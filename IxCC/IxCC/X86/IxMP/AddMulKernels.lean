import IxCC.X86.IxMP.LimbKernels

/-!
# Certified Scalar x86-64 ADX/BMI2 Multiply-Add Kernels (`IxCC.X86.IxMP.AddMulKernels`)

Implements and formally proves machine-code refinement (over `X86.Spec.specRun`, strictly
`⊆ [propext, Classical.choice, Quot.sound]`, zero `sorry`) for the two hot schoolbook/Karatsuba
multiply-add kernels using BMI2 `mulx` and ADX dual-carry chains (`adcx`/`adox`):

1. **`ixmp_addmul1_adx`** (`--isa modern`): zero-prologue 4×-unrolled `mulx`/`adcx`/`adox` loop
   matching GMP `mpn_addmul_1` ABI and refining `IxMP.Mpn.addMulRow`.
2. **`ixmp_addmul2_adx`** (`--isa modern`): zero-spill 4×-unrolled two-pass `mulx`/`adcx`/`adox`
   loop refining `IxMP.Mpn.addMul2Row`.
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP.AddMulKernels

open IxCC.X86
open IxCC.X86.IxMP
open IxCC.X86.IxMP.Algs
open IxCC.X86.IxMP.LimbKernels
open IxMP.Word
open IxMP.Spec
open IxMP.Mpn

local macro "step_seq " e:term : tactic =>
  `(tactic| (apply execScalarSeq_step; · exact $e))

/-! ## Shared ADX Dual-Carry Arithmetic Combinators -/

private theorem encodeRowsList_eq_rowsBytes (rs : List (Op × List Arg)) :
    Encode.encodeRowsList rs = rowsBytes rs := rfl

/-- Exact `Nat` identity for a paired `adcx` + `adox` step into the same accumulator. -/
theorem dual_adcx_adox (x y z : UInt64) (cf of_ : Bool) :
    let t := x + y + (if cf then 1 else 0)
    let cf' := decide (2 ^ 64 ≤ x.toNat + y.toNat + (if cf then 1 else 0))
    let r := t + z + (if of_ then 1 else 0)
    let of' := decide (2 ^ 64 ≤ t.toNat + z.toNat + (if of_ then 1 else 0))
    r.toNat + ((if cf' then 1 else 0) + (if of' then 1 else 0)) * 2 ^ 64 =
      x.toNat + y.toNat + z.toNat + (if cf then 1 else 0) + (if of_ then 1 else 0) := by
  have h1 := adc_step_nat x y cf
  have h2 := adc_step_nat (x + y + (if cf then 1 else 0)) z of_
  dsimp only at h1 h2 ⊢
  calc (x + y + (if cf then 1 else 0) + z + (if of_ then 1 else 0)).toNat +
        ((if decide (2 ^ 64 ≤ x.toNat + y.toNat + (if cf then 1 else 0)) then 1 else 0) +
         (if decide (2 ^ 64 ≤ (x + y + (if cf then 1 else 0)).toNat + z.toNat + (if of_ then 1 else 0)) then 1 else 0)) * 2 ^ 64
      = ((x + y + (if cf then 1 else 0) + z + (if of_ then 1 else 0)).toNat +
         (if decide (2 ^ 64 ≤ (x + y + (if cf then 1 else 0)).toNat + z.toNat + (if of_ then 1 else 0)) then 1 else 0) * 2 ^ 64) +
        (if decide (2 ^ 64 ≤ x.toNat + y.toNat + (if cf then 1 else 0)) then 1 else 0) * 2 ^ 64 := by
          rw [Nat.add_mul, Nat.add_comm ((if decide (2 ^ 64 ≤ x.toNat + y.toNat + (if cf then 1 else 0)) then 1 else 0) * 2 ^ 64), ← Nat.add_assoc]
    _ = ((x + y + (if cf then 1 else 0)).toNat + z.toNat + (if of_ then 1 else 0)) +
        (if decide (2 ^ 64 ≤ x.toNat + y.toNat + (if cf then 1 else 0)) then 1 else 0) * 2 ^ 64 := by rw [h2]
    _ = ((x + y + (if cf then 1 else 0)).toNat +
         (if decide (2 ^ 64 ≤ x.toNat + y.toNat + (if cf then 1 else 0)) then 1 else 0) * 2 ^ 64) +
        z.toNat + (if of_ then 1 else 0) := by ac_rfl
    _ = x.toNat + y.toNat + (if cf then 1 else 0) + z.toNat + (if of_ then 1 else 0) := by rw [h1]
    _ = x.toNat + y.toNat + z.toNat + (if cf then 1 else 0) + (if of_ then 1 else 0) := by ac_rfl

/-- Exact `Nat` identity for a paired `adcx` + `adox` starting with `cf = false, of = false`. -/
theorem dual_adcx_adox_ff (x y z : UInt64) :
    let t := x + y + (if false then 1 else 0)
    let cf' := decide (2 ^ 64 ≤ x.toNat + y.toNat + (if false then 1 else 0))
    let r := t + z + (if false then 1 else 0)
    let of' := decide (2 ^ 64 ≤ t.toNat + z.toNat + (if false then 1 else 0))
    r.toNat + ((if cf' then 1 else 0) + (if of' then 1 else 0)) * 2 ^ 64 =
      x.toNat + y.toNat + z.toNat := by
  have h := dual_adcx_adox x y z false false
  dsimp only at h ⊢
  rw [h]; rfl

/-- Drain of `adcx r, 0; adox r, 0`. -/
theorem dual_drain (x : UInt64) (cf of_ : Bool) :
    let t := x + 0 + (if cf then 1 else 0)
    let cf' := decide (2 ^ 64 ≤ x.toNat + (0 : UInt64).toNat + (if cf then 1 else 0))
    let r := t + 0 + (if of_ then 1 else 0)
    let of' := decide (2 ^ 64 ≤ t.toNat + (0 : UInt64).toNat + (if of_ then 1 else 0))
    r.toNat + ((if cf' then 1 else 0) + (if of' then 1 else 0)) * 2 ^ 64 =
      x.toNat + (if cf then 1 else 0) + (if of_ then 1 else 0) := by
  have h := dual_adcx_adox x 0 0 cf of_
  dsimp only at h ⊢
  have h0 : (0 : UInt64).toNat = 0 := UInt64.toNat_zero
  rw [h]; simp only [h0, Nat.add_zero]

/-- Exact 1-limb ADX `addmul1` identity (overflow flags vanish automatically by `addmul1_step_bound`). -/
theorem adx_combine1 (a0 d0 m c w0 cOut : UInt64) (cf0 cf1 of0 of1 : Bool)
    (h0 : w0.toNat + ((if cf0 then 1 else 0) + (if of0 then 1 else 0)) * 2 ^ 64 =
            (mulWideLo a0 m).toNat + d0.toNat + c.toNat)
    (h1 : cOut.toNat + ((if cf1 then 1 else 0) + (if of1 then 1 else 0)) * 2 ^ 64 =
            (mulWideHi a0 m).toNat + (if cf0 then 1 else 0) + (if of0 then 1 else 0)) :
    w0.toNat + 2 ^ 64 * cOut.toNat = d0.toNat + a0.toNat * m.toNat + c.toNat := by
  have hm0 := IxMP.Word.mulWide_spec a0 m
  have hbnd := addmul1_step_bound d0 a0 m c
  have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
  have e1 := congrArg (2 ^ 64 * ·) h1
  simp only [Nat.mul_add] at e1
  have ec1 : 2 ^ 64 * (((if cf1 then 1 else 0) + (if of1 then 1 else 0)) * 2 ^ 64) =
      ((if cf1 then 1 else 0) + (if of1 then 1 else 0)) * 2 ^ 128 := by rw [Nat.mul_left_comm, h128]
  have ec0 : 2 ^ 64 * (if cf0 then 1 else 0) + 2 ^ 64 * (if of0 then 1 else 0) =
      ((if cf0 then 1 else 0) + (if of0 then 1 else 0)) * 2 ^ 64 := by
    rw [← Nat.mul_add, Nat.mul_comm]
  have hm0' : (mulWideLo a0 m).toNat + 2 ^ 64 * (mulWideHi a0 m).toNat = a0.toNat * m.toNat := by
    rw [Nat.mul_comm (2 ^ 64)]; exact hm0
  rw [ec1] at e1
  have htot : w0.toNat + 2 ^ 64 * cOut.toNat +
      ((if cf1 then 1 else 0) + (if of1 then 1 else 0)) * 2 ^ 128 =
      d0.toNat + a0.toNat * m.toNat + c.toNat := by omega
  have hzero : (if cf1 then 1 else 0) + (if of1 then 1 else 0) = 0 := by
    by_cases hz : (if cf1 then 1 else 0) + (if of1 then 1 else 0) = 0
    · exact hz
    · have hge : 1 * 2 ^ 128 ≤ ((if cf1 then 1 else 0) + (if of1 then 1 else 0)) * 2 ^ 128 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  rw [hzero, Nat.zero_mul, Nat.add_zero] at htot
  exact htot

/-- Exact 4-limb ADX `addmul1` identity (overflow flags vanish automatically by `addmul1_4_bound`). -/
theorem adx_combine4 (a0 a1 a2 a3 d0 d1 d2 d3 m c w0 w1 w2 w3 cOut : UInt64)
    (cf0 cf1 cf2 cf3 cf4 of0 of1 of2 of3 of4 : Bool)
    (h0 : w0.toNat + ((if cf0 then 1 else 0) + (if of0 then 1 else 0)) * 2 ^ 64 =
            (mulWideLo a0 m).toNat + d0.toNat + c.toNat)
    (h1 : w1.toNat + ((if cf1 then 1 else 0) + (if of1 then 1 else 0)) * 2 ^ 64 =
            (mulWideLo a1 m).toNat + d1.toNat + (mulWideHi a0 m).toNat + (if cf0 then 1 else 0) + (if of0 then 1 else 0))
    (h2 : w2.toNat + ((if cf2 then 1 else 0) + (if of2 then 1 else 0)) * 2 ^ 64 =
            (mulWideLo a2 m).toNat + d2.toNat + (mulWideHi a1 m).toNat + (if cf1 then 1 else 0) + (if of1 then 1 else 0))
    (h3 : w3.toNat + ((if cf3 then 1 else 0) + (if of3 then 1 else 0)) * 2 ^ 64 =
            (mulWideLo a3 m).toNat + d3.toNat + (mulWideHi a2 m).toNat + (if cf2 then 1 else 0) + (if of2 then 1 else 0))
    (h4 : cOut.toNat + ((if cf4 then 1 else 0) + (if of4 then 1 else 0)) * 2 ^ 64 =
            (mulWideHi a3 m).toNat + (if cf3 then 1 else 0) + (if of3 then 1 else 0)) :
    w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat + 2 ^ 256 * cOut.toNat =
      (d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * d2.toNat + 2 ^ 192 * d3.toNat) +
      (a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat) * m.toNat +
      c.toNat := by
  have hm0 := IxMP.Word.mulWide_spec a0 m
  have hm1 := IxMP.Word.mulWide_spec a1 m
  have hm2 := IxMP.Word.mulWide_spec a2 m
  have hm3 := IxMP.Word.mulWide_spec a3 m
  have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
  have h192 : (2 ^ 128 : Nat) * 2 ^ 64 = 2 ^ 192 := by decide
  have h256 : (2 ^ 192 : Nat) * 2 ^ 64 = 2 ^ 256 := by decide
  have hpow4 : (2 ^ 64 : Nat) ^ 4 = 2 ^ 256 := by decide
  let B5 : Nat := 2 ^ 256 * 2 ^ 64
  have hDlt : d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * d2.toNat + 2 ^ 192 * d3.toNat < (2 ^ 64) ^ 4 := by
    have := UInt64.toNat_lt d0; have := UInt64.toNat_lt d1
    have := UInt64.toNat_lt d2; have := UInt64.toNat_lt d3
    rw [hpow4]; omega
  have hAlt : a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat < (2 ^ 64) ^ 4 := by
    have := UInt64.toNat_lt a0; have := UInt64.toNat_lt a1
    have := UInt64.toNat_lt a2; have := UInt64.toNat_lt a3
    rw [hpow4]; omega
  have hbnd : (d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * d2.toNat + 2 ^ 192 * d3.toNat) + c.toNat +
      (a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat) * m.toNat < B5 := by
    have h := addmul1_gen_bound (by decide) hDlt hAlt (UInt64.toNat_lt m) (UInt64.toNat_lt c)
    rw [hpow4] at h; exact h
  have e1 := congrArg (2 ^ 64 * ·) h1
  have e2 := congrArg (2 ^ 128 * ·) h2
  have e3 := congrArg (2 ^ 192 * ·) h3
  have e4 := congrArg (2 ^ 256 * ·) h4
  simp only [Nat.mul_add] at e1 e2 e3 e4
  have ec1 : 2 ^ 64 * (((if cf1 then 1 else 0) + (if of1 then 1 else 0)) * 2 ^ 64) =
      ((if cf1 then 1 else 0) + (if of1 then 1 else 0)) * 2 ^ 128 := by rw [Nat.mul_left_comm, h128]
  have ec2 : 2 ^ 128 * (((if cf2 then 1 else 0) + (if of2 then 1 else 0)) * 2 ^ 64) =
      ((if cf2 then 1 else 0) + (if of2 then 1 else 0)) * 2 ^ 192 := by rw [Nat.mul_left_comm, h192]
  have ec3 : 2 ^ 192 * (((if cf3 then 1 else 0) + (if of3 then 1 else 0)) * 2 ^ 64) =
      ((if cf3 then 1 else 0) + (if of3 then 1 else 0)) * 2 ^ 256 := by rw [Nat.mul_left_comm, h256]
  have ec4 : 2 ^ 256 * (((if cf4 then 1 else 0) + (if of4 then 1 else 0)) * 2 ^ 64) =
      ((if cf4 then 1 else 0) + (if of4 then 1 else 0)) * B5 := Nat.mul_left_comm ..
  have ed0 : 2 ^ 64 * (if cf0 then 1 else 0) + 2 ^ 64 * (if of0 then 1 else 0) =
      ((if cf0 then 1 else 0) + (if of0 then 1 else 0)) * 2 ^ 64 := by rw [← Nat.mul_add, Nat.mul_comm]
  have ed1 : 2 ^ 128 * (if cf1 then 1 else 0) + 2 ^ 128 * (if of1 then 1 else 0) =
      ((if cf1 then 1 else 0) + (if of1 then 1 else 0)) * 2 ^ 128 := by rw [← Nat.mul_add, Nat.mul_comm]
  have ed2 : 2 ^ 192 * (if cf2 then 1 else 0) + 2 ^ 192 * (if of2 then 1 else 0) =
      ((if cf2 then 1 else 0) + (if of2 then 1 else 0)) * 2 ^ 192 := by rw [← Nat.mul_add, Nat.mul_comm]
  have ed3 : 2 ^ 256 * (if cf3 then 1 else 0) + 2 ^ 256 * (if of3 then 1 else 0) =
      ((if cf3 then 1 else 0) + (if of3 then 1 else 0)) * 2 ^ 256 := by rw [← Nat.mul_add, Nat.mul_comm]
  rw [ec1] at e1; rw [ec2] at e2; rw [ec3] at e3; rw [ec4] at e4
  have pm0 : (mulWideLo a0 m).toNat + 2 ^ 64 * (mulWideHi a0 m).toNat = a0.toNat * m.toNat := by
    rw [Nat.mul_comm (2 ^ 64)]; exact hm0
  have pm1 : 2 ^ 64 * (mulWideLo a1 m).toNat + 2 ^ 128 * (mulWideHi a1 m).toNat = 2 ^ 64 * (a1.toNat * m.toNat) := by
    have h := congrArg (2 ^ 64 * ·) hm1; rw [Nat.mul_add, Nat.mul_left_comm, h128, Nat.mul_comm (mulWideHi a1 m).toNat] at h; exact h
  have pm2 : 2 ^ 128 * (mulWideLo a2 m).toNat + 2 ^ 192 * (mulWideHi a2 m).toNat = 2 ^ 128 * (a2.toNat * m.toNat) := by
    have h := congrArg (2 ^ 128 * ·) hm2; rw [Nat.mul_add, Nat.mul_left_comm, h192, Nat.mul_comm (mulWideHi a2 m).toNat] at h; exact h
  have pm3 : 2 ^ 192 * (mulWideLo a3 m).toNat + 2 ^ 256 * (mulWideHi a3 m).toNat = 2 ^ 192 * (a3.toNat * m.toNat) := by
    have h := congrArg (2 ^ 192 * ·) hm3; rw [Nat.mul_add, Nat.mul_left_comm, h256, Nat.mul_comm (mulWideHi a3 m).toNat] at h; exact h
  have hmulDist : (a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat) * m.toNat =
      a0.toNat * m.toNat + 2 ^ 64 * (a1.toNat * m.toNat) + 2 ^ 128 * (a2.toNat * m.toNat) + 2 ^ 192 * (a3.toNat * m.toNat) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  have htot : w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat + 2 ^ 256 * cOut.toNat +
      ((if cf4 then 1 else 0) + (if of4 then 1 else 0)) * B5 =
      (d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * d2.toNat + 2 ^ 192 * d3.toNat) +
      (a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat) * m.toNat + c.toNat := by
    rw [hmulDist]; omega
  have hzero : (if cf4 then 1 else 0) + (if of4 then 1 else 0) = 0 := by
    by_cases hz : (if cf4 then 1 else 0) + (if of4 then 1 else 0) = 0
    · exact hz
    · have hge : 1 * B5 ≤ ((if cf4 then 1 else 0) + (if of4 then 1 else 0)) * B5 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  rw [hzero, Nat.zero_mul, Nat.add_zero] at htot
  exact htot

/-- Combine Pass 1 (`w0..w4 = d0..3 + c0 + a0..3 * m0`) and Pass 2 (`u0..u2, c0', c1' = w1..w4 + c1 + a0..3 * m1`)
into the exact 4-limb 2-row multiply-add identity. -/
theorem adx_twoPass4_combine
    (dVal aVal : Nat) (m0 m1 c0 c1 w0 u0 u1 u2 c0' c1' w1 w2 w3 w4 : UInt64)
    (hp1 : w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat + 2 ^ 256 * w4.toNat =
             dVal + aVal * m0.toNat + c0.toNat)
    (hp2 : u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat + 2 ^ 192 * c0'.toNat + 2 ^ 256 * c1'.toNat =
             (w1.toNat + 2 ^ 64 * w2.toNat + 2 ^ 128 * w3.toNat + 2 ^ 192 * w4.toNat) +
             aVal * m1.toNat + c1.toNat) :
    (w0.toNat + 2 ^ 64 * u0.toNat + 2 ^ 128 * u1.toNat + 2 ^ 192 * u2.toNat) +
      (2 ^ 64) ^ 4 * (c0'.toNat + 2 ^ 64 * c1'.toNat) =
      dVal + aVal * (m0.toNat + 2 ^ 64 * m1.toNat) + (c0.toNat + 2 ^ 64 * c1.toNat) := by
  have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
  have h192 : (2 ^ 64 : Nat) * 2 ^ 128 = 2 ^ 192 := by decide
  have h256 : (2 ^ 64 : Nat) * 2 ^ 192 = 2 ^ 256 := by decide
  have hpow4 : (2 ^ 64 : Nat) ^ 4 = 2 ^ 256 := by decide
  have hmul2 := congrArg (2 ^ 64 * ·) hp2
  simp only [Nat.mul_add] at hmul2
  rw [← Nat.mul_assoc (2 ^ 64) (2 ^ 64), h128,
      ← Nat.mul_assoc (2 ^ 64) (2 ^ 128), h192,
      ← Nat.mul_assoc (2 ^ 64) (2 ^ 192), h256] at hmul2
  have hc1eq : 2 ^ 256 * (2 ^ 64 * c1'.toNat) = 2 ^ 64 * (2 ^ 256 * c1'.toNat) := Nat.mul_left_comm ..
  rw [hpow4, Nat.mul_add (2 ^ 256), hc1eq, Nat.mul_add aVal, Nat.mul_left_comm aVal (2 ^ 64) m1.toNat]
  omega

/-- Combine Pass 1 (`w0 + 2^64*w1 = d0 + a0*m0 + c0`) and Pass 2 (`c0' + 2^64*c1' = w1 + a0*m1 + c1`)
into the exact 1-limb 2-row multiply-add identity. -/
theorem adx_twoPass1_combine
    (d0 a0 m0 m1 c0 c1 w0 w1 c0' c1' : UInt64)
    (hp1 : w0.toNat + 2 ^ 64 * w1.toNat = d0.toNat + a0.toNat * m0.toNat + c0.toNat)
    (hp2 : c0'.toNat + 2 ^ 64 * c1'.toNat = w1.toNat + a0.toNat * m1.toNat + c1.toNat) :
    w0.toNat + 2 ^ 64 * (c0'.toNat + 2 ^ 64 * c1'.toNat) =
      d0.toNat + a0.toNat * (m0.toNat + 2 ^ 64 * m1.toNat) + (c0.toNat + 2 ^ 64 * c1.toNat) := by
  have hmul2 := congrArg (2 ^ 64 * ·) hp2
  simp only [Nat.mul_add] at hmul2
  rw [Nat.mul_add a0.toNat, Nat.mul_left_comm a0.toNat (2 ^ 64) m1.toNat]
  omega

/-! ## 1. Certified `ixmp_addmul1_adx` (`--isa modern`, Zero-Prologue 4×-Unrolled ADX Loop) -/

/-- `ixmp_addmul1_adx(rdi = dst, rsi = a, rdx = n, rcx = m) -> rax = carry_out`. -/
def am1_entry : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r8,  .reg .rdx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rcx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rcx, .reg .r8]),
  ({ mn := .shr, w := .w64, form := .MI }, [.reg .rcx, .imm (2 : UInt8).toUInt64]),
  ({ mn := .and, w := .w64, form := .MI8 }, [.reg .r8, .imm 3]),
  ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
  ({ mn := .test, w := .w64, form := .MR }, [.reg .rcx, .reg .rcx])
]

/-- 4×-unrolled dual-carry `mulx`/`adcx`/`adox` loop body (22 linear instructions, zero spills). -/
def am1_loop4Body : List (Op × List Arg) := [
  ({ mn := .xor, w := .w32, form := .MR }, [.reg .r11, .reg .r11]),
  -- Limb 0: lo -> r9, hi -> r10; r9 += dst[0] (CF) + rax (OF)
  (Op.mulxVRM .w64, [.reg .r9, .reg .r10, .mem (Asm.mBase .rsi 0)]),
  (Op.adcxRM .w64,  [.reg .r9, .mem (Asm.mBase .rdi 0)]),
  (Op.adoxRM .w64,  [.reg .r9, .reg .rax]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .r9]),
  -- Limb 1: lo -> r9, hi -> rax; r9 += dst[1] (CF) + hi0(r10) (OF)
  (Op.mulxVRM .w64, [.reg .r9, .reg .rax, .mem (Asm.mBase .rsi 8)]),
  (Op.adcxRM .w64,  [.reg .r9, .mem (Asm.mBase .rdi 8)]),
  (Op.adoxRM .w64,  [.reg .r9, .reg .r10]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 8), .reg .r9]),
  -- Limb 2: lo -> r9, hi -> r10; r9 += dst[2] (CF) + hi1(rax) (OF)
  (Op.mulxVRM .w64, [.reg .r9, .reg .r10, .mem (Asm.mBase .rsi 16)]),
  (Op.adcxRM .w64,  [.reg .r9, .mem (Asm.mBase .rdi 16)]),
  (Op.adoxRM .w64,  [.reg .r9, .reg .rax]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 16), .reg .r9]),
  -- Limb 3: lo -> r9, hi -> rax; r9 += dst[3] (CF) + hi2(r10) (OF)
  (Op.mulxVRM .w64, [.reg .r9, .reg .rax, .mem (Asm.mBase .rsi 24)]),
  (Op.adcxRM .w64,  [.reg .r9, .mem (Asm.mBase .rdi 24)]),
  (Op.adoxRM .w64,  [.reg .r9, .reg .r10]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 24), .reg .r9]),
  -- Drain CF and OF into hi3(rax)
  (Op.adcxRM .w64,  [.reg .rax, .reg .r11]),
  (Op.adoxRM .w64,  [.reg .rax, .reg .r11]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, .mem (Asm.mBase .rsi 32)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 32)]),
  (Op.decM .w64, [.reg .rcx])
]

def am1_tailCheck : List (Op × List Arg) := [
  ({ mn := .test, w := .w64, form := .MR }, [.reg .r8, .reg .r8])
]

def am1_tail1Body : List (Op × List Arg) := [
  ({ mn := .xor, w := .w32, form := .MR }, [.reg .r11, .reg .r11]),
  (Op.mulxVRM .w64, [.reg .r9, .reg .r10, .mem (Asm.mBase .rsi 0)]),
  (Op.adcxRM .w64,  [.reg .r9, .mem (Asm.mBase .rdi 0)]),
  (Op.adoxRM .w64,  [.reg .r9, .reg .rax]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .r9]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rax, .reg .r10]),
  (Op.adcxRM .w64,  [.reg .rax, .reg .r11]),
  (Op.adoxRM .w64,  [.reg .rax, .reg .r11]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, .mem (Asm.mBase .rsi 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 8)]),
  (Op.decM .w64, [.reg .r8])
]

def am1_offLoop4 : Nat := (rowsBytes am1_entry).length + 6
def am1_offJnz4  : Nat := am1_offLoop4 + (rowsBytes am1_loop4Body).length
def am1_offTailC : Nat := am1_offJnz4 + 6
def am1_offTail1 : Nat := am1_offTailC + (rowsBytes am1_tailCheck).length + 6
def am1_offJnz1  : Nat := am1_offTail1 + (rowsBytes am1_tail1Body).length
def am1_offRet   : Nat := am1_offJnz1 + 6

def am1_jzSkip4 : Op × List Arg := (Op.jccRel32 .eq, [.imm (rel32Disp am1_offLoop4 am1_offTailC)])
def am1_jnz4    : Op × List Arg := (Op.jccRel32 .ne, [.imm (rel32Disp am1_offTailC am1_offLoop4)])
def am1_jzSkip1 : Op × List Arg := (Op.jccRel32 .eq, [.imm (rel32Disp am1_offTail1 am1_offRet)])
def am1_jnz1    : Op × List Arg := (Op.jccRel32 .ne, [.imm (rel32Disp am1_offRet am1_offTail1)])
def am1_retRow  : Op × List Arg := (Op.retZO, [])

def ixmp_addmul1_adx_rows : List (Op × List Arg) :=
  am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
  am1_tailCheck ++ [am1_jzSkip1] ++ am1_tail1Body ++ [am1_jnz1] ++ [am1_retRow]

def ixmp_addmul1_adx_bytes : ByteArray :=
  ⟨(rowsBytes ixmp_addmul1_adx_rows).toArray⟩

private theorem am1_rows_valid : rowsValid ixmp_addmul1_adx_rows = true := by decide +kernel
private theorem am1_entry_lin : am1_entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem am1_loop4_lin : am1_loop4Body.all (fun p => isLinearOp p.1) = true := by decide
private theorem am1_tailC_lin : am1_tailCheck.all (fun p => isLinearOp p.1) = true := by decide
private theorem am1_tail1_lin : am1_tail1Body.all (fun p => isLinearOp p.1) = true := by decide

private theorem am1_len_jz4  : (Encode.encodeList am1_jzSkip4.1 am1_jzSkip4.2).length = 6 := by decide
private theorem am1_len_jnz4 : (Encode.encodeList am1_jnz4.1 am1_jnz4.2).length = 6 := by decide
private theorem am1_len_jz1  : (Encode.encodeList am1_jzSkip1.1 am1_jzSkip1.2).length = 6 := by decide
private theorem am1_len_jnz1 : (Encode.encodeList am1_jnz1.1 am1_jnz1.2).length = 6 := by decide
private theorem am1_len_entry_lt : (rowsBytes am1_entry).length < 1000 := by decide +kernel
private theorem am1_len_loop4_lt : (rowsBytes am1_loop4Body).length < 1000 := by decide +kernel
private theorem am1_len_tailC_lt : (rowsBytes am1_tailCheck).length < 1000 := by decide +kernel
private theorem am1_len_tail1_lt : (rowsBytes am1_tail1Body).length < 1000 := by decide +kernel

private theorem am1_off_bounds :
    am1_offLoop4 < 2 ^ 31 ∧ am1_offJnz4 < 2 ^ 31 ∧ am1_offTailC < 2 ^ 31 ∧
    am1_offTail1 < 2 ^ 31 ∧ am1_offJnz1 < 2 ^ 31 ∧ am1_offRet < 2 ^ 31 := by
  unfold am1_offRet am1_offJnz1 am1_offTail1 am1_offTailC am1_offJnz4 am1_offLoop4
  have := am1_len_entry_lt; have := am1_len_loop4_lt
  have := am1_len_tailC_lt; have := am1_len_tail1_lt
  omega

/-- Straight-line effect of one 4-limb `am1_loop4Body` iteration. -/
private theorem exec_am1_loop4Body
    (dstPtr aPtr m c : Word) (dst a : Array UInt64) (i cnt : Nat)
    (hsz : dst.size = a.size) (hi : i + 4 ≤ a.size) (hcnt : 1 ≤ cnt)
    (hdisj : DisjointRanges dstPtr a.size aPtr a.size)
    (st : ByteEval.State)
    (hmD : MemArray st.core.memory dstPtr dst) (hwD : MemWritable st.core.memory dstPtr a.size)
    (hmA : MemArray st.core.memory aPtr a)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrdx : st.core.readReg .rdx = m)
    (hrcx : st.core.readReg .rcx = UInt64.ofNat cnt)
    (hrax : st.core.readReg .rax = c) :
    ∃ (st' : ByteEval.State) (dst' : Array UInt64) (c' : Word),
      execScalarSeq am1_loop4Body st = .ok st' ∧
      st'.rip = st.rip + UInt64.ofNat (rowsBytes am1_loop4Body).length ∧
      dst'.size = dst.size ∧
      (∀ k, k < i ∨ i + 4 ≤ k → limbAt dst' k = limbAt dst k) ∧
      natOfWindow dst' i 4 + c'.toNat * (2 ^ 64) ^ 4 =
        natOfWindow dst i 4 + natOfWindow a i 4 * m.toNat + c.toNat ∧
      MemArray st'.core.memory dstPtr dst' ∧
      MemWritable st'.core.memory dstPtr a.size ∧
      MemArray st'.core.memory aPtr a ∧
      st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rdx = m ∧
      st'.core.readReg .rcx = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rax = c' ∧
      st'.core.readReg .r8 = st.core.readReg .r8 ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hnoD := hmD.noWrap; rw [hsz] at hnoD
  have hnoA := hmA.noWrap
  let a0 := a[i]'(by omega); let a1 := a[i+1]'(by omega)
  let a2 := a[i+2]'(by omega); let a3 := a[i+3]'(by omega)
  let d0 := dst[i]'(by omega); let d1 := dst[i+1]'(by omega)
  let d2 := dst[i+2]'(by omega); let d3 := dst[i+3]'(by omega)
  let lo0 := mulWideLo a0 m; let hi0 := mulWideHi a0 m
  let t0 := lo0 + d0 + (if false then 1 else 0)
  let cf0 := decide (2 ^ 64 ≤ lo0.toNat + d0.toNat + (if false then 1 else 0))
  let w0 := t0 + c + (if false then 1 else 0)
  let of0 := decide (2 ^ 64 ≤ t0.toNat + c.toNat + (if false then 1 else 0))
  let lo1 := mulWideLo a1 m; let hi1 := mulWideHi a1 m
  let t1 := lo1 + d1 + (if cf0 then 1 else 0)
  let cf1 := decide (2 ^ 64 ≤ lo1.toNat + d1.toNat + (if cf0 then 1 else 0))
  let w1 := t1 + hi0 + (if of0 then 1 else 0)
  let of1 := decide (2 ^ 64 ≤ t1.toNat + hi0.toNat + (if of0 then 1 else 0))
  let lo2 := mulWideLo a2 m; let hi2 := mulWideHi a2 m
  let t2 := lo2 + d2 + (if cf1 then 1 else 0)
  let cf2 := decide (2 ^ 64 ≤ lo2.toNat + d2.toNat + (if cf1 then 1 else 0))
  let w2 := t2 + hi1 + (if of1 then 1 else 0)
  let of2 := decide (2 ^ 64 ≤ t2.toNat + hi1.toNat + (if of1 then 1 else 0))
  let lo3 := mulWideLo a3 m; let hi3 := mulWideHi a3 m
  let t3 := lo3 + d3 + (if cf2 then 1 else 0)
  let cf3 := decide (2 ^ 64 ≤ lo3.toNat + d3.toNat + (if cf2 then 1 else 0))
  let w3 := t3 + hi2 + (if of2 then 1 else 0)
  let of3 := decide (2 ^ 64 ≤ t3.toNat + hi2.toNat + (if of2 then 1 else 0))
  let td := hi3 + 0 + (if cf3 then 1 else 0)
  let cf4 := decide (2 ^ 64 ≤ hi3.toNat + (0 : UInt64).toNat + (if cf3 then 1 else 0))
  let c' := td + 0 + (if of3 then 1 else 0)
  let of4 := decide (2 ^ 64 ≤ td.toNat + (0 : UInt64).toNat + (if of3 then 1 else 0))
  -- Memory chain
  let m1 := st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * i)) w0
  let m2 := m1.write64 (dstPtr + UInt64.ofNat (8 * (i + 1))) w1
  let m3 := m2.write64 (dstPtr + UInt64.ofNat (8 * (i + 2))) w2
  let m4 := m3.write64 (dstPtr + UInt64.ofNat (8 * (i + 3))) w3
  let arr1 := dst.set i w0 (by omega)
  let arr2 := arr1.set (i + 1) w1 (by simp only [arr1, Array.size_set]; omega)
  let arr3 := arr2.set (i + 2) w2 (by simp only [arr2, arr1, Array.size_set]; omega)
  let arr4 := arr3.set (i + 3) w3 (by simp only [arr3, arr2, arr1, Array.size_set]; omega)
  have hmD1 : MemArray m1 dstPtr arr1 := memArray_write64 hmD (by omega) w0
  have hmD2 : MemArray m2 dstPtr arr2 := memArray_write64 hmD1 (by simp only [arr1, Array.size_set]; omega) w1
  have hmD3 : MemArray m3 dstPtr arr3 := memArray_write64 hmD2 (by simp only [arr2, arr1, Array.size_set]; omega) w2
  have hmD4 : MemArray m4 dstPtr arr4 := memArray_write64 hmD3 (by simp only [arr3, arr2, arr1, Array.size_set]; omega) w3
  have hmA1 : MemArray m1 aPtr a := memArray_write64_disjoint hmA hnoD hmD.aligned hdisj (by omega) w0
  have hmA2 : MemArray m2 aPtr a := memArray_write64_disjoint hmA1 hnoD hmD.aligned hdisj (by omega) w1
  have hmA3 : MemArray m3 aPtr a := memArray_write64_disjoint hmA2 hnoD hmD.aligned hdisj (by omega) w2
  have hmA4 : MemArray m4 aPtr a := memArray_write64_disjoint hmA3 hnoD hmD.aligned hdisj (by omega) w3
  have hwD1 := memWritable_write64 hwD (dstPtr + UInt64.ofNat (8 * i)) w0
  have hwD2 := memWritable_write64 hwD1 (dstPtr + UInt64.ofNat (8 * (i + 1))) w1
  have hwD3 := memWritable_write64 hwD2 (dstPtr + UInt64.ofNat (8 * (i + 2))) w2
  have hwD4 := memWritable_write64 hwD3 (dstPtr + UInt64.ofNat (8 * (i + 3))) w3
  -- Core checkpoints
  let c0 := st.core.setReg .r11 0
  let c1 := { ((((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).setReg .r9 w0) with memory := m1 }
  let c2 := { ((((c1.setReg .r9 lo1).setReg .rax hi1).setReg .r9 t1).setReg .r9 w1) with memory := m2 }
  let c3 := { ((((c2.setReg .r9 lo2).setReg .r10 hi2).setReg .r9 t2).setReg .r9 w2) with memory := m3 }
  let c4 := { ((((c3.setReg .r9 lo3).setReg .rax hi3).setReg .r9 t3).setReg .r9 w3) with memory := m4 }
  let c5 := ((((c4.setReg .rax td).setReg .rax c')
              |>.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rcx (UInt64.ofNat cnt - 1)
  have hseq : ∃ rip', execScalarSeq am1_loop4Body st =
      .ok { core := c5
            rip := rip'
            flags := {
              carry := some cf4
              zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold am1_loop4Body
    -- 1. xor r11d, r11d
    step_seq exec_xor32Self .r11 _ _
    -- 2. mulx r10, r9, [rsi+0]
    step_seq exec_mulxRM .r9 .r10 _ a0 _ _ (by
      rw [mBase_eval, show c0.readReg .rsi = st.core.readReg .rsi by simp [c0, readReg_setReg],
          hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hmA (by omega))
    rw [show c0.readReg .rdx = m by simp [c0, readReg_setReg, hrdx]]
    -- 3. adcx r9, [rdi+0]
    step_seq exec_adcxRM .r9 _ d0 false _ _ rfl (by
      rw [mBase_eval, show ((c0.setReg .r9 lo0).setReg .r10 hi0).readReg .rdi = st.core.readReg .rdi by
            simp [c0, readReg_setReg], hrdi,
          show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hmD (by omega))
    rw [show ((c0.setReg .r9 lo0).setReg .r10 hi0).readReg .r9 = lo0 by simp [readReg_setReg]]
    -- 4. adox r9, rax
    step_seq exec_adoxRR .r9 .rax false _ _ rfl
    rw [show (((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).readReg .r9 = t0 by simp [readReg_setReg],
        show (((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).readReg .rax = c by simp [c0, readReg_setReg, hrax]]
    -- 5. mov [rdi+0], r9
    step_seq exec_store64 _ .r9 m1 _ _ (by
      rw [mBase_eval, show ((((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).setReg .r9 w0).readReg .rdi = st.core.readReg .rdi by
            simp [c0, readReg_setReg], hrdi,
          show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show ((((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).setReg .r9 w0).readReg .r9 = w0 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD (by omega))
    -- 6. mulx rax, r9, [rsi+8]
    step_seq exec_mulxRM .r9 .rax _ a1 _ _ (by
      rw [mBase_eval, show c1.readReg .rsi = st.core.readReg .rsi by simp [c1, c0, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb aPtr i 1 (by omega)]
      exact read64?_of_memArray hmA1 (by omega))
    rw [show c1.readReg .rdx = m by simp [c1, c0, readReg_withMem, readReg_setReg, hrdx]]
    -- 7. adcx r9, [rdi+8]
    step_seq exec_adcxRM .r9 _ d1 cf0 _ _ rfl (by
      rw [mBase_eval, show ((c1.setReg .r9 lo1).setReg .rax hi1).readReg .rdi = st.core.readReg .rdi by
            simp [c1, c0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega)]
      have hread := read64?_of_memArray hmD1 (show i + 1 < arr1.size by simp only [arr1, Array.size_set]; omega)
      have hget : arr1[i + 1]'(by simp only [arr1, Array.size_set]; omega) = d1 :=
        Array.getElem_set_ne (by omega) (by omega) (by omega)
      rw [hget] at hread; exact hread)
    rw [show ((c1.setReg .r9 lo1).setReg .rax hi1).readReg .r9 = lo1 by simp [readReg_setReg]]
    -- 8. adox r9, r10
    step_seq exec_adoxRR .r9 .r10 of0 _ _ rfl
    rw [show (((c1.setReg .r9 lo1).setReg .rax hi1).setReg .r9 t1).readReg .r9 = t1 by simp [readReg_setReg],
        show (((c1.setReg .r9 lo1).setReg .rax hi1).setReg .r9 t1).readReg .r10 = hi0 by simp [c1, readReg_withMem, readReg_setReg]]
    -- 9. mov [rdi+8], r9
    step_seq exec_store64 _ .r9 m2 _ _ (by
      rw [mBase_eval, show ((((c1.setReg .r9 lo1).setReg .rax hi1).setReg .r9 t1).setReg .r9 w1).readReg .rdi = st.core.readReg .rdi by
            simp [c1, c0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega),
          show ((((c1.setReg .r9 lo1).setReg .rax hi1).setReg .r9 t1).setReg .r9 w1).readReg .r9 = w1 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD1 (by omega))
    -- 10. mulx r10, r9, [rsi+16]
    step_seq exec_mulxRM .r9 .r10 _ a2 _ _ (by
      rw [mBase_eval, show c2.readReg .rsi = st.core.readReg .rsi by simp [c2, c1, c0, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb aPtr i 2 (by omega)]
      exact read64?_of_memArray hmA2 (by omega))
    rw [show c2.readReg .rdx = m by simp [c2, c1, c0, readReg_withMem, readReg_setReg, hrdx]]
    -- 11. adcx r9, [rdi+16]
    step_seq exec_adcxRM .r9 _ d2 cf1 _ _ rfl (by
      rw [mBase_eval, show ((c2.setReg .r9 lo2).setReg .r10 hi2).readReg .rdi = st.core.readReg .rdi by
            simp [c2, c1, c0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb dstPtr i 2 (by omega)]
      have hread := read64?_of_memArray hmD2 (show i + 2 < arr2.size by simp only [arr2, arr1, Array.size_set]; omega)
      have hget : arr2[i + 2]'(by simp only [arr2, arr1, Array.size_set]; omega) = d2 := by
        simp only [arr2, arr1]
        rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
            Array.getElem_set_ne (by omega) (by omega) (by omega)]
      rw [hget] at hread; exact hread)
    rw [show ((c2.setReg .r9 lo2).setReg .r10 hi2).readReg .r9 = lo2 by simp [readReg_setReg]]
    -- 12. adox r9, rax
    step_seq exec_adoxRR .r9 .rax of1 _ _ rfl
    rw [show (((c2.setReg .r9 lo2).setReg .r10 hi2).setReg .r9 t2).readReg .r9 = t2 by simp [readReg_setReg],
        show (((c2.setReg .r9 lo2).setReg .r10 hi2).setReg .r9 t2).readReg .rax = hi1 by simp [c2, readReg_withMem, readReg_setReg]]
    -- 13. mov [rdi+16], r9
    step_seq exec_store64 _ .r9 m3 _ _ (by
      rw [mBase_eval, show ((((c2.setReg .r9 lo2).setReg .r10 hi2).setReg .r9 t2).setReg .r9 w2).readReg .rdi = st.core.readReg .rdi by
            simp [c2, c1, c0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb dstPtr i 2 (by omega),
          show ((((c2.setReg .r9 lo2).setReg .r10 hi2).setReg .r9 t2).setReg .r9 w2).readReg .r9 = w2 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD2 (by omega))
    -- 14. mulx rax, r9, [rsi+24]
    step_seq exec_mulxRM .r9 .rax _ a3 _ _ (by
      rw [mBase_eval, show c3.readReg .rsi = st.core.readReg .rsi by simp [c3, c2, c1, c0, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb aPtr i 3 (by omega)]
      exact read64?_of_memArray hmA3 (by omega))
    rw [show c3.readReg .rdx = m by simp [c3, c2, c1, c0, readReg_withMem, readReg_setReg, hrdx]]
    -- 15. adcx r9, [rdi+24]
    step_seq exec_adcxRM .r9 _ d3 cf2 _ _ rfl (by
      rw [mBase_eval, show ((c3.setReg .r9 lo3).setReg .rax hi3).readReg .rdi = st.core.readReg .rdi by
            simp [c3, c2, c1, c0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb dstPtr i 3 (by omega)]
      have hread := read64?_of_memArray hmD3 (show i + 3 < arr3.size by simp only [arr3, arr2, arr1, Array.size_set]; omega)
      have hget : arr3[i + 3]'(by simp only [arr3, arr2, arr1, Array.size_set]; omega) = d3 := by
        simp only [arr3, arr2, arr1]
        rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
            Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
            Array.getElem_set_ne (by omega) (by omega) (by omega)]
      rw [hget] at hread; exact hread)
    rw [show ((c3.setReg .r9 lo3).setReg .rax hi3).readReg .r9 = lo3 by simp [readReg_setReg]]
    -- 16. adox r9, r10
    step_seq exec_adoxRR .r9 .r10 of2 _ _ rfl
    rw [show (((c3.setReg .r9 lo3).setReg .rax hi3).setReg .r9 t3).readReg .r9 = t3 by simp [readReg_setReg],
        show (((c3.setReg .r9 lo3).setReg .rax hi3).setReg .r9 t3).readReg .r10 = hi2 by simp [c3, readReg_withMem, readReg_setReg]]
    -- 17. mov [rdi+24], r9
    step_seq exec_store64 _ .r9 m4 _ _ (by
      rw [mBase_eval, show ((((c3.setReg .r9 lo3).setReg .rax hi3).setReg .r9 t3).setReg .r9 w3).readReg .rdi = st.core.readReg .rdi by
            simp [c3, c2, c1, c0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb dstPtr i 3 (by omega),
          show ((((c3.setReg .r9 lo3).setReg .rax hi3).setReg .r9 t3).setReg .r9 w3).readReg .r9 = w3 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD3 (by omega))
    -- 18. adcx rax, r11
    step_seq exec_adcxRR .rax .r11 cf3 _ _ rfl
    rw [show c4.readReg .rax = hi3 by simp [c4, readReg_withMem, readReg_setReg],
        show c4.readReg .r11 = 0 by simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]]
    -- 19. adox rax, r11
    step_seq exec_adoxRR .rax .r11 of3 _ _ rfl
    rw [show (c4.setReg .rax td).readReg .rax = td by simp [readReg_setReg],
        show (c4.setReg .rax td).readReg .r11 = 0 by simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]]
    -- 20. lea rsi, [rsi+32]
    step_seq exec_lea64 .rsi _ _ _
    rw [show (Asm.mBase .rsi 32).eval ((c4.setReg .rax td).setReg .rax c') = aPtr + UInt64.ofNat (8 * (i + 4)) by
      rw [mBase_eval, show ((c4.setReg .rax td).setReg .rax c').readReg .rsi = st.core.readReg .rsi by
            simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg], hrsi,
          show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb aPtr i 4 (by omega)]]
    -- 21. lea rdi, [rdi+32]
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 32).eval (((c4.setReg .rax td).setReg .rax c').setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))) =
        dstPtr + UInt64.ofNat (8 * (i + 4)) by
      rw [mBase_eval, show (((c4.setReg .rax td).setReg .rax c').setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rdi = st.core.readReg .rdi by
            simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb dstPtr i 4 (by omega)]]
    -- 22. dec rcx
    step_seq exec_dec64 .rcx _ _
    rw [show ((((c4.setReg .rax td).setReg .rax c').setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rcx = UInt64.ofNat cnt by
      simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg, hrcx]]
    exact execScalarSeq_nil _
  obtain ⟨rip', hseq⟩ := hseq
  have hrip' : rip' = st.rip + UInt64.ofNat (rowsBytes am1_loop4Body).length :=
    execScalarSeq_rip am1_loop4Body (fun p hp => List.all_eq_true.mp am1_loop4_lin p hp) st _ hseq
  subst hrip'
  have hnat4 : natOfWindow arr4 i 4 + c'.toNat * (2 ^ 64) ^ 4 =
      natOfWindow dst i 4 + natOfWindow a i 4 * m.toNat + c.toNat := by
    have hsz4 : arr4.size = dst.size := by simp [arr4, arr3, arr2, arr1]
    rw [natOfWindow_four arr4 i (by omega), natOfWindow_four dst i (by omega), natOfWindow_four a i (by omega)]
    have hg0 : arr4[i]'(by omega) = w0 := by
      simp only [arr4, arr3, arr2, arr1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega), Array.getElem_set_self]
    have hg1 : arr4[i + 1]'(by omega) = w1 := by
      simp only [arr4, arr3, arr2, arr1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega), Array.getElem_set_self]
    have hg2 : arr4[i + 2]'(by omega) = w2 := by
      simp only [arr4, arr3, arr2, arr1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega), Array.getElem_set_self]
    have hg3 : arr4[i + 3]'(by omega) = w3 := by simp only [arr4, arr3, arr2, arr1, Array.getElem_set_self]
    rw [hg0, hg1, hg2, hg3, show (2 ^ 64 : Nat) ^ 4 = 2 ^ 256 by decide, Nat.mul_comm c'.toNat (2 ^ 256)]
    have hs0 := dual_adcx_adox lo0 d0 c false false
    have hs1 := dual_adcx_adox lo1 d1 hi0 cf0 of0
    have hs2 := dual_adcx_adox lo2 d2 hi1 cf1 of1
    have hs3 := dual_adcx_adox lo3 d3 hi2 cf2 of2
    have hsd := dual_drain hi3 cf3 of3
    dsimp only at hs0 hs1 hs2 hs3 hsd
    have hs0' : w0.toNat + ((if cf0 then 1 else 0) + (if of0 then 1 else 0)) * 2 ^ 64 =
        lo0.toNat + d0.toNat + c.toNat := by
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs0; exact hs0
    exact adx_combine4 a0 a1 a2 a3 d0 d1 d2 d3 m c w0 w1 w2 w3 c'
      cf0 cf1 cf2 cf3 cf4 of0 of1 of2 of3 of4 hs0' hs1 hs2 hs3 hsd
  have hcntSub := u64_ofNat_sub1 hcnt
  refine ⟨_, arr4, c', hseq, rfl, by simp [arr4, arr3, arr2, arr1], ?_, hnat4, hmD4, hwD4, hmA4,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkl : k < dst.size
    · rw [limbAt_of_lt (by simp [arr4, arr3, arr2, arr1]; exact hkl), limbAt_of_lt hkl]
      simp only [arr4, arr3, arr2, arr1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by omega) hkl (by omega)]
    · rw [limbAt_of_le (by simp [arr4, arr3, arr2, arr1]; omega), limbAt_of_le (by omega)]
  · simp [c5, readReg_setReg]
  · simp [c5, readReg_setReg]
  · simp [c5, c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg, hrdx]
  · simp [c5, readReg_setReg, hcntSub]
  · simp [c5, readReg_setReg]
  · simp [c5, c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c5, c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c5, c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · rw [aluFlags_sub_w64_zero, hcntSub]
  · intro addr v hdisjO hal hno hread
    exact read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO (by omega)
      (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO (by omega)
        (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO (by omega)
          (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO (by omega) hread)))

/-- Straight-line effect of one 1-limb `am1_tail1Body` iteration. -/
private theorem exec_am1_tail1Body
    (dstPtr aPtr m c : Word) (dst a : Array UInt64) (i cnt : Nat)
    (hsz : dst.size = a.size) (hi : i < a.size) (hcnt : 1 ≤ cnt)
    (hdisj : DisjointRanges dstPtr a.size aPtr a.size)
    (st : ByteEval.State)
    (hmD : MemArray st.core.memory dstPtr dst) (hwD : MemWritable st.core.memory dstPtr a.size)
    (hmA : MemArray st.core.memory aPtr a)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrdx : st.core.readReg .rdx = m)
    (hr8  : st.core.readReg .r8  = UInt64.ofNat cnt)
    (hrax : st.core.readReg .rax = c) :
    ∃ (st' : ByteEval.State) (dst' : Array UInt64) (c' : Word),
      execScalarSeq am1_tail1Body st = .ok st' ∧
      st'.rip = st.rip + UInt64.ofNat (rowsBytes am1_tail1Body).length ∧
      dst'.size = dst.size ∧
      (∀ k, k ≠ i → limbAt dst' k = limbAt dst k) ∧
      natOfWindow dst' i 1 + c'.toNat * 2 ^ 64 =
        natOfWindow dst i 1 + natOfWindow a i 1 * m.toNat + c.toNat ∧
      MemArray st'.core.memory dstPtr dst' ∧
      MemWritable st'.core.memory dstPtr a.size ∧
      MemArray st'.core.memory aPtr a ∧
      st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rdx = m ∧
      st'.core.readReg .r8  = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rax = c' ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hnoD := hmD.noWrap; rw [hsz] at hnoD
  have hnoA := hmA.noWrap
  let a0 := a[i]'hi; let d0 := dst[i]'(by omega)
  let lo0 := mulWideLo a0 m; let hi0 := mulWideHi a0 m
  let t0 := lo0 + d0 + (if false then 1 else 0)
  let cf0 := decide (2 ^ 64 ≤ lo0.toNat + d0.toNat + (if false then 1 else 0))
  let w0 := t0 + c + (if false then 1 else 0)
  let of0 := decide (2 ^ 64 ≤ t0.toNat + c.toNat + (if false then 1 else 0))
  let td := hi0 + 0 + (if cf0 then 1 else 0)
  let cf1 := decide (2 ^ 64 ≤ hi0.toNat + (0 : UInt64).toNat + (if cf0 then 1 else 0))
  let c' := td + 0 + (if of0 then 1 else 0)
  let of1 := decide (2 ^ 64 ≤ td.toNat + (0 : UInt64).toNat + (if of0 then 1 else 0))
  let m1 := st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * i)) w0
  let arr1 := dst.set i w0 (by omega)
  let c0 := st.core.setReg .r11 0
  let c1 := { ((((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).setReg .r9 w0) with memory := m1 }
  let c2 := (((((c1.setReg .rax hi0).setReg .rax td).setReg .rax c')
              |>.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .r8 (UInt64.ofNat cnt - 1)
  have hseq : ∃ rip', execScalarSeq am1_tail1Body st =
      .ok { core := c2
            rip := rip'
            flags := {
              carry := some cf1
              zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold am1_tail1Body
    step_seq exec_xor32Self .r11 _ _
    step_seq exec_mulxRM .r9 .r10 _ a0 _ _ (by
      rw [mBase_eval, show c0.readReg .rsi = st.core.readReg .rsi by simp [c0, readReg_setReg],
          hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hmA hi)
    rw [show c0.readReg .rdx = m by simp [c0, readReg_setReg, hrdx]]
    step_seq exec_adcxRM .r9 _ d0 false _ _ rfl (by
      rw [mBase_eval, show ((c0.setReg .r9 lo0).setReg .r10 hi0).readReg .rdi = st.core.readReg .rdi by
            simp [c0, readReg_setReg], hrdi,
          show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hmD (by omega))
    rw [show ((c0.setReg .r9 lo0).setReg .r10 hi0).readReg .r9 = lo0 by simp [readReg_setReg]]
    step_seq exec_adoxRR .r9 .rax false _ _ rfl
    rw [show (((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).readReg .r9 = t0 by simp [readReg_setReg],
        show (((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).readReg .rax = c by simp [c0, readReg_setReg, hrax]]
    step_seq exec_store64 _ .r9 m1 _ _ (by
      rw [mBase_eval, show ((((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).setReg .r9 w0).readReg .rdi = st.core.readReg .rdi by
            simp [c0, readReg_setReg], hrdi,
          show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show ((((c0.setReg .r9 lo0).setReg .r10 hi0).setReg .r9 t0).setReg .r9 w0).readReg .r9 = w0 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD hi)
    step_seq exec_movRR .rax .r10 _ _
    rw [show c1.readReg .r10 = hi0 by simp [c1, readReg_withMem, readReg_setReg]]
    step_seq exec_adcxRR .rax .r11 cf0 _ _ rfl
    rw [show (c1.setReg .rax hi0).readReg .rax = hi0 by simp [readReg_setReg],
        show (c1.setReg .rax hi0).readReg .r11 = 0 by simp [c1, c0, readReg_withMem, readReg_setReg]]
    step_seq exec_adoxRR .rax .r11 of0 _ _ rfl
    rw [show ((c1.setReg .rax hi0).setReg .rax td).readReg .rax = td by simp [readReg_setReg],
        show ((c1.setReg .rax hi0).setReg .rax td).readReg .r11 = 0 by simp [c1, c0, readReg_withMem, readReg_setReg]]
    step_seq exec_lea64 .rsi _ _ _
    rw [show (Asm.mBase .rsi 8).eval (((c1.setReg .rax hi0).setReg .rax td).setReg .rax c') = aPtr + UInt64.ofNat (8 * (i + 1)) by
      rw [mBase_eval, show (((c1.setReg .rax hi0).setReg .rax td).setReg .rax c').readReg .rsi = st.core.readReg .rsi by
            simp [c1, c0, readReg_withMem, readReg_setReg], hrsi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb aPtr i 1 (by omega)]]
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 8).eval ((((c1.setReg .rax hi0).setReg .rax td).setReg .rax c').setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))) =
        dstPtr + UInt64.ofNat (8 * (i + 1)) by
      rw [mBase_eval, show ((((c1.setReg .rax hi0).setReg .rax td).setReg .rax c').setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).readReg .rdi = st.core.readReg .rdi by
            simp [c1, c0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega)]]
    step_seq exec_dec64 .r8 _ _
    rw [show (((((c1.setReg .rax hi0).setReg .rax td).setReg .rax c').setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 1)))).readReg .r8 = UInt64.ofNat cnt by
      simp [c1, c0, readReg_withMem, readReg_setReg, hr8]]
    exact execScalarSeq_nil _
  obtain ⟨rip', hseq⟩ := hseq
  have hrip' : rip' = st.rip + UInt64.ofNat (rowsBytes am1_tail1Body).length :=
    execScalarSeq_rip am1_tail1Body (fun p hp => List.all_eq_true.mp am1_tail1_lin p hp) st _ hseq
  subst hrip'
  have hnat1 : natOfWindow arr1 i 1 + c'.toNat * 2 ^ 64 =
      natOfWindow dst i 1 + natOfWindow a i 1 * m.toNat + c.toNat := by
    rw [natOfWindow_one arr1 i (by simp [arr1]; omega), natOfWindow_one dst i (by omega),
        natOfWindow_one a i hi]
    simp only [arr1, Array.getElem_set_self]
    rw [Nat.mul_comm c'.toNat (2 ^ 64)]
    have hs0 := dual_adcx_adox lo0 d0 c false false
    have hsd := dual_drain hi0 cf0 of0
    dsimp only at hs0 hsd
    have hs0' : w0.toNat + ((if cf0 then 1 else 0) + (if of0 then 1 else 0)) * 2 ^ 64 =
        lo0.toNat + d0.toNat + c.toNat := by
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs0; exact hs0
    exact adx_combine1 a0 d0 m c w0 c' cf0 cf1 of0 of1 hs0' hsd
  have hcntSub := u64_ofNat_sub1 hcnt
  refine ⟨_, arr1, c', hseq, rfl, by simp [arr1], ?_, hnat1,
    memArray_write64 hmD (by omega) w0, memWritable_write64 hwD _ _,
    memArray_write64_disjoint hmA hnoD hmD.aligned hdisj hi w0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkl : k < dst.size
    · rw [limbAt_of_lt (by simp [arr1]; exact hkl), limbAt_of_lt hkl]
      exact Array.getElem_set_ne (by omega) hkl (Ne.symm hk)
    · rw [limbAt_of_le (by simp [arr1]; omega), limbAt_of_le (by omega)]
  · simp [c2, readReg_setReg]
  · simp [c2, readReg_setReg]
  · simp [c2, c1, c0, readReg_withMem, readReg_setReg, hrdx]
  · simp [c2, readReg_setReg, hcntSub]
  · simp [c2, readReg_setReg]
  · simp [c2, c1, c0, readReg_withMem, readReg_setReg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c2, c1, c0, readReg_withMem, readReg_setReg]
  · rw [aluFlags_sub_w64_zero, hcntSub]
  · intro addr v hdisjO hal hno hread
    exact read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO hi hread

private theorem run_am1_loop4 (textBase dstPtr aPtr m : Word) (a : Array UInt64)
    (hdisj : DisjointRanges dstPtr a.size aPtr a.size) :
    ∀ (k : Nat) (i : Nat) (dst : Array UInt64) (c : Word) (st : ByteEval.State),
      1 ≤ k → i + 4 * k ≤ a.size → dst.size = a.size →
      st.rip = textBase + UInt64.ofNat am1_offLoop4 →
      MemArray st.core.memory dstPtr dst → MemWritable st.core.memory dstPtr a.size →
      MemArray st.core.memory aPtr a →
      st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rdx = m →
      st.core.readReg .rcx = UInt64.ofNat k →
      st.core.readReg .rax = c →
      ∃ (fuel : Nat) (st' : ByteEval.State) (dst' : Array UInt64) (c' : Word),
        ByteEval.run ixmp_addmul1_adx_bytes textBase fuel st = .ok st' ∧
        st'.rip = textBase + UInt64.ofNat am1_offTailC ∧
        dst'.size = a.size ∧
        (∀ idx, idx < i ∨ i + 4 * k ≤ idx → limbAt dst' idx = limbAt dst idx) ∧
        natOfWindow dst' i (4 * k) + c'.toNat * (2 ^ 64) ^ (4 * k) =
          natOfWindow dst i (4 * k) + natOfWindow a i (4 * k) * m.toNat + c.toNat ∧
        MemArray st'.core.memory dstPtr dst' ∧
        MemWritable st'.core.memory dstPtr a.size ∧
        MemArray st'.core.memory aPtr a ∧
        st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .rdx = m ∧
        st'.core.readReg .rax = c' ∧
        st'.core.readReg .r8 = st.core.readReg .r8 ∧
        st'.core.readReg .rsp = st.core.readReg .rsp ∧
        CalleeSavedPreserved st.core st'.core ∧
        (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
          addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
          st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hbnds := am1_off_bounds
  have hbytesSplit : ixmp_addmul1_adx_bytes =
      ⟨(rowsBytes (am1_entry ++ [am1_jzSkip4]) ++ Encode.encodeRowsList am1_loop4Body ++
        rowsBytes ([am1_jnz4] ++ am1_tailCheck ++ [am1_jzSkip1] ++ am1_tail1Body ++ [am1_jnz1] ++ [am1_retRow])).toArray⟩ := by
    unfold ixmp_addmul1_adx_bytes ixmp_addmul1_adx_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  have hpreLen : (rowsBytes (am1_entry ++ [am1_jzSkip4])).length = am1_offLoop4 := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, am1_len_jz4]; rfl
  have hbytesJnz : ixmp_addmul1_adx_bytes =
      ⟨(rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body) ++
        Encode.encodeList am1_jnz4.1 am1_jnz4.2 ++
        rowsBytes (am1_tailCheck ++ [am1_jzSkip1] ++ am1_tail1Body ++ [am1_jnz1] ++ [am1_retRow])).toArray⟩ := by
    simp only [ixmp_addmul1_adx_bytes, ixmp_addmul1_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJnz : (rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body)).length = am1_offJnz4 := by
    rw [rowsBytes_append, List.length_append, hpreLen]; rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k' ih =>
      intro i dst c st _ hik hszD hrip hmD hwD hmA hrdi hrsi hrdx hrcx hrax
      obtain ⟨st1, dst1, c1, hseq, hrip1, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1,
              hrdi1, hrsi1, hrdx1, hrcx1, hrax1, hr81, hrsp1, hcs1, hzf1, hoth1⟩ :=
        exec_am1_loop4Body dstPtr aPtr m c dst a i (k' + 1) hszD (by omega) (by omega) hdisj
          st hmD hwD hmA hrdi hrsi hrdx hrcx hrax
      have hrunBody : ByteEval.run ixmp_addmul1_adx_bytes textBase am1_loop4Body.length st = .ok st1 := by
        rw [hbytesSplit]
        have hv : ∀ p ∈ am1_loop4Body, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
          fun p hp => rowsValid_mem am1_rows_valid p (by simp only [ixmp_addmul1_adx_rows, List.mem_append, List.mem_singleton, hp, true_or, or_true])
        have hl : ∀ p ∈ am1_loop4Body, ∀ s s',
            ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
            s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
          fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp am1_loop4_lin p hp) hx
        have hbd : (rowsBytes (am1_entry ++ [am1_jzSkip4])).length +
            (Encode.encodeRowsList am1_loop4Body).length < 2 ^ 64 := by
          rw [hpreLen, encodeRowsList_eq_rowsBytes]
          have := am1_len_loop4_lt; omega
        rw [byteRun_seq _ _ am1_loop4Body hv hl textBase st (by rw [hpreLen]; exact hrip) hbd]
        exact hseq
      have hrip1' : st1.rip = textBase + UInt64.ofNat am1_offJnz4 := by
        rw [hrip1, hrip, rip_add_step _ _ _ (by have := am1_len_loop4_lt; omega)]
        congr 1
      have hvJnz : am1_jnz4.1 ∈ Op.rows ∧ am1_jnz4.1.argsOk am1_jnz4.2 = true :=
        rowsValid_mem am1_rows_valid am1_jnz4 (by simp only [ixmp_addmul1_adx_rows, List.mem_append, List.mem_singleton, true_or, or_true])
      have hstepJnz : ByteEval.step ixmp_addmul1_adx_bytes textBase st1 =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat am1_offLoop4
            else textBase + UInt64.ofNat am1_offTailC } := by
        rw [hbytesJnz, byteStep_at _ _ hvJnz.1 hvJnz.2 textBase st1
            (by rw [hpreJnz]; exact hrip1') (by rw [hpreJnz]; omega)]
        rw [am1_len_jnz4]; dsimp only [am1_jnz4]
        rw [exec_jcc_ne _ _ 6 st1 (by simpa using hzf1)]
        have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat am1_offTailC := by
          rw [hrip1', rip_add_step _ _ _ (by omega)]; rfl
        have htake : st1.rip + UInt64.ofNat 6 + rel32Disp am1_offTailC am1_offLoop4 =
            textBase + UInt64.ofNat am1_offLoop4 := by
          rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.1 hbnds.1]
        rw [htake, hfall]
      have hrun1 : ByteEval.run ixmp_addmul1_adx_bytes textBase (am1_loop4Body.length + 1) st =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat am1_offLoop4
            else textBase + UInt64.ofNat am1_offTailC } := by
        rw [byteRun_add, hrunBody]; simp [bind, Except.bind, ByteEval.run, hstepJnz]
      cases k' with
      | zero =>
          have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
          rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          refine ⟨am1_loop4Body.length + 1, _, dst1, c1, hrun1, rfl, by omega,
            fun idx hidx => hfr1 idx (by omega), by simpa using hnat1,
            hmD1, hwD1, hmA1, hrdi1, hrsi1, hrdx1, hrax1, hr81, hrsp1, hcs1, hoth1⟩
      | succ k'' =>
          have hne0 := u64_ofNat_ne_zero (show 0 < k'' + 1 by omega) (by have := hmA.noWrap; omega)
          have hcond : (!(UInt64.ofNat (k'' + 1) == 0)) = true := by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne0
          rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
          let st2 : ByteEval.State := { st1 with rip := textBase + UInt64.ofNat am1_offLoop4 }
          obtain ⟨fuel2, stF, dstF, cF, hrun2, hripF, hszF, hfr2, hnat2, hmDF, hwDF, hmAF,
                  hrdiF, hrsiF, hrdxF, hraxF, hr8F, hrspF, hcsF, hothF⟩ :=
            ih (i + 4) dst1 c1 st2 (by omega) (by omega) (by omega) rfl hmD1 hwD1 hmA1
              hrdi1 hrsi1 hrdx1 (by simpa using hrcx1) hrax1
          have hrunAll : ByteEval.run ixmp_addmul1_adx_bytes textBase (am1_loop4Body.length + 1 + fuel2) st = .ok stF := by
            rw [byteRun_add, hrun1]; exact hrun2
          refine ⟨am1_loop4Body.length + 1 + fuel2, stF, dstF, cF, hrunAll, hripF, hszF,
            ?_, ?_, hmDF, hwDF, hmAF,
            by rw [hrdiF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            by rw [hrsiF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            hrdxF, hraxF, hr8F.trans hr81, hrspF.trans hrsp1, calleeSaved_trans hcs1 hcsF,
            fun addr v hd hal hno hr => hothF addr v hd hal hno (hoth1 addr v hd hal hno hr)⟩
          · intro idx hidx; rw [hfr2 idx (by omega), hfr1 idx (by omega)]
          · have hsplit : 4 * (k'' + 1 + 1) = 4 + 4 * (k'' + 1) := by omega
            rw [hsplit, natOfWindow_split dstF i 4 (4 * (k'' + 1)),
                natOfWindow_split dst i 4 (4 * (k'' + 1)),
                natOfWindow_split a i 4 (4 * (k'' + 1)), Nat.pow_add, Nat.add_mul]
            have hlow : natOfWindow dstF i 4 = natOfWindow dst1 i 4 :=
              natOfWindow_congr dstF dst1 i 4 (fun k hk1 hk2 => hfr2 k (Or.inl (by omega)))
            have hhi : natOfWindow dst1 (i + 4) (4 * (k'' + 1)) = natOfWindow dst (i + 4) (4 * (k'' + 1)) :=
              natOfWindow_congr dst1 dst (i + 4) (4 * (k'' + 1)) (fun k hk1 _ => hfr1 k (Or.inr (by omega)))
            rw [hlow]; rw [hhi] at hnat2
            have hmul := congrArg ((2 ^ 64) ^ 4 * ·) hnat2
            simp only [Nat.mul_add] at hmul
            have hc1 : (2 ^ 64) ^ 4 * (cF.toNat * (2 ^ 64) ^ (4 * (k'' + 1))) =
                cF.toNat * ((2 ^ 64) ^ 4 * (2 ^ 64) ^ (4 * (k'' + 1))) := Nat.mul_left_comm ..
            have hc2 : (2 ^ 64) ^ 4 * c1.toNat = c1.toNat * (2 ^ 64) ^ 4 := Nat.mul_comm ..
            have hc3 : (2 ^ 64) ^ 4 * (natOfWindow a (i + 4) (4 * (k'' + 1)) * m.toNat) =
                (2 ^ 64) ^ 4 * natOfWindow a (i + 4) (4 * (k'' + 1)) * m.toNat := (Nat.mul_assoc ..).symm
            omega

private theorem run_am1_tail1 (textBase dstPtr aPtr m : Word) (a : Array UInt64)
    (hdisj : DisjointRanges dstPtr a.size aPtr a.size) :
    ∀ (k : Nat) (i : Nat) (dst : Array UInt64) (c : Word) (st : ByteEval.State),
      1 ≤ k → i + k ≤ a.size → dst.size = a.size →
      st.rip = textBase + UInt64.ofNat am1_offTail1 →
      MemArray st.core.memory dstPtr dst → MemWritable st.core.memory dstPtr a.size →
      MemArray st.core.memory aPtr a →
      st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rdx = m →
      st.core.readReg .r8  = UInt64.ofNat k →
      st.core.readReg .rax = c →
      ∃ (fuel : Nat) (st' : ByteEval.State) (dst' : Array UInt64) (c' : Word),
        ByteEval.run ixmp_addmul1_adx_bytes textBase fuel st = .ok st' ∧
        st'.rip = textBase + UInt64.ofNat am1_offRet ∧
        dst'.size = a.size ∧
        (∀ idx, idx < i ∨ i + k ≤ idx → limbAt dst' idx = limbAt dst idx) ∧
        natOfWindow dst' i k + c'.toNat * (2 ^ 64) ^ k =
          natOfWindow dst i k + natOfWindow a i k * m.toNat + c.toNat ∧
        MemArray st'.core.memory dstPtr dst' ∧
        MemWritable st'.core.memory dstPtr a.size ∧
        MemArray st'.core.memory aPtr a ∧
        st'.core.readReg .rax = c' ∧
        st'.core.readReg .rsp = st.core.readReg .rsp ∧
        CalleeSavedPreserved st.core st'.core ∧
        (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
          addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
          st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hbnds := am1_off_bounds
  have hpreTail1 : (rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
      am1_tailCheck ++ [am1_jzSkip1])).length = am1_offTail1 := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      am1_len_jz4, am1_len_jnz4, am1_len_jz1]
    unfold am1_offTail1 am1_offTailC am1_offJnz4 am1_offLoop4; omega
  have hbytesSplit : ixmp_addmul1_adx_bytes =
      ⟨(rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
          am1_tailCheck ++ [am1_jzSkip1]) ++ Encode.encodeRowsList am1_tail1Body ++
        rowsBytes ([am1_jnz1] ++ [am1_retRow])).toArray⟩ := by
    unfold ixmp_addmul1_adx_bytes ixmp_addmul1_adx_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  have hbytesJnz : ixmp_addmul1_adx_bytes =
      ⟨(rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
          am1_tailCheck ++ [am1_jzSkip1] ++ am1_tail1Body) ++
        Encode.encodeList am1_jnz1.1 am1_jnz1.2 ++ rowsBytes [am1_retRow]).toArray⟩ := by
    simp only [ixmp_addmul1_adx_bytes, ixmp_addmul1_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJnz : (rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
      am1_tailCheck ++ [am1_jzSkip1] ++ am1_tail1Body)).length = am1_offJnz1 := by
    rw [rowsBytes_append, List.length_append, hpreTail1]; rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k' ih =>
      intro i dst c st _ hik hszD hrip hmD hwD hmA hrdi hrsi hrdx hr8 hrax
      obtain ⟨st1, dst1, c1, hseq, hrip1, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1,
              hrdi1, hrsi1, hrdx1, hr81, hrax1, hrsp1, hcs1, hzf1, hoth1⟩ :=
        exec_am1_tail1Body dstPtr aPtr m c dst a i (k' + 1) hszD (by omega) (by omega) hdisj
          st hmD hwD hmA hrdi hrsi hrdx hr8 hrax
      have hrunBody : ByteEval.run ixmp_addmul1_adx_bytes textBase am1_tail1Body.length st = .ok st1 := by
        rw [hbytesSplit]
        have hv : ∀ p ∈ am1_tail1Body, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
          fun p hp => rowsValid_mem am1_rows_valid p (by simp only [ixmp_addmul1_adx_rows, List.mem_append, List.mem_singleton, hp, true_or, or_true])
        have hl : ∀ p ∈ am1_tail1Body, ∀ s s',
            ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
            s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
          fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp am1_tail1_lin p hp) hx
        have hbd : (rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
            am1_tailCheck ++ [am1_jzSkip1])).length + (Encode.encodeRowsList am1_tail1Body).length < 2 ^ 64 := by
          rw [hpreTail1, encodeRowsList_eq_rowsBytes]
          have := am1_len_tail1_lt; omega
        rw [byteRun_seq _ _ am1_tail1Body hv hl textBase st (by rw [hpreTail1]; exact hrip) hbd]
        exact hseq
      have hrip1' : st1.rip = textBase + UInt64.ofNat am1_offJnz1 := by
        rw [hrip1, hrip, rip_add_step _ _ _ (by have := am1_len_tail1_lt; omega)]
        congr 1
      have hvJnz : am1_jnz1.1 ∈ Op.rows ∧ am1_jnz1.1.argsOk am1_jnz1.2 = true :=
        rowsValid_mem am1_rows_valid am1_jnz1 (by simp only [ixmp_addmul1_adx_rows, List.mem_append, List.mem_singleton, true_or, or_true])
      have hstepJnz : ByteEval.step ixmp_addmul1_adx_bytes textBase st1 =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat am1_offTail1
            else textBase + UInt64.ofNat am1_offRet } := by
        rw [hbytesJnz, byteStep_at _ _ hvJnz.1 hvJnz.2 textBase st1
            (by rw [hpreJnz]; exact hrip1') (by rw [hpreJnz]; omega)]
        rw [am1_len_jnz1]; dsimp only [am1_jnz1]
        rw [exec_jcc_ne _ _ 6 st1 (by simpa using hzf1)]
        have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat am1_offRet := by
          rw [hrip1', rip_add_step _ _ _ (by omega)]; rfl
        have htake : st1.rip + UInt64.ofNat 6 + rel32Disp am1_offRet am1_offTail1 =
            textBase + UInt64.ofNat am1_offTail1 := by
          rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.2.2.2 hbnds.2.2.2.1]
        rw [htake, hfall]
      have hrun1 : ByteEval.run ixmp_addmul1_adx_bytes textBase (am1_tail1Body.length + 1) st =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat am1_offTail1
            else textBase + UInt64.ofNat am1_offRet } := by
        rw [byteRun_add, hrunBody]; simp [bind, Except.bind, ByteEval.run, hstepJnz]
      cases k' with
      | zero =>
          have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
          rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          refine ⟨am1_tail1Body.length + 1, _, dst1, c1, hrun1, rfl, by omega,
            fun idx hidx => hfr1 idx (by omega), by simpa using hnat1,
            hmD1, hwD1, hmA1, hrax1, hrsp1, hcs1, hoth1⟩
      | succ k'' =>
          have hne0 := u64_ofNat_ne_zero (show 0 < k'' + 1 by omega) (by have := hmA.noWrap; omega)
          have hcond : (!(UInt64.ofNat (k'' + 1) == 0)) = true := by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne0
          rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
          let st2 : ByteEval.State := { st1 with rip := textBase + UInt64.ofNat am1_offTail1 }
          obtain ⟨fuel2, stF, dstF, cF, hrun2, hripF, hszF, hfr2, hnat2, hmDF, hwDF, hmAF,
                  hraxF, hrspF, hcsF, hothF⟩ :=
            ih (i + 1) dst1 c1 st2 (by omega) (by omega) (by omega) rfl hmD1 hwD1 hmA1
              hrdi1 hrsi1 hrdx1 (by simpa using hr81) hrax1
          have hrunAll : ByteEval.run ixmp_addmul1_adx_bytes textBase (am1_tail1Body.length + 1 + fuel2) st = .ok stF := by
            rw [byteRun_add, hrun1]; exact hrun2
          refine ⟨am1_tail1Body.length + 1 + fuel2, stF, dstF, cF, hrunAll, hripF, hszF,
            ?_, ?_, hmDF, hwDF, hmAF, hraxF, hrspF.trans hrsp1, calleeSaved_trans hcs1 hcsF,
            fun addr v hd hal hno hr => hothF addr v hd hal hno (hoth1 addr v hd hal hno hr)⟩
          · intro idx hidx; rw [hfr2 idx (by omega), hfr1 idx (by omega)]
          · have hsplit : k'' + 1 + 1 = 1 + (k'' + 1) := by omega
            rw [hsplit, natOfWindow_split dstF i 1 (k'' + 1),
                natOfWindow_split dst i 1 (k'' + 1),
                natOfWindow_split a i 1 (k'' + 1), Nat.pow_add, Nat.pow_one, Nat.add_mul]
            have hlow : natOfWindow dstF i 1 = natOfWindow dst1 i 1 :=
              natOfWindow_congr dstF dst1 i 1 (fun k hk1 hk2 => hfr2 k (Or.inl (by omega)))
            have hhi : natOfWindow dst1 (i + 1) (k'' + 1) = natOfWindow dst (i + 1) (k'' + 1) :=
              natOfWindow_congr dst1 dst (i + 1) (k'' + 1) (fun k hk1 _ => hfr1 k (by omega))
            rw [hlow]; rw [hhi] at hnat2
            have hmul := congrArg (2 ^ 64 * ·) hnat2
            simp only [Nat.mul_add] at hmul
            have hc1 : 2 ^ 64 * (cF.toNat * (2 ^ 64) ^ (k'' + 1)) =
                cF.toNat * (2 ^ 64 * (2 ^ 64) ^ (k'' + 1)) := Nat.mul_left_comm ..
            have hc2 : 2 ^ 64 * c1.toNat = c1.toNat * 2 ^ 64 := Nat.mul_comm ..
            have hc3 : 2 ^ 64 * (natOfWindow a (i + 1) (k'' + 1) * m.toNat) =
                2 ^ 64 * natOfWindow a (i + 1) (k'' + 1) * m.toNat := (Nat.mul_assoc ..).symm
            omega

/-- Body execution theorem for `ixmp_addmul1_adx` stopping at `am1_offRet` (no `ret` step, no `hret`). -/
theorem ixmp_addmul1_adx_body (textBase dstPtr aPtr m : Word)
    (dst a : Array UInt64) (st0 : ByteEval.State)
    (hszD : dst.size = a.size)
    (hdisj : DisjointRanges dstPtr a.size aPtr a.size)
    (hrip0 : st0.rip = textBase)
    (hmD : MemArray st0.core.memory dstPtr dst) (hwD : MemWritable st0.core.memory dstPtr a.size)
    (hmA : MemArray st0.core.memory aPtr a)
    (hrdi : st0.core.readReg .rdi = dstPtr) (hrsi : st0.core.readReg .rsi = aPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat a.size) (hrcx : st0.core.readReg .rcx = m)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat) :
    ∃ (fuel : Nat) (stR : ByteEval.State) (dst' : Array UInt64),
      ByteEval.run ixmp_addmul1_adx_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat am1_offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      dst'.size = a.size ∧
      natOfWindow dst' 0 a.size + (stR.core.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * m.toNat ∧
      MemArray stR.core.memory dstPtr dst' ∧
      MemArray stR.core.memory aPtr a ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hbnds := am1_off_bounds
  have hnLt : a.size < 2 ^ 64 := by have := hmA.noWrap; omega
  have hnDiv : UInt64.ofNat a.size >>> (2 : UInt8).toUInt64 = UInt64.ofNat (a.size / 4) := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      show ((2 : UInt8).toUInt64).toNat % 64 = 2 from rfl, Nat.mod_eq_of_lt hnLt,
      Nat.mod_eq_of_lt (show a.size / 4 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  have hnMod : UInt64.ofNat a.size &&& 3 = UInt64.ofNat (a.size % 4) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hnLt, Nat.mod_eq_of_lt (show a.size % 4 < 2 ^ 64 by omega)]
  have hbytesEntry : ixmp_addmul1_adx_bytes =
      ⟨([] ++ Encode.encodeRowsList am1_entry ++
        rowsBytes ([am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
          am1_tailCheck ++ [am1_jzSkip1] ++ am1_tail1Body ++ [am1_jnz1] ++ [am1_retRow])).toArray⟩ := by
    unfold ixmp_addmul1_adx_bytes ixmp_addmul1_adx_rows
    simp only [rowsBytes_append, List.nil_append, List.append_assoc]; rfl
  have hrip0' : st0.rip = textBase + UInt64.ofNat ([] : List UInt8).length := by simp [hrip0]
  let stE : ByteEval.State :=
    { core := (((((st0.core.setReg .r8 (UInt64.ofNat a.size))
        |>.setReg .rdx m)
        |>.setReg .rcx (UInt64.ofNat a.size))
        |>.setReg .rcx (UInt64.ofNat (a.size / 4)))
        |>.setReg .r8 (UInt64.ofNat (a.size % 4)))
        |>.setReg .rax 0
      rip := textBase + UInt64.ofNat (rowsBytes am1_entry).length
      flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size / 4)) (UInt64.ofNat (a.size / 4)) }
  have hrunEntry : ByteEval.run ixmp_addmul1_adx_bytes textBase am1_entry.length st0 = .ok stE := by
    rw [hbytesEntry]
    have hv : ∀ p ∈ am1_entry, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem am1_rows_valid p (by simp only [ixmp_addmul1_adx_rows, List.mem_append, hp, true_or])
    have hl : ∀ p ∈ am1_entry, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp am1_entry_lin p hp) hx
    have hbdE : ([] : List UInt8).length + (Encode.encodeRowsList am1_entry).length < 2 ^ 64 := by
      rw [encodeRowsList_eq_rowsBytes]; simp only [List.length_nil]
      have := am1_len_entry_lt; omega
    rw [byteRun_seq [] _ am1_entry hv hl textBase st0 hrip0' hbdE]
    have hseqE : ∃ ripE, execScalarSeq am1_entry st0 = .ok { stE with rip := ripE } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold am1_entry
      step_seq exec_movRR .r8 .rdx _ _; rw [hrdx]
      step_seq exec_movRR .rdx .rcx _ _
      rw [show (st0.core.setReg .r8 (UInt64.ofNat a.size)).readReg .rcx = m by simp [readReg_setReg, hrcx]]
      step_seq exec_movRR .rcx .r8 _ _
      rw [show ((st0.core.setReg .r8 (UInt64.ofNat a.size)).setReg .rdx m).readReg .r8 = UInt64.ofNat a.size by simp [readReg_setReg]]
      step_seq exec_shrImm .rcx 2 _ _ (by decide)
      rw [show (((st0.core.setReg .r8 (UInt64.ofNat a.size)).setReg .rdx m).setReg .rcx (UInt64.ofNat a.size)).readReg .rcx = UInt64.ofNat a.size by simp [readReg_setReg], hnDiv]
      step_seq exec_andImm8 .r8 3 _ _
      rw [show ((((st0.core.setReg .r8 (UInt64.ofNat a.size)).setReg .rdx m).setReg .rcx (UInt64.ofNat a.size)).setReg .rcx (UInt64.ofNat (a.size / 4))).readReg .r8 = UInt64.ofNat a.size by simp [readReg_setReg], hnMod]
      step_seq exec_xor32Self .rax _ _
      step_seq exec_testRR .rcx .rcx _ _
      rw [show ((((((st0.core.setReg .r8 (UInt64.ofNat a.size)).setReg .rdx m).setReg .rcx (UInt64.ofNat a.size)).setReg .rcx (UInt64.ofNat (a.size / 4))).setReg .r8 (UInt64.ofNat (a.size % 4))).setReg .rax 0).readReg .rcx = UInt64.ofNat (a.size / 4) by simp [readReg_setReg]]
      exact execScalarSeq_nil _
    obtain ⟨ripE, hseqE⟩ := hseqE
    have hripE := execScalarSeq_rip am1_entry (fun p hp => List.all_eq_true.mp am1_entry_lin p hp) st0 _ hseqE
    dsimp only at hripE
    rw [hrip0] at hripE
    rw [hseqE, hripE]
  have hzfE : stE.flags.zero = some (UInt64.ofNat (a.size / 4) == 0) := by
    change (ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size / 4)) (UInt64.ofNat (a.size / 4))).zero = _
    rw [aluFlags_and_w64_zero, UInt64.and_self]
  have hbytesJz4 : ixmp_addmul1_adx_bytes =
      ⟨(rowsBytes am1_entry ++ Encode.encodeList am1_jzSkip4.1 am1_jzSkip4.2 ++
        rowsBytes (am1_loop4Body ++ [am1_jnz4] ++ am1_tailCheck ++ [am1_jzSkip1] ++
          am1_tail1Body ++ [am1_jnz1] ++ [am1_retRow])).toArray⟩ := by
    simp only [ixmp_addmul1_adx_bytes, ixmp_addmul1_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hvJz4 : am1_jzSkip4.1 ∈ Op.rows ∧ am1_jzSkip4.1.argsOk am1_jzSkip4.2 = true :=
    rowsValid_mem am1_rows_valid am1_jzSkip4 (by simp only [ixmp_addmul1_adx_rows, List.mem_append, List.mem_singleton, true_or, or_true])
  have hstepJz4 : ByteEval.step ixmp_addmul1_adx_bytes textBase stE =
      .ok { stE with rip := if UInt64.ofNat (a.size / 4) == 0
        then textBase + UInt64.ofNat am1_offTailC
        else textBase + UInt64.ofNat am1_offLoop4 } := by
    rw [hbytesJz4, byteStep_at _ _ hvJz4.1 hvJz4.2 textBase stE rfl (by have := am1_len_entry_lt; omega)]
    rw [am1_len_jz4]; dsimp only [am1_jzSkip4]
    rw [exec_jcc_eq _ _ 6 stE hzfE]
    have hfall : stE.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat am1_offLoop4 := by
      change textBase + UInt64.ofNat (rowsBytes am1_entry).length + UInt64.ofNat 6 = _
      rw [rip_add_step _ _ _ (by have := am1_len_entry_lt; omega)]; rfl
    have htake : stE.rip + UInt64.ofNat 6 + rel32Disp am1_offLoop4 am1_offTailC =
        textBase + UInt64.ofNat am1_offTailC := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbnds.1 hbnds.2.2.1]
    rw [htake, hfall]
  -- Phase 2: Reach `am1_offTailC`
  have hphase2 : ∃ (fuel2 : Nat) (stT : ByteEval.State) (dst1 : Array UInt64) (c1 : Word),
      ByteEval.run ixmp_addmul1_adx_bytes textBase fuel2 st0 = .ok stT ∧
      stT.rip = textBase + UInt64.ofNat am1_offTailC ∧
      dst1.size = a.size ∧
      (∀ idx, 4 * (a.size / 4) ≤ idx → limbAt dst1 idx = limbAt dst idx) ∧
      natOfWindow dst1 0 (4 * (a.size / 4)) + c1.toNat * (2 ^ 64) ^ (4 * (a.size / 4)) =
        natOfWindow dst 0 (4 * (a.size / 4)) + natOfWindow a 0 (4 * (a.size / 4)) * m.toNat ∧
      MemArray stT.core.memory dstPtr dst1 ∧
      MemWritable stT.core.memory dstPtr a.size ∧
      MemArray stT.core.memory aPtr a ∧
      stT.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .rdx = m ∧
      stT.core.readReg .rax = c1 ∧
      stT.core.readReg .r8 = UInt64.ofNat (a.size % 4) ∧
      stT.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stT.core ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stT.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
    by_cases hq : a.size / 4 = 0
    · have hrun : ByteEval.run ixmp_addmul1_adx_bytes textBase (am1_entry.length + 1) st0 =
          .ok { stE with rip := textBase + UInt64.ofNat am1_offTailC } := by
        rw [byteRun_add, hrunEntry]; simp [bind, Except.bind, ByteEval.run, hstepJz4, hq]
      refine ⟨am1_entry.length + 1, _, dst, 0, hrun, rfl, hszD, fun _ _ => rfl, ?_, hmD, hwD, hmA,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ hr => hr⟩
      · simp [hq]
      · simp [stE, hq, readReg_setReg, hrdi]
      · simp [stE, hq, readReg_setReg, hrsi]
      · simp [stE, readReg_setReg]
      · simp [stE, readReg_setReg]
      · simp [stE, readReg_setReg]
      · simp [stE, readReg_setReg]
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stE, readReg_setReg]
    · have hne := u64_ofNat_ne_zero (show 0 < a.size / 4 by omega) (by omega)
      have hrun1 : ByteEval.run ixmp_addmul1_adx_bytes textBase (am1_entry.length + 1) st0 =
          .ok { stE with rip := textBase + UInt64.ofNat am1_offLoop4 } := by
        rw [byteRun_add, hrunEntry]; simp [bind, Except.bind, ByteEval.run, hstepJz4, hne]
      obtain ⟨fuelL, stT, dst1, c1, hrunL, hripT, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1,
              hrdi1, hrsi1, hrdx1, hrax1, hr81, hrsp1, hcs1, hoth1⟩ :=
        run_am1_loop4 textBase dstPtr aPtr m a hdisj (a.size / 4) 0 dst 0
          { stE with rip := textBase + UInt64.ofNat am1_offLoop4 }
          (by omega) (by omega) hszD rfl hmD hwD hmA
          (by simp [stE, readReg_setReg, hrdi])
          (by simp [stE, readReg_setReg, hrsi])
          (by simp [stE, readReg_setReg])
          (by simp [stE, readReg_setReg])
          (by simp [stE, readReg_setReg])
      have hcsE : CalleeSavedPreserved st0.core stE.core := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stE, readReg_setReg]
      refine ⟨am1_entry.length + 1 + fuelL, stT, dst1, c1,
        by rw [byteRun_add, hrun1]; exact hrunL, hripT, hsz1,
        fun idx hidx => hfr1 idx (Or.inr (by omega)),
        by simpa using hnat1,
        hmD1, hwD1, hmA1, by simpa using hrdi1, by simpa using hrsi1, hrdx1, hrax1,
        by rw [hr81]; simp [stE, readReg_setReg],
        by rw [hrsp1]; simp [stE, readReg_setReg],
        calleeSaved_trans hcsE hcs1,
        fun r hr => hoth1 (st0.core.readReg .rsp) r hrspDisj hrspAl hrspNo hr⟩
  obtain ⟨fuel2, stT, dst1, c1, hrun2, hripT, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1,
          hrdi1, hrsi1, hrdx1, hrax1, hr81, hrsp1, hcs1, hret1⟩ := hphase2
  -- Phase 3: TailCheck (`test r8, r8`) + `jzSkip1` + optional `tail1` -> `am1_offRet`
  have hpreTC : (rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4])).length = am1_offTailC := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, am1_len_jz4, am1_len_jnz4]
    unfold am1_offTailC am1_offJnz4 am1_offLoop4; omega
  have hbytesTC : ixmp_addmul1_adx_bytes =
      ⟨(rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4]) ++
        Encode.encodeRowsList am1_tailCheck ++
        rowsBytes ([am1_jzSkip1] ++ am1_tail1Body ++ [am1_jnz1] ++ [am1_retRow])).toArray⟩ := by
    unfold ixmp_addmul1_adx_bytes ixmp_addmul1_adx_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  let stTC : ByteEval.State :=
    { core := stT.core
      rip := textBase + UInt64.ofNat (am1_offTailC + (rowsBytes am1_tailCheck).length)
      flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size % 4)) (UInt64.ofNat (a.size % 4)) }
  have hrunTC : ByteEval.run ixmp_addmul1_adx_bytes textBase am1_tailCheck.length stT = .ok stTC := by
    rw [hbytesTC]
    have hv : ∀ p ∈ am1_tailCheck, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem am1_rows_valid p (by simp only [ixmp_addmul1_adx_rows, List.mem_append, List.mem_singleton, hp, true_or, or_true])
    have hl : ∀ p ∈ am1_tailCheck, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp am1_tailC_lin p hp) hx
    have hbdTC : (rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4])).length +
        (Encode.encodeRowsList am1_tailCheck).length < 2 ^ 64 := by
      rw [hpreTC, encodeRowsList_eq_rowsBytes]
      have := am1_len_tailC_lt; omega
    rw [byteRun_seq _ _ am1_tailCheck hv hl textBase stT (by rw [hpreTC]; exact hripT) hbdTC]
    have hseqTC : ∃ ripTC, execScalarSeq am1_tailCheck stT = .ok { stTC with rip := ripTC } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold am1_tailCheck
      step_seq exec_testRR .r8 .r8 _ _; rw [hr81]
      exact execScalarSeq_nil _
    obtain ⟨ripTC, hseqTC⟩ := hseqTC
    have hripTC := execScalarSeq_rip am1_tailCheck (fun p hp => List.all_eq_true.mp am1_tailC_lin p hp) stT _ hseqTC
    dsimp only at hripTC
    rw [hripT, rip_add_step _ _ _ (by have := am1_len_tailC_lt; omega)] at hripTC
    rw [hseqTC, hripTC]
  have hzfTC : stTC.flags.zero = some (UInt64.ofNat (a.size % 4) == 0) := by
    change (ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size % 4)) (UInt64.ofNat (a.size % 4))).zero = _
    rw [aluFlags_and_w64_zero, UInt64.and_self]
  have hbytesJz1 : ixmp_addmul1_adx_bytes =
      ⟨(rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++ am1_tailCheck) ++
        Encode.encodeList am1_jzSkip1.1 am1_jzSkip1.2 ++
        rowsBytes (am1_tail1Body ++ [am1_jnz1] ++ [am1_retRow])).toArray⟩ := by
    simp only [ixmp_addmul1_adx_bytes, ixmp_addmul1_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJz1 : (rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
      am1_tailCheck)).length = am1_offTailC + (rowsBytes am1_tailCheck).length := by
    rw [rowsBytes_append, List.length_append, hpreTC]
  have hvJz1 : am1_jzSkip1.1 ∈ Op.rows ∧ am1_jzSkip1.1.argsOk am1_jzSkip1.2 = true :=
    rowsValid_mem am1_rows_valid am1_jzSkip1 (by simp only [ixmp_addmul1_adx_rows, List.mem_append, List.mem_singleton, true_or, or_true])
  have hstepJz1 : ByteEval.step ixmp_addmul1_adx_bytes textBase stTC =
      .ok { stTC with rip := if UInt64.ofNat (a.size % 4) == 0
        then textBase + UInt64.ofNat am1_offRet
        else textBase + UInt64.ofNat am1_offTail1 } := by
    rw [hbytesJz1, byteStep_at _ _ hvJz1.1 hvJz1.2 textBase stTC (by rw [hpreJz1])
        (by rw [hpreJz1]; have := am1_len_tailC_lt; omega)]
    rw [am1_len_jz1]; dsimp only [am1_jzSkip1]
    rw [exec_jcc_eq _ _ 6 stTC hzfTC]
    have hfall : stTC.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat am1_offTail1 := by
      change textBase + UInt64.ofNat (am1_offTailC + (rowsBytes am1_tailCheck).length) + UInt64.ofNat 6 = _
      rw [rip_add_step _ _ _ (by have := am1_len_tailC_lt; omega)]; rfl
    have htake : stTC.rip + UInt64.ofNat 6 + rel32Disp am1_offTail1 am1_offRet =
        textBase + UInt64.ofNat am1_offRet := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.2.1 hbnds.2.2.2.2.2]
    rw [htake, hfall]
  have hphase3 : ∃ (fuel3 : Nat) (stR : ByteEval.State) (dst2 : Array UInt64) (c2 : Word),
      ByteEval.run ixmp_addmul1_adx_bytes textBase fuel3 st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat am1_offRet ∧
      dst2.size = a.size ∧
      natOfWindow dst2 0 a.size + c2.toNat * (2 ^ 64) ^ a.size =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * m.toNat ∧
      MemArray stR.core.memory dstPtr dst2 ∧
      MemArray stR.core.memory aPtr a ∧
      stR.core.readReg .rax = c2 ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
    by_cases hr : a.size % 4 = 0
    · have hrun : ByteEval.run ixmp_addmul1_adx_bytes textBase (fuel2 + am1_tailCheck.length + 1) st0 =
          .ok { stTC with rip := textBase + UInt64.ofNat am1_offRet } := by
        rw [byteRun_add, byteRun_add, hrun2]
        simp [bind, Except.bind, hrunTC, ByteEval.run, hstepJz1, hr]
      have hnEq : 4 * (a.size / 4) = a.size := by omega
      rw [hnEq] at hnat1
      refine ⟨fuel2 + am1_tailCheck.length + 1, _, dst1, c1, hrun, rfl, hsz1, hnat1,
        hmD1, hmA1, hrax1, hrsp1, hcs1, hret1⟩
    · have hne := u64_ofNat_ne_zero (show 0 < a.size % 4 by omega) (by omega)
      have hrunPre : ByteEval.run ixmp_addmul1_adx_bytes textBase (fuel2 + am1_tailCheck.length + 1) st0 =
          .ok { stTC with rip := textBase + UInt64.ofNat am1_offTail1 } := by
        rw [byteRun_add, byteRun_add, hrun2]
        simp [bind, Except.bind, hrunTC, ByteEval.run, hstepJz1, hne]
      obtain ⟨fuelT, stR, dst2, c2, hrunT, hripR, hsz2, hfr2, hnat2, hmD2, _, hmA2,
              hrax2, hrsp2, hcs2, hoth2⟩ :=
        run_am1_tail1 textBase dstPtr aPtr m a hdisj (a.size % 4) (4 * (a.size / 4)) dst1 c1
          { stTC with rip := textBase + UInt64.ofNat am1_offTail1 }
          (by omega) (by omega) hsz1 rfl hmD1 hwD1 hmA1 hrdi1 hrsi1 hrdx1 hr81 hrax1
      have hnEq : 4 * (a.size / 4) + a.size % 4 = a.size := by omega
      have hnatAll : natOfWindow dst2 0 a.size + c2.toNat * (2 ^ 64) ^ a.size =
          natOfWindow dst 0 a.size + natOfWindow a 0 a.size * m.toNat := by
        rw [← hnEq, natOfWindow_split dst2 0 (4 * (a.size / 4)) (a.size % 4),
            natOfWindow_split dst 0 (4 * (a.size / 4)) (a.size % 4),
            natOfWindow_split a 0 (4 * (a.size / 4)) (a.size % 4), Nat.pow_add, Nat.add_mul]
        simp only [Nat.zero_add]
        have hlow : natOfWindow dst2 0 (4 * (a.size / 4)) = natOfWindow dst1 0 (4 * (a.size / 4)) :=
          natOfWindow_congr dst2 dst1 0 (4 * (a.size / 4)) (fun k _ hk2 => hfr2 k (Or.inl (by omega)))
        have hhi : natOfWindow dst1 (4 * (a.size / 4)) (a.size % 4) = natOfWindow dst (4 * (a.size / 4)) (a.size % 4) :=
          natOfWindow_congr dst1 dst (4 * (a.size / 4)) (a.size % 4) (fun k hk1 _ => hfr1 k (by omega))
        rw [hlow]; rw [hhi] at hnat2
        have hmul := congrArg ((2 ^ 64) ^ (4 * (a.size / 4)) * ·) hnat2
        simp only [Nat.mul_add] at hmul
        have hc1 : (2 ^ 64) ^ (4 * (a.size / 4)) * (c2.toNat * (2 ^ 64) ^ (a.size % 4)) =
            c2.toNat * ((2 ^ 64) ^ (4 * (a.size / 4)) * (2 ^ 64) ^ (a.size % 4)) := Nat.mul_left_comm ..
        have hc2 : (2 ^ 64) ^ (4 * (a.size / 4)) * c1.toNat =
            c1.toNat * (2 ^ 64) ^ (4 * (a.size / 4)) := Nat.mul_comm ..
        have hc3 : (2 ^ 64) ^ (4 * (a.size / 4)) * (natOfWindow a (4 * (a.size / 4)) (a.size % 4) * m.toNat) =
            (2 ^ 64) ^ (4 * (a.size / 4)) * natOfWindow a (4 * (a.size / 4)) (a.size % 4) * m.toNat := (Nat.mul_assoc ..).symm
        omega
      refine ⟨fuel2 + am1_tailCheck.length + 1 + fuelT, stR, dst2, c2,
        by rw [byteRun_add, hrunPre]; exact hrunT, hripR, hsz2, hnatAll,
        hmD2, hmA2, hrax2, hrsp2.trans hrsp1, calleeSaved_trans hcs1 hcs2,
        fun r hr => hoth2 (st0.core.readReg .rsp) r hrspDisj hrspAl hrspNo (hret1 r hr)⟩
  obtain ⟨fuel3, stR, dst2, c2, hrun3, hripR, hsz2, hnatAll, hmD2, hmA2,
          hraxR, hrspR, hcsR, hretR⟩ := hphase3
  exact ⟨fuel3, stR, dst2, hrun3, hripR, hrspR, hcsR, hsz2, by rw [hraxR]; exact hnatAll, hmD2, hmA2, hretR⟩

/-- **Full Machine-Code Refinement Theorem for `ixmp_addmul1_adx` (over `X86.Spec.specRun`)**. -/
theorem ixmp_addmul1_adx_spec (textBase dstPtr aPtr m retAddr : Word)
    (dst a : Array UInt64) (st0 : ByteEval.State)
    (hszD : dst.size = a.size)
    (hdisj : DisjointRanges dstPtr a.size aPtr a.size)
    (hrip0 : st0.rip = textBase)
    (hmD : MemArray st0.core.memory dstPtr dst) (hwD : MemWritable st0.core.memory dstPtr a.size)
    (hmA : MemArray st0.core.memory aPtr a)
    (hrdi : st0.core.readReg .rdi = dstPtr) (hrsi : st0.core.readReg .rsi = aPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat a.size) (hrcx : st0.core.readReg .rcx = m)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State) (dst' : Array UInt64),
      Spec.specRun ixmp_addmul1_adx_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      dst'.size = a.size ∧
      natOfWindow dst' 0 a.size + (stF.core.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * m.toNat ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a := by
  have hbnds := am1_off_bounds
  obtain ⟨fuel3, stR, dst2, hrun3, hripR, hrspR, hcsR, hsz2, hnatAll, hmD2, hmA2, hretPres⟩ :=
    ixmp_addmul1_adx_body textBase dstPtr aPtr m dst a st0 hszD hdisj hrip0 hmD hwD hmA
      hrdi hrsi hrdx hrcx hrspAl hrspNo hrspDisj
  have hpreRet : (rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
      am1_tailCheck ++ [am1_jzSkip1] ++ am1_tail1Body ++ [am1_jnz1])).length = am1_offRet := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      am1_len_jz4, am1_len_jnz4, am1_len_jz1, am1_len_jnz1]
    unfold am1_offRet am1_offJnz1 am1_offTail1 am1_offTailC am1_offJnz4 am1_offLoop4; omega
  have hbytesRet : ixmp_addmul1_adx_bytes =
      ⟨(rowsBytes (am1_entry ++ [am1_jzSkip4] ++ am1_loop4Body ++ [am1_jnz4] ++
          am1_tailCheck ++ [am1_jzSkip1] ++ am1_tail1Body ++ [am1_jnz1]) ++
        Encode.encodeList am1_retRow.1 am1_retRow.2 ++ []).toArray⟩ := by
    simp only [ixmp_addmul1_adx_bytes, ixmp_addmul1_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_nil, List.append_assoc]
  have hvRet : am1_retRow.1 ∈ Op.rows ∧ am1_retRow.1.argsOk am1_retRow.2 = true :=
    rowsValid_mem am1_rows_valid am1_retRow (by simp only [ixmp_addmul1_adx_rows, List.mem_append, List.mem_singleton, or_true])
  have hstepRet : ByteEval.step ixmp_addmul1_adx_bytes textBase stR =
      .ok { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr } := by
    rw [hbytesRet, byteStep_at _ [] hvRet.1 hvRet.2 textBase stR (by rw [hpreRet]; exact hripR)
        (by rw [hpreRet]; omega)]
    dsimp only [am1_retRow]
    exact exec_ret retAddr _ stR (by rw [hrspR]; exact hretPres retAddr hret)
  let stF : ByteEval.State := { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr }
  have hrunAll : ByteEval.run ixmp_addmul1_adx_bytes textBase (fuel3 + 1) st0 = .ok stF := by
    rw [byteRun_add, hrun3]; simp [bind, Except.bind, ByteEval.run, hstepRet, stF]
  have hcsF : CalleeSavedPreserved stR.core stF.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stF, readReg_setReg]
  refine ⟨fuel3 + 1, stF, dst2, specRun_of_byteRun hrunAll, rfl,
    by simp [stF, readReg_setReg, hrspR],
    calleeSaved_trans hcsR hcsF, hsz2,
    by simpa [stF, readReg_setReg] using hnatAll, hmD2, hmA2⟩

/-- **Direct Bit-Exact Refinement of `IxMP.Mpn.addMulRow`**. -/
theorem ixmp_addmul1_adx_refines_addMulRow (dst dst' a : Array UInt64) (j : Nat) (m carryOut : UInt64)
    (h : j + a.size < dst.size) (hsz : dst'.size = dst.size)
    (hframe : ∀ k, k < j ∨ j + a.size < k → limbAt dst' k = limbAt dst k)
    (hcarry : limbAt dst' (j + a.size) = carryOut)
    (hval : natOfWindow dst' j a.size + carryOut.toNat * (2 ^ 64) ^ a.size =
      natOfWindow dst j a.size + natOfWindow a 0 a.size * m.toNat) :
    dst' = IxMP.Mpn.addMulRow dst j a m := by
  have hspec := IxMP.Mpn.addMulRow_spec dst j a m h
  obtain ⟨hszR, hfrR, hvalR⟩ := hspec
  apply array_eq_of_natOfWindow_eq (hsz.trans hszR.symm) j (a.size + 1) (by omega)
  · intro k hk; rw [hframe k (by omega), hfrR k (by omega)]
  · rw [natOfWindow_split dst' j a.size 1, hvalR]
    have h1 : natOfWindow dst' (j + a.size) 1 = carryOut.toNat := by
      rw [natOfWindow_succ, natOfWindow_zero, hcarry]; omega
    rw [h1, Nat.mul_comm ((2 ^ 64) ^ a.size) carryOut.toNat, hval]

/-! ## 2. Certified `ixmp_addmul2_adx` (`--isa modern`, Zero-Spill 4×-Unrolled 2-Pass ADX Loop) -/

/-- `ixmp_addmul2_adx(rdi = dst, rsi = a, rdx = n, rcx = m0, r8 = m1) -> rax = c1`,
updating `dst[0..n)` and writing `(c0, c1)` into `(dst[n], dst[n+1])` (matching `addMul2Row`). -/
def am2_entry : List (Op × List Arg) := [
  ({ mn := .push, w := .w64, form := .O }, [.reg .rbx]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .rbp]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .r12]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .r13]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .r14]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .r15]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbp, .reg .rcx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbx, .reg .r8]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rcx, .reg .rdx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r14, .reg .rdx]),
  ({ mn := .shr, w := .w64, form := .MI }, [.reg .rcx, .imm (2 : UInt8).toUInt64]),
  ({ mn := .and, w := .w64, form := .MI8 }, [.reg .r14, .imm 3]),
  ({ mn := .xor, w := .w32, form := .MR }, [.reg .r8,  .reg .r8]),
  ({ mn := .xor, w := .w32, form := .MR }, [.reg .r9,  .reg .r9]),
  ({ mn := .test, w := .w64, form := .MR }, [.reg .rcx, .reg .rcx])
]

/-- Pass 1 of `am2_loop4Body` (17 linear insns): `dst[0..3] + c0(r8) + a[0..3]*m0` → store `w0`, keep `w1..w4` in `r10..r13`. -/
def am2_pass1 : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rbp]),
  ({ mn := .xor, w := .w32, form := .MR }, [.reg .r15, .reg .r15]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r10, .mem (Asm.mBase .rsi 0)]),
  (Op.adcxRM .w64,  [.reg .rax, .mem (Asm.mBase .rdi 0)]),
  (Op.adoxRM .w64,  [.reg .rax, .reg .r8]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .rax]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r11, .mem (Asm.mBase .rsi 8)]),
  (Op.adcxRM .w64,  [.reg .r10, .reg .rax]),
  (Op.adoxRM .w64,  [.reg .r10, .mem (Asm.mBase .rdi 8)]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r12, .mem (Asm.mBase .rsi 16)]),
  (Op.adcxRM .w64,  [.reg .r11, .reg .rax]),
  (Op.adoxRM .w64,  [.reg .r11, .mem (Asm.mBase .rdi 16)]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r13, .mem (Asm.mBase .rsi 24)]),
  (Op.adcxRM .w64,  [.reg .r12, .reg .rax]),
  (Op.adoxRM .w64,  [.reg .r12, .mem (Asm.mBase .rdi 24)]),
  (Op.adcxRM .w64,  [.reg .r13, .reg .r15]),
  (Op.adoxRM .w64,  [.reg .r13, .reg .r15])
]

/-- Pass 2 of `am2_loop4Body` (23 linear insns): `(w1..w4 in r10..r13) + c1(r9) + a[0..3]*m1` → store `dst[1..3]`, new `(c0',c1')` in `(r8,r9)`, ptr+=32, `dec rcx`. -/
def am2_pass2 : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rbx]),
  ({ mn := .xor, w := .w32, form := .MR }, [.reg .r15, .reg .r15]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r8,  .mem (Asm.mBase .rsi 0)]),
  (Op.adcxRM .w64,  [.reg .r10, .reg .rax]),
  (Op.adoxRM .w64,  [.reg .r10, .reg .r9]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 8), .reg .r10]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r10, .mem (Asm.mBase .rsi 8)]),
  (Op.adcxRM .w64,  [.reg .r11, .reg .rax]),
  (Op.adoxRM .w64,  [.reg .r11, .reg .r8]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 16), .reg .r11]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r8,  .mem (Asm.mBase .rsi 16)]),
  (Op.adcxRM .w64,  [.reg .r12, .reg .rax]),
  (Op.adoxRM .w64,  [.reg .r12, .reg .r10]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 24), .reg .r12]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r9,  .mem (Asm.mBase .rsi 24)]),
  (Op.adcxRM .w64,  [.reg .r13, .reg .rax]),
  (Op.adoxRM .w64,  [.reg .r13, .reg .r8]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r8, .reg .r13]),
  (Op.adcxRM .w64,  [.reg .r9, .reg .r15]),
  (Op.adoxRM .w64,  [.reg .r9, .reg .r15]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, .mem (Asm.mBase .rsi 32)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 32)]),
  (Op.decM .w64, [.reg .rcx])
]

/-- Zero-spill 4×-unrolled two-pass `mulx`/`adcx`/`adox` loop body (40 linear instructions for 8 multiplies). -/
def am2_loop4Body : List (Op × List Arg) := am2_pass1 ++ am2_pass2

def am2_tailCheck : List (Op × List Arg) := [
  ({ mn := .test, w := .w64, form := .MR }, [.reg .r14, .reg .r14])
]

def am2_tail1Body : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rbp]),
  ({ mn := .xor, w := .w32, form := .MR }, [.reg .r15, .reg .r15]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r10, .mem (Asm.mBase .rsi 0)]),
  (Op.adcxRM .w64,  [.reg .rax, .mem (Asm.mBase .rdi 0)]),
  (Op.adoxRM .w64,  [.reg .rax, .reg .r8]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .rax]),
  (Op.adcxRM .w64,  [.reg .r10, .reg .r15]),
  (Op.adoxRM .w64,  [.reg .r10, .reg .r15]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rbx]),
  ({ mn := .xor, w := .w32, form := .MR }, [.reg .r15, .reg .r15]),
  (Op.mulxVRM .w64, [.reg .rax, .reg .r11, .mem (Asm.mBase .rsi 0)]),
  (Op.adcxRM .w64,  [.reg .r10, .reg .rax]),
  (Op.adoxRM .w64,  [.reg .r10, .reg .r9]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r8, .reg .r10]),
  (Op.adcxRM .w64,  [.reg .r11, .reg .r15]),
  (Op.adoxRM .w64,  [.reg .r11, .reg .r15]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r9, .reg .r11]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, .mem (Asm.mBase .rsi 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 8)]),
  (Op.decM .w64, [.reg .r14])
]

def am2_done : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .r8]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 8), .reg .r9]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rax, .reg .r9]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .r15]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .r14]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .r13]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .r12]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .rbp]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .rbx])
]

def am2_offLoop4 : Nat := (rowsBytes am2_entry).length + 6
def am2_offJnz4  : Nat := am2_offLoop4 + (rowsBytes am2_loop4Body).length
def am2_offTailC : Nat := am2_offJnz4 + 6
def am2_offTail1 : Nat := am2_offTailC + (rowsBytes am2_tailCheck).length + 6
def am2_offJnz1  : Nat := am2_offTail1 + (rowsBytes am2_tail1Body).length
def am2_offDone  : Nat := am2_offJnz1 + 6
def am2_offRet   : Nat := am2_offDone + (rowsBytes am2_done).length

def am2_jzSkip4 : Op × List Arg := (Op.jccRel32 .eq, [.imm (rel32Disp am2_offLoop4 am2_offTailC)])
def am2_jnz4    : Op × List Arg := (Op.jccRel32 .ne, [.imm (rel32Disp am2_offTailC am2_offLoop4)])
def am2_jzSkip1 : Op × List Arg := (Op.jccRel32 .eq, [.imm (rel32Disp am2_offTail1 am2_offDone)])
def am2_jnz1    : Op × List Arg := (Op.jccRel32 .ne, [.imm (rel32Disp am2_offDone am2_offTail1)])
def am2_retRow  : Op × List Arg := (Op.retZO, [])

def ixmp_addmul2_adx_rows : List (Op × List Arg) :=
  am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
  am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1] ++
  am2_done ++ [am2_retRow]

def ixmp_addmul2_adx_bytes : ByteArray :=
  ⟨(rowsBytes ixmp_addmul2_adx_rows).toArray⟩

private theorem am2_rows_valid : rowsValid ixmp_addmul2_adx_rows = true := by decide +kernel
private theorem am2_entry_lin : am2_entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem am2_loop4_lin : am2_loop4Body.all (fun p => isLinearOp p.1) = true := by decide
private theorem am2_tailC_lin : am2_tailCheck.all (fun p => isLinearOp p.1) = true := by decide
private theorem am2_tail1_lin : am2_tail1Body.all (fun p => isLinearOp p.1) = true := by decide
private theorem am2_done_lin  : am2_done.all (fun p => isLinearOp p.1) = true := by decide

private theorem am2_len_jz4  : (Encode.encodeList am2_jzSkip4.1 am2_jzSkip4.2).length = 6 := by decide
private theorem am2_len_jnz4 : (Encode.encodeList am2_jnz4.1 am2_jnz4.2).length = 6 := by decide
private theorem am2_len_jz1  : (Encode.encodeList am2_jzSkip1.1 am2_jzSkip1.2).length = 6 := by decide
private theorem am2_len_jnz1 : (Encode.encodeList am2_jnz1.1 am2_jnz1.2).length = 6 := by decide
private theorem am2_len_entry_lt : (rowsBytes am2_entry).length < 1000 := by decide +kernel
private theorem am2_len_loop4_lt : (rowsBytes am2_loop4Body).length < 1000 := by decide +kernel
private theorem am2_len_tailC_lt : (rowsBytes am2_tailCheck).length < 1000 := by decide +kernel
private theorem am2_len_tail1_lt : (rowsBytes am2_tail1Body).length < 1000 := by decide +kernel
private theorem am2_len_done_lt  : (rowsBytes am2_done).length < 1000 := by decide +kernel
private theorem am2_pass1_lin : am2_pass1.all (fun p => isLinearOp p.1) = true := by decide
private theorem am2_pass2_lin : am2_pass2.all (fun p => isLinearOp p.1) = true := by decide

private theorem am2_off_bounds :
    am2_offLoop4 < 2 ^ 31 ∧ am2_offJnz4 < 2 ^ 31 ∧ am2_offTailC < 2 ^ 31 ∧
    am2_offTail1 < 2 ^ 31 ∧ am2_offJnz1 < 2 ^ 31 ∧ am2_offDone < 2 ^ 31 ∧
    am2_offRet < 2 ^ 31 := by
  unfold am2_offRet am2_offDone am2_offJnz1 am2_offTail1 am2_offTailC am2_offJnz4 am2_offLoop4
  have := am2_len_entry_lt; have := am2_len_loop4_lt; have := am2_len_tailC_lt
  have := am2_len_tail1_lt; have := am2_len_done_lt
  omega

/-- Pass 1 (17 insns) of `am2_loop4Body`. -/
private theorem exec_am2_pass1
    (dstPtr aPtr m0 c0 : Word) (dst a : Array UInt64) (i : Nat)
    {PrD : Nat → Prop} (hPrD : ∀ k < a.size, PrD k)
    (hsz : dst.size = a.size + 2) (hi : i + 4 ≤ a.size)
    (hdisj : DisjointRanges dstPtr (a.size + 2) aPtr a.size)
    (st : ByteEval.State)
    (hmD : MemArrayP st.core.memory dstPtr dst PrD) (hwD : MemWritable st.core.memory dstPtr (a.size + 2))
    (hmA : MemArray st.core.memory aPtr a)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrbp : st.core.readReg .rbp = m0)
    (hr8  : st.core.readReg .r8  = c0) :
    ∃ (st1 : ByteEval.State) (w0 w1 w2 w3 w4 : Word),
      execScalarSeq am2_pass1 st = .ok st1 ∧
      w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat + 2 ^ 256 * w4.toNat =
        ((dst[i]'(by omega)).toNat + 2 ^ 64 * (dst[i+1]'(by omega)).toNat +
         2 ^ 128 * (dst[i+2]'(by omega)).toNat + 2 ^ 192 * (dst[i+3]'(by omega)).toNat) +
        ((a[i]'(by omega)).toNat + 2 ^ 64 * (a[i+1]'(by omega)).toNat +
         2 ^ 128 * (a[i+2]'(by omega)).toNat + 2 ^ 192 * (a[i+3]'(by omega)).toNat) * m0.toNat + c0.toNat ∧
      st1.core.memory = st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * i)) w0 ∧
      st1.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i) ∧
      st1.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i) ∧
      st1.core.readReg .rbp = m0 ∧
      st1.core.readReg .rbx = st.core.readReg .rbx ∧
      st1.core.readReg .r9  = st.core.readReg .r9 ∧
      st1.core.readReg .r10 = w1 ∧
      st1.core.readReg .r11 = w2 ∧
      st1.core.readReg .r12 = w3 ∧
      st1.core.readReg .r13 = w4 ∧
      st1.core.readReg .rcx = st.core.readReg .rcx ∧
      st1.core.readReg .r14 = st.core.readReg .r14 ∧
      st1.core.readReg .rsp = st.core.readReg .rsp := by
  have hnoD := hmD.noWrap; rw [hsz] at hnoD
  have hnoA := hmA.noWrap
  let a0 := a[i]'(by omega); let a1 := a[i+1]'(by omega)
  let a2 := a[i+2]'(by omega); let a3 := a[i+3]'(by omega)
  let d0 := dst[i]'(by omega); let d1 := dst[i+1]'(by omega)
  let d2 := dst[i+2]'(by omega); let d3 := dst[i+3]'(by omega)
  let p0lo := mulWideLo a0 m0; let p0hi := mulWideHi a0 m0
  let pt0 := p0lo + d0 + (if false then 1 else 0)
  let pcf0 := decide (2 ^ 64 ≤ p0lo.toNat + d0.toNat + (if false then 1 else 0))
  let w0 := pt0 + c0 + (if false then 1 else 0)
  let pof0 := decide (2 ^ 64 ≤ pt0.toNat + c0.toNat + (if false then 1 else 0))
  let p1lo := mulWideLo a1 m0; let p1hi := mulWideHi a1 m0
  let pt1 := p0hi + p1lo + (if pcf0 then 1 else 0)
  let pcf1 := decide (2 ^ 64 ≤ p0hi.toNat + p1lo.toNat + (if pcf0 then 1 else 0))
  let w1 := pt1 + d1 + (if pof0 then 1 else 0)
  let pof1 := decide (2 ^ 64 ≤ pt1.toNat + d1.toNat + (if pof0 then 1 else 0))
  let p2lo := mulWideLo a2 m0; let p2hi := mulWideHi a2 m0
  let pt2 := p1hi + p2lo + (if pcf1 then 1 else 0)
  let pcf2 := decide (2 ^ 64 ≤ p1hi.toNat + p2lo.toNat + (if pcf1 then 1 else 0))
  let w2 := pt2 + d2 + (if pof1 then 1 else 0)
  let pof2 := decide (2 ^ 64 ≤ pt2.toNat + d2.toNat + (if pof1 then 1 else 0))
  let p3lo := mulWideLo a3 m0; let p3hi := mulWideHi a3 m0
  let pt3 := p2hi + p3lo + (if pcf2 then 1 else 0)
  let pcf3 := decide (2 ^ 64 ≤ p2hi.toNat + p3lo.toNat + (if pcf2 then 1 else 0))
  let w3 := pt3 + d3 + (if pof2 then 1 else 0)
  let pof3 := decide (2 ^ 64 ≤ pt3.toNat + d3.toNat + (if pof2 then 1 else 0))
  let ptd := p3hi + 0 + (if pcf3 then 1 else 0)
  let pcf4 := decide (2 ^ 64 ≤ p3hi.toNat + (0 : UInt64).toNat + (if pcf3 then 1 else 0))
  let w4 := ptd + 0 + (if pof3 then 1 else 0)
  let pof4 := decide (2 ^ 64 ≤ ptd.toNat + (0 : UInt64).toNat + (if pof3 then 1 else 0))
  let mem1 := st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * i)) w0
  let arr1 := dst.set i w0 (by omega)
  have hmD1 : MemArrayP mem1 dstPtr arr1 PrD := memArrayP_write64 hmD (by omega) w0
  have hmA1 : MemArray mem1 aPtr a := memArray_write64_disjoint hmA hnoD hmD.aligned hdisj (by omega) w0
  let k0 := (st.core.setReg .rdx m0).setReg .r15 0
  let k1 := { ((((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).setReg .rax w0) with memory := mem1 }
  let k1a := (((k1.setReg .rax p1lo).setReg .r11 p1hi).setReg .r10 pt1).setReg .r10 w1
  let k1b := (((k1a.setReg .rax p2lo).setReg .r12 p2hi).setReg .r11 pt2).setReg .r11 w2
  let k1c := (((k1b.setReg .rax p3lo).setReg .r13 p3hi).setReg .r12 pt3).setReg .r12 w3
  let k2 := (k1c.setReg .r13 ptd).setReg .r13 w4
  have hseq : ∃ rip1 fl1, execScalarSeq am2_pass1 st = .ok { core := k2, rip := rip1, flags := fl1 } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    unfold am2_pass1
    step_seq exec_movRR .rdx .rbp _ _; rw [hrbp]
    step_seq exec_xor32Self .r15 _ _
    step_seq exec_mulxRM .rax .r10 _ a0 _ _ (by
      rw [mBase_eval, show k0.readReg .rsi = st.core.readReg .rsi by simp [k0, readReg_setReg],
          hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hmA (by omega))
    rw [show k0.readReg .rdx = m0 by simp [k0, readReg_setReg]]
    step_seq exec_adcxRM .rax _ d0 false _ _ rfl (by
      rw [mBase_eval, show ((k0.setReg .rax p0lo).setReg .r10 p0hi).readReg .rdi = st.core.readReg .rdi by
            simp [k0, readReg_setReg], hrdi,
          show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayP hmD (by omega) (hPrD i (by omega)))
    rw [show ((k0.setReg .rax p0lo).setReg .r10 p0hi).readReg .rax = p0lo by simp [readReg_setReg]]
    step_seq exec_adoxRR .rax .r8 false _ _ rfl
    rw [show (((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).readReg .rax = pt0 by simp [readReg_setReg],
        show (((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).readReg .r8 = c0 by simp [k0, readReg_setReg, hr8]]
    step_seq exec_store64 _ .rax mem1 _ _ (by
      rw [mBase_eval, show ((((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).setReg .rax w0).readReg .rdi = st.core.readReg .rdi by
            simp [k0, readReg_setReg], hrdi,
          show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show ((((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).setReg .rax w0).readReg .rax = w0 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD (by omega))
    step_seq exec_mulxRM .rax .r11 _ a1 _ _ (by
      rw [mBase_eval, show k1.readReg .rsi = st.core.readReg .rsi by simp [k1, k0, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb aPtr i 1 (by omega)]
      exact read64?_of_memArray hmA1 (by omega))
    rw [show k1.readReg .rdx = m0 by simp [k1, k0, readReg_withMem, readReg_setReg]]
    step_seq exec_adcxRR .r10 .rax pcf0 _ _ rfl
    rw [show ((k1.setReg .rax p1lo).setReg .r11 p1hi).readReg .r10 = p0hi by simp [k1, readReg_withMem, readReg_setReg],
        show ((k1.setReg .rax p1lo).setReg .r11 p1hi).readReg .rax = p1lo by simp [readReg_setReg]]
    step_seq exec_adoxRM .r10 _ d1 pof0 _ _ rfl (by
      rw [mBase_eval, show (((k1.setReg .rax p1lo).setReg .r11 p1hi).setReg .r10 pt1).readReg .rdi = st.core.readReg .rdi by
            simp [k1, k0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega)]
      have hread := read64?_of_memArrayP hmD1 (show i + 1 < arr1.size by simp only [arr1, Array.size_set]; omega) (hPrD (i + 1) (by omega))
      have hget : arr1[i + 1]'(by simp only [arr1, Array.size_set]; omega) = d1 :=
        Array.getElem_set_ne (by omega) (by omega) (by omega)
      rw [hget] at hread; exact hread)
    rw [show (((k1.setReg .rax p1lo).setReg .r11 p1hi).setReg .r10 pt1).readReg .r10 = pt1 by simp [readReg_setReg]]
    step_seq exec_mulxRM .rax .r12 _ a2 _ _ (by
      rw [mBase_eval, show k1a.readReg .rsi = st.core.readReg .rsi by
            simp [k1a, k1, k0, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb aPtr i 2 (by omega)]
      exact read64?_of_memArray hmA1 (by omega))
    rw [show k1a.readReg .rdx = m0 by simp [k1a, k1, k0, readReg_withMem, readReg_setReg]]
    step_seq exec_adcxRR .r11 .rax pcf1 _ _ rfl
    rw [show ((k1a.setReg .rax p2lo).setReg .r12 p2hi).readReg .r11 = p1hi by simp [k1a, readReg_setReg],
        show ((k1a.setReg .rax p2lo).setReg .r12 p2hi).readReg .rax = p2lo by simp [readReg_setReg]]
    step_seq exec_adoxRM .r11 _ d2 pof1 _ _ rfl (by
      rw [mBase_eval, show (((k1a.setReg .rax p2lo).setReg .r12 p2hi).setReg .r11 pt2).readReg .rdi = st.core.readReg .rdi by
            simp [k1a, k1, k0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb dstPtr i 2 (by omega)]
      have hread := read64?_of_memArrayP hmD1 (show i + 2 < arr1.size by simp only [arr1, Array.size_set]; omega) (hPrD (i + 2) (by omega))
      have hget : arr1[i + 2]'(by simp only [arr1, Array.size_set]; omega) = d2 :=
        Array.getElem_set_ne (by omega) (by omega) (by omega)
      rw [hget] at hread; exact hread)
    rw [show (((k1a.setReg .rax p2lo).setReg .r12 p2hi).setReg .r11 pt2).readReg .r11 = pt2 by simp [readReg_setReg]]
    step_seq exec_mulxRM .rax .r13 _ a3 _ _ (by
      rw [mBase_eval, show k1b.readReg .rsi = st.core.readReg .rsi by
            simp [k1b, k1a, k1, k0, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb aPtr i 3 (by omega)]
      exact read64?_of_memArray hmA1 (by omega))
    rw [show k1b.readReg .rdx = m0 by simp [k1b, k1a, k1, k0, readReg_withMem, readReg_setReg]]
    step_seq exec_adcxRR .r12 .rax pcf2 _ _ rfl
    rw [show ((k1b.setReg .rax p3lo).setReg .r13 p3hi).readReg .r12 = p2hi by simp [k1b, readReg_setReg],
        show ((k1b.setReg .rax p3lo).setReg .r13 p3hi).readReg .rax = p3lo by simp [readReg_setReg]]
    step_seq exec_adoxRM .r12 _ d3 pof2 _ _ rfl (by
      rw [mBase_eval, show (((k1b.setReg .rax p3lo).setReg .r13 p3hi).setReg .r12 pt3).readReg .rdi = st.core.readReg .rdi by
            simp [k1b, k1a, k1, k0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb dstPtr i 3 (by omega)]
      have hread := read64?_of_memArrayP hmD1 (show i + 3 < arr1.size by simp only [arr1, Array.size_set]; omega) (hPrD (i + 3) (by omega))
      have hget : arr1[i + 3]'(by simp only [arr1, Array.size_set]; omega) = d3 :=
        Array.getElem_set_ne (by omega) (by omega) (by omega)
      rw [hget] at hread; exact hread)
    rw [show (((k1b.setReg .rax p3lo).setReg .r13 p3hi).setReg .r12 pt3).readReg .r12 = pt3 by simp [readReg_setReg]]
    step_seq exec_adcxRR .r13 .r15 pcf3 _ _ rfl
    rw [show k1c.readReg .r13 = p3hi by simp [k1c, readReg_setReg],
        show k1c.readReg .r15 = 0 by simp [k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg]]
    step_seq exec_adoxRR .r13 .r15 pof3 _ _ rfl
    rw [show (k1c.setReg .r13 ptd).readReg .r13 = ptd by simp [readReg_setReg],
        show (k1c.setReg .r13 ptd).readReg .r15 = 0 by simp [k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg]]
    exact execScalarSeq_nil _
  obtain ⟨rip1, fl1, hseq⟩ := hseq
  have hp1 : w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat + 2 ^ 256 * w4.toNat =
      (d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * d2.toNat + 2 ^ 192 * d3.toNat) +
      (a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat) * m0.toNat + c0.toNat := by
    have s0 := dual_adcx_adox_ff p0lo d0 c0
    have s1 := dual_adcx_adox p0hi p1lo d1 pcf0 pof0
    have s2 := dual_adcx_adox p1hi p2lo d2 pcf1 pof1
    have s3 := dual_adcx_adox p2hi p3lo d3 pcf2 pof2
    have sd := dual_drain p3hi pcf3 pof3
    dsimp only at s0 s1 s2 s3 sd
    exact adx_combine4 a0 a1 a2 a3 d0 d1 d2 d3 m0 c0 w0 w1 w2 w3 w4
      pcf0 pcf1 pcf2 pcf3 pcf4 pof0 pof1 pof2 pof3 pof4
      s0
      (by rw [s1]; ac_rfl)
      (by rw [s2]; ac_rfl)
      (by rw [s3]; ac_rfl)
      sd
  refine ⟨_, w0, w1, w2, w3, w4, hseq, hp1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [k2, k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg, hrdi]
  · simp [k2, k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg, hrsi]
  · simp [k2, k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg, hrbp]
  · simp [k2, k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg]
  · simp [k2, k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg]
  · simp [k2, k1c, k1b, k1a, readReg_setReg]
  · simp [k2, k1c, k1b, readReg_setReg]
  · simp [k2, k1c, readReg_setReg]
  · simp [k2, readReg_setReg]
  · simp [k2, k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg]
  · simp [k2, k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg]
  · simp [k2, k1c, k1b, k1a, k1, k0, readReg_withMem, readReg_setReg]

/-- Pass 2 (23 insns) of `am2_loop4Body`. -/
private theorem exec_am2_pass2
    (dstPtr aPtr m1 c1 w1 w2 w3 w4 : Word) (a : Array UInt64) (i cnt : Nat)
    (hi : i + 4 ≤ a.size) (hcnt : 1 ≤ cnt)
    (hnoD : dstPtr.toNat + 8 * (a.size + 2) < 2 ^ 64) (halD : dstPtr.toNat % 8 = 0)
    (hdisj : DisjointRanges dstPtr (a.size + 2) aPtr a.size)
    (st : ByteEval.State)
    (hwD : MemWritable st.core.memory dstPtr (a.size + 2))
    (hmA : MemArray st.core.memory aPtr a)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrbx : st.core.readReg .rbx = m1)
    (hr9  : st.core.readReg .r9  = c1)
    (hr10 : st.core.readReg .r10 = w1)
    (hr11 : st.core.readReg .r11 = w2)
    (hr12 : st.core.readReg .r12 = w3)
    (hr13 : st.core.readReg .r13 = w4)
    (hrcx : st.core.readReg .rcx = UInt64.ofNat cnt) :
    ∃ (st2 : ByteEval.State) (u0 u1 u2 c0' c1' : Word),
      execScalarSeq am2_pass2 st = .ok st2 ∧
      u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat + 2 ^ 192 * c0'.toNat + 2 ^ 256 * c1'.toNat =
        (w1.toNat + 2 ^ 64 * w2.toNat + 2 ^ 128 * w3.toNat + 2 ^ 192 * w4.toNat) +
        ((a[i]'(by omega)).toNat + 2 ^ 64 * (a[i+1]'(by omega)).toNat +
         2 ^ 128 * (a[i+2]'(by omega)).toNat + 2 ^ 192 * (a[i+3]'(by omega)).toNat) * m1.toNat + c1.toNat ∧
      st2.core.memory = (((st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * (i + 1))) u0)
          |>.write64 (dstPtr + UInt64.ofNat (8 * (i + 2))) u1)
          |>.write64 (dstPtr + UInt64.ofNat (8 * (i + 3))) u2) ∧
      st2.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st2.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st2.core.readReg .rbp = st.core.readReg .rbp ∧
      st2.core.readReg .rbx = m1 ∧
      st2.core.readReg .r8  = c0' ∧
      st2.core.readReg .r9  = c1' ∧
      st2.core.readReg .rcx = UInt64.ofNat (cnt - 1) ∧
      st2.core.readReg .r14 = st.core.readReg .r14 ∧
      st2.core.readReg .rsp = st.core.readReg .rsp ∧
      st2.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) := by
  have hnoA := hmA.noWrap
  let a0 := a[i]'(by omega); let a1 := a[i+1]'(by omega)
  let a2 := a[i+2]'(by omega); let a3 := a[i+3]'(by omega)
  let q0lo := mulWideLo a0 m1; let q0hi := mulWideHi a0 m1
  let qt0 := w1 + q0lo + (if false then 1 else 0)
  let qcf0 := decide (2 ^ 64 ≤ w1.toNat + q0lo.toNat + (if false then 1 else 0))
  let u0 := qt0 + c1 + (if false then 1 else 0)
  let qof0 := decide (2 ^ 64 ≤ qt0.toNat + c1.toNat + (if false then 1 else 0))
  let q1lo := mulWideLo a1 m1; let q1hi := mulWideHi a1 m1
  let qt1 := w2 + q1lo + (if qcf0 then 1 else 0)
  let qcf1 := decide (2 ^ 64 ≤ w2.toNat + q1lo.toNat + (if qcf0 then 1 else 0))
  let u1 := qt1 + q0hi + (if qof0 then 1 else 0)
  let qof1 := decide (2 ^ 64 ≤ qt1.toNat + q0hi.toNat + (if qof0 then 1 else 0))
  let q2lo := mulWideLo a2 m1; let q2hi := mulWideHi a2 m1
  let qt2 := w3 + q2lo + (if qcf1 then 1 else 0)
  let qcf2 := decide (2 ^ 64 ≤ w3.toNat + q2lo.toNat + (if qcf1 then 1 else 0))
  let u2 := qt2 + q1hi + (if qof1 then 1 else 0)
  let qof2 := decide (2 ^ 64 ≤ qt2.toNat + q1hi.toNat + (if qof1 then 1 else 0))
  let q3lo := mulWideLo a3 m1; let q3hi := mulWideHi a3 m1
  let qt3 := w4 + q3lo + (if qcf2 then 1 else 0)
  let qcf3 := decide (2 ^ 64 ≤ w4.toNat + q3lo.toNat + (if qcf2 then 1 else 0))
  let c0' := qt3 + q2hi + (if qof2 then 1 else 0)
  let qof3 := decide (2 ^ 64 ≤ qt3.toNat + q2hi.toNat + (if qof2 then 1 else 0))
  let qtd := q3hi + 0 + (if qcf3 then 1 else 0)
  let qcf4 := decide (2 ^ 64 ≤ q3hi.toNat + (0 : UInt64).toNat + (if qcf3 then 1 else 0))
  let c1' := qtd + 0 + (if qof3 then 1 else 0)
  let qof4 := decide (2 ^ 64 ≤ qtd.toNat + (0 : UInt64).toNat + (if qof3 then 1 else 0))
  let mem2 := st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * (i + 1))) u0
  let mem3 := mem2.write64 (dstPtr + UInt64.ofNat (8 * (i + 2))) u1
  let mem4 := mem3.write64 (dstPtr + UInt64.ofNat (8 * (i + 3))) u2
  have hmA2 : MemArray mem2 aPtr a := memArray_write64_disjoint hmA hnoD halD hdisj (by omega) u0
  have hmA3 : MemArray mem3 aPtr a := memArray_write64_disjoint hmA2 hnoD halD hdisj (by omega) u1
  have hwD2 := memWritable_write64 hwD (dstPtr + UInt64.ofNat (8 * (i + 1))) u0
  have hwD3 := memWritable_write64 hwD2 (dstPtr + UInt64.ofNat (8 * (i + 2))) u1
  let k3 := (st.core.setReg .rdx m1).setReg .r15 0
  let k4 := { ((((k3.setReg .rax q0lo).setReg .r8 q0hi).setReg .r10 qt0).setReg .r10 u0) with memory := mem2 }
  let k5 := { ((((k4.setReg .rax q1lo).setReg .r10 q1hi).setReg .r11 qt1).setReg .r11 u1) with memory := mem3 }
  let k6 := { ((((k5.setReg .rax q2lo).setReg .r8 q2hi).setReg .r12 qt2).setReg .r12 u2) with memory := mem4 }
  let k6a := (((k6.setReg .rax q3lo).setReg .r9 q3hi).setReg .r13 qt3).setReg .r13 c0'
  let k6b := ((k6a.setReg .r8 c0').setReg .r9 qtd).setReg .r9 c1'
  let k7 := ((k6b.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rcx (UInt64.ofNat cnt - 1)
  have hseq : ∃ rip2, execScalarSeq am2_pass2 st =
      .ok { core := k7
            rip := rip2
            flags := {
              carry := some qcf4
              zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold am2_pass2
    step_seq exec_movRR .rdx .rbx _ _; rw [hrbx]
    step_seq exec_xor32Self .r15 _ _
    step_seq exec_mulxRM .rax .r8 _ a0 _ _ (by
      rw [mBase_eval, show k3.readReg .rsi = st.core.readReg .rsi by simp [k3, readReg_setReg],
          hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hmA (by omega))
    rw [show k3.readReg .rdx = m1 by simp [k3, readReg_setReg]]
    step_seq exec_adcxRR .r10 .rax false _ _ rfl
    rw [show ((k3.setReg .rax q0lo).setReg .r8 q0hi).readReg .r10 = w1 by simp [k3, readReg_setReg, hr10],
        show ((k3.setReg .rax q0lo).setReg .r8 q0hi).readReg .rax = q0lo by simp [readReg_setReg]]
    step_seq exec_adoxRR .r10 .r9 false _ _ rfl
    rw [show (((k3.setReg .rax q0lo).setReg .r8 q0hi).setReg .r10 qt0).readReg .r10 = qt0 by simp [readReg_setReg],
        show (((k3.setReg .rax q0lo).setReg .r8 q0hi).setReg .r10 qt0).readReg .r9 = c1 by simp [k3, readReg_setReg, hr9]]
    step_seq exec_store64 _ .r10 mem2 _ _ (by
      rw [mBase_eval, show ((((k3.setReg .rax q0lo).setReg .r8 q0hi).setReg .r10 qt0).setReg .r10 u0).readReg .rdi = st.core.readReg .rdi by
            simp [k3, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega),
          show ((((k3.setReg .rax q0lo).setReg .r8 q0hi).setReg .r10 qt0).setReg .r10 u0).readReg .r10 = u0 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD (by omega))
    step_seq exec_mulxRM .rax .r10 _ a1 _ _ (by
      rw [mBase_eval, show k4.readReg .rsi = st.core.readReg .rsi by simp [k4, k3, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb aPtr i 1 (by omega)]
      exact read64?_of_memArray hmA2 (by omega))
    rw [show k4.readReg .rdx = m1 by simp [k4, k3, readReg_withMem, readReg_setReg]]
    step_seq exec_adcxRR .r11 .rax qcf0 _ _ rfl
    rw [show ((k4.setReg .rax q1lo).setReg .r10 q1hi).readReg .r11 = w2 by simp [k4, k3, readReg_withMem, readReg_setReg, hr11],
        show ((k4.setReg .rax q1lo).setReg .r10 q1hi).readReg .rax = q1lo by simp [readReg_setReg]]
    step_seq exec_adoxRR .r11 .r8 qof0 _ _ rfl
    rw [show (((k4.setReg .rax q1lo).setReg .r10 q1hi).setReg .r11 qt1).readReg .r11 = qt1 by simp [readReg_setReg],
        show (((k4.setReg .rax q1lo).setReg .r10 q1hi).setReg .r11 qt1).readReg .r8 = q0hi by simp [k4, readReg_withMem, readReg_setReg]]
    step_seq exec_store64 _ .r11 mem3 _ _ (by
      rw [mBase_eval, show ((((k4.setReg .rax q1lo).setReg .r10 q1hi).setReg .r11 qt1).setReg .r11 u1).readReg .rdi = st.core.readReg .rdi by
            simp [k4, k3, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb dstPtr i 2 (by omega),
          show ((((k4.setReg .rax q1lo).setReg .r10 q1hi).setReg .r11 qt1).setReg .r11 u1).readReg .r11 = u1 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD2 (by omega))
    step_seq exec_mulxRM .rax .r8 _ a2 _ _ (by
      rw [mBase_eval, show k5.readReg .rsi = st.core.readReg .rsi by simp [k5, k4, k3, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb aPtr i 2 (by omega)]
      exact read64?_of_memArray hmA3 (by omega))
    rw [show k5.readReg .rdx = m1 by simp [k5, k4, k3, readReg_withMem, readReg_setReg]]
    step_seq exec_adcxRR .r12 .rax qcf1 _ _ rfl
    rw [show ((k5.setReg .rax q2lo).setReg .r8 q2hi).readReg .r12 = w3 by simp [k5, k4, k3, readReg_withMem, readReg_setReg, hr12],
        show ((k5.setReg .rax q2lo).setReg .r8 q2hi).readReg .rax = q2lo by simp [readReg_setReg]]
    step_seq exec_adoxRR .r12 .r10 qof1 _ _ rfl
    rw [show (((k5.setReg .rax q2lo).setReg .r8 q2hi).setReg .r12 qt2).readReg .r12 = qt2 by simp [readReg_setReg],
        show (((k5.setReg .rax q2lo).setReg .r8 q2hi).setReg .r12 qt2).readReg .r10 = q1hi by simp [k5, readReg_withMem, readReg_setReg]]
    step_seq exec_store64 _ .r12 mem4 _ _ (by
      rw [mBase_eval, show ((((k5.setReg .rax q2lo).setReg .r8 q2hi).setReg .r12 qt2).setReg .r12 u2).readReg .rdi = st.core.readReg .rdi by
            simp [k5, k4, k3, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb dstPtr i 3 (by omega),
          show ((((k5.setReg .rax q2lo).setReg .r8 q2hi).setReg .r12 qt2).setReg .r12 u2).readReg .r12 = u2 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD3 (by omega))
    step_seq exec_mulxRM .rax .r9 _ a3 _ _ (by
      rw [mBase_eval, show k6.readReg .rsi = st.core.readReg .rsi by simp [k6, k5, k4, k3, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb aPtr i 3 (by omega)]
      exact read64?_of_memArray (memArray_write64_disjoint hmA3 hnoD halD hdisj (by omega) u2) (by omega))
    rw [show k6.readReg .rdx = m1 by simp [k6, k5, k4, k3, readReg_withMem, readReg_setReg]]
    step_seq exec_adcxRR .r13 .rax qcf2 _ _ rfl
    rw [show ((k6.setReg .rax q3lo).setReg .r9 q3hi).readReg .r13 = w4 by simp [k6, k5, k4, k3, readReg_withMem, readReg_setReg, hr13],
        show ((k6.setReg .rax q3lo).setReg .r9 q3hi).readReg .rax = q3lo by simp [readReg_setReg]]
    step_seq exec_adoxRR .r13 .r8 qof2 _ _ rfl
    rw [show (((k6.setReg .rax q3lo).setReg .r9 q3hi).setReg .r13 qt3).readReg .r13 = qt3 by simp [readReg_setReg],
        show (((k6.setReg .rax q3lo).setReg .r9 q3hi).setReg .r13 qt3).readReg .r8 = q2hi by simp [k6, readReg_withMem, readReg_setReg]]
    step_seq exec_movRR .r8 .r13 _ _
    rw [show k6a.readReg .r13 = c0' by simp [k6a, readReg_setReg]]
    step_seq exec_adcxRR .r9 .r15 qcf3 _ _ rfl
    rw [show (k6a.setReg .r8 c0').readReg .r9 = q3hi by simp [k6a, readReg_setReg],
        show (k6a.setReg .r8 c0').readReg .r15 = 0 by simp [k6a, k6, k5, k4, k3, readReg_withMem, readReg_setReg]]
    step_seq exec_adoxRR .r9 .r15 qof3 _ _ rfl
    rw [show ((k6a.setReg .r8 c0').setReg .r9 qtd).readReg .r9 = qtd by simp [readReg_setReg],
        show ((k6a.setReg .r8 c0').setReg .r9 qtd).readReg .r15 = 0 by simp [k6a, k6, k5, k4, k3, readReg_withMem, readReg_setReg]]
    step_seq exec_lea64 .rsi _ _ _
    rw [show (Asm.mBase .rsi 32).eval k6b = aPtr + UInt64.ofNat (8 * (i + 4)) by
      rw [mBase_eval, show k6b.readReg .rsi = st.core.readReg .rsi by
            simp [k6b, k6a, k6, k5, k4, k3, readReg_withMem, readReg_setReg], hrsi,
          show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb aPtr i 4 (by omega)]]
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 32).eval (k6b.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))) = dstPtr + UInt64.ofNat (8 * (i + 4)) by
      rw [mBase_eval, show (k6b.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rdi = st.core.readReg .rdi by
            simp [k6b, k6a, k6, k5, k4, k3, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb dstPtr i 4 (by omega)]]
    step_seq exec_dec64 .rcx _ _
    rw [show ((k6b.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rcx = UInt64.ofNat cnt by
      simp [k6b, k6a, k6, k5, k4, k3, readReg_withMem, readReg_setReg, hrcx]]
    exact execScalarSeq_nil _
  obtain ⟨rip2, hseq⟩ := hseq
  have hp2 : u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat + 2 ^ 192 * c0'.toNat + 2 ^ 256 * c1'.toNat =
      (w1.toNat + 2 ^ 64 * w2.toNat + 2 ^ 128 * w3.toNat + 2 ^ 192 * w4.toNat) +
      (a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat) * m1.toNat + c1.toNat := by
    have s0 := dual_adcx_adox_ff w1 q0lo c1
    have s1 := dual_adcx_adox w2 q1lo q0hi qcf0 qof0
    have s2 := dual_adcx_adox w3 q2lo q1hi qcf1 qof1
    have s3 := dual_adcx_adox w4 q3lo q2hi qcf2 qof2
    have sd := dual_drain q3hi qcf3 qof3
    dsimp only at s0 s1 s2 s3 sd
    exact adx_combine4 a0 a1 a2 a3 w1 w2 w3 w4 m1 c1 u0 u1 u2 c0' c1'
      qcf0 qcf1 qcf2 qcf3 qcf4 qof0 qof1 qof2 qof3 qof4
      (by rw [s0]; ac_rfl)
      (by rw [s1]; ac_rfl)
      (by rw [s2]; ac_rfl)
      (by rw [s3]; ac_rfl)
      sd
  have hcntSub := u64_ofNat_sub1 hcnt
  refine ⟨_, u0, u1, u2, c0', c1', hseq, hp2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [k7, readReg_setReg]
  · simp [k7, readReg_setReg]
  · simp [k7, k6b, k6a, k6, k5, k4, k3, readReg_withMem, readReg_setReg]
  · simp [k7, k6b, k6a, k6, k5, k4, k3, readReg_withMem, readReg_setReg, hrbx]
  · simp [k7, k6b, readReg_setReg]
  · simp [k7, k6b, readReg_setReg]
  · simp [k7, readReg_setReg, hcntSub]
  · simp [k7, k6b, k6a, k6, k5, k4, k3, readReg_withMem, readReg_setReg]
  · simp [k7, k6b, k6a, k6, k5, k4, k3, readReg_withMem, readReg_setReg]
  · rw [aluFlags_sub_w64_zero, hcntSub]

/-- Straight-line effect of one 4-limb two-pass `am2_loop4Body` iteration (composed from Pass 1 + Pass 2). -/
private theorem exec_am2_loop4Body
    (dstPtr aPtr m0 m1 c0 c1 : Word) (dst a : Array UInt64) (i cnt : Nat)
    {PrD : Nat → Prop} (hPrD : ∀ k < a.size, PrD k)
    (hsz : dst.size = a.size + 2) (hi : i + 4 ≤ a.size) (hcnt : 1 ≤ cnt)
    (hdisj : DisjointRanges dstPtr (a.size + 2) aPtr a.size)
    (st : ByteEval.State)
    (hmD : MemArrayP st.core.memory dstPtr dst PrD) (hwD : MemWritable st.core.memory dstPtr (a.size + 2))
    (hmA : MemArray st.core.memory aPtr a)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrbp : st.core.readReg .rbp = m0)
    (hrbx : st.core.readReg .rbx = m1)
    (hr8  : st.core.readReg .r8  = c0)
    (hr9  : st.core.readReg .r9  = c1)
    (hrcx : st.core.readReg .rcx = UInt64.ofNat cnt) :
    ∃ (st' : ByteEval.State) (dst' : Array UInt64) (c0' c1' : Word),
      execScalarSeq am2_loop4Body st = .ok st' ∧
      st'.rip = st.rip + UInt64.ofNat (rowsBytes am2_loop4Body).length ∧
      dst'.size = dst.size ∧
      (∀ k, k < i ∨ i + 4 ≤ k → limbAt dst' k = limbAt dst k) ∧
      natOfWindow dst' i 4 + (2 ^ 64) ^ 4 * (c0'.toNat + 2 ^ 64 * c1'.toNat) =
        natOfWindow dst i 4 + natOfWindow a i 4 * (m0.toNat + 2 ^ 64 * m1.toNat) +
          (c0.toNat + 2 ^ 64 * c1.toNat) ∧
      MemArrayP st'.core.memory dstPtr dst' PrD ∧
      MemWritable st'.core.memory dstPtr (a.size + 2) ∧
      MemArray st'.core.memory aPtr a ∧
      st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rbp = m0 ∧
      st'.core.readReg .rbx = m1 ∧
      st'.core.readReg .r8  = c0' ∧
      st'.core.readReg .r9  = c1' ∧
      st'.core.readReg .rcx = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .r14 = st.core.readReg .r14 ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ addr v, (dstPtr.toNat + 8 * (a.size + 2) ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hnoD := hmD.noWrap; rw [hsz] at hnoD
  obtain ⟨st1, w0, w1, w2, w3, w4, hseq1, hp1, hmem1, hrdi1, hrsi1, hrbp1, hrbx1, hr9_1,
          hr10_1, hr11_1, hr12_1, hr13_1, hrcx1, hr14_1, hrsp1⟩ :=
    exec_am2_pass1 dstPtr aPtr m0 c0 dst a i hPrD hsz hi hdisj st hmD hwD hmA hrdi hrsi hrbp hr8
  let arr1 := dst.set i w0 (by omega)
  have hmD1 : MemArrayP st1.core.memory dstPtr arr1 PrD := by
    rw [hmem1]; exact memArrayP_write64 hmD (by omega) w0
  have hwD1 : MemWritable st1.core.memory dstPtr (a.size + 2) := by
    rw [hmem1]; exact memWritable_write64 hwD _ _
  have hmA1 : MemArray st1.core.memory aPtr a := by
    rw [hmem1]; exact memArray_write64_disjoint hmA hnoD hmD.aligned hdisj (by omega) w0
  obtain ⟨st2, u0, u1, u2, c0', c1', hseq2, hp2, hmem2, hrdi2, hrsi2, hrbp2, hrbx2, hr8_2, hr9_2,
          hrcx2, hr14_2, hrsp2, hzf2⟩ :=
    exec_am2_pass2 dstPtr aPtr m1 c1 w1 w2 w3 w4 a i cnt hi hcnt hnoD hmD.aligned hdisj st1
      hwD1 hmA1 hrdi1 hrsi1 (hrbx1.trans hrbx) (hr9_1.trans hr9) hr10_1 hr11_1 hr12_1 hr13_1 (hrcx1.trans hrcx)
  have hseq : execScalarSeq am2_loop4Body st = .ok st2 :=
    execScalarSeq_append am2_pass1 am2_pass2 hseq1 hseq2
  have hrip2 : st2.rip = st.rip + UInt64.ofNat (rowsBytes am2_loop4Body).length :=
    execScalarSeq_rip am2_loop4Body (fun p hp => List.all_eq_true.mp am2_loop4_lin p hp) st st2 hseq
  let arr2 := arr1.set (i + 1) u0 (by simp only [arr1, Array.size_set]; omega)
  let arr3 := arr2.set (i + 2) u1 (by simp only [arr2, arr1, Array.size_set]; omega)
  let arr4 := arr3.set (i + 3) u2 (by simp only [arr3, arr2, arr1, Array.size_set]; omega)
  have hmD4 : MemArrayP st2.core.memory dstPtr arr4 PrD := by
    rw [hmem2]
    exact memArrayP_write64 (memArrayP_write64 (memArrayP_write64 hmD1
      (by simp only [arr1, Array.size_set]; omega) u0)
      (by simp only [arr1, Array.size_set]; omega) u1)
      (by simp only [arr1, Array.size_set]; omega) u2
  have hwD4 : MemWritable st2.core.memory dstPtr (a.size + 2) := by
    rw [hmem2]; exact memWritable_write64 (memWritable_write64 (memWritable_write64 hwD1 _ _) _ _) _ _
  have hmA4 : MemArray st2.core.memory aPtr a := by
    rw [hmem2]
    exact memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint hmA1
      hnoD hmD.aligned hdisj (by omega) u0) hnoD hmD.aligned hdisj (by omega) u1)
      hnoD hmD.aligned hdisj (by omega) u2
  have hnat4 : natOfWindow arr4 i 4 + (2 ^ 64) ^ 4 * (c0'.toNat + 2 ^ 64 * c1'.toNat) =
      natOfWindow dst i 4 + natOfWindow a i 4 * (m0.toNat + 2 ^ 64 * m1.toNat) +
        (c0.toNat + 2 ^ 64 * c1.toNat) := by
    have hsz4 : arr4.size = dst.size := by simp [arr4, arr3, arr2, arr1]
    rw [natOfWindow_four arr4 i (by omega), natOfWindow_four dst i (by omega), natOfWindow_four a i (by omega)]
    have hg0 : arr4[i]'(by omega) = w0 := by
      simp only [arr4, arr3, arr2, arr1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega), Array.getElem_set_self]
    have hg1 : arr4[i + 1]'(by omega) = u0 := by
      simp only [arr4, arr3, arr2, arr1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega), Array.getElem_set_self]
    have hg2 : arr4[i + 2]'(by omega) = u1 := by
      simp only [arr4, arr3, arr2, arr1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega), Array.getElem_set_self]
    have hg3 : arr4[i + 3]'(by omega) = u2 := by simp only [arr4, arr3, arr2, arr1, Array.getElem_set_self]
    rw [hg0, hg1, hg2, hg3]
    exact adx_twoPass4_combine _ _ m0 m1 c0 c1 w0 u0 u1 u2 c0' c1' w1 w2 w3 w4 hp1 hp2
  refine ⟨st2, arr4, c0', c1', hseq, hrip2, by simp [arr4, arr3, arr2, arr1], ?_, hnat4, hmD4, hwD4, hmA4,
    hrdi2, hrsi2, hrbp2.trans hrbp1, hrbx2, hr8_2, hr9_2, hrcx2, hr14_2.trans hr14_1, hrsp2.trans hrsp1, hzf2, ?_⟩
  · intro k hk
    by_cases hkl : k < dst.size
    · rw [limbAt_of_lt (by simp [arr4, arr3, arr2, arr1]; exact hkl), limbAt_of_lt hkl]
      simp only [arr4, arr3, arr2, arr1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by omega) hkl (by omega)]
    · rw [limbAt_of_le (by simp [arr4, arr3, arr2, arr1]; omega), limbAt_of_le (by omega)]
  · intro addr v hdisjO hal hno hread
    rw [hmem2, hmem1]
    exact read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO (by omega)
      (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO (by omega)
        (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO (by omega)
          (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO (by omega) hread)))

/-- Straight-line effect of one 1-limb two-pass `am2_tail1Body` iteration. -/
private theorem exec_am2_tail1Body
    (dstPtr aPtr m0 m1 c0 c1 : Word) (dst a : Array UInt64) (i cnt : Nat)
    {PrD : Nat → Prop} (hPrD : ∀ k < a.size, PrD k)
    (hsz : dst.size = a.size + 2) (hi : i < a.size) (hcnt : 1 ≤ cnt)
    (hdisj : DisjointRanges dstPtr (a.size + 2) aPtr a.size)
    (st : ByteEval.State)
    (hmD : MemArrayP st.core.memory dstPtr dst PrD) (hwD : MemWritable st.core.memory dstPtr (a.size + 2))
    (hmA : MemArray st.core.memory aPtr a)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrbp : st.core.readReg .rbp = m0)
    (hrbx : st.core.readReg .rbx = m1)
    (hr8  : st.core.readReg .r8  = c0)
    (hr9  : st.core.readReg .r9  = c1)
    (hr14 : st.core.readReg .r14 = UInt64.ofNat cnt) :
    ∃ (st' : ByteEval.State) (dst' : Array UInt64) (c0' c1' : Word),
      execScalarSeq am2_tail1Body st = .ok st' ∧
      st'.rip = st.rip + UInt64.ofNat (rowsBytes am2_tail1Body).length ∧
      dst'.size = dst.size ∧
      (∀ k, k ≠ i → limbAt dst' k = limbAt dst k) ∧
      natOfWindow dst' i 1 + 2 ^ 64 * (c0'.toNat + 2 ^ 64 * c1'.toNat) =
        natOfWindow dst i 1 + natOfWindow a i 1 * (m0.toNat + 2 ^ 64 * m1.toNat) +
          (c0.toNat + 2 ^ 64 * c1.toNat) ∧
      MemArrayP st'.core.memory dstPtr dst' PrD ∧
      MemWritable st'.core.memory dstPtr (a.size + 2) ∧
      MemArray st'.core.memory aPtr a ∧
      st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rbp = m0 ∧
      st'.core.readReg .rbx = m1 ∧
      st'.core.readReg .r8  = c0' ∧
      st'.core.readReg .r9  = c1' ∧
      st'.core.readReg .r14 = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ addr v, (dstPtr.toNat + 8 * (a.size + 2) ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hnoD := hmD.noWrap; rw [hsz] at hnoD
  have hnoA := hmA.noWrap
  let a0 := a[i]'hi; let d0 := dst[i]'(by omega)
  let p0lo := mulWideLo a0 m0; let p0hi := mulWideHi a0 m0
  let pt0 := p0lo + d0 + (if false then 1 else 0)
  let pcf0 := decide (2 ^ 64 ≤ p0lo.toNat + d0.toNat + (if false then 1 else 0))
  let w0 := pt0 + c0 + (if false then 1 else 0)
  let pof0 := decide (2 ^ 64 ≤ pt0.toNat + c0.toNat + (if false then 1 else 0))
  let ptd := p0hi + 0 + (if pcf0 then 1 else 0)
  let pcf1 := decide (2 ^ 64 ≤ p0hi.toNat + (0 : UInt64).toNat + (if pcf0 then 1 else 0))
  let w1 := ptd + 0 + (if pof0 then 1 else 0)
  let pof1 := decide (2 ^ 64 ≤ ptd.toNat + (0 : UInt64).toNat + (if pof0 then 1 else 0))
  let q0lo := mulWideLo a0 m1; let q0hi := mulWideHi a0 m1
  let qt0 := w1 + q0lo + (if false then 1 else 0)
  let qcf0 := decide (2 ^ 64 ≤ w1.toNat + q0lo.toNat + (if false then 1 else 0))
  let c0' := qt0 + c1 + (if false then 1 else 0)
  let qof0 := decide (2 ^ 64 ≤ qt0.toNat + c1.toNat + (if false then 1 else 0))
  let qtd := q0hi + 0 + (if qcf0 then 1 else 0)
  let qcf1 := decide (2 ^ 64 ≤ q0hi.toNat + (0 : UInt64).toNat + (if qcf0 then 1 else 0))
  let c1' := qtd + 0 + (if qof0 then 1 else 0)
  let qof1 := decide (2 ^ 64 ≤ qtd.toNat + (0 : UInt64).toNat + (if qof0 then 1 else 0))
  let mem1 := st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * i)) w0
  let arr1 := dst.set i w0 (by omega)
  have hmA1 : MemArray mem1 aPtr a := memArray_write64_disjoint hmA hnoD hmD.aligned hdisj (by omega) w0
  let k0 := (st.core.setReg .rdx m0).setReg .r15 0
  let k1 := { ((((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).setReg .rax w0) with memory := mem1 }
  let k2 := (((k1.setReg .r10 ptd).setReg .r10 w1).setReg .rdx m1).setReg .r15 0
  let k3 := ((((((((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0')
              |>.setReg .r8 c0').setReg .r11 qtd).setReg .r11 c1').setReg .r9 c1')
              |>.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .r14 (UInt64.ofNat cnt - 1)
  have hseq : ∃ rip', execScalarSeq am2_tail1Body st =
      .ok { core := k3
            rip := rip'
            flags := {
              carry := some qcf1
              zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold am2_tail1Body
    step_seq exec_movRR .rdx .rbp _ _; rw [hrbp]
    step_seq exec_xor32Self .r15 _ _
    step_seq exec_mulxRM .rax .r10 _ a0 _ _ (by
      rw [mBase_eval, show k0.readReg .rsi = st.core.readReg .rsi by simp [k0, readReg_setReg],
          hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hmA hi)
    rw [show k0.readReg .rdx = m0 by simp [k0, readReg_setReg]]
    step_seq exec_adcxRM .rax _ d0 false _ _ rfl (by
      rw [mBase_eval, show ((k0.setReg .rax p0lo).setReg .r10 p0hi).readReg .rdi = st.core.readReg .rdi by
            simp [k0, readReg_setReg], hrdi,
          show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayP hmD (by omega) (hPrD i (by omega)))
    rw [show ((k0.setReg .rax p0lo).setReg .r10 p0hi).readReg .rax = p0lo by simp [readReg_setReg]]
    step_seq exec_adoxRR .rax .r8 false _ _ rfl
    rw [show (((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).readReg .rax = pt0 by simp [readReg_setReg],
        show (((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).readReg .r8 = c0 by simp [k0, readReg_setReg, hr8]]
    step_seq exec_store64 _ .rax mem1 _ _ (by
      rw [mBase_eval, show ((((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).setReg .rax w0).readReg .rdi = st.core.readReg .rdi by
            simp [k0, readReg_setReg], hrdi,
          show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show ((((k0.setReg .rax p0lo).setReg .r10 p0hi).setReg .rax pt0).setReg .rax w0).readReg .rax = w0 by simp [readReg_setReg]]
      exact write64?_of_writable hnoD hwD (by omega))
    step_seq exec_adcxRR .r10 .r15 pcf0 _ _ rfl
    rw [show k1.readReg .r10 = p0hi by simp [k1, readReg_withMem, readReg_setReg],
        show k1.readReg .r15 = 0 by simp [k1, k0, readReg_withMem, readReg_setReg]]
    step_seq exec_adoxRR .r10 .r15 pof0 _ _ rfl
    rw [show (k1.setReg .r10 ptd).readReg .r10 = ptd by simp [readReg_setReg],
        show (k1.setReg .r10 ptd).readReg .r15 = 0 by simp [k1, k0, readReg_withMem, readReg_setReg]]
    step_seq exec_movRR .rdx .rbx _ _
    rw [show ((k1.setReg .r10 ptd).setReg .r10 w1).readReg .rbx = m1 by simp [k1, k0, readReg_withMem, readReg_setReg, hrbx]]
    step_seq exec_xor32Self .r15 _ _
    step_seq exec_mulxRM .rax .r11 _ a0 _ _ (by
      rw [mBase_eval, show k2.readReg .rsi = st.core.readReg .rsi by simp [k2, k1, k0, readReg_withMem, readReg_setReg],
          hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero (aPtr + UInt64.ofNat (8 * i))]
      exact read64?_of_memArray hmA1 hi)
    rw [show k2.readReg .rdx = m1 by simp [k2, readReg_setReg]]
    step_seq exec_adcxRR .r10 .rax false _ _ rfl
    rw [show ((k2.setReg .rax q0lo).setReg .r11 q0hi).readReg .r10 = w1 by simp [k2, readReg_setReg],
        show ((k2.setReg .rax q0lo).setReg .r11 q0hi).readReg .rax = q0lo by simp [readReg_setReg]]
    step_seq exec_adoxRR .r10 .r9 false _ _ rfl
    rw [show (((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).readReg .r10 = qt0 by simp [readReg_setReg],
        show (((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).readReg .r9 = c1 by simp [k2, k1, k0, readReg_withMem, readReg_setReg, hr9]]
    step_seq exec_movRR .r8 .r10 _ _
    rw [show ((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').readReg .r10 = c0' by simp [readReg_setReg]]
    step_seq exec_adcxRR .r11 .r15 qcf0 _ _ rfl
    rw [show (((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').readReg .r11 = q0hi by simp [readReg_setReg],
        show (((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').readReg .r15 = 0 by simp [k2, readReg_setReg]]
    step_seq exec_adoxRR .r11 .r15 qof0 _ _ rfl
    rw [show ((((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').setReg .r11 qtd).readReg .r11 = qtd by simp [readReg_setReg],
        show ((((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').setReg .r11 qtd).readReg .r15 = 0 by simp [k2, readReg_setReg]]
    step_seq exec_movRR .r9 .r11 _ _
    rw [show (((((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').setReg .r11 qtd).setReg .r11 c1').readReg .r11 = c1' by simp [readReg_setReg]]
    step_seq exec_lea64 .rsi _ _ _
    rw [show (Asm.mBase .rsi 8).eval ((((((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').setReg .r11 qtd).setReg .r11 c1').setReg .r9 c1') = aPtr + UInt64.ofNat (8 * (i + 1)) by
      rw [mBase_eval, show ((((((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').setReg .r11 qtd).setReg .r11 c1').setReg .r9 c1').readReg .rsi = st.core.readReg .rsi by
            simp [k2, k1, k0, readReg_withMem, readReg_setReg], hrsi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb aPtr i 1 (by omega)]]
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 8).eval (((((((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').setReg .r11 qtd).setReg .r11 c1').setReg .r9 c1').setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))) = dstPtr + UInt64.ofNat (8 * (i + 1)) by
      rw [mBase_eval, show (((((((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').setReg .r11 qtd).setReg .r11 c1').setReg .r9 c1').setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).readReg .rdi = st.core.readReg .rdi by
            simp [k2, k1, k0, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega)]]
    step_seq exec_dec64 .r14 _ _
    rw [show ((((((((((k2.setReg .rax q0lo).setReg .r11 q0hi).setReg .r10 qt0).setReg .r10 c0').setReg .r8 c0').setReg .r11 qtd).setReg .r11 c1').setReg .r9 c1').setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 1)))).readReg .r14 = UInt64.ofNat cnt by
      simp [k2, k1, k0, readReg_withMem, readReg_setReg, hr14]]
    exact execScalarSeq_nil _
  obtain ⟨rip', hseq⟩ := hseq
  have hrip' : rip' = st.rip + UInt64.ofNat (rowsBytes am2_tail1Body).length :=
    execScalarSeq_rip am2_tail1Body (fun p hp => List.all_eq_true.mp am2_tail1_lin p hp) st _ hseq
  subst hrip'
  have hp1 : w0.toNat + 2 ^ 64 * w1.toNat = d0.toNat + a0.toNat * m0.toNat + c0.toNat := by
    have s0 := dual_adcx_adox_ff p0lo d0 c0
    have sd := dual_drain p0hi pcf0 pof0
    dsimp only at s0 sd
    exact adx_combine1 a0 d0 m0 c0 w0 w1 pcf0 pcf1 pof0 pof1 s0 sd
  have hp2 : c0'.toNat + 2 ^ 64 * c1'.toNat = w1.toNat + a0.toNat * m1.toNat + c1.toNat := by
    have s0 := dual_adcx_adox_ff w1 q0lo c1
    have sd := dual_drain q0hi qcf0 qof0
    dsimp only at s0 sd
    exact adx_combine1 a0 w1 m1 c1 c0' c1' qcf0 qcf1 qof0 qof1 (by rw [s0]; ac_rfl) sd
  have hnat1 : natOfWindow arr1 i 1 + 2 ^ 64 * (c0'.toNat + 2 ^ 64 * c1'.toNat) =
      natOfWindow dst i 1 + natOfWindow a i 1 * (m0.toNat + 2 ^ 64 * m1.toNat) +
        (c0.toNat + 2 ^ 64 * c1.toNat) := by
    rw [natOfWindow_one arr1 i (by simp [arr1]; omega), natOfWindow_one dst i (by omega),
        natOfWindow_one a i hi]
    simp only [arr1, Array.getElem_set_self]
    exact adx_twoPass1_combine d0 a0 m0 m1 c0 c1 w0 w1 c0' c1' hp1 hp2
  have hcntSub := u64_ofNat_sub1 hcnt
  refine ⟨_, arr1, c0', c1', hseq, rfl, by simp [arr1], ?_, hnat1,
    memArrayP_write64 hmD (by omega) w0, memWritable_write64 hwD _ _, hmA1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkl : k < dst.size
    · rw [limbAt_of_lt (by simp [arr1]; exact hkl), limbAt_of_lt hkl]
      exact Array.getElem_set_ne (by omega) hkl (Ne.symm hk)
    · rw [limbAt_of_le (by simp [arr1]; omega), limbAt_of_le (by omega)]
  · simp [k3, readReg_setReg]
  · simp [k3, readReg_setReg]
  · simp [k3, k2, k1, k0, readReg_withMem, readReg_setReg, hrbp]
  · simp [k3, k2, k1, k0, readReg_withMem, readReg_setReg, hrbx]
  · simp [k3, readReg_setReg]
  · simp [k3, readReg_setReg]
  · simp [k3, readReg_setReg, hcntSub]
  · simp [k3, k2, k1, k0, readReg_withMem, readReg_setReg]
  · rw [aluFlags_sub_w64_zero, hcntSub]
  · intro addr v hdisjO hal hno hread
    exact read64?_write64_disjoint hnoD hmD.aligned hal hno hdisjO (by omega) hread

private theorem run_am2_loop4 (textBase dstPtr aPtr m0 m1 : Word) (a : Array UInt64)
    {PrD : Nat → Prop} (hPrD : ∀ k < a.size, PrD k)
    (hdisj : DisjointRanges dstPtr (a.size + 2) aPtr a.size) :
    ∀ (k : Nat) (i : Nat) (dst : Array UInt64) (c0 c1 : Word) (st : ByteEval.State),
      1 ≤ k → i + 4 * k ≤ a.size → dst.size = a.size + 2 →
      st.rip = textBase + UInt64.ofNat am2_offLoop4 →
      MemArrayP st.core.memory dstPtr dst PrD → MemWritable st.core.memory dstPtr (a.size + 2) →
      MemArray st.core.memory aPtr a →
      st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rbp = m0 →
      st.core.readReg .rbx = m1 →
      st.core.readReg .r8  = c0 →
      st.core.readReg .r9  = c1 →
      st.core.readReg .rcx = UInt64.ofNat k →
      ∃ (fuel : Nat) (st' : ByteEval.State) (dst' : Array UInt64) (c0' c1' : Word),
        ByteEval.run ixmp_addmul2_adx_bytes textBase fuel st = .ok st' ∧
        st'.rip = textBase + UInt64.ofNat am2_offTailC ∧
        dst'.size = a.size + 2 ∧
        (∀ idx, idx < i ∨ i + 4 * k ≤ idx → limbAt dst' idx = limbAt dst idx) ∧
        natOfWindow dst' i (4 * k) + (2 ^ 64) ^ (4 * k) * (c0'.toNat + 2 ^ 64 * c1'.toNat) =
          natOfWindow dst i (4 * k) + natOfWindow a i (4 * k) * (m0.toNat + 2 ^ 64 * m1.toNat) +
            (c0.toNat + 2 ^ 64 * c1.toNat) ∧
        MemArrayP st'.core.memory dstPtr dst' PrD ∧
        MemWritable st'.core.memory dstPtr (a.size + 2) ∧
        MemArray st'.core.memory aPtr a ∧
        st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .rbp = m0 ∧
        st'.core.readReg .rbx = m1 ∧
        st'.core.readReg .r8  = c0' ∧
        st'.core.readReg .r9  = c1' ∧
        st'.core.readReg .r14 = st.core.readReg .r14 ∧
        st'.core.readReg .rsp = st.core.readReg .rsp ∧
        (∀ addr v, (dstPtr.toNat + 8 * (a.size + 2) ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
          addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
          st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hbnds := am2_off_bounds
  have hbytesSplit : ixmp_addmul2_adx_bytes =
      ⟨(rowsBytes (am2_entry ++ [am2_jzSkip4]) ++ Encode.encodeRowsList am2_loop4Body ++
        rowsBytes ([am2_jnz4] ++ am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1] ++
          am2_done ++ [am2_retRow])).toArray⟩ := by
    unfold ixmp_addmul2_adx_bytes ixmp_addmul2_adx_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  have hpreLen : (rowsBytes (am2_entry ++ [am2_jzSkip4])).length = am2_offLoop4 := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, am2_len_jz4]; rfl
  have hbytesJnz : ixmp_addmul2_adx_bytes =
      ⟨(rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body) ++
        Encode.encodeList am2_jnz4.1 am2_jnz4.2 ++
        rowsBytes (am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1] ++
          am2_done ++ [am2_retRow])).toArray⟩ := by
    simp only [ixmp_addmul2_adx_bytes, ixmp_addmul2_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJnz : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body)).length = am2_offJnz4 := by
    rw [rowsBytes_append, List.length_append, hpreLen]; rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ _ h; omega
  | succ k' ih =>
      intro i dst c0 c1 st _ hik hszD hrip hmD hwD hmA hrdi hrsi hrbp hrbx hr8 hr9 hrcx
      obtain ⟨st1, dst1, c0_1, c1_1, hseq, hrip1, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1,
              hrdi1, hrsi1, hrbp1, hrbx1, hr81, hr91, hrcx1, hr141, hrsp1, hzf1, hoth1⟩ :=
        exec_am2_loop4Body dstPtr aPtr m0 m1 c0 c1 dst a i (k' + 1) hPrD hszD (by omega) (by omega) hdisj
          st hmD hwD hmA hrdi hrsi hrbp hrbx hr8 hr9 hrcx
      have hrunBody : ByteEval.run ixmp_addmul2_adx_bytes textBase am2_loop4Body.length st = .ok st1 := by
        rw [hbytesSplit]
        have hv : ∀ p ∈ am2_loop4Body, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
          fun p hp => rowsValid_mem am2_rows_valid p (by simp only [ixmp_addmul2_adx_rows, List.mem_append, List.mem_singleton, hp, true_or, or_true])
        have hl : ∀ p ∈ am2_loop4Body, ∀ s s',
            ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
            s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
          fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp am2_loop4_lin p hp) hx
        have hbd : (rowsBytes (am2_entry ++ [am2_jzSkip4])).length +
            (Encode.encodeRowsList am2_loop4Body).length < 2 ^ 64 := by
          rw [hpreLen, encodeRowsList_eq_rowsBytes]
          have := am2_len_loop4_lt; omega
        rw [byteRun_seq _ _ am2_loop4Body hv hl textBase st (by rw [hpreLen]; exact hrip) hbd]
        exact hseq
      have hrip1' : st1.rip = textBase + UInt64.ofNat am2_offJnz4 := by
        rw [hrip1, hrip, rip_add_step _ _ _ (by have := am2_len_loop4_lt; omega)]
        congr 1
      have hvJnz : am2_jnz4.1 ∈ Op.rows ∧ am2_jnz4.1.argsOk am2_jnz4.2 = true :=
        rowsValid_mem am2_rows_valid am2_jnz4 (by simp only [ixmp_addmul2_adx_rows, List.mem_append, List.mem_singleton, true_or, or_true])
      have hstepJnz : ByteEval.step ixmp_addmul2_adx_bytes textBase st1 =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat am2_offLoop4
            else textBase + UInt64.ofNat am2_offTailC } := by
        rw [hbytesJnz, byteStep_at _ _ hvJnz.1 hvJnz.2 textBase st1
            (by rw [hpreJnz]; exact hrip1') (by rw [hpreJnz]; omega)]
        rw [am2_len_jnz4]; dsimp only [am2_jnz4]
        rw [exec_jcc_ne _ _ 6 st1 (by simpa using hzf1)]
        have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat am2_offTailC := by
          rw [hrip1', rip_add_step _ _ _ (by omega)]; rfl
        have htake : st1.rip + UInt64.ofNat 6 + rel32Disp am2_offTailC am2_offLoop4 =
            textBase + UInt64.ofNat am2_offLoop4 := by
          rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.1 hbnds.1]
        rw [htake, hfall]
      have hrun1 : ByteEval.run ixmp_addmul2_adx_bytes textBase (am2_loop4Body.length + 1) st =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat am2_offLoop4
            else textBase + UInt64.ofNat am2_offTailC } := by
        rw [byteRun_add, hrunBody]; simp [bind, Except.bind, ByteEval.run, hstepJnz]
      cases k' with
      | zero =>
          have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
          rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          refine ⟨am2_loop4Body.length + 1, _, dst1, c0_1, c1_1, hrun1, rfl, by omega,
            fun idx hidx => hfr1 idx (by omega), by simpa using hnat1,
            hmD1, hwD1, hmA1, hrdi1, hrsi1, hrbp1, hrbx1, hr81, hr91, hr141, hrsp1, hoth1⟩
      | succ k'' =>
          have hne0 := u64_ofNat_ne_zero (show 0 < k'' + 1 by omega) (by have := hmA.noWrap; omega)
          have hcond : (!(UInt64.ofNat (k'' + 1) == 0)) = true := by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne0
          rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
          let st2 : ByteEval.State := { st1 with rip := textBase + UInt64.ofNat am2_offLoop4 }
          obtain ⟨fuel2, stF, dstF, c0F, c1F, hrun2, hripF, hszF, hfr2, hnat2, hmDF, hwDF, hmAF,
                  hrdiF, hrsiF, hrbpF, hrbxF, hr8F, hr9F, hr14F, hrspF, hothF⟩ :=
            ih (i + 4) dst1 c0_1 c1_1 st2 (by omega) (by omega) (by omega) rfl hmD1 hwD1 hmA1
              hrdi1 hrsi1 hrbp1 hrbx1 hr81 hr91 (by simpa using hrcx1)
          have hrunAll : ByteEval.run ixmp_addmul2_adx_bytes textBase (am2_loop4Body.length + 1 + fuel2) st = .ok stF := by
            rw [byteRun_add, hrun1]; exact hrun2
          refine ⟨am2_loop4Body.length + 1 + fuel2, stF, dstF, c0F, c1F, hrunAll, hripF, hszF,
            ?_, ?_, hmDF, hwDF, hmAF,
            by rw [hrdiF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            by rw [hrsiF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            hrbpF, hrbxF, hr8F, hr9F, hr14F.trans hr141, hrspF.trans hrsp1,
            fun addr v hd hal hno hr => hothF addr v hd hal hno (hoth1 addr v hd hal hno hr)⟩
          · intro idx hidx; rw [hfr2 idx (by omega), hfr1 idx (by omega)]
          · have hsplit : 4 * (k'' + 1 + 1) = 4 + 4 * (k'' + 1) := by omega
            rw [hsplit, natOfWindow_split dstF i 4 (4 * (k'' + 1)),
                natOfWindow_split dst i 4 (4 * (k'' + 1)),
                natOfWindow_split a i 4 (4 * (k'' + 1)), Nat.pow_add, Nat.add_mul]
            have hlow : natOfWindow dstF i 4 = natOfWindow dst1 i 4 :=
              natOfWindow_congr dstF dst1 i 4 (fun k hk1 hk2 => hfr2 k (Or.inl (by omega)))
            have hhi : natOfWindow dst1 (i + 4) (4 * (k'' + 1)) = natOfWindow dst (i + 4) (4 * (k'' + 1)) :=
              natOfWindow_congr dst1 dst (i + 4) (4 * (k'' + 1)) (fun k hk1 _ => hfr1 k (Or.inr (by omega)))
            rw [hlow]; rw [hhi] at hnat2
            have hmul := congrArg ((2 ^ 64) ^ 4 * ·) hnat2
            simp only [Nat.mul_add] at hmul
            have hc1 : (2 ^ 64) ^ 4 * ((2 ^ 64) ^ (4 * (k'' + 1)) * (c0F.toNat + 2 ^ 64 * c1F.toNat)) =
                ((2 ^ 64) ^ 4 * (2 ^ 64) ^ (4 * (k'' + 1))) * (c0F.toNat + 2 ^ 64 * c1F.toNat) := (Nat.mul_assoc ..).symm
            have hc3 : (2 ^ 64) ^ 4 * (natOfWindow a (i + 4) (4 * (k'' + 1)) * (m0.toNat + 2 ^ 64 * m1.toNat)) =
                (2 ^ 64) ^ 4 * natOfWindow a (i + 4) (4 * (k'' + 1)) * (m0.toNat + 2 ^ 64 * m1.toNat) := (Nat.mul_assoc ..).symm
            omega

private theorem run_am2_tail1 (textBase dstPtr aPtr m0 m1 : Word) (a : Array UInt64)
    {PrD : Nat → Prop} (hPrD : ∀ k < a.size, PrD k)
    (hdisj : DisjointRanges dstPtr (a.size + 2) aPtr a.size) :
    ∀ (k : Nat) (i : Nat) (dst : Array UInt64) (c0 c1 : Word) (st : ByteEval.State),
      1 ≤ k → i + k ≤ a.size → dst.size = a.size + 2 →
      st.rip = textBase + UInt64.ofNat am2_offTail1 →
      MemArrayP st.core.memory dstPtr dst PrD → MemWritable st.core.memory dstPtr (a.size + 2) →
      MemArray st.core.memory aPtr a →
      st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rbp = m0 →
      st.core.readReg .rbx = m1 →
      st.core.readReg .r8  = c0 →
      st.core.readReg .r9  = c1 →
      st.core.readReg .r14 = UInt64.ofNat k →
      ∃ (fuel : Nat) (st' : ByteEval.State) (dst' : Array UInt64) (c0' c1' : Word),
        ByteEval.run ixmp_addmul2_adx_bytes textBase fuel st = .ok st' ∧
        st'.rip = textBase + UInt64.ofNat am2_offDone ∧
        dst'.size = a.size + 2 ∧
        (∀ idx, idx < i ∨ i + k ≤ idx → limbAt dst' idx = limbAt dst idx) ∧
        natOfWindow dst' i k + (2 ^ 64) ^ k * (c0'.toNat + 2 ^ 64 * c1'.toNat) =
          natOfWindow dst i k + natOfWindow a i k * (m0.toNat + 2 ^ 64 * m1.toNat) +
            (c0.toNat + 2 ^ 64 * c1.toNat) ∧
        MemArrayP st'.core.memory dstPtr dst' PrD ∧
        MemWritable st'.core.memory dstPtr (a.size + 2) ∧
        MemArray st'.core.memory aPtr a ∧
        st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + k)) ∧
        st'.core.readReg .r8  = c0' ∧
        st'.core.readReg .r9  = c1' ∧
        st'.core.readReg .rsp = st.core.readReg .rsp ∧
        (∀ addr v, (dstPtr.toNat + 8 * (a.size + 2) ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
          addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
          st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hbnds := am2_off_bounds
  have hpreTail1 : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
      am2_tailCheck ++ [am2_jzSkip1])).length = am2_offTail1 := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      am2_len_jz4, am2_len_jnz4, am2_len_jz1]
    unfold am2_offTail1 am2_offTailC am2_offJnz4 am2_offLoop4; omega
  have hbytesSplit : ixmp_addmul2_adx_bytes =
      ⟨(rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
          am2_tailCheck ++ [am2_jzSkip1]) ++ Encode.encodeRowsList am2_tail1Body ++
        rowsBytes ([am2_jnz1] ++ am2_done ++ [am2_retRow])).toArray⟩ := by
    unfold ixmp_addmul2_adx_bytes ixmp_addmul2_adx_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  have hbytesJnz : ixmp_addmul2_adx_bytes =
      ⟨(rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
          am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body) ++
        Encode.encodeList am2_jnz1.1 am2_jnz1.2 ++
        rowsBytes (am2_done ++ [am2_retRow])).toArray⟩ := by
    simp only [ixmp_addmul2_adx_bytes, ixmp_addmul2_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJnz : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
      am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body)).length = am2_offJnz1 := by
    rw [rowsBytes_append, List.length_append, hpreTail1]; rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ _ h; omega
  | succ k' ih =>
      intro i dst c0 c1 st _ hik hszD hrip hmD hwD hmA hrdi hrsi hrbp hrbx hr8 hr9 hr14
      obtain ⟨st1, dst1, c0_1, c1_1, hseq, hrip1, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1,
              hrdi1, hrsi1, hrbp1, hrbx1, hr81, hr91, hr141, hrsp1, hzf1, hoth1⟩ :=
        exec_am2_tail1Body dstPtr aPtr m0 m1 c0 c1 dst a i (k' + 1) hPrD hszD (by omega) (by omega) hdisj
          st hmD hwD hmA hrdi hrsi hrbp hrbx hr8 hr9 hr14
      have hrunBody : ByteEval.run ixmp_addmul2_adx_bytes textBase am2_tail1Body.length st = .ok st1 := by
        rw [hbytesSplit]
        have hv : ∀ p ∈ am2_tail1Body, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
          fun p hp => rowsValid_mem am2_rows_valid p (by simp only [ixmp_addmul2_adx_rows, List.mem_append, List.mem_singleton, hp, true_or, or_true])
        have hl : ∀ p ∈ am2_tail1Body, ∀ s s',
            ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
            s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
          fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp am2_tail1_lin p hp) hx
        have hbd : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
            am2_tailCheck ++ [am2_jzSkip1])).length + (Encode.encodeRowsList am2_tail1Body).length < 2 ^ 64 := by
          rw [hpreTail1, encodeRowsList_eq_rowsBytes]
          have := am2_len_tail1_lt; omega
        rw [byteRun_seq _ _ am2_tail1Body hv hl textBase st (by rw [hpreTail1]; exact hrip) hbd]
        exact hseq
      have hrip1' : st1.rip = textBase + UInt64.ofNat am2_offJnz1 := by
        rw [hrip1, hrip, rip_add_step _ _ _ (by have := am2_len_tail1_lt; omega)]
        congr 1
      have hvJnz : am2_jnz1.1 ∈ Op.rows ∧ am2_jnz1.1.argsOk am2_jnz1.2 = true :=
        rowsValid_mem am2_rows_valid am2_jnz1 (by simp only [ixmp_addmul2_adx_rows, List.mem_append, List.mem_singleton, true_or, or_true])
      have hstepJnz : ByteEval.step ixmp_addmul2_adx_bytes textBase st1 =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat am2_offTail1
            else textBase + UInt64.ofNat am2_offDone } := by
        rw [hbytesJnz, byteStep_at _ _ hvJnz.1 hvJnz.2 textBase st1
            (by rw [hpreJnz]; exact hrip1') (by rw [hpreJnz]; omega)]
        rw [am2_len_jnz1]; dsimp only [am2_jnz1]
        rw [exec_jcc_ne _ _ 6 st1 (by simpa using hzf1)]
        have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat am2_offDone := by
          rw [hrip1', rip_add_step _ _ _ (by omega)]; rfl
        have htake : st1.rip + UInt64.ofNat 6 + rel32Disp am2_offDone am2_offTail1 =
            textBase + UInt64.ofNat am2_offTail1 := by
          rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.2.2.2.1 hbnds.2.2.2.1]
        rw [htake, hfall]
      have hrun1 : ByteEval.run ixmp_addmul2_adx_bytes textBase (am2_tail1Body.length + 1) st =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat am2_offTail1
            else textBase + UInt64.ofNat am2_offDone } := by
        rw [byteRun_add, hrunBody]; simp [bind, Except.bind, ByteEval.run, hstepJnz]
      cases k' with
      | zero =>
          have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
          rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          refine ⟨am2_tail1Body.length + 1, _, dst1, c0_1, c1_1, hrun1, rfl, by omega,
            fun idx hidx => hfr1 idx (by omega), by simpa using hnat1,
            hmD1, hwD1, hmA1, hrdi1, hr81, hr91, hrsp1, hoth1⟩
      | succ k'' =>
          have hne0 := u64_ofNat_ne_zero (show 0 < k'' + 1 by omega) (by have := hmA.noWrap; omega)
          have hcond : (!(UInt64.ofNat (k'' + 1) == 0)) = true := by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne0
          rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
          let st2 : ByteEval.State := { st1 with rip := textBase + UInt64.ofNat am2_offTail1 }
          obtain ⟨fuel2, stF, dstF, c0F, c1F, hrun2, hripF, hszF, hfr2, hnat2, hmDF, hwDF, hmAF,
                  hrdiF, hr8F, hr9F, hrspF, hothF⟩ :=
            ih (i + 1) dst1 c0_1 c1_1 st2 (by omega) (by omega) (by omega) rfl hmD1 hwD1 hmA1
              hrdi1 hrsi1 hrbp1 hrbx1 hr81 hr91 (by simpa using hr141)
          have hrunAll : ByteEval.run ixmp_addmul2_adx_bytes textBase (am2_tail1Body.length + 1 + fuel2) st = .ok stF := by
            rw [byteRun_add, hrun1]; exact hrun2
          refine ⟨am2_tail1Body.length + 1 + fuel2, stF, dstF, c0F, c1F, hrunAll, hripF, hszF,
            ?_, ?_, hmDF, hwDF, hmAF,
            by rw [hrdiF, show i + 1 + (k'' + 1) = i + (k'' + 1 + 1) by omega],
            hr8F, hr9F, hrspF.trans hrsp1,
            fun addr v hd hal hno hr => hothF addr v hd hal hno (hoth1 addr v hd hal hno hr)⟩
          · intro idx hidx; rw [hfr2 idx (by omega), hfr1 idx (by omega)]
          · have hsplit : k'' + 1 + 1 = 1 + (k'' + 1) := by omega
            rw [hsplit, natOfWindow_split dstF i 1 (k'' + 1),
                natOfWindow_split dst i 1 (k'' + 1),
                natOfWindow_split a i 1 (k'' + 1), Nat.pow_add, Nat.pow_one, Nat.add_mul]
            have hlow : natOfWindow dstF i 1 = natOfWindow dst1 i 1 :=
              natOfWindow_congr dstF dst1 i 1 (fun k hk1 hk2 => hfr2 k (Or.inl (by omega)))
            have hhi : natOfWindow dst1 (i + 1) (k'' + 1) = natOfWindow dst (i + 1) (k'' + 1) :=
              natOfWindow_congr dst1 dst (i + 1) (k'' + 1) (fun k hk1 _ => hfr1 k (by omega))
            rw [hlow]; rw [hhi] at hnat2
            have hmul := congrArg (2 ^ 64 * ·) hnat2
            simp only [Nat.mul_add] at hmul
            have hc1 : 2 ^ 64 * ((2 ^ 64) ^ (k'' + 1) * (c0F.toNat + 2 ^ 64 * c1F.toNat)) =
                (2 ^ 64 * (2 ^ 64) ^ (k'' + 1)) * (c0F.toNat + 2 ^ 64 * c1F.toNat) := (Nat.mul_assoc ..).symm
            have hc3 : 2 ^ 64 * (natOfWindow a (i + 1) (k'' + 1) * (m0.toNat + 2 ^ 64 * m1.toNat)) =
                2 ^ 64 * natOfWindow a (i + 1) (k'' + 1) * (m0.toNat + 2 ^ 64 * m1.toNat) := (Nat.mul_assoc ..).symm
            omega

private theorem sub_u64_exact (base : Word) (k : Nat) (hk : k ≤ base.toNat) :
    (base - UInt64.ofNat k).toNat = base.toNat - k := by
  have hklt : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk (UInt64.toNat_lt base)
  rw [UInt64.toNat_sub_of_le]
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hklt]
  · exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hklt]; exact hk)

/-- Body execution theorem for `ixmp_addmul2_adx` stopping at `am2_offRet` (no `ret` step, no `hret`). -/
theorem ixmp_addmul2_adx_body (textBase dstPtr aPtr m0 m1 : Word)
    (dst a stkInit : Array UInt64) (st0 : ByteEval.State)
    {PrD : Nat → Prop} (hPrD : ∀ k < a.size, PrD k)
    (hszD : dst.size = a.size + 2) (hszStk : stkInit.size = 6)
    (hdisj : DisjointRanges dstPtr (a.size + 2) aPtr a.size)
    (hrip0 : st0.rip = textBase)
    (hmD : MemArrayP st0.core.memory dstPtr dst PrD) (hwD : MemWritable st0.core.memory dstPtr (a.size + 2))
    (hmA : MemArray st0.core.memory aPtr a)
    (hrdi : st0.core.readReg .rdi = dstPtr) (hrsi : st0.core.readReg .rsi = aPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat a.size)
    (hrcx : st0.core.readReg .rcx = m0) (hr8 : st0.core.readReg .r8 = m1)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkD : DisjointRanges dstPtr (a.size + 2) (st0.core.readReg .rsp - 48) 7)
    (hdisjStkA : DisjointRanges (st0.core.readReg .rsp - 48) 6 aPtr a.size) :
    ∃ (fuel : Nat) (stR : ByteEval.State) (dst' : Array UInt64),
      ByteEval.run ixmp_addmul2_adx_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat am2_offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      dst'.size = a.size + 2 ∧
      natOfWindow dst' 0 (a.size + 2) =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat) ∧
      stR.core.readReg .rax = limbAt dst' (a.size + 1) ∧
      MemArrayP stR.core.memory dstPtr dst' PrD ∧
      MemArray stR.core.memory aPtr a ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hbnds := am2_off_bounds
  have hnLt : a.size < 2 ^ 64 := by have := hmA.noWrap; omega
  have hnoD := hmD.noWrap; rw [hszD] at hnoD
  let rsp0 := st0.core.readReg .rsp
  let stkBase := rsp0 - 48
  have hrspLo' : 48 ≤ rsp0.toNat := hrspLo
  have hrspAl' : rsp0.toNat % 8 = 0 := hrspAl
  have hrspNo' : rsp0.toNat + 8 ≤ 2 ^ 64 := hrspNo
  have hdisjStkD' : DisjointRanges dstPtr (a.size + 2) stkBase 7 := hdisjStkD
  have hstkToNat : stkBase.toNat = rsp0.toNat - 48 := by
    simpa only [stkBase, show (48 : UInt64) = UInt64.ofNat 48 from rfl] using sub_u64_exact rsp0 48 hrspLo'
  have hstkAl : stkBase.toNat % 8 = 0 := by omega
  have hstkNo6 : stkBase.toNat + 8 * 6 < 2 ^ 64 := by omega
  have hstkSlot : ∀ j : Nat, j ≤ 6 → stkBase + UInt64.ofNat (8 * j) = rsp0 - UInt64.ofNat (8 * (6 - j)) := by
    intro j hj
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
        hstkToNat, Nat.mod_eq_of_lt (show rsp0.toNat - 48 + 8 * j < 2 ^ 64 by omega),
        sub_u64_exact rsp0 (8 * (6 - j)) (by omega)]
    omega
  have hdisjStkD6 : DisjointRanges stkBase 6 dstPtr (a.size + 2) := by
    rcases hdisjStkD' with h | h
    · exact Or.inr h
    · exact Or.inl (by omega)
  have hstkDisjAddr : ∀ j : Nat, j ≤ 6 →
      (dstPtr.toNat + 8 * (a.size + 2) ≤ (stkBase + UInt64.ofNat (8 * j)).toNat ∨
       (stkBase + UInt64.ofNat (8 * j)).toNat + 8 ≤ dstPtr.toNat) ∧
      (stkBase + UInt64.ofNat (8 * j)).toNat % 8 = 0 ∧
      (stkBase + UInt64.ofNat (8 * j)).toNat + 8 ≤ 2 ^ 64 := by
    intro j hj
    have htn : (stkBase + UInt64.ofNat (8 * j)).toNat = stkBase.toNat + 8 * j := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (by omega)]
    rw [htn]
    refine ⟨?_, by omega, by omega⟩
    rcases hdisjStkD' with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hnDiv : UInt64.ofNat a.size >>> (2 : UInt8).toUInt64 = UInt64.ofNat (a.size / 4) := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      show ((2 : UInt8).toUInt64).toNat % 64 = 2 from rfl, Nat.mod_eq_of_lt hnLt,
      Nat.mod_eq_of_lt (show a.size / 4 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  have hnMod : UInt64.ofNat a.size &&& 3 = UInt64.ofNat (a.size % 4) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hnLt, Nat.mod_eq_of_lt (show a.size % 4 < 2 ^ 64 by omega)]
  -- 6-push memory chain
  let rbx0 := st0.core.readReg .rbx; let rbp0 := st0.core.readReg .rbp
  let r12_0 := st0.core.readReg .r12; let r13_0 := st0.core.readReg .r13
  let r14_0 := st0.core.readReg .r14; let r15_0 := st0.core.readReg .r15
  let ms1 := st0.core.memory.write64 (stkBase + UInt64.ofNat (8 * 5)) rbx0
  let ms2 := ms1.write64 (stkBase + UInt64.ofNat (8 * 4)) rbp0
  let ms3 := ms2.write64 (stkBase + UInt64.ofNat (8 * 3)) r12_0
  let ms4 := ms3.write64 (stkBase + UInt64.ofNat (8 * 2)) r13_0
  let ms5 := ms4.write64 (stkBase + UInt64.ofNat (8 * 1)) r14_0
  let ms6 := ms5.write64 (stkBase + UInt64.ofNat (8 * 0)) r15_0
  let stk1 := stkInit.set 5 rbx0 (by omega)
  let stk2 := stk1.set 4 rbp0 (by simp only [stk1, Array.size_set]; omega)
  let stk3 := stk2.set 3 r12_0 (by simp only [stk2, stk1, Array.size_set]; omega)
  let stk4 := stk3.set 2 r13_0 (by simp only [stk3, stk2, stk1, Array.size_set]; omega)
  let stk5 := stk4.set 1 r14_0 (by simp only [stk4, stk3, stk2, stk1, Array.size_set]; omega)
  let stk6 := stk5.set 0 r15_0 (by simp only [stk5, stk4, stk3, stk2, stk1, Array.size_set]; omega)
  have hmStk6 : MemArray ms6 stkBase stk6 :=
    memArray_write64 (memArray_write64 (memArray_write64 (memArray_write64 (memArray_write64
      (memArray_write64 hmStk (by omega) rbx0) (by simp only [Array.size_set]; omega) rbp0)
      (by simp only [Array.size_set]; omega) r12_0) (by simp only [Array.size_set]; omega) r13_0)
      (by simp only [Array.size_set]; omega) r14_0) (by simp only [Array.size_set]; omega) r15_0
  have hstkSz : stk1.size = 6 ∧ stk2.size = 6 ∧ stk3.size = 6 ∧ stk4.size = 6 ∧ stk5.size = 6 ∧ stk6.size = 6 := by
    simp [stk6, stk5, stk4, stk3, stk2, stk1, hszStk]
  have hms_read : ∀ j : Nat, (hj : j < 6) →
      ms6.read64? (stkBase + UInt64.ofNat (8 * j)) =
        .ok (#[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0][j]'(by simpa using hj)) := by
    intro j hj
    have hr := read64?_of_memArray hmStk6 (show j < stk6.size by omega)
    have hget : stk6[j]'(by omega) =
        #[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0][j]'(by simpa using hj) := by
      match j, hj with
      | 0, _ => simp only [stk6, Array.getElem_set_self]; rfl
      | 1, _ => simp only [stk6, stk5]; rw [Array.getElem_set_ne (by simp [stk4, stk3, stk2, stk1, hszStk]) (by simp [stk4, stk3, stk2, stk1, hszStk]) (by omega), Array.getElem_set_self]; rfl
      | 2, _ => simp only [stk6, stk5, stk4]; rw [Array.getElem_set_ne (by simp [stk3, stk2, stk1, hszStk]) (by simp [stk3, stk2, stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk3, stk2, stk1, hszStk]) (by simp [stk3, stk2, stk1, hszStk]) (by omega), Array.getElem_set_self]; rfl
      | 3, _ => simp only [stk6, stk5, stk4, stk3]; rw [Array.getElem_set_ne (by simp [stk2, stk1, hszStk]) (by simp [stk2, stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk2, stk1, hszStk]) (by simp [stk2, stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk2, stk1, hszStk]) (by simp [stk2, stk1, hszStk]) (by omega), Array.getElem_set_self]; rfl
      | 4, _ => simp only [stk6, stk5, stk4, stk3, stk2]; rw [Array.getElem_set_ne (by simp [stk1, hszStk]) (by simp [stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk1, hszStk]) (by simp [stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk1, hszStk]) (by simp [stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk1, hszStk]) (by simp [stk1, hszStk]) (by omega), Array.getElem_set_self]; rfl
      | 5, _ => simp only [stk6, stk5, stk4, stk3, stk2, stk1]; rw [Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_self]; rfl
    rw [← hget]; exact hr
  have hms_ret : ∀ r, st0.core.memory.read64? rsp0 = .ok r → ms6.read64? rsp0 = .ok r := by
    intro r hr
    have hdisjRet : stkBase.toNat + 8 * 6 ≤ rsp0.toNat ∨ rsp0.toNat + 8 ≤ stkBase.toNat := Or.inl (by omega)
    exact read64?_write64_disjoint hstkNo6 hstkAl hrspAl hrspNo hdisjRet (by omega)
      (read64?_write64_disjoint hstkNo6 hstkAl hrspAl hrspNo hdisjRet (by omega)
        (read64?_write64_disjoint hstkNo6 hstkAl hrspAl hrspNo hdisjRet (by omega)
          (read64?_write64_disjoint hstkNo6 hstkAl hrspAl hrspNo hdisjRet (by omega)
            (read64?_write64_disjoint hstkNo6 hstkAl hrspAl hrspNo hdisjRet (by omega)
              (read64?_write64_disjoint hstkNo6 hstkAl hrspAl hrspNo hdisjRet (by omega) hr)))))
  have hmD_ms6 : MemArrayP ms6 dstPtr dst PrD :=
    memArrayP_write64_disjoint (memArrayP_write64_disjoint (memArrayP_write64_disjoint
      (memArrayP_write64_disjoint (memArrayP_write64_disjoint (memArrayP_write64_disjoint hmD
        hstkNo6 hstkAl (by rw [hszD]; exact hdisjStkD6) (by omega) rbx0)
        hstkNo6 hstkAl (by rw [hszD]; exact hdisjStkD6) (by omega) rbp0)
        hstkNo6 hstkAl (by rw [hszD]; exact hdisjStkD6) (by omega) r12_0)
        hstkNo6 hstkAl (by rw [hszD]; exact hdisjStkD6) (by omega) r13_0)
        hstkNo6 hstkAl (by rw [hszD]; exact hdisjStkD6) (by omega) r14_0)
        hstkNo6 hstkAl (by rw [hszD]; exact hdisjStkD6) (by omega) r15_0
  have hwD_ms6 : MemWritable ms6 dstPtr (a.size + 2) :=
    memWritable_write64 (memWritable_write64 (memWritable_write64
      (memWritable_write64 (memWritable_write64 (memWritable_write64 hwD _ _) _ _) _ _) _ _) _ _) _ _
  have hmA_ms6 : MemArray ms6 aPtr a :=
    memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint
      (memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint hmA
        hstkNo6 hstkAl hdisjStkA (by omega) rbx0)
        hstkNo6 hstkAl hdisjStkA (by omega) rbp0)
        hstkNo6 hstkAl hdisjStkA (by omega) r12_0)
        hstkNo6 hstkAl hdisjStkA (by omega) r13_0)
        hstkNo6 hstkAl hdisjStkA (by omega) r14_0)
        hstkNo6 hstkAl hdisjStkA (by omega) r15_0
  -- Phase 1: Entry (`am2_entry`)
  have hbytesEntry : ixmp_addmul2_adx_bytes =
      ⟨([] ++ Encode.encodeRowsList am2_entry ++
        rowsBytes ([am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++ am2_tailCheck ++
          [am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1] ++ am2_done ++ [am2_retRow])).toArray⟩ := by
    unfold ixmp_addmul2_adx_bytes ixmp_addmul2_adx_rows
    simp only [rowsBytes_append, List.nil_append, List.append_assoc]; rfl
  have hrip0' : st0.rip = textBase + UInt64.ofNat ([] : List UInt8).length := by simp [hrip0]
  let cP1 : Core := { st0.core.setReg .rsp (rsp0 - 8) with memory := ms1 }
  let cP2 : Core := { cP1.setReg .rsp (rsp0 - 16) with memory := ms2 }
  let cP3 : Core := { cP2.setReg .rsp (rsp0 - 24) with memory := ms3 }
  let cP4 : Core := { cP3.setReg .rsp (rsp0 - 32) with memory := ms4 }
  let cP5 : Core := { cP4.setReg .rsp (rsp0 - 40) with memory := ms5 }
  let cP6 : Core := { cP5.setReg .rsp (rsp0 - 48) with memory := ms6 }
  let stE : ByteEval.State :=
    { core := (((((((cP6.setReg .rbp m0).setReg .rbx m1)
        |>.setReg .rcx (UInt64.ofNat a.size))
        |>.setReg .r14 (UInt64.ofNat a.size))
        |>.setReg .rcx (UInt64.ofNat (a.size / 4)))
        |>.setReg .r14 (UInt64.ofNat (a.size % 4)))
        |>.setReg .r8 0)
        |>.setReg .r9 0
      rip := textBase + UInt64.ofNat (rowsBytes am2_entry).length
      flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size / 4)) (UInt64.ofNat (a.size / 4)) }
  have hsubStep : ∀ k : Nat, k ≤ 40 → rsp0 - UInt64.ofNat k - 8 = rsp0 - UInt64.ofNat (k + 8) := by
    intro k hk; apply UInt64.toNat_inj.mp
    have h8 : (8 : UInt64) = UInt64.ofNat 8 := rfl
    rw [h8, sub_u64_exact (rsp0 - UInt64.ofNat k) 8 (by rw [sub_u64_exact rsp0 k (by omega)]; omega),
        sub_u64_exact rsp0 k (by omega), sub_u64_exact rsp0 (k + 8) (by omega)]; omega
  have hsub16 : rsp0 - 8 - 8 = rsp0 - 16 := hsubStep 8 (by omega)
  have hsub24 : rsp0 - 16 - 8 = rsp0 - 24 := hsubStep 16 (by omega)
  have hsub32 : rsp0 - 24 - 8 = rsp0 - 32 := hsubStep 24 (by omega)
  have hsub40 : rsp0 - 32 - 8 = rsp0 - 40 := hsubStep 32 (by omega)
  have hsub48 : rsp0 - 40 - 8 = rsp0 - 48 := hsubStep 40 (by omega)
  have hrunEntry : ByteEval.run ixmp_addmul2_adx_bytes textBase am2_entry.length st0 = .ok stE := by
    rw [hbytesEntry]
    have hv : ∀ p ∈ am2_entry, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem am2_rows_valid p (by simp only [ixmp_addmul2_adx_rows, List.mem_append, hp, true_or])
    have hl : ∀ p ∈ am2_entry, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp am2_entry_lin p hp) hx
    have hbdE : ([] : List UInt8).length + (Encode.encodeRowsList am2_entry).length < 2 ^ 64 := by
      rw [encodeRowsList_eq_rowsBytes]; simp only [List.length_nil]
      have := am2_len_entry_lt; omega
    rw [byteRun_seq [] _ am2_entry hv hl textBase st0 hrip0' hbdE]
    have hseqE : ∃ ripE, execScalarSeq am2_entry st0 = .ok { stE with rip := ripE } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold am2_entry
      step_seq exec_push64 .rbx ms1 _ _ (by
        rw [show st0.core.readReg .rsp - 8 = stkBase + UInt64.ofNat (8 * 5) from (hstkSlot 5 (by omega)).symm]
        exact write64?_of_writable hstkNo6 hwStk (by omega))
      step_seq exec_push64 .rbp ms2 _ _ (by
        rw [show cP1.readReg .rsp = rsp0 - 8 by simp [cP1, readReg_withMem, readReg_setReg],
            show cP1.readReg .rbp = rbp0 by simp [cP1, readReg_withMem, readReg_setReg, rbp0],
            hsub16, show rsp0 - 16 = stkBase + UInt64.ofNat (8 * 4) from (hstkSlot 4 (by omega)).symm]
        exact write64?_of_writable hstkNo6 (memWritable_write64 hwStk _ _) (by omega))
      rw [show cP1.readReg .rsp - 8 = rsp0 - 16 by rw [show cP1.readReg .rsp = rsp0 - 8 by simp [cP1, readReg_withMem, readReg_setReg]]; exact hsub16]
      step_seq exec_push64 .r12 ms3 _ _ (by
        rw [show cP2.readReg .rsp = rsp0 - 16 by simp [cP2, readReg_withMem, readReg_setReg],
            show cP2.readReg .r12 = r12_0 by simp [cP2, cP1, readReg_withMem, readReg_setReg, r12_0],
            hsub24, show rsp0 - 24 = stkBase + UInt64.ofNat (8 * 3) from (hstkSlot 3 (by omega)).symm]
        exact write64?_of_writable hstkNo6 (memWritable_write64 (memWritable_write64 hwStk _ _) _ _) (by omega))
      rw [show cP2.readReg .rsp - 8 = rsp0 - 24 by rw [show cP2.readReg .rsp = rsp0 - 16 by simp [cP2, readReg_withMem, readReg_setReg]]; exact hsub24]
      step_seq exec_push64 .r13 ms4 _ _ (by
        rw [show cP3.readReg .rsp = rsp0 - 24 by simp [cP3, readReg_withMem, readReg_setReg],
            show cP3.readReg .r13 = r13_0 by simp [cP3, cP2, cP1, readReg_withMem, readReg_setReg, r13_0],
            hsub32, show rsp0 - 32 = stkBase + UInt64.ofNat (8 * 2) from (hstkSlot 2 (by omega)).symm]
        exact write64?_of_writable hstkNo6 (memWritable_write64 (memWritable_write64 (memWritable_write64 hwStk _ _) _ _) _ _) (by omega))
      rw [show cP3.readReg .rsp - 8 = rsp0 - 32 by rw [show cP3.readReg .rsp = rsp0 - 24 by simp [cP3, readReg_withMem, readReg_setReg]]; exact hsub32]
      step_seq exec_push64 .r14 ms5 _ _ (by
        rw [show cP4.readReg .rsp = rsp0 - 32 by simp [cP4, readReg_withMem, readReg_setReg],
            show cP4.readReg .r14 = r14_0 by simp [cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, r14_0],
            hsub40, show rsp0 - 40 = stkBase + UInt64.ofNat (8 * 1) from (hstkSlot 1 (by omega)).symm]
        exact write64?_of_writable hstkNo6 (memWritable_write64 (memWritable_write64 (memWritable_write64 (memWritable_write64 hwStk _ _) _ _) _ _) _ _) (by omega))
      rw [show cP4.readReg .rsp - 8 = rsp0 - 40 by rw [show cP4.readReg .rsp = rsp0 - 32 by simp [cP4, readReg_withMem, readReg_setReg]]; exact hsub40]
      step_seq exec_push64 .r15 ms6 _ _ (by
        rw [show cP5.readReg .rsp = rsp0 - 40 by simp [cP5, readReg_withMem, readReg_setReg],
            show cP5.readReg .r15 = r15_0 by simp [cP5, cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, r15_0],
            hsub48, show rsp0 - 48 = stkBase + UInt64.ofNat (8 * 0) from (hstkSlot 0 (by omega)).symm]
        exact write64?_of_writable hstkNo6 (memWritable_write64 (memWritable_write64 (memWritable_write64 (memWritable_write64 (memWritable_write64 hwStk _ _) _ _) _ _) _ _) _ _) (by omega))
      rw [show cP5.readReg .rsp - 8 = rsp0 - 48 by rw [show cP5.readReg .rsp = rsp0 - 40 by simp [cP5, readReg_withMem, readReg_setReg]]; exact hsub48]
      step_seq exec_movRR .rbp .rcx _ _
      rw [show cP6.readReg .rcx = m0 by simp [cP6, cP5, cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, hrcx]]
      step_seq exec_movRR .rbx .r8 _ _
      rw [show (cP6.setReg .rbp m0).readReg .r8 = m1 by simp [cP6, cP5, cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, hr8]]
      step_seq exec_movRR .rcx .rdx _ _
      rw [show ((cP6.setReg .rbp m0).setReg .rbx m1).readReg .rdx = UInt64.ofNat a.size by simp [cP6, cP5, cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, hrdx]]
      step_seq exec_movRR .r14 .rdx _ _
      rw [show (((cP6.setReg .rbp m0).setReg .rbx m1).setReg .rcx (UInt64.ofNat a.size)).readReg .rdx = UInt64.ofNat a.size by simp [cP6, cP5, cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, hrdx]]
      step_seq exec_shrImm .rcx 2 _ _ (by decide)
      rw [show ((((cP6.setReg .rbp m0).setReg .rbx m1).setReg .rcx (UInt64.ofNat a.size)).setReg .r14 (UInt64.ofNat a.size)).readReg .rcx = UInt64.ofNat a.size by simp [readReg_setReg], hnDiv]
      step_seq exec_andImm8 .r14 3 _ _
      rw [show (((((cP6.setReg .rbp m0).setReg .rbx m1).setReg .rcx (UInt64.ofNat a.size)).setReg .r14 (UInt64.ofNat a.size)).setReg .rcx (UInt64.ofNat (a.size / 4))).readReg .r14 = UInt64.ofNat a.size by simp [readReg_setReg], hnMod]
      step_seq exec_xor32Self .r8 _ _
      step_seq exec_xor32Self .r9 _ _
      step_seq exec_testRR .rcx .rcx _ _
      rw [show ((((((((cP6.setReg .rbp m0).setReg .rbx m1).setReg .rcx (UInt64.ofNat a.size)).setReg .r14 (UInt64.ofNat a.size)).setReg .rcx (UInt64.ofNat (a.size / 4))).setReg .r14 (UInt64.ofNat (a.size % 4))).setReg .r8 0).setReg .r9 0).readReg .rcx = UInt64.ofNat (a.size / 4) by simp [readReg_setReg]]
      exact execScalarSeq_nil _
    obtain ⟨ripE, hseqE⟩ := hseqE
    have hripE := execScalarSeq_rip am2_entry (fun p hp => List.all_eq_true.mp am2_entry_lin p hp) st0 _ hseqE
    dsimp only at hripE
    rw [hrip0] at hripE
    rw [hseqE, hripE]
  have hzfE : stE.flags.zero = some (UInt64.ofNat (a.size / 4) == 0) := by
    change (ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size / 4)) (UInt64.ofNat (a.size / 4))).zero = _
    rw [aluFlags_and_w64_zero, UInt64.and_self]
  have hbytesJz4 : ixmp_addmul2_adx_bytes =
      ⟨(rowsBytes am2_entry ++ Encode.encodeList am2_jzSkip4.1 am2_jzSkip4.2 ++
        rowsBytes (am2_loop4Body ++ [am2_jnz4] ++ am2_tailCheck ++ [am2_jzSkip1] ++
          am2_tail1Body ++ [am2_jnz1] ++ am2_done ++ [am2_retRow])).toArray⟩ := by
    simp only [ixmp_addmul2_adx_bytes, ixmp_addmul2_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hvJz4 : am2_jzSkip4.1 ∈ Op.rows ∧ am2_jzSkip4.1.argsOk am2_jzSkip4.2 = true :=
    rowsValid_mem am2_rows_valid am2_jzSkip4 (by simp only [ixmp_addmul2_adx_rows, List.mem_append, List.mem_singleton, true_or, or_true])
  have hstepJz4 : ByteEval.step ixmp_addmul2_adx_bytes textBase stE =
      .ok { stE with rip := if UInt64.ofNat (a.size / 4) == 0
        then textBase + UInt64.ofNat am2_offTailC
        else textBase + UInt64.ofNat am2_offLoop4 } := by
    rw [hbytesJz4, byteStep_at _ _ hvJz4.1 hvJz4.2 textBase stE rfl (by have := am2_len_entry_lt; omega)]
    rw [am2_len_jz4]; dsimp only [am2_jzSkip4]
    rw [exec_jcc_eq _ _ 6 stE hzfE]
    have hfall : stE.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat am2_offLoop4 := by
      change textBase + UInt64.ofNat (rowsBytes am2_entry).length + UInt64.ofNat 6 = _
      rw [rip_add_step _ _ _ (by have := am2_len_entry_lt; omega)]; rfl
    have htake : stE.rip + UInt64.ofNat 6 + rel32Disp am2_offLoop4 am2_offTailC =
        textBase + UInt64.ofNat am2_offTailC := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbnds.1 hbnds.2.2.1]
    rw [htake, hfall]
  -- Phase 2: Reach `am2_offTailC`
  have hphase2 : ∃ (fuel2 : Nat) (stT : ByteEval.State) (dst1 : Array UInt64) (c0_1 c1_1 : Word),
      ByteEval.run ixmp_addmul2_adx_bytes textBase fuel2 st0 = .ok stT ∧
      stT.rip = textBase + UInt64.ofNat am2_offTailC ∧
      dst1.size = a.size + 2 ∧
      (∀ idx, 4 * (a.size / 4) ≤ idx → limbAt dst1 idx = limbAt dst idx) ∧
      natOfWindow dst1 0 (4 * (a.size / 4)) + (2 ^ 64) ^ (4 * (a.size / 4)) * (c0_1.toNat + 2 ^ 64 * c1_1.toNat) =
        natOfWindow dst 0 (4 * (a.size / 4)) + natOfWindow a 0 (4 * (a.size / 4)) * (m0.toNat + 2 ^ 64 * m1.toNat) ∧
      MemArrayP stT.core.memory dstPtr dst1 PrD ∧
      MemWritable stT.core.memory dstPtr (a.size + 2) ∧
      MemArray stT.core.memory aPtr a ∧
      stT.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .rbp = m0 ∧
      stT.core.readReg .rbx = m1 ∧
      stT.core.readReg .r8  = c0_1 ∧
      stT.core.readReg .r9  = c1_1 ∧
      stT.core.readReg .r14 = UInt64.ofNat (a.size % 4) ∧
      stT.core.readReg .rsp = stkBase ∧
      (∀ j : Nat, (hj : j < 6) → stT.core.memory.read64? (stkBase + UInt64.ofNat (8 * j)) =
        .ok (#[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0][j]'(by simpa using hj))) ∧
      (∀ r, st0.core.memory.read64? rsp0 = .ok r → stT.core.memory.read64? rsp0 = .ok r) := by
    by_cases hq : a.size / 4 = 0
    · have hrun : ByteEval.run ixmp_addmul2_adx_bytes textBase (am2_entry.length + 1) st0 =
          .ok { stE with rip := textBase + UInt64.ofNat am2_offTailC } := by
        rw [byteRun_add, hrunEntry]; simp [bind, Except.bind, ByteEval.run, hstepJz4, hq]
      refine ⟨am2_entry.length + 1, _, dst, 0, 0, hrun, rfl, hszD, fun _ _ => rfl, ?_,
        hmD_ms6, hwD_ms6, hmA_ms6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hms_read, hms_ret⟩
      · simp [hq]
      · simp [stE, cP6, cP5, cP4, cP3, cP2, cP1, hq, readReg_withMem, readReg_setReg, hrdi]
      · simp [stE, cP6, cP5, cP4, cP3, cP2, cP1, hq, readReg_withMem, readReg_setReg, hrsi]
      · simp [stE, readReg_setReg]
      · simp [stE, readReg_setReg]
      · simp [stE, readReg_setReg]
      · simp [stE, readReg_setReg]
      · simp [stE, readReg_setReg]
      · simp [stE, cP6, readReg_withMem, readReg_setReg, stkBase]
    · have hne := u64_ofNat_ne_zero (show 0 < a.size / 4 by omega) (by omega)
      have hrun1 : ByteEval.run ixmp_addmul2_adx_bytes textBase (am2_entry.length + 1) st0 =
          .ok { stE with rip := textBase + UInt64.ofNat am2_offLoop4 } := by
        rw [byteRun_add, hrunEntry]; simp [bind, Except.bind, ByteEval.run, hstepJz4, hne]
      obtain ⟨fuelL, stT, dst1, c0_1, c1_1, hrunL, hripT, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1,
              hrdi1, hrsi1, hrbp1, hrbx1, hr81, hr91, hr141, hrsp1, hoth1⟩ :=
        run_am2_loop4 textBase dstPtr aPtr m0 m1 a hPrD hdisj (a.size / 4) 0 dst 0 0
          { stE with rip := textBase + UInt64.ofNat am2_offLoop4 }
          (by omega) (by omega) hszD rfl hmD_ms6 hwD_ms6 hmA_ms6
          (by simp [stE, cP6, cP5, cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, hrdi])
          (by simp [stE, cP6, cP5, cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, hrsi])
          (by simp [stE, readReg_setReg])
          (by simp [stE, readReg_setReg])
          (by simp [stE, readReg_setReg])
          (by simp [stE, readReg_setReg])
          (by simp [stE, readReg_setReg])
      refine ⟨am2_entry.length + 1 + fuelL, stT, dst1, c0_1, c1_1,
        by rw [byteRun_add, hrun1]; exact hrunL, hripT, hsz1,
        fun idx hidx => hfr1 idx (Or.inr (by omega)), by simpa using hnat1,
        hmD1, hwD1, hmA1, by simpa using hrdi1, by simpa using hrsi1,
        hrbp1, hrbx1, hr81, hr91,
        by rw [hr141]; simp [stE, readReg_setReg],
        by rw [hrsp1]; simp [stE, cP6, readReg_withMem, readReg_setReg, stkBase],
        fun j hj => hoth1 _ _ (hstkDisjAddr j (by omega)).1 (hstkDisjAddr j (by omega)).2.1
          (hstkDisjAddr j (by omega)).2.2 (hms_read j hj),
        ?_⟩
      intro r hr
      have h6 := hstkDisjAddr 6 (by omega)
      have h6eq : stkBase + UInt64.ofNat (8 * 6) = rsp0 := by rw [hstkSlot 6 (by omega)]; simp
      rw [h6eq] at h6
      exact hoth1 rsp0 r h6.1 h6.2.1 h6.2.2 (hms_ret r hr)
  obtain ⟨fuel2, stT, dst1, c0_1, c1_1, hrun2, hripT, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1,
          hrdi1, hrsi1, hrbp1, hrbx1, hr81, hr91, hr141, hrsp1, hstk1, hret1⟩ := hphase2
  -- Phase 3: TailCheck (`test r14, r14`) + `jzSkip1` + optional `tail1` -> `am2_offDone`
  have hpreTC : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4])).length = am2_offTailC := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, am2_len_jz4, am2_len_jnz4]
    unfold am2_offTailC am2_offJnz4 am2_offLoop4; omega
  have hbytesTC : ixmp_addmul2_adx_bytes =
      ⟨(rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4]) ++
        Encode.encodeRowsList am2_tailCheck ++
        rowsBytes ([am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1] ++ am2_done ++ [am2_retRow])).toArray⟩ := by
    unfold ixmp_addmul2_adx_bytes ixmp_addmul2_adx_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  let stTC : ByteEval.State :=
    { core := stT.core
      rip := textBase + UInt64.ofNat (am2_offTailC + (rowsBytes am2_tailCheck).length)
      flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size % 4)) (UInt64.ofNat (a.size % 4)) }
  have hrunTC : ByteEval.run ixmp_addmul2_adx_bytes textBase am2_tailCheck.length stT = .ok stTC := by
    rw [hbytesTC]
    have hv : ∀ p ∈ am2_tailCheck, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem am2_rows_valid p (by simp only [ixmp_addmul2_adx_rows, List.mem_append, List.mem_singleton, hp, true_or, or_true])
    have hl : ∀ p ∈ am2_tailCheck, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp am2_tailC_lin p hp) hx
    have hbdTC : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4])).length +
        (Encode.encodeRowsList am2_tailCheck).length < 2 ^ 64 := by
      rw [hpreTC, encodeRowsList_eq_rowsBytes]
      have := am2_len_tailC_lt; omega
    rw [byteRun_seq _ _ am2_tailCheck hv hl textBase stT (by rw [hpreTC]; exact hripT) hbdTC]
    have hseqTC : ∃ ripTC, execScalarSeq am2_tailCheck stT = .ok { stTC with rip := ripTC } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold am2_tailCheck
      step_seq exec_testRR .r14 .r14 _ _; rw [hr141]
      exact execScalarSeq_nil _
    obtain ⟨ripTC, hseqTC⟩ := hseqTC
    have hripTC := execScalarSeq_rip am2_tailCheck (fun p hp => List.all_eq_true.mp am2_tailC_lin p hp) stT _ hseqTC
    dsimp only at hripTC
    rw [hripT, rip_add_step _ _ _ (by have := am2_len_tailC_lt; omega)] at hripTC
    rw [hseqTC, hripTC]
  have hzfTC : stTC.flags.zero = some (UInt64.ofNat (a.size % 4) == 0) := by
    change (ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size % 4)) (UInt64.ofNat (a.size % 4))).zero = _
    rw [aluFlags_and_w64_zero, UInt64.and_self]
  have hbytesJz1 : ixmp_addmul2_adx_bytes =
      ⟨(rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++ am2_tailCheck) ++
        Encode.encodeList am2_jzSkip1.1 am2_jzSkip1.2 ++
        rowsBytes (am2_tail1Body ++ [am2_jnz1] ++ am2_done ++ [am2_retRow])).toArray⟩ := by
    simp only [ixmp_addmul2_adx_bytes, ixmp_addmul2_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJz1 : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
      am2_tailCheck)).length = am2_offTailC + (rowsBytes am2_tailCheck).length := by
    rw [rowsBytes_append, List.length_append, hpreTC]
  have hvJz1 : am2_jzSkip1.1 ∈ Op.rows ∧ am2_jzSkip1.1.argsOk am2_jzSkip1.2 = true :=
    rowsValid_mem am2_rows_valid am2_jzSkip1 (by simp only [ixmp_addmul2_adx_rows, List.mem_append, List.mem_singleton, true_or, or_true])
  have hstepJz1 : ByteEval.step ixmp_addmul2_adx_bytes textBase stTC =
      .ok { stTC with rip := if UInt64.ofNat (a.size % 4) == 0
        then textBase + UInt64.ofNat am2_offDone
        else textBase + UInt64.ofNat am2_offTail1 } := by
    rw [hbytesJz1, byteStep_at _ _ hvJz1.1 hvJz1.2 textBase stTC (by rw [hpreJz1])
        (by rw [hpreJz1]; have := am2_len_tailC_lt; omega)]
    rw [am2_len_jz1]; dsimp only [am2_jzSkip1]
    rw [exec_jcc_eq _ _ 6 stTC hzfTC]
    have hfall : stTC.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat am2_offTail1 := by
      change textBase + UInt64.ofNat (am2_offTailC + (rowsBytes am2_tailCheck).length) + UInt64.ofNat 6 = _
      rw [rip_add_step _ _ _ (by have := am2_len_tailC_lt; omega)]; rfl
    have htake : stTC.rip + UInt64.ofNat 6 + rel32Disp am2_offTail1 am2_offDone =
        textBase + UInt64.ofNat am2_offDone := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.2.1 hbnds.2.2.2.2.2.1]
    rw [htake, hfall]
  have hphase3 : ∃ (fuel3 : Nat) (stD : ByteEval.State) (dst2 : Array UInt64) (c0_2 c1_2 : Word),
      ByteEval.run ixmp_addmul2_adx_bytes textBase fuel3 st0 = .ok stD ∧
      stD.rip = textBase + UInt64.ofNat am2_offDone ∧
      dst2.size = a.size + 2 ∧
      natOfWindow dst2 0 a.size + (2 ^ 64) ^ a.size * (c0_2.toNat + 2 ^ 64 * c1_2.toNat) =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat) ∧
      MemArrayP stD.core.memory dstPtr dst2 PrD ∧
      MemWritable stD.core.memory dstPtr (a.size + 2) ∧
      MemArray stD.core.memory aPtr a ∧
      stD.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * a.size) ∧
      stD.core.readReg .r8  = c0_2 ∧
      stD.core.readReg .r9  = c1_2 ∧
      stD.core.readReg .rsp = stkBase ∧
      (∀ j : Nat, (hj : j < 6) → stD.core.memory.read64? (stkBase + UInt64.ofNat (8 * j)) =
        .ok (#[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0][j]'(by simpa using hj))) ∧
      (∀ r, st0.core.memory.read64? rsp0 = .ok r → stD.core.memory.read64? rsp0 = .ok r) := by
    by_cases hr : a.size % 4 = 0
    · have hrun : ByteEval.run ixmp_addmul2_adx_bytes textBase (fuel2 + am2_tailCheck.length + 1) st0 =
          .ok { stTC with rip := textBase + UInt64.ofNat am2_offDone } := by
        rw [byteRun_add, byteRun_add, hrun2]
        simp [bind, Except.bind, hrunTC, ByteEval.run, hstepJz1, hr]
      have hnEq : 4 * (a.size / 4) = a.size := by omega
      rw [hnEq] at hnat1 hrdi1
      refine ⟨fuel2 + am2_tailCheck.length + 1, _, dst1, c0_1, c1_1, hrun, rfl, hsz1, hnat1,
        hmD1, hwD1, hmA1, hrdi1, hr81, hr91, hrsp1, hstk1, hret1⟩
    · have hne := u64_ofNat_ne_zero (show 0 < a.size % 4 by omega) (by omega)
      have hrunPre : ByteEval.run ixmp_addmul2_adx_bytes textBase (fuel2 + am2_tailCheck.length + 1) st0 =
          .ok { stTC with rip := textBase + UInt64.ofNat am2_offTail1 } := by
        rw [byteRun_add, byteRun_add, hrun2]
        simp [bind, Except.bind, hrunTC, ByteEval.run, hstepJz1, hne]
      obtain ⟨fuelT, stD, dst2, c0_2, c1_2, hrunT, hripD, hsz2, hfr2, hnat2, hmD2, hwD2, hmA2,
              hrdi2, hr82, hr92, hrsp2, hoth2⟩ :=
        run_am2_tail1 textBase dstPtr aPtr m0 m1 a hPrD hdisj (a.size % 4) (4 * (a.size / 4)) dst1 c0_1 c1_1
          { stTC with rip := textBase + UInt64.ofNat am2_offTail1 }
          (by omega) (by omega) hsz1 rfl hmD1 hwD1 hmA1 hrdi1 hrsi1 hrbp1 hrbx1 hr81 hr91 hr141
      have hnEq : 4 * (a.size / 4) + a.size % 4 = a.size := by omega
      have hnatAll : natOfWindow dst2 0 a.size + (2 ^ 64) ^ a.size * (c0_2.toNat + 2 ^ 64 * c1_2.toNat) =
          natOfWindow dst 0 a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat) := by
        rw [← hnEq, natOfWindow_split dst2 0 (4 * (a.size / 4)) (a.size % 4),
            natOfWindow_split dst 0 (4 * (a.size / 4)) (a.size % 4),
            natOfWindow_split a 0 (4 * (a.size / 4)) (a.size % 4), Nat.pow_add, Nat.add_mul]
        simp only [Nat.zero_add]
        have hlow : natOfWindow dst2 0 (4 * (a.size / 4)) = natOfWindow dst1 0 (4 * (a.size / 4)) :=
          natOfWindow_congr dst2 dst1 0 (4 * (a.size / 4)) (fun k _ hk2 => hfr2 k (Or.inl (by omega)))
        have hhi : natOfWindow dst1 (4 * (a.size / 4)) (a.size % 4) = natOfWindow dst (4 * (a.size / 4)) (a.size % 4) :=
          natOfWindow_congr dst1 dst (4 * (a.size / 4)) (a.size % 4) (fun k hk1 _ => hfr1 k (by omega))
        rw [hlow]; rw [hhi] at hnat2
        have hmul : (2 ^ 64) ^ (4 * (a.size / 4)) * natOfWindow dst2 (4 * (a.size / 4)) (a.size % 4) +
            (2 ^ 64) ^ (4 * (a.size / 4)) * ((2 ^ 64) ^ (a.size % 4) * (c0_2.toNat + 2 ^ 64 * c1_2.toNat)) =
            (2 ^ 64) ^ (4 * (a.size / 4)) * natOfWindow dst (4 * (a.size / 4)) (a.size % 4) +
            (2 ^ 64) ^ (4 * (a.size / 4)) * (natOfWindow a (4 * (a.size / 4)) (a.size % 4) * (m0.toNat + 2 ^ 64 * m1.toNat)) +
            (2 ^ 64) ^ (4 * (a.size / 4)) * (c0_1.toNat + 2 ^ 64 * c1_1.toNat) := by
          rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hnat2]
        have hc1 : (2 ^ 64) ^ (4 * (a.size / 4)) * ((2 ^ 64) ^ (a.size % 4) * (c0_2.toNat + 2 ^ 64 * c1_2.toNat)) =
            ((2 ^ 64) ^ (4 * (a.size / 4)) * (2 ^ 64) ^ (a.size % 4)) * (c0_2.toNat + 2 ^ 64 * c1_2.toNat) := (Nat.mul_assoc ..).symm
        have hc3 : (2 ^ 64) ^ (4 * (a.size / 4)) * (natOfWindow a (4 * (a.size / 4)) (a.size % 4) * (m0.toNat + 2 ^ 64 * m1.toNat)) =
            (2 ^ 64) ^ (4 * (a.size / 4)) * natOfWindow a (4 * (a.size / 4)) (a.size % 4) * (m0.toNat + 2 ^ 64 * m1.toNat) := (Nat.mul_assoc ..).symm
        omega
      refine ⟨fuel2 + am2_tailCheck.length + 1 + fuelT, stD, dst2, c0_2, c1_2,
        by rw [byteRun_add, hrunPre]; exact hrunT, hripD, hsz2, hnatAll,
        hmD2, hwD2, hmA2, by rw [hrdi2, hnEq], hr82, hr92, hrsp2.trans hrsp1,
        fun j hj => hoth2 _ _ (hstkDisjAddr j (by omega)).1 (hstkDisjAddr j (by omega)).2.1
          (hstkDisjAddr j (by omega)).2.2 (hstk1 j hj),
        ?_⟩
      intro r hr
      have h6 := hstkDisjAddr 6 (by omega)
      have h6eq : stkBase + UInt64.ofNat (8 * 6) = rsp0 := by rw [hstkSlot 6 (by omega)]; simp
      rw [h6eq] at h6
      exact hoth2 rsp0 r h6.1 h6.2.1 h6.2.2 (hret1 r hr)
  obtain ⟨fuel3, stD, dst2, c0_2, c1_2, hrun3, hripD, hsz2, hnatAll, hmD2, hwD2, hmA2,
          hrdiD, hr8D, hr9D, hrspD, hstkD, hretD⟩ := hphase3
  -- Phase 4: `am2_done` (store `dst[n]:=c0, dst[n+1]:=c1`, `rax:=c1`, pop 6 regs)
  let md1 := stD.core.memory.write64 (dstPtr + UInt64.ofNat (8 * a.size)) c0_2
  let md2 := md1.write64 (dstPtr + UInt64.ofNat (8 * (a.size + 1))) c1_2
  let dst3a := dst2.set a.size c0_2 (by omega)
  let dst3 := dst3a.set (a.size + 1) c1_2 (by simp only [dst3a, Array.size_set]; omega)
  have hmD3 : MemArrayP md2 dstPtr dst3 PrD :=
    memArrayP_write64 (memArrayP_write64 hmD2 (by omega) c0_2) (by simp only [Array.size_set]; omega) c1_2
  have hmA3 : MemArray md2 aPtr a :=
    memArray_write64_disjoint (memArray_write64_disjoint hmA2 hnoD hmD2.aligned hdisj (by omega) c0_2)
      hnoD hmD2.aligned hdisj (by omega) c1_2
  have hstkD2 : ∀ j : Nat, (hj : j < 6) → md2.read64? (stkBase + UInt64.ofNat (8 * j)) =
      .ok (#[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0][j]'(by simpa using hj)) := fun j hj =>
    read64?_write64_disjoint hnoD hmD2.aligned (hstkDisjAddr j (by omega)).2.1 (hstkDisjAddr j (by omega)).2.2
      (hstkDisjAddr j (by omega)).1 (by omega)
      (read64?_write64_disjoint hnoD hmD2.aligned (hstkDisjAddr j (by omega)).2.1 (hstkDisjAddr j (by omega)).2.2
        (hstkDisjAddr j (by omega)).1 (by omega) (hstkD j hj))
  have hretD2 : ∀ r, st0.core.memory.read64? rsp0 = .ok r → md2.read64? rsp0 = .ok r := by
    intro r hr
    have h6 := hstkDisjAddr 6 (by omega)
    have h6eq : stkBase + UInt64.ofNat (8 * 6) = rsp0 := by rw [hstkSlot 6 (by omega)]; simp
    rw [h6eq] at h6
    exact read64?_write64_disjoint hnoD hmD2.aligned h6.2.1 h6.2.2 h6.1 (by omega)
      (read64?_write64_disjoint hnoD hmD2.aligned h6.2.1 h6.2.2 h6.1 (by omega) (hretD r hr))
  have hstkAdd : ∀ j : Nat, j < 6 → stkBase + UInt64.ofNat (8 * j) + 8 = stkBase + UInt64.ofNat (8 * (j + 1)) := by
    intro j hj; exact addr_add_limb stkBase j 1 (by omega)
  let cD0 : Core := ({ stD.core with memory := md2 } : Core).setReg .rax c1_2
  let cR : Core := (((((((((((cD0
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 5))).setReg .rbp rbp0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 6))).setReg .rbx rbx0
  let stR : ByteEval.State := { core := cR, rip := textBase + UInt64.ofNat am2_offRet, flags := stD.flags }
  have hpreDone : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
      am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1])).length = am2_offDone := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      am2_len_jz4, am2_len_jnz4, am2_len_jz1, am2_len_jnz1]
    unfold am2_offDone am2_offJnz1 am2_offTail1 am2_offTailC am2_offJnz4 am2_offLoop4; omega
  have hbytesDone : ixmp_addmul2_adx_bytes =
      ⟨(rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
          am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1]) ++
        Encode.encodeRowsList am2_done ++ rowsBytes [am2_retRow]).toArray⟩ := by
    unfold ixmp_addmul2_adx_bytes ixmp_addmul2_adx_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  have hrunDone : ByteEval.run ixmp_addmul2_adx_bytes textBase am2_done.length stD = .ok stR := by
    rw [hbytesDone]
    have hv : ∀ p ∈ am2_done, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem am2_rows_valid p (by simp only [ixmp_addmul2_adx_rows, List.mem_append, List.mem_singleton, hp, true_or, or_true])
    have hl : ∀ p ∈ am2_done, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp am2_done_lin p hp) hx
    have hbdD : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
        am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1])).length +
        (Encode.encodeRowsList am2_done).length < 2 ^ 64 := by
      rw [hpreDone, encodeRowsList_eq_rowsBytes]
      have := am2_len_done_lt; omega
    rw [byteRun_seq _ _ am2_done hv hl textBase stD (by rw [hpreDone]; exact hripD) hbdD]
    have hseqD : ∃ ripD, execScalarSeq am2_done stD = .ok { stR with rip := ripD } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold am2_done
      step_seq exec_store64 _ .r8 md1 _ _ (by
        rw [mBase_eval, hrdiD, hr8D, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact write64?_of_writable hnoD hwD2 (by omega))
      step_seq exec_store64 _ .r9 md2 _ _ (by
        rw [mBase_eval, show ({ stD.core with memory := md1 } : Core).readReg .rdi = stD.core.readReg .rdi from rfl,
            show ({ stD.core with memory := md1 } : Core).readReg .r9 = c1_2 from hr9D, hrdiD,
            show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl,
            addr_add_limb dstPtr a.size 1 (by omega)]
        exact write64?_of_writable hnoD (memWritable_write64 hwD2 _ _) (by omega))
      step_seq exec_movRR .rax .r9 _ _
      rw [show ({ stD.core with memory := md2 } : Core).readReg .r9 = c1_2 from hr9D]
      step_seq exec_pop64 .r15 r15_0 _ _ (by
        rw [show cD0.readReg .rsp = stkBase + UInt64.ofNat (8 * 0) by simp [cD0, readReg_withMem, readReg_setReg, hrspD]]
        exact hstkD2 0 (by omega))
      rw [show cD0.readReg .rsp + 8 = stkBase + UInt64.ofNat (8 * 1) by
            rw [show cD0.readReg .rsp = stkBase + UInt64.ofNat (8 * 0) by simp [cD0, readReg_withMem, readReg_setReg, hrspD]]
            exact hstkAdd 0 (by omega)]
      step_seq exec_pop64 .r14 r14_0 _ _ (by
        rw [show ((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).readReg .rsp = stkBase + UInt64.ofNat (8 * 1) by simp [readReg_setReg]]
        exact hstkD2 1 (by omega))
      rw [show ((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).readReg .rsp + 8 = stkBase + UInt64.ofNat (8 * 2) by
            rw [show ((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).readReg .rsp = stkBase + UInt64.ofNat (8 * 1) by simp [readReg_setReg]]
            exact hstkAdd 1 (by omega)]
      step_seq exec_pop64 .r13 r13_0 _ _ (by
        rw [show ((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).readReg .rsp = stkBase + UInt64.ofNat (8 * 2) by simp [readReg_setReg]]
        exact hstkD2 2 (by omega))
      rw [show ((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).readReg .rsp + 8 = stkBase + UInt64.ofNat (8 * 3) by
            rw [show ((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).readReg .rsp = stkBase + UInt64.ofNat (8 * 2) by simp [readReg_setReg]]
            exact hstkAdd 2 (by omega)]
      step_seq exec_pop64 .r12 r12_0 _ _ (by
        rw [show ((((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).readReg .rsp = stkBase + UInt64.ofNat (8 * 3) by simp [readReg_setReg]]
        exact hstkD2 3 (by omega))
      rw [show ((((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).readReg .rsp + 8 = stkBase + UInt64.ofNat (8 * 4) by
            rw [show ((((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).readReg .rsp = stkBase + UInt64.ofNat (8 * 3) by simp [readReg_setReg]]
            exact hstkAdd 3 (by omega)]
      step_seq exec_pop64 .rbp rbp0 _ _ (by
        rw [show ((((((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).readReg .rsp = stkBase + UInt64.ofNat (8 * 4) by simp [readReg_setReg]]
        exact hstkD2 4 (by omega))
      rw [show ((((((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).readReg .rsp + 8 = stkBase + UInt64.ofNat (8 * 5) by
            rw [show ((((((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).readReg .rsp = stkBase + UInt64.ofNat (8 * 4) by simp [readReg_setReg]]
            exact hstkAdd 4 (by omega)]
      step_seq exec_pop64 .rbx rbx0 _ _ (by
        rw [show ((((((((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 5))).setReg .rbp rbp0).readReg .rsp = stkBase + UInt64.ofNat (8 * 5) by simp [readReg_setReg]]
        exact hstkD2 5 (by omega))
      rw [show ((((((((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 5))).setReg .rbp rbp0).readReg .rsp + 8 = stkBase + UInt64.ofNat (8 * 6) by
            rw [show ((((((((((cD0.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 5))).setReg .rbp rbp0).readReg .rsp = stkBase + UInt64.ofNat (8 * 5) by simp [readReg_setReg]]
            exact hstkAdd 5 (by omega)]
      exact execScalarSeq_nil _
    obtain ⟨ripD, hseqD⟩ := hseqD
    have hripDR := execScalarSeq_rip am2_done (fun p hp => List.all_eq_true.mp am2_done_lin p hp) stD _ hseqD
    dsimp only at hripDR
    rw [hripD, rip_add_step _ _ _ (by have := am2_len_done_lt; omega)] at hripDR
    rw [hseqD, hripDR]; rfl
  have hrspR : stR.core.readReg .rsp = rsp0 := by
    have h6eq : stkBase + UInt64.ofNat (8 * 6) = rsp0 := by rw [hstkSlot 6 (by omega)]; simp
    simp only [stR, cR, readReg_setReg]; exact h6eq
  have hrunPre : ByteEval.run ixmp_addmul2_adx_bytes textBase (fuel3 + am2_done.length) st0 = .ok stR := by
    rw [byteRun_add, hrun3]; simp only [Except.bind, hrunDone]
  have hnat3 : natOfWindow dst3 0 (a.size + 2) =
      natOfWindow dst 0 a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat) := by
    rw [natOfWindow_split dst3 0 a.size 2, Nat.zero_add]
    have hlow : natOfWindow dst3 0 a.size = natOfWindow dst2 0 a.size := by
      apply LimbKernels.natOfWindow_congr
      intro k _ hk2
      rw [limbAt_of_lt (by simp [dst3, dst3a]; omega), limbAt_of_lt (by omega)]
      simp only [dst3, dst3a]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by omega) (by omega) (by omega)]
    have hhi : natOfWindow dst3 a.size 2 = c0_2.toNat + 2 ^ 64 * c1_2.toNat := by
      rw [natOfWindow_succ, natOfWindow_succ, natOfWindow_zero]
      have h0 : limbAt dst3 a.size = c0_2 := by
        rw [limbAt_of_lt (by simp [dst3, dst3a]; omega)]
        simp only [dst3, dst3a]
        rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega), Array.getElem_set_self]
      have h1 : limbAt dst3 (a.size + 1) = c1_2 := by
        rw [limbAt_of_lt (by simp [dst3, dst3a]; omega)]
        simp only [dst3, dst3a, Array.getElem_set_self]
      rw [h0, h1]; omega
    rw [hlow, hhi]; exact hnatAll
  have hlimbLast : limbAt dst3 (a.size + 1) = c1_2 := by
    rw [limbAt_of_lt (by simp [dst3, dst3a]; omega)]
    simp only [dst3, dst3a, Array.getElem_set_self]
  refine ⟨fuel3 + am2_done.length, stR, dst3, hrunPre, rfl, hrspR, ?_, by simp [dst3, dst3a, hsz2], hnat3,
    by rw [hlimbLast]; simp [stR, cR, cD0, readReg_setReg], hmD3, hmA3, hretD2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stR, cR, readReg_setReg, rbx0, rbp0, r12_0, r13_0, r14_0, r15_0]

/-- **Full Machine-Code Refinement Theorem for `ixmp_addmul2_adx` (over `X86.Spec.specRun`)**. -/
theorem ixmp_addmul2_adx_spec (textBase dstPtr aPtr m0 m1 retAddr : Word)
    (dst a stkInit : Array UInt64) (st0 : ByteEval.State)
    (hszD : dst.size = a.size + 2) (hszStk : stkInit.size = 6)
    (hdisj : DisjointRanges dstPtr (a.size + 2) aPtr a.size)
    (hrip0 : st0.rip = textBase)
    (hmD : MemArray st0.core.memory dstPtr dst) (hwD : MemWritable st0.core.memory dstPtr (a.size + 2))
    (hmA : MemArray st0.core.memory aPtr a)
    (hrdi : st0.core.readReg .rdi = dstPtr) (hrsi : st0.core.readReg .rsi = aPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat a.size)
    (hrcx : st0.core.readReg .rcx = m0) (hr8 : st0.core.readReg .r8 = m1)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkD : DisjointRanges dstPtr (a.size + 2) (st0.core.readReg .rsp - 48) 7)
    (hdisjStkA : DisjointRanges (st0.core.readReg .rsp - 48) 6 aPtr a.size)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State) (dst' : Array UInt64),
      Spec.specRun ixmp_addmul2_adx_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      dst'.size = a.size + 2 ∧
      natOfWindow dst' 0 (a.size + 2) =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat) ∧
      stF.core.readReg .rax = limbAt dst' (a.size + 1) ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a := by
  have hbnds := am2_off_bounds
  obtain ⟨fuelB, stR, dst3, hrunB, hripR, hrspR, hcsR, hsz3, hnat3, hrax3, hmD3, hmA3, hretPres⟩ :=
    ixmp_addmul2_adx_body textBase dstPtr aPtr m0 m1 dst a stkInit st0 (fun _ _ => trivial) hszD hszStk hdisj hrip0
      hmD.toP hwD hmA hrdi hrsi hrdx hrcx hr8 hrspLo hrspAl hrspNo hmStk hwStk hdisjStkD hdisjStkA
  have hpreRet : (rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
      am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1] ++ am2_done)).length = am2_offRet := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      am2_len_jz4, am2_len_jnz4, am2_len_jz1, am2_len_jnz1]
    unfold am2_offRet am2_offDone am2_offJnz1 am2_offTail1 am2_offTailC am2_offJnz4 am2_offLoop4; omega
  have hbytesRet : ixmp_addmul2_adx_bytes =
      ⟨(rowsBytes (am2_entry ++ [am2_jzSkip4] ++ am2_loop4Body ++ [am2_jnz4] ++
          am2_tailCheck ++ [am2_jzSkip1] ++ am2_tail1Body ++ [am2_jnz1] ++ am2_done) ++
        Encode.encodeList am2_retRow.1 am2_retRow.2 ++ []).toArray⟩ := by
    simp only [ixmp_addmul2_adx_bytes, ixmp_addmul2_adx_rows, rowsBytes_append, rowsBytes_singleton, List.append_nil, List.append_assoc]
  have hvRet : am2_retRow.1 ∈ Op.rows ∧ am2_retRow.1.argsOk am2_retRow.2 = true :=
    rowsValid_mem am2_rows_valid am2_retRow (by simp only [ixmp_addmul2_adx_rows, List.mem_append, List.mem_singleton, or_true])
  have hstepRet : ByteEval.step ixmp_addmul2_adx_bytes textBase stR =
      .ok { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr } := by
    rw [hbytesRet, byteStep_at _ [] hvRet.1 hvRet.2 textBase stR (by rw [hpreRet]; exact hripR) (by rw [hpreRet]; omega)]
    dsimp only [am2_retRow]
    exact exec_ret retAddr _ stR (by rw [hrspR]; exact hretPres retAddr hret)
  let stF : ByteEval.State := { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr }
  have hrunAll : ByteEval.run ixmp_addmul2_adx_bytes textBase (fuelB + 1) st0 = .ok stF := by
    rw [byteRun_add, hrunB]; simp [bind, Except.bind, ByteEval.run, hstepRet, stF]
  have hcsF : CalleeSavedPreserved stR.core stF.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stF, readReg_setReg]
  refine ⟨fuelB + 1, stF, dst3, specRun_of_byteRun hrunAll, rfl,
    by simp [stF, readReg_setReg, hrspR], calleeSaved_trans hcsR hcsF, hsz3, hnat3,
    by simpa [stF, readReg_setReg] using hrax3, hmD3.toMemArray, hmA3⟩

/-- **Direct Bit-Exact Refinement of `IxMP.Mpn.addMul2Row`**. -/
theorem ixmp_addmul2_adx_refines_addMul2Row (dst dst' a : Array UInt64) (j : Nat) (m0 m1 : UInt64)
    (h : j + a.size + 1 < dst.size) (hsz : dst'.size = dst.size)
    (hframe : ∀ k, k < j ∨ j + a.size + 1 < k → limbAt dst' k = limbAt dst k)
    (hval : natOfWindow dst' j (a.size + 2) =
      natOfWindow dst j a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat)) :
    dst' = IxMP.Mpn.addMul2Row dst j a m0 m1 := by
  have hspec := IxMP.Mpn.addMul2Row_spec dst j a m0 m1 h
  obtain ⟨hszR, hfrR, hvalR⟩ := hspec
  apply array_eq_of_natOfWindow_eq (hsz.trans hszR.symm) j (a.size + 2) (by omega)
  · intro k hk; rw [hframe k (by omega), hfrR k (by omega)]
  · rw [hval, hvalR]

end IxCC.X86.IxMP.AddMulKernels
