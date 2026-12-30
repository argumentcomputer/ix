import IxMP.Mpn.NttFast
import IxMP.Mpn.Proof.NttDft
import IxMP.Mpn.Proof.Div

/-!
# Correctness Proofs for 3-Prime 62-Bit Proth Harvey/Shoup Radix-4 NTT (`IxMP.Mpn.Proof.NttFast`)

Proves:
* 62-bit lazy Harvey/Shoup/Montgomery arithmetic specs (`canonQ_spec`, `add2Q_spec`, `sub2Q_spec`,
  `mulShoup_spec`, `shoupQ_spec`, `mulMont_spec`, `reduceLimbQ_spec`, `sqrNShoup_spec`,
  `scaleMontInvN_spec`).
* Kernel-checked Pratt primality & primitive root theorems for `q₁, q₂, q₃` (`q1_prime`,
  `q2_prime`, `q3_prime`) and 32-bit 2-adic root certificates (`w1_root_spec`, `w2_root_spec`,
  `w3_root_spec`).
* Shared interleaved twiddle table specification (`buildPows_spec`).
* In-place Radix-4 DIF forward NTT (`difFwdQ_spec`) and DIT inverse NTT (`ditInvQ_spec`)
  connecting to `IxMP.Mpn.NttMul.{difSpec, ditSpec}`.
* Exact 3-prime Garner CRT (`garner3Q_exact`) and fused scaling + carry loop
  (`garnerScaleLoopQ_spec`).
* End-to-end big-integer correctness theorems:
  - `nttFastMulLimbs_spec`
  - `nttFastSqrLimbs_spec`

Strictly zero `sorry` and strictly within `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxMP.Mpn.NttFast

open IxMP.Word IxMP.Spec IxMP.Field IxMP.Mpn.NttMul

/-! ## Section 1: 62-Bit Lazy Arithmetic Specifications -/

private theorem pow2_64_eq : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
private theorem pow2_62_eq : (2 : Nat) ^ 62 = 4611686018427387904 := by decide
private theorem pow2_61_eq : (2 : Nat) ^ 61 = 2305843009213693952 := by decide

private theorem limbAt_set_eq {a : Array UInt64} {p : Nat} {v : UInt64} (hp : p < a.size) :
    limbAt (a.set p v hp) p = v := by
  have h1 : p < (a.set p v hp).size := by rw [Array.size_set]; exact hp
  rw [limbAt_of_lt h1, Array.getElem_set_self]

private theorem limbAt_set_ne {a : Array UInt64} {p j : Nat} {v : UInt64} (hp : p < a.size)
    (hne : p ≠ j) : limbAt (a.set p v hp) j = limbAt a j := by
  by_cases hj : j < a.size
  · have h1 : j < (a.set p v hp).size := by rw [Array.size_set]; exact hj
    rw [limbAt_of_lt h1, limbAt_of_lt hj, Array.getElem_set_ne _ _ hne]
  · have h1 : (a.set p v hp).size ≤ j := by rw [Array.size_set]; omega
    rw [limbAt_of_le h1, limbAt_of_le (by omega)]

private theorem limbAt_push_lt {a : Array UInt64} {v : UInt64} {j : Nat} (hj : j < a.size) :
    limbAt (a.push v) j = limbAt a j := by
  have h1 : j < (a.push v).size := by rw [Array.size_push]; omega
  rw [limbAt_of_lt h1, limbAt_of_lt hj, Array.getElem_push_lt hj]

private theorem limbAt_push_eq {a : Array UInt64} {v : UInt64} :
    limbAt (a.push v) a.size = v := by
  have h1 : a.size < (a.push v).size := by rw [Array.size_push]; omega
  rw [limbAt_of_lt h1, Array.getElem_push_eq]

private theorem limbAt_zeroPush4_lt {a : Array UInt64} {z : UInt64} {m j : Nat} (hj : j < a.size) :
    limbAt (zeroPush4 a z m) j = limbAt a j := by
  have hlen : (zeroPush4 a z m).size = a.size + m := by
    rw [← Array.length_toList, zeroPush4_toList, List.length_append, List.length_replicate, Array.length_toList]
  have h1 : j < (zeroPush4 a z m).size := by omega
  rw [limbAt_of_lt h1, limbAt_of_lt hj]
  have hget : (zeroPush4 a z m)[j]'h1 = (zeroPush4 a z m).toList[j]'(by rw [Array.length_toList]; exact h1) := rfl
  rw [hget]
  simp only [zeroPush4_toList]
  rw [List.getElem_append_left (by rw [Array.length_toList]; exact hj)]
  rfl

private theorem limbAt_zeroPush4_ge {a : Array UInt64} {z : UInt64} {m j : Nat}
    (hj1 : a.size ≤ j) (hj2 : j < a.size + m) :
    limbAt (zeroPush4 a z m) j = z := by
  have hlen : (zeroPush4 a z m).size = a.size + m := by
    rw [← Array.length_toList, zeroPush4_toList, List.length_append, List.length_replicate, Array.length_toList]
  have h1 : j < (zeroPush4 a z m).size := by omega
  rw [limbAt_of_lt h1]
  have hget : (zeroPush4 a z m)[j]'h1 = (zeroPush4 a z m).toList[j]'(by rw [Array.length_toList]; exact h1) := rfl
  rw [hget]
  simp only [zeroPush4_toList]
  rw [List.getElem_append_right (by rw [Array.length_toList]; exact hj1), List.getElem_replicate]

theorem canonQ_spec (q x : UInt64) (hq : 2 * q.toNat < 2 ^ 64) (hx : x.toNat < 2 * q.toNat) :
    (canonQ q x).toNat < q.toNat ∧ (canonQ q x).toNat = x.toNat % q.toNat := by
  have hxLt := UInt64.toNat_lt x
  unfold canonQ
  by_cases h : q ≤ x
  · have hle : q.toNat ≤ x.toNat := UInt64.le_iff_toNat_le.mp h
    rw [ite_eq_left h, UInt64.toNat_sub]
    have hsub : (2 ^ 64 - q.toNat + x.toNat) % 2 ^ 64 = x.toNat - q.toNat := by
      have : 2 ^ 64 - q.toNat + x.toNat = (x.toNat - q.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
  · have hlt : x.toNat < q.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr h; omega
    rw [ite_eq_right h, Nat.mod_eq_of_lt hlt]
    exact ⟨hlt, rfl⟩

theorem add2Q_spec (q q2 a b : UInt64)
    (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (ha : a.toNat < 2 * q.toNat) (hb : b.toNat < 2 * q.toNat) :
    (add2Q q2 a b).toNat < 2 * q.toNat ∧
    (add2Q q2 a b).toNat % q.toNat = (a.toNat + b.toNat) % q.toNat := by
  unfold add2Q
  dsimp only
  have hs : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  by_cases h : q2 ≤ a + b
  · have hle : q2.toNat ≤ (a + b).toNat := UInt64.le_iff_toNat_le.mp h
    rw [ite_eq_left h, UInt64.toNat_sub, hs]
    have hsub : (2 ^ 64 - q2.toNat + (a.toNat + b.toNat)) % 2 ^ 64 = a.toNat + b.toNat - 2 * q.toNat := by
      have : 2 ^ 64 - q2.toNat + (a.toNat + b.toNat) = (a.toNat + b.toNat - 2 * q.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    refine ⟨by omega, ?_⟩
    have heq : a.toNat + b.toNat = (a.toNat + b.toNat - 2 * q.toNat) + 2 * q.toNat := by omega
    conv => rhs; rw [heq]
    rw [Nat.add_mul_mod_self_right]
  · have hlt : (a + b).toNat < q2.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr h; omega
    rw [ite_eq_right h, hs]
    exact ⟨by omega, rfl⟩

theorem sub2Q_raw_spec (q q2 a b : UInt64)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (ha : a.toNat < 2 * q.toNat) (hb : b.toNat < 2 * q.toNat) :
    (a + q2 - b).toNat < 4 * q.toNat ∧
    (a + q2 - b).toNat % q.toNat = (a.toNat + q.toNat - b.toNat % q.toNat) % q.toNat := by
  have haq : (a + q2).toNat = a.toNat + 2 * q.toNat := by
    rw [UInt64.toNat_add, hq2, Nat.mod_eq_of_lt (by omega)]
  have hsub : (a + q2 - b).toNat = a.toNat + 2 * q.toNat - b.toNat := by
    rw [UInt64.toNat_sub, haq]
    have : 2 ^ 64 - b.toNat + (a.toNat + 2 * q.toNat) = (a.toNat + 2 * q.toNat - b.toNat) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  refine ⟨by omega, ?_⟩
  by_cases hbm : b.toNat < q.toNat
  · rw [Nat.mod_eq_of_lt hbm]
    have heq : a.toNat + 2 * q.toNat - b.toNat = (a.toNat + q.toNat - b.toNat) + q.toNat := by omega
    rw [heq, Nat.add_mod_right]
  · have hbmod : b.toNat % q.toNat = b.toNat - q.toNat := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hbmod]
    have heq : a.toNat + 2 * q.toNat - b.toNat = a.toNat + q.toNat - (b.toNat - q.toNat) := by omega
    rw [heq]

theorem sub2Q_spec (q q2 a b : UInt64)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (ha : a.toNat < 2 * q.toNat) (hb : b.toNat < 2 * q.toNat) :
    (sub2Q q2 a b).toNat < 2 * q.toNat ∧
    (sub2Q q2 a b).toNat % q.toNat = (a.toNat + q.toNat - b.toNat % q.toNat) % q.toNat := by
  have ⟨hdLt, hdMod⟩ := sub2Q_raw_spec q q2 a b hqPos hq2 hq4 ha hb
  unfold sub2Q
  dsimp only
  generalize hd : a + q2 - b = d at hdLt hdMod ⊢
  by_cases h : q2 ≤ d
  · have hle : q2.toNat ≤ d.toNat := UInt64.le_iff_toNat_le.mp h
    rw [ite_eq_left h, UInt64.toNat_sub]
    have hsub : (2 ^ 64 - q2.toNat + d.toNat) % 2 ^ 64 = d.toNat - 2 * q.toNat := by
      have : 2 ^ 64 - q2.toNat + d.toNat = (d.toNat - 2 * q.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    refine ⟨by omega, ?_⟩
    rw [← hdMod]
    have heq : d.toNat = (d.toNat - 2 * q.toNat) + 2 * q.toNat := by omega
    conv => rhs; rw [heq]
    rw [Nat.add_mul_mod_self_right]
  · have hlt : d.toNat < q2.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr h; omega
    rw [ite_eq_right h]
    exact ⟨by omega, hdMod⟩

/-- **Shoup modular multiplication specification**: for `q < 2^62`, `w < q`, `wq = ⌊w · 2^64 / q⌋`,
and any `v : UInt64`, `mulShoup q w wq v` returns `< 2q` congruent to `v · w (mod q)`. -/
theorem mulShoup_spec (q w wq v : UInt64)
    (hqPos : 0 < q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (_hw : w.toNat < q.toNat) (hwq : wq.toNat = (w.toNat * 2 ^ 64) / q.toNat) :
    (mulShoup q w wq v).toNat < 2 * q.toNat ∧
    (mulShoup q w wq v).toNat % q.toNat = (v.toNat * w.toNat) % q.toNat := by
  have hvLt := UInt64.toNat_lt v
  have hwide := mulWide_spec v wq
  have hloLt := UInt64.toNat_lt (mulWideLo v wq)
  let quo := (mulWideHi v wq).toNat
  -- Upper bound: quo * q ≤ v * w
  have hdmW := Nat.div_add_mod (w.toNat * 2 ^ 64) q.toNat
  have hmodW := Nat.mod_lt (w.toNat * 2 ^ 64) hqPos
  have hwqLe : wq.toNat * q.toNat ≤ w.toNat * 2 ^ 64 := by
    rw [hwq, Nat.mul_comm]; omega
  have hquoLe : quo * 2 ^ 64 ≤ v.toNat * wq.toNat := by dsimp only [quo]; omega
  have hloBound : quo * q.toNat ≤ v.toNat * w.toNat := by
    have h1 : (quo * q.toNat) * 2 ^ 64 ≤ (v.toNat * w.toNat) * 2 ^ 64 := by
      calc (quo * q.toNat) * 2 ^ 64
          = (quo * 2 ^ 64) * q.toNat := by ac_rfl
        _ ≤ (v.toNat * wq.toNat) * q.toNat := Nat.mul_le_mul_right _ hquoLe
        _ = v.toNat * (wq.toNat * q.toNat) := Nat.mul_assoc ..
        _ ≤ v.toNat * (w.toNat * 2 ^ 64) := Nat.mul_le_mul_left _ hwqLe
        _ = (v.toNat * w.toNat) * 2 ^ 64 := (Nat.mul_assoc ..).symm
    exact Nat.le_of_mul_le_mul_right h1 (by decide : 0 < 2 ^ 64)
  -- Lower bound: v * w < (quo + 2) * q
  have hquoHi : v.toNat * wq.toNat < (quo + 1) * 2 ^ 64 := by
    dsimp only [quo]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hwqHi : w.toNat * 2 ^ 64 < (wq.toNat + 1) * q.toNat := by
    rw [hwq, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ q.toNat]; omega
  have hhiBound : v.toNat * w.toNat < (quo + 2) * q.toNat := by
    have h1 : (v.toNat * w.toNat) * 2 ^ 64 < ((quo + 2) * q.toNat) * 2 ^ 64 := by
      have hvq : v.toNat * q.toNat < 2 ^ 64 * q.toNat := Nat.mul_lt_mul_of_pos_right hvLt hqPos
      calc (v.toNat * w.toNat) * 2 ^ 64
          = v.toNat * (w.toNat * 2 ^ 64) := Nat.mul_assoc ..
        _ ≤ v.toNat * (wq.toNat * q.toNat + q.toNat) :=
            Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.one_mul] at hwqHi; exact Nat.le_of_lt hwqHi)
        _ = (v.toNat * wq.toNat) * q.toNat + v.toNat * q.toNat := by
            rw [Nat.mul_add, Nat.mul_assoc]
        _ < ((quo + 1) * 2 ^ 64) * q.toNat + 2 ^ 64 * q.toNat :=
            Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hquoHi hqPos) hvq
        _ = ((quo + 2) * q.toNat) * 2 ^ 64 := by
            rw [Nat.mul_right_comm (quo + 1) (2 ^ 64) q.toNat, Nat.mul_comm (2 ^ 64) q.toNat,
              ← Nat.add_mul, show (quo + 1) * q.toNat + q.toNat = (quo + 2) * q.toNat by
                rw [show quo + 2 = (quo + 1) + 1 by omega, Nat.add_mul (quo + 1) 1, Nat.one_mul]]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hdiffLt : v.toNat * w.toNat - quo * q.toNat < 2 * q.toNat := by
    rw [Nat.add_mul] at hhiBound; omega
  -- UInt64 subtraction computes exact (v * w - quo * q) mod 2^64 = v * w - quo * q
  unfold mulShoup
  dsimp only
  have huEq : (v * w - mulWideHi v wq * q).toNat = v.toNat * w.toNat - quo * q.toNat := by
    rw [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_mul]
    let A := v.toNat * w.toNat
    let B := quo * q.toNat
    change (2 ^ 64 - B % 2 ^ 64 + A % 2 ^ 64) % 2 ^ 64 = A - B
    have hAB : B ≤ A := hloBound
    have hDlt : A - B < 2 ^ 64 := by omega
    have hAmod := Nat.div_add_mod A (2 ^ 64)
    have hBmod := Nat.div_add_mod B (2 ^ 64)
    have hBmLt : B % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt B (by decide)
    have hAmLt : A % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt A (by decide)
    have hsubEq : (2 ^ 64 - B % 2 ^ 64 + A % 2 ^ 64) % 2 ^ 64 = (A - B) % 2 ^ 64 := by
      have hdivGe : B / 2 ^ 64 ≤ A / 2 ^ 64 := Nat.div_le_div_right hAB
      by_cases hleM : B % 2 ^ 64 ≤ A % 2 ^ 64
      · have h1 : 2 ^ 64 - B % 2 ^ 64 + A % 2 ^ 64 = (A % 2 ^ 64 - B % 2 ^ 64) + 2 ^ 64 := by omega
        have h2 : A - B = (A % 2 ^ 64 - B % 2 ^ 64) + (A / 2 ^ 64 - B / 2 ^ 64) * 2 ^ 64 := by
          rw [Nat.sub_mul, Nat.mul_comm (A / 2 ^ 64), Nat.mul_comm (B / 2 ^ 64)]; omega
        rw [h1, h2, Nat.add_mod_right, Nat.add_mul_mod_self_right]
      · have hdivGt : B / 2 ^ 64 + 1 ≤ A / 2 ^ 64 := by
          by_cases heqD : A / 2 ^ 64 = B / 2 ^ 64
          · rw [heqD] at hAmod; omega
          · omega
        have h2 : A - B = (2 ^ 64 - B % 2 ^ 64 + A % 2 ^ 64) +
            (A / 2 ^ 64 - B / 2 ^ 64 - 1) * 2 ^ 64 := by
          rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul,
              Nat.mul_comm (A / 2 ^ 64), Nat.mul_comm (B / 2 ^ 64)]
          have : (B / 2 ^ 64 + 1) * 2 ^ 64 ≤ A / 2 ^ 64 * 2 ^ 64 :=
            Nat.mul_le_mul_right _ hdivGt
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (B / 2 ^ 64), Nat.mul_comm (A / 2 ^ 64)] at this
          omega
        rw [h2, Nat.add_mul_mod_self_right]
    rw [hsubEq, Nat.mod_eq_of_lt hDlt]
  rw [huEq]
  refine ⟨hdiffLt, ?_⟩
  have hback : v.toNat * w.toNat = (v.toNat * w.toNat - quo * q.toNat) + quo * q.toNat := by omega
  conv => rhs; rw [hback]
  rw [Nat.add_mul_mod_self_right]

/-- **Exact Shoup quotient specification** via `IxMP.Mpn.div_limb`. -/
theorem shoupQ_spec (q qNorm qRecip w : UInt64)
    (hqLo : 2 ^ 61 ≤ q.toNat) (hqHi : q.toNat < 2 ^ 62)
    (hqNorm : qNorm.toNat = 4 * q.toNat)
    (hr1 : qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat < 2 ^ 128)
    (hr2 : 2 ^ 128 ≤ qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat + qNorm.toNat)
    (hw : w.toNat < q.toNat) :
    (shoupQ qNorm qRecip w).toNat = (w.toNat * 2 ^ 64) / q.toNat := by
  have hp64 := pow2_64_eq
  have hp62 := pow2_62_eq
  have hp61 := pow2_61_eq
  have hsh : (w <<< 2).toNat = 4 * w.toNat := by
    rw [UInt64.toNat_shiftLeft]
    have h2 : (2 : UInt64).toNat % 64 = 2 := by decide
    rw [h2, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hdl := IxMP.Mpn.div_limb qNorm qRecip (w <<< 2) 0 (by omega) hr1 hr2 (by rw [hsh, hqNorm]; omega)
  obtain ⟨heq, hrem⟩ := hdl
  rw [hsh, hqNorm, UInt64.toNat_zero, Nat.add_zero] at heq
  rw [hqNorm] at hrem
  unfold shoupQ
  let Q := (IxMP.Mpn.divQ qNorm qRecip (w <<< 2) 0).toNat
  let R := (IxMP.Mpn.divR qNorm qRecip (w <<< 2) 0).toNat
  change Q = (w.toNat * 2 ^ 64) / q.toNat
  have h4div : 4 * (Q * q.toNat) + R = 4 * (w.toNat * 2 ^ 64) := by
    calc 4 * (Q * q.toNat) + R = Q * (4 * q.toNat) + R := by congr 1; ac_rfl
      _ = 4 * w.toNat * 2 ^ 64 := heq
      _ = 4 * (w.toNat * 2 ^ 64) := Nat.mul_assoc ..
  have hR4 : R / 4 < q.toNat := by omega
  have hRmod : R % 4 = 0 := by omega
  have hmain : Q * q.toNat + R / 4 = w.toNat * 2 ^ 64 := by omega
  have hdm := Nat.div_add_mod (w.toNat * 2 ^ 64) q.toNat
  have hmod := Nat.mod_lt (w.toNat * 2 ^ 64) (by omega : 0 < q.toNat)
  have hqcomm : q.toNat * ((w.toNat * 2 ^ 64) / q.toNat) = ((w.toNat * 2 ^ 64) / q.toNat) * q.toNat :=
    Nat.mul_comm ..
  by_cases heqQ : Q = (w.toNat * 2 ^ 64) / q.toNat
  · exact heqQ
  · exfalso
    rcases Nat.lt_or_gt_of_ne heqQ with hlt | hgt
    · have : (Q + 1) * q.toNat ≤ ((w.toNat * 2 ^ 64) / q.toNat) * q.toNat :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : ((w.toNat * 2 ^ 64) / q.toNat + 1) * q.toNat ≤ Q * q.toNat :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- **Branchless sub-Montgomery multiplication specification**: for `4q < 2^64`,
`q · qInv ≡ 1 (mod 2^64)`, `a < 2q`, `b < 2q`, returns `r < 2q` with `r · 2^64 ≡ a · b (mod q)`. -/
theorem mulMont_spec (q qInv a b : UInt64)
    (hqPos : 0 < q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hinv : (q.toNat * qInv.toNat) % 2 ^ 64 = 1)
    (ha : a.toNat < 2 * q.toNat) (hb : b.toNat < 2 * q.toNat) :
    (mulMont q qInv a b).toNat < 2 * q.toNat ∧
    ((mulMont q qInv a b).toNat * 2 ^ 64) % q.toNat = (a.toNat * b.toNat) % q.toNat := by
  have hp64 := pow2_64_eq
  unfold mulMont
  dsimp only
  let lo := mulWideLo a b
  let hi := mulWideHi a b
  let m := lo * qInv
  let t := mulWideHi m q
  change (hi + q - t).toNat < 2 * q.toNat ∧ ((hi + q - t).toNat * 2 ^ 64) % q.toNat = (a.toNat * b.toNat) % q.toNat
  have hab := mulWide_spec a b
  have hmq := mulWide_spec m q
  have hloLt := UInt64.toNat_lt lo
  have hmLt := UInt64.toNat_lt m
  have hmloLt := UInt64.toNat_lt (mulWideLo m q)
  have hhiLt : hi.toNat < q.toNat := by
    have hmul : a.toNat * b.toNat < (2 * q.toNat) * (2 * q.toNat) := Nat.mul_lt_mul_of_lt_of_lt ha hb
    have h2 : (2 * q.toNat) * (2 * q.toNat) < q.toNat * 2 ^ 64 := by
      have : (2 * q.toNat) * (2 * q.toNat) = q.toNat * (4 * q.toNat) := by ac_rfl
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hq4 hqPos
    have hle : hi.toNat * 2 ^ 64 ≤ a.toNat * b.toNat := by dsimp only [hi]; omega
    have hlt : hi.toNat * 2 ^ 64 < q.toNat * 2 ^ 64 := Nat.lt_of_le_of_lt hle (Nat.lt_trans hmul h2)
    exact Nat.lt_of_mul_lt_mul_right hlt
  have htLt : t.toNat < q.toNat := by
    have h1 : t.toNat * 2 ^ 64 ≤ m.toNat * q.toNat := by dsimp only [t]; omega
    have h2 : m.toNat * q.toNat < 2 ^ 64 * q.toNat := Nat.mul_lt_mul_of_pos_right hmLt hqPos
    have h3 : t.toNat * 2 ^ 64 < q.toNat * 2 ^ 64 := by rw [Nat.mul_comm q.toNat]; exact Nat.lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3
  have hmloEq : (mulWideLo m q).toNat = lo.toNat := by
    have hmMod : (m.toNat * q.toNat) % 2 ^ 64 = lo.toNat := by
      have hmDef : m.toNat = (lo.toNat * qInv.toNat) % 2 ^ 64 := UInt64.toNat_mul lo qInv
      calc (m.toNat * q.toNat) % 2 ^ 64
          = ((lo.toNat * qInv.toNat) * q.toNat) % 2 ^ 64 := by
              rw [hmDef, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (lo.toNat * (q.toNat * qInv.toNat)) % 2 ^ 64 := by congr 1; ac_rfl
        _ = (lo.toNat * ((q.toNat * qInv.toNat) % 2 ^ 64)) % 2 ^ 64 := by
              rw [Nat.mul_mod lo.toNat (q.toNat * qInv.toNat),
                  Nat.mul_mod lo.toNat ((q.toNat * qInv.toNat) % 2 ^ 64), Nat.mod_mod]
        _ = lo.toNat % 2 ^ 64 := by rw [hinv, Nat.mul_one]
        _ = lo.toNat := Nat.mod_eq_of_lt hloLt
    have hmqMod : (m.toNat * q.toNat) % 2 ^ 64 = (mulWideLo m q).toNat := by
      rw [← hmq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmloLt]
    exact hmqMod.symm.trans hmMod
  have hadd : (hi + q).toNat = hi.toNat + q.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hres : (hi + q - t).toNat = hi.toNat + q.toNat - t.toNat := by
    rw [UInt64.toNat_sub, hadd]
    have : 2 ^ 64 - t.toNat + (hi.toNat + q.toNat) = (hi.toNat + q.toNat - t.toNat) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hres]
  refine ⟨by omega, ?_⟩
  have hid : (hi.toNat + q.toNat - t.toNat) * 2 ^ 64 + m.toNat * q.toNat =
      a.toNat * b.toNat + 2 ^ 64 * q.toNat := by
    have hsub : (hi.toNat + q.toNat - t.toNat) * 2 ^ 64 + t.toNat * 2 ^ 64 =
        (hi.toNat + q.toNat) * 2 ^ 64 := by
      rw [← Nat.add_mul]; congr 1; omega
    have hmq' : lo.toNat + t.toNat * 2 ^ 64 = m.toNat * q.toNat := by
      dsimp only [t]; rw [← hmloEq]; exact hmq
    have hab' : lo.toNat + hi.toNat * 2 ^ 64 = a.toNat * b.toNat := hab
    have h1 : (hi.toNat + q.toNat) * 2 ^ 64 = hi.toNat * 2 ^ 64 + 2 ^ 64 * q.toNat := by
      rw [Nat.add_mul, Nat.mul_comm q.toNat]
    calc (hi.toNat + q.toNat - t.toNat) * 2 ^ 64 + m.toNat * q.toNat
        = (hi.toNat + q.toNat - t.toNat) * 2 ^ 64 + (lo.toNat + t.toNat * 2 ^ 64) := by rw [hmq']
      _ = lo.toNat + ((hi.toNat + q.toNat - t.toNat) * 2 ^ 64 + t.toNat * 2 ^ 64) := by
            rw [Nat.add_left_comm]
      _ = lo.toNat + (hi.toNat * 2 ^ 64 + 2 ^ 64 * q.toNat) := by rw [hsub, h1]
      _ = (lo.toNat + hi.toNat * 2 ^ 64) + 2 ^ 64 * q.toNat := (Nat.add_assoc ..).symm
      _ = a.toNat * b.toNat + 2 ^ 64 * q.toNat := by rw [hab']
  have hmod1 := congrArg (· % q.toNat) hid
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hmod1
  exact hmod1

/-- **4-instruction branchless `UInt64 → [0, 2q)` reduction specification**. -/
theorem reduceLimbQ_spec (q qInv125 x : UInt64)
    (hqLo : 2 ^ 61 ≤ q.toNat) (hqHi : q.toNat < 2 ^ 62)
    (hinv125 : qInv125.toNat = 2 ^ 125 / q.toNat) :
    (reduceLimbQ q qInv125 x).toNat < 2 * q.toNat ∧
    (reduceLimbQ q qInv125 x).toNat % q.toNat = x.toNat % q.toNat := by
  have hp64 := pow2_64_eq
  have hp62 := pow2_62_eq
  have hp61 := pow2_61_eq
  have hxLt := UInt64.toNat_lt x
  have hwide := mulWide_spec x qInv125
  have hloLt := UInt64.toNat_lt (mulWideLo x qInv125)
  unfold reduceLimbQ
  dsimp only
  let quoU := (mulWideHi x qInv125) >>> 61
  change (x - quoU * q).toNat < 2 * q.toNat ∧ (x - quoU * q).toNat % q.toNat = x.toNat % q.toNat
  have hquoEq : quoU.toNat = (mulWideHi x qInv125).toNat / 2 ^ 61 := by
    dsimp only [quoU]
    rw [UInt64.toNat_shiftRight]
    have : (61 : UInt64).toNat % 64 = 61 := by decide
    rw [this, Nat.shiftRight_eq_div_pow]
  have h125 : (2 : Nat) ^ 125 = 2 ^ 61 * 2 ^ 64 := by rw [← Nat.pow_add]
  have hquoLe125 : quoU.toNat * 2 ^ 125 ≤ x.toNat * qInv125.toNat := by
    have h1 : quoU.toNat * 2 ^ 61 ≤ (mulWideHi x qInv125).toNat := by
      rw [hquoEq, Nat.mul_comm]; exact Nat.mul_div_le _ _
    have h2 := Nat.mul_le_mul_right (2 ^ 64) h1
    rw [Nat.mul_assoc, ← h125] at h2
    exact Nat.le_trans h2 (by rw [← hwide]; exact Nat.le_add_left _ _)
  have hquoHi125 : x.toNat * qInv125.toNat < (quoU.toNat + 1) * 2 ^ 125 := by
    have h1 : (mulWideHi x qInv125).toNat < (quoU.toNat + 1) * 2 ^ 61 := by
      rw [hquoEq, Nat.add_mul, Nat.one_mul]
      have hdm := Nat.div_add_mod (mulWideHi x qInv125).toNat (2 ^ 61)
      have hlt := Nat.mod_lt (mulWideHi x qInv125).toNat (by decide : 0 < 2 ^ 61)
      rw [Nat.mul_comm (2 ^ 61)] at hdm; omega
    have h2 : (mulWideHi x qInv125).toNat * 2 ^ 64 + 2 ^ 64 ≤ (quoU.toNat + 1) * 2 ^ 125 := by
      have hm := Nat.mul_le_mul_right (2 ^ 64) (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul, Nat.mul_assoc (quoU.toNat + 1), ← h125] at hm
      exact hm
    have hlt3 : (mulWideLo x qInv125).toNat + (mulWideHi x qInv125).toNat * 2 ^ 64 <
        2 ^ 64 + (mulWideHi x qInv125).toNat * 2 ^ 64 := Nat.add_lt_add_right hloLt _
    rw [hwide, Nat.add_comm (2 ^ 64)] at hlt3
    exact Nat.lt_of_lt_of_le hlt3 h2
  have hqInvLe : qInv125.toNat * q.toNat ≤ 2 ^ 125 := by
    rw [hinv125, Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hqInvHi : 2 ^ 125 < (qInv125.toNat + 1) * q.toNat := by
    rw [hinv125, Nat.add_mul, Nat.one_mul]
    have hdm := Nat.div_add_mod (2 ^ 125) q.toNat
    have hlt := Nat.mod_lt (2 ^ 125) (by omega : 0 < q.toNat)
    rw [Nat.mul_comm q.toNat] at hdm; omega
  have hloBound : quoU.toNat * q.toNat ≤ x.toNat := by
    have h1 : (quoU.toNat * q.toNat) * 2 ^ 125 ≤ x.toNat * 2 ^ 125 := by
      calc (quoU.toNat * q.toNat) * 2 ^ 125
          = (quoU.toNat * 2 ^ 125) * q.toNat := by rw [Nat.mul_right_comm]
        _ ≤ (x.toNat * qInv125.toNat) * q.toNat := Nat.mul_le_mul_right _ hquoLe125
        _ = x.toNat * (qInv125.toNat * q.toNat) := Nat.mul_assoc ..
        _ ≤ x.toNat * 2 ^ 125 := Nat.mul_le_mul_left _ hqInvLe
    exact Nat.le_of_mul_le_mul_right h1 (by decide : 0 < 2 ^ 125)
  have hhiBound : x.toNat < (quoU.toNat + 2) * q.toNat := by
    have h1 : x.toNat * 2 ^ 125 < ((quoU.toNat + 2) * q.toNat) * 2 ^ 125 := by
      have hxq : x.toNat * q.toNat < 2 ^ 125 * q.toNat :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_trans hxLt (by decide : 2 ^ 64 < 2 ^ 125)) (by omega)
      calc x.toNat * 2 ^ 125
          ≤ x.toNat * (qInv125.toNat * q.toNat + q.toNat) :=
            Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.one_mul] at hqInvHi; exact Nat.le_of_lt hqInvHi)
        _ = (x.toNat * qInv125.toNat) * q.toNat + x.toNat * q.toNat := by
            rw [Nat.mul_add, Nat.mul_assoc]
        _ < ((quoU.toNat + 1) * 2 ^ 125) * q.toNat + 2 ^ 125 * q.toNat :=
            Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hquoHi125 (by omega)) hxq
        _ = ((quoU.toNat + 2) * q.toNat) * 2 ^ 125 := by
            rw [Nat.mul_right_comm (quoU.toNat + 1) (2 ^ 125) q.toNat, Nat.mul_comm (2 ^ 125) q.toNat,
              ← Nat.add_mul, show (quoU.toNat + 1) * q.toNat + q.toNat = (quoU.toNat + 2) * q.toNat by
                rw [show quoU.toNat + 2 = (quoU.toNat + 1) + 1 by omega, Nat.add_mul (quoU.toNat + 1) 1, Nat.one_mul]]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hmulNoOv : (quoU * q).toNat = quoU.toNat * q.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hres : (x - quoU * q).toNat = x.toNat - quoU.toNat * q.toNat := by
    rw [UInt64.toNat_sub, hmulNoOv]
    have : 2 ^ 64 - quoU.toNat * q.toNat + x.toNat = (x.toNat - quoU.toNat * q.toNat) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hres]
  refine ⟨by rw [Nat.add_mul] at hhiBound; omega, ?_⟩
  have hback : x.toNat = (x.toNat - quoU.toNat * q.toNat) + quoU.toNat * q.toNat := by omega
  conv => rhs; rw [hback]
  rw [Nat.add_mul_mod_self_right]

theorem sqrNShoup_spec (q qNorm qRecip x : UInt64) (steps : Nat)
    (hqLo : 2 ^ 61 ≤ q.toNat) (hqHi : q.toNat < 2 ^ 62)
    (hqNorm : qNorm.toNat = 4 * q.toNat)
    (hr1 : qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat < 2 ^ 128)
    (hr2 : 2 ^ 128 ≤ qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat + qNorm.toNat)
    (hx : x.toNat < 2 * q.toNat) :
    (sqrNShoup q qNorm qRecip x steps).toNat < q.toNat ∧
    (sqrNShoup q qNorm qRecip x steps).toNat = x.toNat ^ (2 ^ steps) % q.toNat := by
  have hp64 := pow2_64_eq
  have hp62 := pow2_62_eq
  have hp61 := pow2_61_eq
  induction steps generalizing x with
  | zero =>
    unfold sqrNShoup
    have ⟨hlt, heq⟩ := canonQ_spec q x (by omega) hx
    rw [Nat.pow_zero, Nat.pow_one]
    exact ⟨hlt, heq⟩
  | succ s' ih =>
    unfold sqrNShoup
    dsimp only
    have ⟨hxcLt, hxcEq⟩ := canonQ_spec q x (by omega) hx
    have hxq := shoupQ_spec q qNorm qRecip (canonQ q x) hqLo hqHi hqNorm hr1 hr2 hxcLt
    have ⟨hmLt, hmMod⟩ := mulShoup_spec q (canonQ q x) (shoupQ qNorm qRecip (canonQ q x)) (canonQ q x)
      (by omega) (by omega) hxcLt hxq
    have ⟨hcLt, hcEq⟩ := canonQ_spec q (mulShoup q (canonQ q x) (shoupQ qNorm qRecip (canonQ q x)) (canonQ q x)) (by omega) hmLt
    have ⟨rLt, rEq⟩ := ih (canonQ q (mulShoup q (canonQ q x) (shoupQ qNorm qRecip (canonQ q x)) (canonQ q x))) (by omega)
    refine ⟨rLt, ?_⟩
    rw [rEq, hcEq, hmMod, hxcEq]
    calc ((x.toNat % q.toNat * (x.toNat % q.toNat)) % q.toNat) ^ (2 ^ s') % q.toNat
        = (x.toNat * x.toNat % q.toNat) ^ (2 ^ s') % q.toNat := by
            rw [← Nat.mul_mod x.toNat x.toNat q.toNat]
      _ = (x.toNat * x.toNat) ^ (2 ^ s') % q.toNat := (Nat.pow_mod ..).symm
      _ = (x.toNat ^ 2) ^ (2 ^ s') % q.toNat := by rw [Nat.pow_two]
      _ = x.toNat ^ (2 * 2 ^ s') % q.toNat := by rw [← Nat.pow_mul]
      _ = x.toNat ^ (2 ^ (s' + 1)) % q.toNat := by rw [Nat.pow_succ, Nat.mul_comm]

theorem mulInv2PowLoop_spec (q inv2 inv2q acc : UInt64) (k : Nat)
    (hqPos : 0 < q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hinv2Lt : inv2.toNat < q.toNat)
    (hinv2q : inv2q.toNat = (inv2.toNat * 2 ^ 64) / q.toNat)
    (hinv2 : (2 * inv2.toNat) % q.toNat = 1)
    (hacc : acc.toNat < 2 * q.toNat) :
    (mulInv2PowLoop q inv2 inv2q acc k).toNat < q.toNat ∧
    (2 ^ k * (mulInv2PowLoop q inv2 inv2q acc k).toNat) % q.toNat = acc.toNat % q.toNat := by
  induction k generalizing acc with
  | zero =>
    unfold mulInv2PowLoop
    have ⟨hlt, heq⟩ := canonQ_spec q acc (by omega) hacc
    refine ⟨hlt, ?_⟩
    rw [Nat.pow_zero, Nat.one_mul, heq, Nat.mod_mod]
  | succ k' ih =>
    unfold mulInv2PowLoop
    have ⟨hmLt, hmMod⟩ := mulShoup_spec q inv2 inv2q acc hqPos hq4 hinv2Lt hinv2q
    have ⟨hcLt, hcEq⟩ := canonQ_spec q (mulShoup q inv2 inv2q acc) (by omega) hmLt
    have ⟨rLt, rEq⟩ := ih (canonQ q (mulShoup q inv2 inv2q acc)) (by omega)
    refine ⟨rLt, ?_⟩
    have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    calc (2 ^ (k' + 1) * (mulInv2PowLoop q inv2 inv2q (canonQ q (mulShoup q inv2 inv2q acc)) k').toNat) % q.toNat
        = (2 * (2 ^ k' * (mulInv2PowLoop q inv2 inv2q (canonQ q (mulShoup q inv2 inv2q acc)) k').toNat)) % q.toNat := by
            rw [hpow, Nat.mul_assoc]
      _ = (2 * ((2 ^ k' * (mulInv2PowLoop q inv2 inv2q (canonQ q (mulShoup q inv2 inv2q acc)) k').toNat) % q.toNat)) % q.toNat := by
            rw [Nat.mul_mod 2, Nat.mul_mod 2 (_ % q.toNat), Nat.mod_mod]
      _ = (2 * ((canonQ q (mulShoup q inv2 inv2q acc)).toNat % q.toNat)) % q.toNat := by rw [rEq]
      _ = (2 * ((acc.toNat * inv2.toNat) % q.toNat)) % q.toNat := by rw [hcEq, Nat.mod_mod, hmMod]
      _ = (2 * (acc.toNat * inv2.toNat)) % q.toNat := by
            rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((2 * inv2.toNat) * acc.toNat) % q.toNat := by congr 1; ac_rfl
      _ = ((2 * inv2.toNat % q.toNat) * acc.toNat) % q.toNat := by
            rw [Nat.mul_mod (2 * inv2.toNat % q.toNat), Nat.mod_mod, ← Nat.mul_mod]
      _ = acc.toNat % q.toNat := by rw [hinv2, Nat.one_mul]

theorem scaleMontInvN_spec (q qNorm qRecip r1ModQ inv2 : UInt64) (k : Nat)
    (hqLo : 2 ^ 61 ≤ q.toNat) (hqHi : q.toNat < 2 ^ 62)
    (hqNorm : qNorm.toNat = 4 * q.toNat)
    (hr1 : qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat < 2 ^ 128)
    (hr2 : 2 ^ 128 ≤ qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat + qNorm.toNat)
    (hr1Mod : r1ModQ.toNat = 2 ^ 64 % q.toNat)
    (hinv2Lt : inv2.toNat < q.toNat) (hinv2 : (2 * inv2.toNat) % q.toNat = 1) :
    (scaleMontInvN q qNorm qRecip r1ModQ inv2 k).toNat < q.toNat ∧
    (2 ^ k * (scaleMontInvN q qNorm qRecip r1ModQ inv2 k).toNat) % q.toNat = 2 ^ 64 % q.toNat := by
  have hp64 := pow2_64_eq
  have hp62 := pow2_62_eq
  have hp61 := pow2_61_eq
  unfold scaleMontInvN
  have hinv2q := shoupQ_spec q qNorm qRecip inv2 hqLo hqHi hqNorm hr1 hr2 hinv2Lt
  have hr1Lt : r1ModQ.toNat < 2 * q.toNat := by
    have := Nat.mod_lt (2 ^ 64) (by omega : 0 < q.toNat); omega
  have ⟨hlt, heq⟩ := mulInv2PowLoop_spec q inv2 _ r1ModQ k (by omega) (by omega) hinv2Lt hinv2q hinv2 hr1Lt
  refine ⟨hlt, ?_⟩
  rw [heq, hr1Mod, Nat.mod_mod]

/-! ## Section 2: Primes `q₁, q₂, q₃`, Primitive Roots, and Exact 3-Prime Garner CRT -/

abbrev Q1 : Nat := 2485986994308513793
abbrev Q2 : Nat := 3188548536178311169
abbrev Q3 : Nat := 4134304457926115329

/-- Helper structure bundling verified parameter facts for a 62-bit Proth prime. -/
structure PrimeQParams (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip r1ModQ inv2 w32 iw32 : UInt64) : Prop where
  hqLo : 2 ^ 61 ≤ q.toNat
  hqHi : q.toNat < 2 ^ 62
  hqOdd : q.toNat % 2 = 1
  hq2 : q2.toNat = 2 * q.toNat
  hqNorm : qNorm.toNat = 4 * q.toNat
  hr1 : qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat < 2 ^ 128
  hr2 : 2 ^ 128 ≤ qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat + qNorm.toNat
  hqInv : (q.toNat * qInv.toNat) % 2 ^ 64 = 1
  hqInv125 : qInv125.toNat = 2 ^ 125 / q.toNat
  hr1Mod : r1ModQ.toNat = 2 ^ 64 % q.toNat
  hinv2Lt : inv2.toNat < q.toNat
  hinv2 : (2 * inv2.toNat) % q.toNat = 1
  hwLt : w32.toNat < q.toNat
  hiwLt : iw32.toNat < q.toNat
  hJLt : J.toNat < q.toNat
  hiJLt : iJ.toNat < q.toNat
  hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat
  hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat
  hwHalf : w32.toNat ^ (2 ^ 31) % q.toNat = q.toNat - 1
  hwInv : (w32.toNat * iw32.toNat) % q.toNat = 1
  hJEq : w32.toNat ^ (2 ^ 30) % q.toNat = J.toNat
  hiJEq : iw32.toNat ^ (2 ^ 30) % q.toNat = iJ.toNat

theorem q1_params :
    PrimeQParams q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip r1ModQ1 inv2Q1 w1 iw1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, by decide, ?_, ?_⟩
  · rw [← sqPowMod_eq q1.toNat w1.toNat 31]; decide
  · rw [← sqPowMod_eq q1.toNat w1.toNat 30]; decide
  · rw [← sqPowMod_eq q1.toNat iw1.toNat 30]; decide

theorem q2_params :
    PrimeQParams q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip r1ModQ2 inv2Q2 w2 iw2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, by decide, ?_, ?_⟩
  · rw [← sqPowMod_eq q2.toNat w2.toNat 31]; decide
  · rw [← sqPowMod_eq q2.toNat w2.toNat 30]; decide
  · rw [← sqPowMod_eq q2.toNat iw2.toNat 30]; decide

theorem q3_params :
    PrimeQParams q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip r1ModQ3 inv2Q3 w3 iw3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, by decide, ?_, ?_⟩
  · rw [← sqPowMod_eq q3.toNat w3.toNat 31]; decide
  · rw [← sqPowMod_eq q3.toNat w3.toNat 30]; decide
  · rw [← sqPowMod_eq q3.toNat iw3.toNat 30]; decide

private def q1Factors : List Nat := List.replicate 55 2 ++ [3, 23]
private def q2Factors : List Nat := List.replicate 54 2 ++ [3, 59]
private def q3Factors : List Nat := List.replicate 53 2 ++ [3, 3, 3, 17]

theorem q1_primRoot : HasPrimRoot Q1 5 := by
  apply hasPrimRoot_of_factors Q1 5 q1Factors (by decide) (by decide)
  · intro r hr
    simp only [q1Factors, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨_, rfl⟩ | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert Q1 5 (Q1 - 1) 1
      [(2, 25), (2, 156326295727231226), (8, 485722980378757198), (0, 752456758723633476),
       (0, 1758630770602462862), (0, 851818472244183051), (0, 67309198275803163),
       (0, 156391628899078668), (0, 1889338009012904600), (0, 684682611306744311),
       (0, 302511727560153733), (0, 1943462128093967450), (0, 509831636460362503),
       (0, 45769159862393932), (0, 60870063617853085), (0, 1)]
      (by decide) rfl
  · intro r hr
    simp only [q1Factors, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨_, rfl⟩ | rfl | rfl
    · have h := pow_mod_eq_of_cert Q1 5 ((Q1 - 1) / 2) 2485986994308513792
        [(1, 5), (1, 762939453125), (4, 1662021815730718504), (0, 852064576546073427),
         (0, 2189737945779397792), (0, 1697697269155913431), (0, 2097675049961813413),
         (0, 1799551643166740869), (0, 435547557718874362), (0, 2038582162183299541),
         (0, 686262854678515387), (0, 1553301169558193652), (0, 666989703624419397),
         (0, 812885794693474621), (0, 2197303492040802175), (0, 2485986994308513792)]
        (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert Q1 5 ((Q1 - 1) / 3) 2382658856445012066
        [(11, 48828125), (8, 1576274374701128146), (0, 1445413576947188027),
         (0, 707659713658297547), (0, 1735863773711578500), (0, 887625398541494018),
         (0, 1006821096361048884), (0, 2270117307893366854), (0, 2392087364020706810),
         (0, 2030258840969109217), (0, 1983633174751618720), (0, 1839370449801872890),
         (0, 2113423931304686667), (0, 1675621870777831164), (0, 2382658856445012066)]
        (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert Q1 5 ((Q1 - 1) / 23) 1985457890148362922
        [(1, 5), (8, 59604644775390625), (0, 1061116331746418736), (0, 1597093827601569623),
         (0, 1052182957118711499), (0, 2044537269358868181), (0, 2357803692106212561),
         (0, 1301357412425520019), (0, 1263300860833007876), (0, 757104868667933128),
         (0, 1208321253829337274), (0, 1962481283831245392), (0, 748139532257661351),
         (0, 2027290451350631716), (0, 1985457890148362922)]
        (by decide) rfl
      rw [h]; decide

theorem q1_prime : IsPrime Q1 := isPrime_of_primRoot q1_primRoot

theorem q2_primRoot : HasPrimRoot Q2 7 := by
  apply hasPrimRoot_of_factors Q2 7 q2Factors (by decide) (by decide)
  · intro r hr
    simp only [q2Factors, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨_, rfl⟩ | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert Q2 7 (Q2 - 1) 1
      [(2, 49), (12, 1861492671548600155), (4, 633230020169434199), (0, 3002119894879246554),
       (0, 689227311532166999), (0, 2016295256825281177), (0, 1940021788394269760),
       (0, 433691934993019482), (0, 1473236311807111192), (0, 1785209434269927196),
       (0, 988177103167403853), (0, 1121430225394413885), (0, 1191135205875166670),
       (0, 2294881955241180793), (0, 2668842643601374639), (0, 1)]
      (by decide) rfl
  · intro r hr
    simp only [q2Factors, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨_, rfl⟩ | rfl | rfl
    · have h := pow_mod_eq_of_cert Q2 7 ((Q2 - 1) / 2) 3188548536178311168
        [(1, 7), (6, 721272512404676880), (2, 1591388240081876500), (0, 615198898663023003),
         (0, 1541605095774767555), (0, 2974603619419555829), (0, 2610525309729508361),
         (0, 1799691488201710893), (0, 2935555452304311827), (0, 1116796880536606025),
         (0, 2825249793432047220), (0, 628946966151281775), (0, 2412511814715744372),
         (0, 1401690236241736924), (0, 2249629573652153306), (0, 3188548536178311168)]
        (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert Q2 7 ((Q2 - 1) / 3) 3037924844585747336
        [(14, 678223072849), (12, 2242099133289581561), (0, 3095192292416748787),
         (0, 2958394121458421444), (0, 936320594230244295), (0, 2287255732013947927),
         (0, 910032518977004011), (0, 1997727681074678387), (0, 2606308593851035372),
         (0, 766005376211769787), (0, 886594178718041752), (0, 2682712879769311929),
         (0, 600456928242275323), (0, 3044752535954792564), (0, 3037924844585747336)]
        (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert Q2 7 ((Q2 - 1) / 59) 2808621357320302368
        [(12, 13841287201), (0, 1011293528117896334), (0, 1606021298620601944),
         (0, 1745883022315689646), (0, 330137879527168539), (0, 775189783315283388),
         (0, 382339812685340036), (0, 3040175368443357863), (0, 1172263667467565980),
         (0, 1546934940362939238), (0, 1704109315309831139), (0, 2530230311803332299),
         (0, 330133648917575643), (0, 2808621357320302368)]
        (by decide) rfl
      rw [h]; decide

theorem q2_prime : IsPrime Q2 := isPrime_of_primRoot q2_primRoot

theorem q3_primRoot : HasPrimRoot Q3 7 := by
  apply hasPrimRoot_of_factors Q3 7 q3Factors (by decide) (by decide)
  · intro r hr
    simp only [q3Factors, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert Q3 7 (Q3 - 1) 1
      [(3, 343), (9, 808653740380105835), (6, 4035605307364736111), (0, 949266246464678312),
       (0, 3413620241458861807), (0, 2184736351544630307), (0, 1028052972446287460),
       (0, 1779801689620237287), (0, 408039998102624521), (0, 2081159213574758558),
       (0, 3639618063218193627), (0, 3956988319304962944), (0, 1257930263706098599),
       (0, 696507522300948907), (0, 509282964750369234), (0, 1)]
      (by decide) rfl
  · intro r hr
    have h3 : (7 : Nat) ^ ((Q3 - 1) / 3) % Q3 ≠ 1 := by
      have h := pow_mod_eq_of_cert Q3 7 ((Q3 - 1) / 3) 866231114977627831
        [(1, 7), (3, 11398895185373143), (2, 1384911818694357942), (0, 3646913210555328675),
         (0, 210057452113104217), (0, 3356491496446865188), (0, 3556047724069402625),
         (0, 2330945459167667517), (0, 2320787833396890299), (0, 30117092252350534),
         (0, 4091251591169667496), (0, 627115274937854076), (0, 1871495540611475356),
         (0, 2481453700032708259), (0, 1966455981480930369), (0, 866231114977627831)]
        (by decide) rfl
      rw [h]; decide
    simp only [q3Factors, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
    · have h := pow_mod_eq_of_cert Q3 7 ((Q3 - 1) / 2) 4134304457926115328
        [(1, 7), (12, 3822555880369472261), (11, 666129971692892859), (0, 3506635805275271697),
         (0, 2689956639166046838), (0, 1948618827764584766), (0, 1823424653685099862),
         (0, 2256617332137370815), (0, 1238172688204639607), (0, 2863147685446087069),
         (0, 2159233301508391916), (0, 1480012984603940446), (0, 2735208014853117336),
         (0, 2831635446475602489), (0, 1335384716556901594), (0, 4134304457926115328)]
        (by decide) rfl
      rw [h]; decide
    · exact h3
    · exact h3
    · exact h3
    · have h := pow_mod_eq_of_cert Q3 7 ((Q3 - 1) / 17) 829488620821451309
        [(3, 343), (6, 1979109576793769737), (0, 2486000461487846800), (0, 532913414422424507),
         (0, 2453509618816628527), (0, 70076638312040926), (0, 1938839737809602572),
         (0, 1845879804716228870), (0, 706019301525533959), (0, 3759675378231600030),
         (0, 982566492218138035), (0, 2257687032929372495), (0, 1733964398178910699),
         (0, 895624048712330717), (0, 829488620821451309)]
        (by decide) rfl
      rw [h]; decide

theorem q3_prime : IsPrime Q3 := isPrime_of_primRoot q3_primRoot

theorem pow155_lt_q1q2q3 : 2 ^ 155 < Q1 * Q2 * Q3 := by
  have h1 : 2 ^ 61 < Q1 := by decide
  have h2 : 2 ^ 61 < Q2 := by decide
  have h3 : 2 ^ 61 < Q3 := by decide
  have h12 : 2 ^ 61 * 2 ^ 61 < Q1 * Q2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have h123 : (2 ^ 61 * 2 ^ 61) * 2 ^ 61 < Q1 * Q2 * Q3 := Nat.mul_lt_mul_of_lt_of_lt h12 h3
  have hpow : 2 ^ 155 < (2 ^ 61 * 2 ^ 61) * 2 ^ 61 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  exact Nat.lt_trans hpow h123

theorem q1q2_lt_pow128 : Q1 * Q2 < 2 ^ 128 := by
  have h1 : Q1 < 2 ^ 64 := by decide
  have h2 : Q2 < 2 ^ 64 := by decide
  have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  rwa [← Nat.pow_add] at hm

theorem q1q2q3_lt_pow192 : Q1 * Q2 * Q3 < 2 ^ 192 := by
  have h3 : Q3 < 2 ^ 64 := by decide
  have hm := Nat.mul_lt_mul_of_lt_of_lt q1q2_lt_pow128 h3
  rwa [← Nat.pow_add] at hm

/-- **Exact 3-prime Garner CRT for `Q1, Q2, Q3`**. -/
theorem garner3Q_exact (C : Nat) (hC : C < Q1 * Q2 * Q3) :
    let r1 := C % Q1
    let r2 := C % Q2
    let r3 := C % Q3
    let x1 := r1
    let x2 := (((r2 + Q2 - x1 % Q2) % Q2) * inv12.toNat) % Q2
    let x3 := (((r3 + Q3 - (x1 + Q1 * x2) % Q3) % Q3) * inv123.toNat) % Q3
    x1 + Q1 * x2 + Q1 * Q2 * x3 = C := by
  dsimp only
  let r1 := C % Q1
  let r2 := C % Q2
  let r3 := C % Q3
  let x1 := r1
  let x2 := (((r2 + Q2 - x1 % Q2) % Q2) * inv12.toNat) % Q2
  let x3 := (((r3 + Q3 - (x1 + Q1 * x2) % Q3) % Q3) * inv123.toNat) % Q3
  have hx1Lt : x1 < Q1 := Nat.mod_lt C (by decide)
  have hx2Lt : x2 < Q2 := Nat.mod_lt _ (by decide)
  have hx3Lt : x3 < Q3 := Nat.mod_lt _ (by decide)
  have hinv12 : (Q1 * inv12.toNat) % Q2 = 1 := by decide
  have hinv123 : (Q1 * Q2 * inv123.toNat) % Q3 = 1 := by decide
  have h12Bound : x1 + Q1 * x2 < Q1 * Q2 := by
    have hmul : Q1 * (x2 + 1) ≤ Q1 * Q2 := Nat.mul_le_mul_left Q1 hx2Lt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  have hC'Lt : x1 + Q1 * x2 + Q1 * Q2 * x3 < Q1 * Q2 * Q3 := by
    have hmul : Q1 * Q2 * (x3 + 1) ≤ Q1 * Q2 * Q3 := Nat.mul_le_mul_left (Q1 * Q2) hx3Lt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  have hmod1 : (x1 + Q1 * x2 + Q1 * Q2 * x3) % Q1 = C % Q1 := by
    have hassoc : Q1 * Q2 * x3 = Q1 * (Q2 * x3) := Nat.mul_assoc Q1 Q2 x3
    rw [hassoc, Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1Lt]
  have hsubCancel : ∀ (a b m : Nat), a < m → b < m → (b + (a + m - b) % m) % m = a := by
    intro a b m ha hb
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : b + (a + m - b) = a + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hmod2 : (x1 + Q1 * x2 + Q1 * Q2 * x3) % Q2 = C % Q2 := by
    have hcomm : Q1 * Q2 * x3 = (Q1 * x3) * Q2 := by rw [Nat.mul_right_comm]
    rw [hcomm, Nat.add_mul_mod_self_right]
    rw [Nat.add_mod x1 (Q1 * x2), Nat.mul_mod Q1 x2, Nat.mod_mod, ← Nat.mul_mod]
    have hrearr : Q1 * ((r2 + Q2 - x1 % Q2) % Q2 * inv12.toNat) % Q2 =
        ((r2 + Q2 - x1 % Q2) % Q2 * (Q1 * inv12.toNat)) % Q2 := by
      congr 1; exact Nat.mul_left_comm _ _ _
    rw [hrearr, Nat.mul_mod _ (Q1 * inv12.toNat), hinv12, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
    exact hsubCancel r2 (x1 % Q2) Q2 (Nat.mod_lt C (by decide)) (Nat.mod_lt x1 (by decide))
  have hmod3 : (x1 + Q1 * x2 + Q1 * Q2 * x3) % Q3 = C % Q3 := by
    let s12 := x1 + Q1 * x2
    have hstep : (s12 + Q1 * Q2 * x3) % Q3 =
        (s12 % Q3 + (Q1 * Q2 * x3) % Q3) % Q3 := Nat.add_mod s12 (Q1 * Q2 * x3) Q3
    change (s12 + Q1 * Q2 * x3) % Q3 = r3
    rw [hstep, Nat.mul_mod (Q1 * Q2) x3]
    have hx3def : x3 = ((r3 + Q3 - s12 % Q3) % Q3 * inv123.toNat) % Q3 := rfl
    rw [hx3def, Nat.mod_mod, ← Nat.mul_mod]
    have hrearr : (Q1 * Q2) * ((r3 + Q3 - s12 % Q3) % Q3 * inv123.toNat) % Q3 =
        ((r3 + Q3 - s12 % Q3) % Q3 * (Q1 * Q2 * inv123.toNat)) % Q3 := by
      congr 1; exact Nat.mul_left_comm _ _ _
    rw [hrearr, Nat.mul_mod _ (Q1 * Q2 * inv123.toNat), hinv123, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
    exact hsubCancel r3 (s12 % Q3) Q3 (Nat.mod_lt C (by decide)) (Nat.mod_lt s12 (by decide))
  have hcop12 : Nat.Coprime Q1 Q2 := coprime_of_isPrime_ne q1_prime q2_prime (by decide)
  have hcop13 : Nat.Coprime Q1 Q3 := coprime_of_isPrime_ne q1_prime q3_prime (by decide)
  have hcop23 : Nat.Coprime Q2 Q3 := coprime_of_isPrime_ne q2_prime q3_prime (by decide)
  have hcop123 : Nat.Coprime (Q1 * Q2) Q3 := Nat.Coprime.mul_left hcop13 hcop23
  have hdvd_zero : ∀ a b, a < Q1 * Q2 * Q3 → b < Q1 * Q2 * Q3 → b ≤ a →
      a % Q1 = b % Q1 → a % Q2 = b % Q2 → a % Q3 = b % Q3 → a = b := by
    intro a b ha hb hle hm1 hm2 hm3
    have hd1 : Q1 ∣ (a - b) := dvd_sub_of_mod_eq hle hm1
    have hd2 : Q2 ∣ (a - b) := dvd_sub_of_mod_eq hle hm2
    have hd3 : Q3 ∣ (a - b) := dvd_sub_of_mod_eq hle hm3
    have hd12 : Q1 * Q2 ∣ (a - b) := hcop12.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hd123 : Q1 * Q2 * Q3 ∣ (a - b) := hcop123.mul_dvd_of_dvd_of_dvd hd12 hd3
    by_cases heq : a - b = 0
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero heq) hd123; omega
  by_cases hle : C ≤ x1 + Q1 * x2 + Q1 * Q2 * x3
  · exact hdvd_zero _ _ hC'Lt hC hle hmod1 hmod2 hmod3
  · exact (hdvd_zero _ _ hC hC'Lt (Nat.le_of_not_le hle) hmod1.symm hmod2.symm hmod3.symm).symm

/-! ## Section 3: Buffer Load, Shared Interleaved `pows` Table, & Pointwise Montgomery Ops -/

theorem loadModPush_spec (q qInv125 : UInt64) (a dst : Array UInt64) (i rem : Nat)
    (ha : i + rem ≤ a.size)
    (hqLo : 2 ^ 61 ≤ q.toNat) (hqHi : q.toNat < 2 ^ 62)
    (hinv125 : qInv125.toNat = 2 ^ 125 / q.toNat) :
    let out := loadModPush q qInv125 a dst i rem ha
    (∀ r, r < rem →
      (limbAt out (dst.size + r)).toNat < 2 * q.toNat ∧
      (limbAt out (dst.size + r)).toNat % q.toNat = (limbAt a (i + r)).toNat % q.toNat) ∧
    (∀ j, j < dst.size → limbAt out j = limbAt dst j) := by
  induction rem generalizing dst i with
  | zero => exact ⟨fun r hr => by omega, fun j _ => rfl⟩
  | succ rem' ih =>
    unfold loadModPush
    let v := reduceLimbQ q qInv125 (a[i]'(by omega))
    let dst' := dst.push v
    have ⟨hmid, hout⟩ := ih dst' (i + 1) (by omega)
    refine ⟨?_, ?_⟩
    · intro r hr
      cases r with
      | zero =>
        simp only [Nat.add_zero]
        have hlt : dst.size < dst'.size := by dsimp only [dst']; rw [Array.size_push]; omega
        rw [hout dst.size hlt, limbAt_push_eq, limbAt_of_lt (a := a) (by omega)]
        exact reduceLimbQ_spec q qInv125 (a[i]'(by omega)) hqLo hqHi hinv125
      | succ r' =>
        have h1 : dst.size + (r' + 1) = dst'.size + r' := by dsimp only [dst']; rw [Array.size_push]; omega
        have h2 : i + (r' + 1) = (i + 1) + r' := by omega
        rw [h1, h2]
        exact hmid r' (by omega)
    · intro j hj
      have hlt : j < dst'.size := by dsimp only [dst']; rw [Array.size_push]; omega
      rw [hout j hlt, limbAt_push_lt hj]

theorem loadModQ_spec (q qInv125 : UInt64) (a : Array UInt64) (n : Nat) (h : a.size ≤ n)
    (hqLo : 2 ^ 61 ≤ q.toNat) (hqHi : q.toNat < 2 ^ 62)
    (hinv125 : qInv125.toNat = 2 ^ 125 / q.toNat) :
    ∀ j, j < n →
      (limbAt (loadModQ q qInv125 a n h) j).toNat < 2 * q.toNat ∧
      (limbAt (loadModQ q qInv125 a n h) j).toNat % q.toNat = (limbAt a j).toNat % q.toNat := by
  have hp61 := pow2_61_eq
  unfold loadModQ
  let dst := loadModPush q qInv125 a (Array.emptyWithCapacity n) 0 a.size (by omega)
  have he : (Array.emptyWithCapacity (α := UInt64) n).size = 0 := rfl
  have hdstSz : dst.size = a.size := by
    dsimp only [dst]; rw [loadModPush_size, he, Nat.zero_add]
  have ⟨hmid, _⟩ := loadModPush_spec q qInv125 a (Array.emptyWithCapacity n) 0 a.size (by omega) hqLo hqHi hinv125
  intro j hj
  by_cases hja : j < a.size
  · rw [limbAt_zeroPush4_lt (by rw [hdstSz]; exact hja)]
    have h := hmid j hja
    simpa only [he, Nat.zero_add] using h
  · rw [limbAt_zeroPush4_ge (by rw [hdstSz]; omega) (by rw [hdstSz]; omega),
      limbAt_of_le (a := a) (by omega), UInt64.toNat_zero, Nat.zero_mod]
    exact ⟨by omega, rfl⟩

private theorem fillPowsLoPush_spec (q qNorm qRecip root rootQ : UInt64) (dst : Array UInt64)
    (rem : Nat) (cur : UInt64)
    (hqLo : 2 ^ 61 ≤ q.toNat) (hqHi : q.toNat < 2 ^ 62)
    (hqNorm : qNorm.toNat = 4 * q.toNat)
    (hr1 : qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat < 2 ^ 128)
    (hr2 : 2 ^ 128 ≤ qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat + qNorm.toNat)
    (hrootLt : root.toNat < q.toNat) (hrootQ : rootQ.toNat = (root.toNat * 2 ^ 64) / q.toNat)
    (hcurLt : cur.toNat < q.toNat) :
    let out := fillPowsLoPush q qNorm qRecip root rootQ dst rem cur
    (∀ r, r < rem →
      (limbAt out (dst.size + 2 * r)).toNat = (cur.toNat * root.toNat ^ r) % q.toNat ∧
      (limbAt out (dst.size + 2 * r + 1)).toNat =
        ((cur.toNat * root.toNat ^ r) % q.toNat * 2 ^ 64) / q.toNat) ∧
    (∀ j, j < dst.size → limbAt out j = limbAt dst j) := by
  have hp64 := pow2_64_eq
  have hp62 := pow2_62_eq
  have hp61 := pow2_61_eq
  induction rem generalizing dst cur with
  | zero => exact ⟨fun r hr => by omega, fun j _ => rfl⟩
  | succ rem' ih =>
    unfold fillPowsLoPush
    dsimp only
    let cq := shoupQ qNorm qRecip cur
    let p1 := dst.push cur
    let p2 := p1.push cq
    let cur' := canonQ q (mulShoup q root rootQ cur)
    have hcq : cq.toNat = (cur.toNat * 2 ^ 64) / q.toNat :=
      shoupQ_spec q qNorm qRecip cur hqLo hqHi hqNorm hr1 hr2 hcurLt
    have ⟨hmLt, hmMod⟩ := mulShoup_spec q root rootQ cur (by omega) (by omega) hrootLt hrootQ
    have ⟨hc'Lt, hc'Eq⟩ := canonQ_spec q _ (by omega) hmLt
    have hcur'Val : cur'.toNat = (cur.toNat * root.toNat) % q.toNat := by
      dsimp only [cur']; rw [hc'Eq, hmMod]
    have hp1Sz : p1.size = dst.size + 1 := Array.size_push ..
    have hp2Sz : p2.size = dst.size + 2 := by dsimp only [p2]; rw [Array.size_push, hp1Sz]
    have ⟨hmid, hout⟩ := ih p2 cur' hc'Lt
    refine ⟨?_, ?_⟩
    · intro r hr
      cases r with
      | zero =>
        rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hcurLt, Nat.mul_zero, Nat.add_zero]
        constructor
        · rw [hout dst.size (by omega)]
          dsimp only [p2, p1]
          rw [limbAt_push_lt (by rw [Array.size_push]; omega), limbAt_push_eq]
        · rw [hout (dst.size + 1) (by omega)]
          dsimp only [p2]
          rw [← hp1Sz, limbAt_push_eq]
          exact hcq
      | succ r' =>
        have hp1 : dst.size + 2 * (r' + 1) = p2.size + 2 * r' := by omega
        have ⟨h1, h2⟩ := hmid r' (by omega)
        have hpow : (cur'.toNat * root.toNat ^ r') % q.toNat =
            (cur.toNat * root.toNat ^ (r' + 1)) % q.toNat := by
          rw [hcur'Val, Nat.mul_mod _ (root.toNat ^ r'), Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (root.toNat ^ r') root.toNat]
        rw [hpow] at h1 h2
        rw [hp1]
        exact ⟨h1, h2⟩
    · intro j hj
      rw [hout j (by omega)]
      dsimp only [p2, p1]
      rw [limbAt_push_lt (by rw [Array.size_push]; omega), limbAt_push_lt hj]

private theorem shoupQ_sub_eq (q w : Nat) (hqOdd : q % 2 = 1) (hwPos : 0 < w) (hwLt : w < q) :
    ((q - w) * 2 ^ 64) / q = (2 ^ 64 - 1) - (w * 2 ^ 64) / q := by
  have hcop : Nat.Coprime q (2 ^ 64) := by
    have h2 : Nat.Coprime q 2 := by
      unfold Nat.Coprime
      have hle : Nat.gcd q 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right q 2)
      have hpos : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_right q (by decide)
      have hne2 : Nat.gcd q 2 ≠ 2 := by
        intro h2eq
        have hd : 2 ∣ q := h2eq ▸ Nat.gcd_dvd_left q 2
        have hm := Nat.mod_eq_zero_of_dvd hd; omega
      omega
    exact h2.pow_right 64
  have hmodPos : 0 < (w * 2 ^ 64) % q := by
    by_cases hz : (w * 2 ^ 64) % q = 0
    · exfalso
      have hd : q ∣ w * 2 ^ 64 := Nat.dvd_of_mod_eq_zero hz
      have hdw : q ∣ w := hcop.dvd_of_dvd_mul_right hd
      have hle := Nat.le_of_dvd hwPos hdw
      omega
    · omega
  have hmodLt : (w * 2 ^ 64) % q < q := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod (w * 2 ^ 64) q
  have hqLe : (w * 2 ^ 64) / q < 2 ^ 64 := by
    have : w * 2 ^ 64 < q * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hwLt (by decide)
    exact Nat.div_lt_of_lt_mul this
  have hsplit : (q - w) * 2 ^ 64 = ((2 ^ 64 - 1) - (w * 2 ^ 64) / q) * q + (q - (w * 2 ^ 64) % q) := by
    have h1 : (q - w) * 2 ^ 64 + w * 2 ^ 64 = q * 2 ^ 64 := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2 : ((2 ^ 64 - 1) - (w * 2 ^ 64) / q) * q + ((w * 2 ^ 64) / q) * q + q = q * 2 ^ 64 := by
      rw [← Nat.add_mul, show (2 ^ 64 - 1) - (w * 2 ^ 64) / q + (w * 2 ^ 64) / q = 2 ^ 64 - 1 by omega]
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm q (2 ^ 64)]
      have : q ≤ 2 ^ 64 * q := Nat.le_mul_of_pos_left q (by decide)
      omega
    have h3 : ((2 ^ 64 - 1) - (w * 2 ^ 64) / q) * q + (q - (w * 2 ^ 64) % q) + w * 2 ^ 64 = q * 2 ^ 64 := by
      have hcomm : q * ((w * 2 ^ 64) / q) = ((w * 2 ^ 64) / q) * q := Nat.mul_comm ..
      let K := (w * 2 ^ 64) / q
      let R := (w * 2 ^ 64) % q
      have hwEq : w * 2 ^ 64 = K * q + R := by dsimp only [K, R]; rw [← hcomm, hdm]
      have hqAdd : (q - R) + R = q := by dsimp only [R]; omega
      change ((2 ^ 64 - 1) - K) * q + (q - R) + w * 2 ^ 64 = q * 2 ^ 64
      calc ((2 ^ 64 - 1) - K) * q + (q - R) + w * 2 ^ 64
          = ((2 ^ 64 - 1) - K) * q + ((q - R) + (K * q + R)) := by rw [hwEq, Nat.add_assoc]
        _ = ((2 ^ 64 - 1) - K) * q + (K * q + ((q - R) + R)) := by rw [Nat.add_left_comm (q - R)]
        _ = ((2 ^ 64 - 1) - K) * q + K * q + q := by rw [hqAdd, Nat.add_assoc]
        _ = q * 2 ^ 64 := h2
    exact Nat.add_right_cancel (h1.trans h3.symm)
  have hremLt : q - (w * 2 ^ 64) % q < q := by omega
  have hdm2 := Nat.div_add_mod ((q - w) * 2 ^ 64) q
  have hmod2 := Nat.mod_lt ((q - w) * 2 ^ 64) (by omega : 0 < q)
  rw [Nat.mul_comm q] at hdm2
  by_cases heq : ((q - w) * 2 ^ 64) / q = (2 ^ 64 - 1) - (w * 2 ^ 64) / q
  · exact heq
  · exfalso
    rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · have : (((q - w) * 2 ^ 64) / q + 1) * q ≤ ((2 ^ 64 - 1) - (w * 2 ^ 64) / q) * q :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : ((2 ^ 64 - 1) - (w * 2 ^ 64) / q + 1) * q ≤ (((q - w) * 2 ^ 64) / q) * q :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this; omega

private theorem fillPowsHiPush_spec (q : UInt64) (pows : Array UInt64) (pos rem : Nat)
    (hlo : pos + 2 * rem ≤ pows.size)
    (hqOdd : q.toNat % 2 = 1)
    (hsrc : ∀ r, r < rem →
      0 < (limbAt pows (pos + 2 * r)).toNat ∧
      (limbAt pows (pos + 2 * r)).toNat < q.toNat ∧
      (limbAt pows (pos + 2 * r + 1)).toNat = ((limbAt pows (pos + 2 * r)).toNat * 2 ^ 64) / q.toNat) :
    let out := fillPowsHiPush q pows pos rem hlo
    (∀ r, r < rem →
      (limbAt out (pows.size + 2 * r)).toNat = q.toNat - (limbAt pows (pos + 2 * r)).toNat ∧
      (limbAt out (pows.size + 2 * r + 1)).toNat =
        ((q.toNat - (limbAt pows (pos + 2 * r)).toNat) * 2 ^ 64) / q.toNat) ∧
    (∀ j, j < pows.size → limbAt out j = limbAt pows j) := by
  have hp64 := pow2_64_eq
  have hqLt := UInt64.toNat_lt q
  induction rem generalizing pows pos with
  | zero => exact ⟨fun r hr => by omega, fun j _ => rfl⟩
  | succ rem' ih =>
    unfold fillPowsHiPush
    dsimp only
    let w := pows[pos]'(by omega)
    let wq := pows[pos + 1]'(by omega)
    let p1 := pows.push (q - w)
    let p2 := p1.push ((0 - 1) - wq)
    have hp1Sz : p1.size = pows.size + 1 := Array.size_push ..
    have hp2Sz : p2.size = pows.size + 2 := by dsimp only [p2]; rw [Array.size_push, hp1Sz]
    have hsrc0 := hsrc 0 (by omega)
    rw [Nat.mul_zero, Nat.add_zero, limbAt_of_lt (by omega), limbAt_of_lt (by omega)] at hsrc0
    obtain ⟨hwPos, hwLt, hwqEq⟩ := hsrc0
    have hsrc' : ∀ r, r < rem' →
        0 < (limbAt p2 (pos + 2 + 2 * r)).toNat ∧
        (limbAt p2 (pos + 2 + 2 * r)).toNat < q.toNat ∧
        (limbAt p2 (pos + 2 + 2 * r + 1)).toNat =
          ((limbAt p2 (pos + 2 + 2 * r)).toNat * 2 ^ 64) / q.toNat := by
      intro r hr
      have ha1 : limbAt p2 (pos + 2 + 2 * r) = limbAt pows (pos + 2 * (r + 1)) := by
        dsimp only [p2, p1]
        rw [limbAt_push_lt (by rw [Array.size_push]; omega), limbAt_push_lt (by omega)]
        congr 1; omega
      have ha2 : limbAt p2 (pos + 2 + 2 * r + 1) = limbAt pows (pos + 2 * (r + 1) + 1) := by
        dsimp only [p2, p1]
        rw [limbAt_push_lt (by rw [Array.size_push]; omega), limbAt_push_lt (by omega)]
        congr 1; omega
      rw [ha1, ha2]; exact hsrc (r + 1) (by omega)
    have ⟨hmid, hout⟩ := ih p2 (pos + 2) (by omega) hsrc'
    refine ⟨?_, ?_⟩
    · intro r hr
      cases r with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero]
        have hqw : (q - w).toNat = q.toNat - w.toNat := by
          dsimp only [w]
          rw [UInt64.toNat_sub]
          have : 2 ^ 64 - (pows[pos]'(by omega)).toNat + q.toNat =
              (q.toNat - (pows[pos]'(by omega)).toNat) + 2 ^ 64 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hm1 : ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 := by decide
        have hwqLt := UInt64.toNat_lt wq
        have hsubWq : ((0 - 1) - wq).toNat = (2 ^ 64 - 1) - wq.toNat := by
          rw [UInt64.toNat_sub, hm1]
          have : 2 ^ 64 - wq.toNat + (2 ^ 64 - 1) = ((2 ^ 64 - 1) - wq.toNat) + 2 ^ 64 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        constructor
        · rw [limbAt_of_lt (a := pows) (by omega), hout pows.size (by omega)]
          dsimp only [p2, p1]
          rw [limbAt_push_lt (by rw [Array.size_push]; omega), limbAt_push_eq]
          exact hqw
        · rw [limbAt_of_lt (a := pows) (by omega), hout (pows.size + 1) (by omega)]
          dsimp only [p2]
          rw [← hp1Sz, limbAt_push_eq, hsubWq, hwqEq]
          exact (shoupQ_sub_eq q.toNat w.toNat hqOdd hwPos hwLt).symm
      | succ r' =>
        have h1 : pows.size + 2 * (r' + 1) = p2.size + 2 * r' := by omega
        have ⟨hm1, hm2⟩ := hmid r' (by omega)
        have ha : limbAt p2 (pos + 2 + 2 * r') = limbAt pows (pos + 2 * (r' + 1)) := by
          dsimp only [p2, p1]
          rw [limbAt_push_lt (by rw [Array.size_push]; omega), limbAt_push_lt (by omega)]
          congr 1; omega
        rw [ha] at hm1 hm2
        rw [h1]
        exact ⟨hm1, hm2⟩
    · intro j hj
      rw [hout j (by omega)]
      dsimp only [p2, p1]
      rw [limbAt_push_lt (by rw [Array.size_push]; omega), limbAt_push_lt hj]

/-- **Shared interleaved twiddle table specification**: for `root ^ half ≡ -1 (mod q)`,
`buildPows` stores `(root^r % q, shoupQ (root^r % q))` for every `0 ≤ r < 2 * half`. -/
theorem buildPows_spec (q qNorm qRecip root : UInt64) (half : Nat)
    (hqLo : 2 ^ 61 ≤ q.toNat) (hqHi : q.toNat < 2 ^ 62) (hqOdd : q.toNat % 2 = 1)
    (hqNorm : qNorm.toNat = 4 * q.toNat)
    (hr1 : qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat < 2 ^ 128)
    (hr2 : 2 ^ 128 ≤ qRecip.toNat * qNorm.toNat + 2 ^ 64 * qNorm.toNat + qNorm.toNat)
    (hrootLt : root.toNat < q.toNat)
    (hrootHalf : root.toNat ^ half % q.toNat = q.toNat - 1) :
    let pows := buildPows q qNorm qRecip root half
    ∀ r, r < 2 * half →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat := by
  have hp61 := pow2_61_eq
  have hqPos : 0 < q.toNat := by omega
  unfold buildPows
  dsimp only
  let rootQ := shoupQ qNorm qRecip root
  have hrootQ : rootQ.toNat = (root.toNat * 2 ^ 64) / q.toNat :=
    shoupQ_spec q qNorm qRecip root hqLo hqHi hqNorm hr1 hr2 hrootLt
  let pLo := fillPowsLoPush q qNorm qRecip root rootQ (Array.emptyWithCapacity (4 * half)) half 1
  have he : (Array.emptyWithCapacity (α := UInt64) (4 * half)).size = 0 := rfl
  have hpLoSz : pLo.size = 2 * half := by
    dsimp only [pLo]; rw [fillPowsLoPush_size, he, Nat.zero_add]
  have ⟨hloMid, _⟩ := fillPowsLoPush_spec q qNorm qRecip root rootQ (Array.emptyWithCapacity (4 * half)) half 1
    hqLo hqHi hqNorm hr1 hr2 hrootLt hrootQ
    (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hloClean : ∀ r, r < half →
      (limbAt pLo (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pLo (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat := by
    intro r hr
    have h := hloMid r hr
    simp only [he, Nat.zero_add, h1, Nat.one_mul] at h
    exact h
  have hpowPos : ∀ r, r < half → 0 < root.toNat ^ r % q.toNat := by
    intro r hr
    by_cases h0 : root.toNat ^ r % q.toNat = 0
    · exfalso
      have hhalf : root.toNat ^ half % q.toNat = 0 := by
        have hsp : half = r + (half - r) := by omega
        rw [hsp, Nat.pow_add, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
      rw [hrootHalf] at hhalf; omega
    · omega
  have hsrc : ∀ r, r < half →
      0 < (limbAt pLo (0 + 2 * r)).toNat ∧
      (limbAt pLo (0 + 2 * r)).toNat < q.toNat ∧
      (limbAt pLo (0 + 2 * r + 1)).toNat = ((limbAt pLo (0 + 2 * r)).toNat * 2 ^ 64) / q.toNat := by
    intro r hr
    simp only [Nat.zero_add]
    have ⟨hl1, hl2⟩ := hloClean r hr
    rw [hl1, hl2]
    exact ⟨hpowPos r hr, Nat.mod_lt _ hqPos, rfl⟩
  have ⟨hhiMid, hhiKeep⟩ := fillPowsHiPush_spec q pLo 0 half (by omega) hqOdd hsrc
  intro r hr
  by_cases hlt : r < half
  · rw [hhiKeep (2 * r) (by omega), hhiKeep (2 * r + 1) (by omega)]
    have ⟨hl1, hl2⟩ := hloClean r hlt
    exact ⟨by rw [hl1]; exact Nat.mod_lt _ hqPos, hl1, hl2⟩
  · let r' := r - half
    have hr' : r' < half := by omega
    have heq1 : 2 * r = pLo.size + 2 * r' := by omega
    rw [heq1]
    have ⟨hm1, hm2⟩ := hhiMid r' hr'
    have ⟨hl1, _⟩ := hloClean r' hr'
    simp only [Nat.zero_add] at hm1 hm2
    rw [hl1] at hm1 hm2
    have hneg : root.toNat ^ r % q.toNat = q.toNat - root.toNat ^ r' % q.toNat := by
      have hsp : r = half + r' := by omega
      rw [hsp, Nat.pow_add, Nat.mul_mod, hrootHalf]
      have hpos := hpowPos r' hr'
      have hlt' : root.toNat ^ r' % q.toNat < q.toNat := Nat.mod_lt _ hqPos
      let v := root.toNat ^ r' % q.toNat
      change ((q.toNat - 1) * v) % q.toNat = q.toNat - v
      have hm : (q.toNat - 1) * v = (q.toNat - v) + (v - 1) * q.toNat := by
        have h1' : (q.toNat - 1) * v = q.toNat * v - v := by rw [Nat.sub_mul, Nat.one_mul]
        have h2' : (v - 1) * q.toNat = v * q.toNat - q.toNat := by rw [Nat.sub_mul, Nat.one_mul]
        have hge : q.toNat ≤ v * q.toNat := Nat.le_mul_of_pos_left q.toNat hpos
        have hc : q.toNat * v = v * q.toNat := Nat.mul_comm ..
        omega
      rw [hm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hneg]
    exact ⟨by rw [hm1]; have := hpowPos r' hr'; omega, hm1, hm2⟩

theorem pow_inv_eq (q n root rootInv r : Nat)
    (hq2 : 2 ≤ q) (hrHalf : root ^ (n / 2) % q = q - 1) (hnEven : 2 * (n / 2) = n)
    (hpair : (root * rootInv) % q = 1) (_hr : 1 ≤ r) (hrLt : r < n) :
    root ^ (n - r) % q = rootInv ^ r % q := by
  have hrn : root ^ n % q = 1 := by
    rw [← hnEven, Nat.mul_comm, Nat.pow_mul, Nat.pow_mod, hrHalf, Nat.pow_two]
    have h1 : (q - 1) * (q - 1) = 1 + (q - 2) * q := by
      have ha : (q - 1) * (q - 1) = (q - 1) * q - (q - 1) := by rw [Nat.mul_sub, Nat.mul_one]
      have hb : (q - 2) * q = (q - 1) * q - q := by
        rw [show q - 2 = q - 1 - 1 by omega, Nat.sub_mul, Nat.one_mul]
      have hg : q ≤ (q - 1) * q := Nat.le_mul_of_pos_left q (by omega)
      omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h1 : (root ^ (n - r) * (root ^ r * rootInv ^ r)) % q = root ^ (n - r) % q := by
    have hrr : (root ^ r * rootInv ^ r) % q = 1 := by
      rw [← Nat.mul_pow, Nat.pow_mod, hpair, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mul_mod (root ^ (n - r)), hrr, Nat.mul_one, Nat.mod_mod]
  have h2 : (root ^ (n - r) * (root ^ r * rootInv ^ r)) % q = rootInv ^ r % q := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show n - r + r = n by omega,
      Nat.mul_mod (root ^ n), hrn, Nat.one_mul, Nat.mod_mod]
  exact h1.symm.trans h2

theorem pointwiseMulQLoop_spec (q qInv : UInt64) (buf1 buf2 : Array UInt64) (i rem : Nat)
    (h1 : i + rem ≤ buf1.size) (h2 : i + rem ≤ buf2.size)
    (hqPos : 0 < q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hinv : (q.toNat * qInv.toNat) % 2 ^ 64 = 1)
    (hb1 : ∀ j, i ≤ j → j < i + rem → (limbAt buf1 j).toNat < 2 * q.toNat)
    (hb2 : ∀ j, i ≤ j → j < i + rem → (limbAt buf2 j).toNat < 2 * q.toNat) :
    let out := pointwiseMulQLoop q qInv buf1 buf2 i rem h1 h2
    (∀ j, i ≤ j → j < i + rem →
      (limbAt out j).toNat < 2 * q.toNat ∧
      ((limbAt out j).toNat * 2 ^ 64) % q.toNat =
        ((limbAt buf1 j).toNat * (limbAt buf2 j).toNat) % q.toNat) ∧
    (∀ j, j < i ∨ i + rem ≤ j → limbAt out j = limbAt buf1 j) := by
  induction rem generalizing buf1 i with
  | zero => exact ⟨fun j h1' h2' => by omega, fun j _ => rfl⟩
  | succ rem' ih =>
    unfold pointwiseMulQLoop
    let p := mulMont q qInv (buf1[i]'(by omega)) (buf2[i]'(by omega))
    let buf1' := buf1.set i p (by omega)
    have hbi1 : (buf1[i]'(by omega)).toNat < 2 * q.toNat := by
      have := hb1 i (Nat.le_refl i) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hbi2 : (buf2[i]'(by omega)).toNat < 2 * q.toNat := by
      have := hb2 i (Nat.le_refl i) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have ⟨hmid, hout⟩ := ih buf1' (i + 1) (by rw [Array.size_set]; omega) (by omega)
      (fun j hj1 hj2 => by
        rw [limbAt_set_ne (by omega) (by omega)]; exact hb1 j (by omega) (by omega))
      (fun j hj1 hj2 => hb2 j (by omega) (by omega))
    refine ⟨?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        rw [hout j (Or.inl (by omega)), limbAt_set_eq (by omega),
          limbAt_of_lt (a := buf1) (by omega), limbAt_of_lt (a := buf2) (by omega)]
        exact mulMont_spec q qInv (buf1[j]'(by omega)) (buf2[j]'(by omega)) hqPos hq4 hinv hbi1 hbi2
      · have h := hmid j (by omega) (by omega)
        rwa [limbAt_set_ne (by omega) (by omega)] at h
    · intro j hj
      rw [hout j (by omega), limbAt_set_ne (by omega) (by omega)]

theorem pointwiseSqrQLoop_spec (q qInv : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + rem ≤ buf.size)
    (hqPos : 0 < q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hinv : (q.toNat * qInv.toNat) % 2 ^ 64 = 1)
    (hb : ∀ j, i ≤ j → j < i + rem → (limbAt buf j).toNat < 2 * q.toNat) :
    let out := pointwiseSqrQLoop q qInv buf i rem h
    (∀ j, i ≤ j → j < i + rem →
      (limbAt out j).toNat < 2 * q.toNat ∧
      ((limbAt out j).toNat * 2 ^ 64) % q.toNat =
        ((limbAt buf j).toNat * (limbAt buf j).toNat) % q.toNat) ∧
    (∀ j, j < i ∨ i + rem ≤ j → limbAt out j = limbAt buf j) := by
  induction rem generalizing buf i with
  | zero => exact ⟨fun j h1' h2' => by omega, fun j _ => rfl⟩
  | succ rem' ih =>
    unfold pointwiseSqrQLoop
    let x := buf[i]'(by omega)
    let buf' := buf.set i (mulMont q qInv x x) (by omega)
    have hbi : x.toNat < 2 * q.toNat := by
      have := hb i (Nat.le_refl i) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have ⟨hmid, hout⟩ := ih buf' (i + 1) (by rw [Array.size_set]; omega)
      (fun j hj1 hj2 => by
        rw [limbAt_set_ne (by omega) (by omega)]; exact hb j (by omega) (by omega))
    refine ⟨?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        rw [hout j (Or.inl (by omega)), limbAt_set_eq (by omega), limbAt_of_lt (a := buf) (by omega)]
        exact mulMont_spec q qInv x x hqPos hq4 hinv hbi hbi
      · have h := hmid j (by omega) (by omega)
        rwa [limbAt_set_ne (by omega) (by omega)] at h
    · intro j hj
      rw [hout j (by omega), limbAt_set_ne (by omega) (by omega)]

/-! ## Section 4: In-Place DIF Forward NTT (`difFwdQ_spec`) -/

private theorem difFwdStage1_spec (q q2 : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 2 * rem ≤ buf.size)
    (hq2gt : 2 ≤ q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hbuf : ∀ t, j ≤ t → t < j + 2 * rem → (limbAt buf t).toNat < 2 * q.toNat) :
    let out := difFwdStage1 q2 buf j rem hb
    (∀ b idx, b < rem → idx < 2 →
      (limbAt out (j + 2 * b + idx)).toNat < 2 * q.toNat ∧
      (limbAt out (j + 2 * b + idx)).toNat % q.toNat =
        difSpec q.toNat 1 1 (fun i => (limbAt buf (j + 2 * b + i)).toNat) idx) ∧
    (∀ t, t < j ∨ j + 2 * rem ≤ t → limbAt out t = limbAt buf t) := by
  have hqPos : 0 < q.toNat := by omega
  induction rem generalizing buf j with
  | zero => exact ⟨fun b _ hb' _ => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold difFwdStage1
    let u := buf[j]'(by omega)
    let v := buf[j + 1]'(by omega)
    let s := add2Q q2 u v
    let d := sub2Q q2 u v
    let b1 := buf.set j s (by omega)
    let b2 := b1.set (j + 1) d (by rw [Array.size_set]; omega)
    have hu : u.toNat < 2 * q.toNat := by
      have := hbuf j (Nat.le_refl j) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hv : v.toNat < 2 * q.toNat := by
      have := hbuf (j + 1) (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have ⟨hsLt, hsMod⟩ := add2Q_spec q q2 u v hq2 hq4 hu hv
    have ⟨hdLt, hdMod⟩ := sub2Q_spec q q2 u v hqPos hq2 hq4 hu hv
    have ⟨hmid, hout⟩ := ih b2 (j + 2) (by rw [Array.size_set, Array.size_set]; omega)
      (fun t ht1 ht2 => by
        dsimp only [b2, b1]
        rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_ne (by omega) (by omega)]
        exact hbuf t (by omega) (by omega))
    refine ⟨?_, ?_⟩
    · intro b idx hb' hidx
      cases b with
      | zero =>
        have hpos : j + 2 * 0 + idx = j + idx := by omega
        rw [hpos, hout (j + idx) (Or.inl (by omega))]
        dsimp only [b2, b1]
        have heq0 : idx = 0 ∨ idx = 1 := by omega
        rcases heq0 with rfl | rfl
        · rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega)]
          change (limbAt (buf.set j s _) j).toNat < 2 * q.toNat ∧
            (limbAt (buf.set j s _) j).toNat % q.toNat =
              difSpec q.toNat 1 1 (fun i => (limbAt buf (j + 2 * 0 + i)).toNat) 0
          rw [limbAt_set_eq (by omega)]
          refine ⟨hsLt, ?_⟩
          rw [hsMod]; unfold difSpec; dsimp only
          rw [ite_eq_left (by decide : 0 < 2 ^ 0)]; unfold difSpec
          rw [Nat.mod_mod, Nat.mul_zero, Nat.add_zero, Nat.add_zero,
            limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega)]
        · rw [limbAt_set_eq (by rw [Array.size_set]; omega)]
          refine ⟨hdLt, ?_⟩
          rw [hdMod]; unfold difSpec; dsimp only
          rw [ite_eq_right (by decide : ¬ 1 < 2 ^ 0)]; unfold difSpec
          rw [Nat.mod_mod, Nat.sub_self, Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < q.toNat),
            Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.add_zero,
            limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega)]
      | succ b' =>
        have hpos : j + 2 * (b' + 1) + idx = (j + 2) + 2 * b' + idx := by omega
        rw [hpos]
        have ⟨h1, h2⟩ := hmid b' idx (by omega) hidx
        refine ⟨h1, ?_⟩
        rw [h2]
        apply difSpec_congr _ idx hidx
        intro i _
        dsimp only [b2, b1]
        rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_ne (by omega) (by omega),
          show j + 2 + 2 * b' + i = j + 2 * (b' + 1) + i by omega]
    · intro t ht
      rw [hout t (by omega)]
      dsimp only [b2, b1]
      rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
        limbAt_set_ne (by omega) (by omega)]

private theorem difFwdLast2_spec (q q2 J Jq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 4 * rem ≤ buf.size)
    (hq2gt : 2 ≤ q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hJLt : J.toNat < q.toNat) (hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat)
    (hbuf : ∀ t, j ≤ t → t < j + 4 * rem → (limbAt buf t).toNat < 2 * q.toNat) :
    let out := difFwdLast2 q q2 J Jq buf j rem hb
    (∀ b idx, b < rem → idx < 4 →
      (limbAt out (j + 4 * b + idx)).toNat < 2 * q.toNat ∧
      (limbAt out (j + 4 * b + idx)).toNat % q.toNat =
        difSpec q.toNat 2 J.toNat (fun i => (limbAt buf (j + 4 * b + i)).toNat) idx) ∧
    (∀ t, t < j ∨ j + 4 * rem ≤ t → limbAt out t = limbAt buf t) := by
  have hqPos : 0 < q.toNat := by omega
  induction rem generalizing buf j with
  | zero => exact ⟨fun b _ hb' _ => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold difFwdLast2
    let x0 := buf[j]'(by omega)
    let x1 := buf[j + 1]'(by omega)
    let x2 := buf[j + 2]'(by omega)
    let x3 := buf[j + 3]'(by omega)
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let y0 := add2Q q2 a0 a1
    let y1 := sub2Q q2 a0 a1
    let y2 := add2Q q2 d0 d1
    let y3 := sub2Q q2 d0 d1
    let b1 := buf.set j y0 (by omega)
    let b2 := b1.set (j + 1) y1 (by rw [Array.size_set]; omega)
    let b3 := b2.set (j + 2) y2 (by rw [Array.size_set, Array.size_set]; omega)
    let b4 := b3.set (j + 3) y3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
    have hx0 : x0.toNat < 2 * q.toNat := by have := hbuf j (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hx1 : x1.toNat < 2 * q.toNat := by have := hbuf (j + 1) (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hx2 : x2.toNat < 2 * q.toNat := by have := hbuf (j + 2) (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hx3 : x3.toNat < 2 * q.toNat := by have := hbuf (j + 3) (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have ⟨ha0Lt, ha0Mod⟩ := add2Q_spec q q2 x0 x2 hq2 hq4 hx0 hx2
    have ⟨hd0Lt, hd0Mod⟩ := sub2Q_spec q q2 x0 x2 hqPos hq2 hq4 hx0 hx2
    have ⟨ha1Lt, ha1Mod⟩ := add2Q_spec q q2 x1 x3 hq2 hq4 hx1 hx3
    have ⟨_, hsub13Mod⟩ := sub2Q_raw_spec q q2 x1 x3 hqPos hq2 hq4 hx1 hx3
    have ⟨hd1Lt, hd1Mod⟩ := mulShoup_spec q J Jq (x1 + q2 - x3) hqPos hq4 hJLt hJq
    have hd1Eq : d1.toNat % q.toNat = ((x1.toNat + q.toNat - x3.toNat % q.toNat) * J.toNat) % q.toNat := by
      dsimp only [d1]; rw [hd1Mod, Nat.mul_mod _ J.toNat, hsub13Mod, ← Nat.mul_mod]
    have ⟨hy0Lt, hy0Mod⟩ := add2Q_spec q q2 a0 a1 hq2 hq4 ha0Lt ha1Lt
    have ⟨hy1Lt, hy1Mod⟩ := sub2Q_spec q q2 a0 a1 hqPos hq2 hq4 ha0Lt ha1Lt
    have ⟨hy2Lt, hy2Mod⟩ := add2Q_spec q q2 d0 d1 hq2 hq4 hd0Lt hd1Lt
    have ⟨hy3Lt, hy3Mod⟩ := sub2Q_spec q q2 d0 d1 hqPos hq2 hq4 hd0Lt hd1Lt
    have ⟨hmid, hout⟩ := ih b4 (j + 4)
      (by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; omega)
      (fun t ht1 ht2 => by
        dsimp only [b4, b3, b2, b1]
        rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_ne (by omega) (by omega)]
        exact hbuf t (by omega) (by omega))
    have hstep := difSpec_step2 q.toNat 0 J.toNat J.toNat
      (fun i => (limbAt buf (j + 4 * 0 + i)).toNat) hqPos (by rw [Nat.pow_zero, Nat.pow_one])
    dsimp only at hstep
    have hf0 : (limbAt buf (j + 4 * 0 + 0)).toNat = x0.toNat := by
      rw [show j + 4 * 0 + 0 = j by omega, limbAt_of_lt (by omega)]
    have hf1 : (limbAt buf (j + 4 * 0 + 1)).toNat = x1.toNat := by
      rw [show j + 4 * 0 + 1 = j + 1 by omega, limbAt_of_lt (by omega)]
    have hf2 : (limbAt buf (j + 4 * 0 + 2)).toNat = x2.toNat := by
      rw [show j + 4 * 0 + 2 = j + 2 by omega, limbAt_of_lt (by omega)]
    have hf3 : (limbAt buf (j + 4 * 0 + 3)).toNat = x3.toNat := by
      rw [show j + 4 * 0 + 3 = j + 3 by omega, limbAt_of_lt (by omega)]
    have hq1_lt : 1 < q.toNat := by omega
    refine ⟨?_, ?_⟩
    · intro b idx hb' hidx
      cases b with
      | zero =>
        have hpos : j + 4 * 0 + idx = j + idx := by omega
        rw [hpos, hout (j + idx) (Or.inl (by omega)), hstep idx hidx]
        dsimp only [b4, b3, b2, b1]
        have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set]; omega) (by omega)]
          change (limbAt (buf.set j y0 _) j).toNat < 2 * q.toNat ∧
            (limbAt (buf.set j y0 _) j).toNat % q.toNat = _
          rw [limbAt_set_eq (by omega)]
          refine ⟨hy0Lt, ?_⟩
          rw [ite_eq_left (by decide : 0 < 2 ^ 0)]; unfold difSpec
          simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
          rw [hf0, hf1, hf2, hf3, Nat.mod_mod, hy0Mod, Nat.add_mod, ha0Mod, ha1Mod, ← Nat.add_mod]
        · rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_eq (by rw [Array.size_set]; omega)]
          refine ⟨hy1Lt, ?_⟩
          rw [ite_eq_right (by decide : ¬ 1 < 2 ^ 0), ite_eq_left (by decide : 1 < 2 * 2 ^ 0)]; unfold difSpec
          simp only [Nat.pow_zero, Nat.sub_self, Nat.zero_add, Nat.mul_one, Nat.mul_zero,
            Nat.mod_eq_of_lt hq1_lt]
          rw [hf0, hf1, hf2, hf3, Nat.mod_mod, Nat.mod_mod, hy1Mod]
          have hA : (a0.toNat + q.toNat - a1.toNat % q.toNat) % q.toNat =
              (a0.toNat % q.toNat + q.toNat - a1.toNat % q.toNat) % q.toNat := by
            have hbLt : a1.toNat % q.toNat < q.toNat := Nat.mod_lt _ hqPos
            rw [Nat.add_sub_assoc (Nat.le_of_lt hbLt) a0.toNat,
              Nat.add_sub_assoc (Nat.le_of_lt hbLt) (a0.toNat % q.toNat),
              Nat.add_mod a0.toNat, Nat.add_mod (a0.toNat % q.toNat) (q.toNat - a1.toNat % q.toNat), Nat.mod_mod]
          rw [hA, ha0Mod, ha1Mod]
          have hB : (x1.toNat + x3.toNat) % q.toNat < q.toNat := Nat.mod_lt _ hqPos
          rw [Nat.add_sub_assoc (Nat.le_of_lt hB) ((x0.toNat + x2.toNat) % q.toNat),
            Nat.add_sub_assoc (Nat.le_of_lt hB) (x0.toNat + x2.toNat),
            Nat.add_mod ((x0.toNat + x2.toNat) % q.toNat), Nat.mod_mod, ← Nat.add_mod]
        · rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_eq (by rw [Array.size_set, Array.size_set]; omega)]
          refine ⟨hy2Lt, ?_⟩
          rw [ite_eq_right (by decide : ¬ 2 < 2 ^ 0), ite_eq_right (by decide : ¬ 2 < 2 * 2 ^ 0),
            ite_eq_left (by decide : 2 < 3 * 2 ^ 0)]; unfold difSpec
          simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt hq1_lt]
          rw [hf0, hf1, hf2, hf3, Nat.mod_mod, hy2Mod, Nat.add_mod, hd0Mod, hd1Eq,
            Nat.add_mod (x0.toNat + q.toNat - x2.toNat % q.toNat), Nat.mod_mod]
        · rw [limbAt_set_eq (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)]
          refine ⟨hy3Lt, ?_⟩
          rw [ite_eq_right (by decide : ¬ 3 < 2 ^ 0), ite_eq_right (by decide : ¬ 3 < 2 * 2 ^ 0),
            ite_eq_right (by decide : ¬ 3 < 3 * 2 ^ 0)]; unfold difSpec
          simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_self, Nat.zero_add, Nat.mul_zero,
            Nat.mod_eq_of_lt hq1_lt]
          rw [hf0, hf1, hf2, hf3, Nat.mod_mod, Nat.mod_mod, hy3Mod]
          have hA : (d0.toNat + q.toNat - d1.toNat % q.toNat) % q.toNat =
              (d0.toNat % q.toNat + q.toNat - d1.toNat % q.toNat) % q.toNat := by
            have hbLt : d1.toNat % q.toNat < q.toNat := Nat.mod_lt _ hqPos
            rw [Nat.add_sub_assoc (Nat.le_of_lt hbLt) d0.toNat,
              Nat.add_sub_assoc (Nat.le_of_lt hbLt) (d0.toNat % q.toNat),
              Nat.add_mod d0.toNat, Nat.add_mod (d0.toNat % q.toNat) (q.toNat - d1.toNat % q.toNat), Nat.mod_mod]
          rw [hA, hd0Mod, hd1Eq, Nat.mod_mod]
      | succ b' =>
        have hpos : j + 4 * (b' + 1) + idx = (j + 4) + 4 * b' + idx := by omega
        rw [hpos]
        have ⟨h1, h2⟩ := hmid b' idx (by omega) hidx
        refine ⟨h1, ?_⟩
        rw [h2]
        apply difSpec_congr _ idx hidx
        intro i _
        dsimp only [b4, b3, b2, b1]
        rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_ne (by omega) (by omega),
          show j + 4 + 4 * b' + i = j + 4 * (b' + 1) + i by omega]
    · intro t ht
      rw [hout t (by omega)]
      dsimp only [b4, b3, b2, b1]
      rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
        limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
        limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
        limbAt_set_ne (by omega) (by omega)]

private theorem difFwdTopR2Loop_spec (q q2 root : UInt64) (buf pows : Array UInt64)
    (half j0 j1 i0 rem : Nat)
    (hb0 : j0 + rem ≤ buf.size) (hb1 : j1 + rem ≤ buf.size)
    (hp : 2 * i0 + 2 * rem ≤ pows.size) (hdisj : j0 + rem ≤ j1)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hpows : ∀ r, r < i0 + rem →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf0 : ∀ r, r < rem → (limbAt buf (j0 + r)).toNat < 2 * q.toNat)
    (hbuf1 : ∀ r, r < rem → (limbAt buf (j1 + r)).toNat < 2 * q.toNat) :
    let out := difFwdTopR2Loop q q2 buf pows half j0 j1 (2 * i0) rem hb0 hb1 hp
    (∀ r, r < rem →
      (limbAt out (j0 + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + r)).toNat % q.toNat =
        ((limbAt buf (j0 + r)).toNat + (limbAt buf (j1 + r)).toNat) % q.toNat ∧
      (limbAt out (j1 + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j1 + r)).toNat % q.toNat =
        (((limbAt buf (j0 + r)).toNat + q.toNat - (limbAt buf (j1 + r)).toNat % q.toNat) *
          (root.toNat ^ (i0 + r) % q.toNat)) % q.toNat) ∧
    (∀ t, (t < j0 ∨ j0 + rem ≤ t) → (t < j1 ∨ j1 + rem ≤ t) → limbAt out t = limbAt buf t) := by
  induction rem generalizing buf j0 j1 i0 with
  | zero => exact ⟨fun r hr => by omega, fun _ _ _ => rfl⟩
  | succ rem' ih =>
    unfold difFwdTopR2Loop
    let u := buf[j0]'(by omega)
    let v := buf[j1]'(by omega)
    let s := add2Q q2 u v
    let d := u + q2 - v
    let w := pows[2 * i0]'(by omega)
    let wq := pows[2 * i0 + 1]'(by omega)
    let t := mulShoup q w wq d
    let b1 := buf.set j0 s (by omega)
    let b2 := b1.set j1 t (by rw [Array.size_set]; omega)
    have hu : u.toNat < 2 * q.toNat := by
      have := hbuf0 0 (by omega); rwa [Nat.add_zero, limbAt_of_lt (by omega)] at this
    have hv : v.toNat < 2 * q.toNat := by
      have := hbuf1 0 (by omega); rwa [Nat.add_zero, limbAt_of_lt (by omega)] at this
    have ⟨hwLt, hwEq, hwqEq⟩ := hpows i0 (by omega)
    rw [limbAt_of_lt (by omega)] at hwLt hwEq
    rw [limbAt_of_lt (by omega)] at hwqEq
    have ⟨hsLt, hsMod⟩ := add2Q_spec q q2 u v hq2 hq4 hu hv
    have ⟨_, hdMod⟩ := sub2Q_raw_spec q q2 u v hqPos hq2 hq4 hu hv
    have ⟨htLt, htMod⟩ := mulShoup_spec q w wq d hqPos hq4 hwLt (by rw [hwqEq, hwEq])
    have htEq : t.toNat % q.toNat =
        ((u.toNat + q.toNat - v.toNat % q.toNat) * (root.toNat ^ i0 % q.toNat)) % q.toNat := by
      dsimp only [t]; rw [htMod, hwEq, Nat.mul_mod d.toNat, hdMod, ← Nat.mul_mod]
    have htwNext : 2 * (i0 + 1) = 2 * i0 + 2 := by omega
    have ⟨hmid, hout⟩ := ih b2 (j0 + 1) (j1 + 1) (i0 + 1)
      (by rw [Array.size_set, Array.size_set]; omega)
      (by rw [Array.size_set, Array.size_set]; omega)
      (by omega) (by omega)
      (fun r hr => hpows r (by omega))
      (fun r hr => by
        dsimp only [b2, b1]
        rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_ne (by omega) (by omega)]
        have := hbuf0 (r + 1) (by omega)
        rwa [show j0 + (r + 1) = j0 + 1 + r by omega] at this)
      (fun r hr => by
        dsimp only [b2, b1]
        rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_ne (by omega) (by omega)]
        have := hbuf1 (r + 1) (by omega)
        rwa [show j1 + (r + 1) = j1 + 1 + r by omega] at this)
    have hrecEq :
        difFwdTopR2Loop q q2 b2 pows half (j0 + 1) (j1 + 1) (2 * i0 + 2) rem'
          (by rw [Array.size_set, Array.size_set]; omega)
          (by rw [Array.size_set, Array.size_set]; omega) (by omega) =
        difFwdTopR2Loop q q2 b2 pows half (j0 + 1) (j1 + 1) (2 * (i0 + 1)) rem'
          (by rw [Array.size_set, Array.size_set]; omega)
          (by rw [Array.size_set, Array.size_set]; omega) (by omega) := by
      congr 1
    rw [hrecEq]
    refine ⟨?_, ?_⟩
    · intro r hr
      cases r with
      | zero =>
        change (limbAt (difFwdTopR2Loop q q2 b2 pows half (j0 + 1) (j1 + 1) (2 * (i0 + 1)) rem' _ _ _) j0).toNat < 2 * q.toNat ∧
          (limbAt (difFwdTopR2Loop q q2 b2 pows half (j0 + 1) (j1 + 1) (2 * (i0 + 1)) rem' _ _ _) j0).toNat % q.toNat =
            ((limbAt buf j0).toNat + (limbAt buf j1).toNat) % q.toNat ∧
          (limbAt (difFwdTopR2Loop q q2 b2 pows half (j0 + 1) (j1 + 1) (2 * (i0 + 1)) rem' _ _ _) j1).toNat < 2 * q.toNat ∧
          (limbAt (difFwdTopR2Loop q q2 b2 pows half (j0 + 1) (j1 + 1) (2 * (i0 + 1)) rem' _ _ _) j1).toNat % q.toNat =
            (((limbAt buf j0).toNat + q.toNat - (limbAt buf j1).toNat % q.toNat) * (root.toNat ^ i0 % q.toNat)) % q.toNat
        rw [hout j0 (Or.inl (by omega)) (Or.inl (by omega)),
          hout j1 (Or.inr (by omega)) (Or.inl (by omega))]
        dsimp only [b2, b1]
        rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega), limbAt_set_eq (by omega),
          limbAt_set_eq (by rw [Array.size_set]; omega),
          limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega)]
        exact ⟨hsLt, hsMod, htLt, htEq⟩
      | succ r' =>
        have h0 : j0 + (r' + 1) = (j0 + 1) + r' := by omega
        have h1 : j1 + (r' + 1) = (j1 + 1) + r' := by omega
        have hi : i0 + (r' + 1) = (i0 + 1) + r' := by omega
        rw [h0, h1, hi]
        have h := hmid r' (by omega)
        dsimp only [b2, b1] at h
        rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_ne (by omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_ne (by omega) (by omega)] at h
        exact h
    · intro x hx0 hx1
      rw [hout x (by omega) (by omega)]
      dsimp only [b2, b1]
      rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
        limbAt_set_ne (by omega) (by omega)]

/-- One radix-4 DIF butterfly on 4 elements `(x0, x1, x2, x3)` with twiddles `(ω^i, ω^(2i), ω^(3i))`
and `J`. -/
private theorem difR4_butterfly_spec (q q2 J Jq w1 wq1 w2 wq2 w3 wq3 x0 x1 x2 x3 : UInt64)
    (ωi ω2i ω3i : Nat)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hJLt : J.toNat < q.toNat) (hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat)
    (hw1Lt : w1.toNat < q.toNat) (hw1Eq : w1.toNat = ωi % q.toNat) (hwq1 : wq1.toNat = (w1.toNat * 2 ^ 64) / q.toNat)
    (hw2Lt : w2.toNat < q.toNat) (hw2Eq : w2.toNat = ω2i % q.toNat) (hwq2 : wq2.toNat = (w2.toNat * 2 ^ 64) / q.toNat)
    (hw3Lt : w3.toNat < q.toNat) (hw3Eq : w3.toNat = ω3i % q.toNat) (hwq3 : wq3.toNat = (w3.toNat * 2 ^ 64) / q.toNat)
    (hx0 : x0.toNat < 2 * q.toNat) (hx1 : x1.toNat < 2 * q.toNat)
    (hx2 : x2.toNat < 2 * q.toNat) (hx3 : x3.toNat < 2 * q.toNat) :
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let y0 := add2Q q2 a0 a1
    let y1 := mulShoup q w2 wq2 (a0 + q2 - a1)
    let y2 := mulShoup q w1 wq1 (d0 + d1)
    let y3 := mulShoup q w3 wq3 (d0 + q2 - d1)
    y0.toNat < 2 * q.toNat ∧
    y0.toNat % q.toNat = (x0.toNat + x2.toNat + (x1.toNat + x3.toNat)) % q.toNat ∧
    y1.toNat < 2 * q.toNat ∧
    y1.toNat % q.toNat =
      (((x0.toNat + x2.toNat + q.toNat - (x1.toNat + x3.toNat) % q.toNat) % q.toNat) * (ω2i % q.toNat)) % q.toNat ∧
    y2.toNat < 2 * q.toNat ∧
    y2.toNat % q.toNat =
      (((x0.toNat + q.toNat - x2.toNat % q.toNat) +
        ((x1.toNat + q.toNat - x3.toNat % q.toNat) * J.toNat) % q.toNat) * (ωi % q.toNat)) % q.toNat ∧
    y3.toNat < 2 * q.toNat ∧
    y3.toNat % q.toNat =
      ((((x0.toNat + q.toNat - x2.toNat % q.toNat) % q.toNat + q.toNat -
        (((x1.toNat + q.toNat - x3.toNat % q.toNat) * J.toNat) % q.toNat) % q.toNat) % q.toNat) * (ω3i % q.toNat)) % q.toNat := by
  dsimp only
  have ⟨ha0Lt, ha0Mod⟩ := add2Q_spec q q2 x0 x2 hq2 hq4 hx0 hx2
  have ⟨hd0Lt, hd0Mod⟩ := sub2Q_spec q q2 x0 x2 hqPos hq2 hq4 hx0 hx2
  have ⟨ha1Lt, ha1Mod⟩ := add2Q_spec q q2 x1 x3 hq2 hq4 hx1 hx3
  have ⟨_, hsub13Mod⟩ := sub2Q_raw_spec q q2 x1 x3 hqPos hq2 hq4 hx1 hx3
  have ⟨hd1Lt, hd1Mod⟩ := mulShoup_spec q J Jq (x1 + q2 - x3) hqPos hq4 hJLt hJq
  have hd1Eq : (mulShoup q J Jq (x1 + q2 - x3)).toNat % q.toNat =
      ((x1.toNat + q.toNat - x3.toNat % q.toNat) * J.toNat) % q.toNat := by
    rw [hd1Mod, Nat.mul_mod _ J.toNat, hsub13Mod, ← Nat.mul_mod]
  have ⟨hy0Lt, hy0Mod⟩ := add2Q_spec q q2 (add2Q q2 x0 x2) (add2Q q2 x1 x3) hq2 hq4 ha0Lt ha1Lt
  have ⟨_, hsubALt⟩ := sub2Q_raw_spec q q2 (add2Q q2 x0 x2) (add2Q q2 x1 x3) hqPos hq2 hq4 ha0Lt ha1Lt
  have ⟨hy1Lt, hy1Mod⟩ := mulShoup_spec q w2 wq2 (add2Q q2 x0 x2 + q2 - add2Q q2 x1 x3) hqPos hq4 hw2Lt hwq2
  have ⟨hy2Lt, hy2Mod⟩ := mulShoup_spec q w1 wq1 (sub2Q q2 x0 x2 + mulShoup q J Jq (x1 + q2 - x3)) hqPos hq4 hw1Lt hwq1
  have ⟨_, hsubDLt⟩ := sub2Q_raw_spec q q2 (sub2Q q2 x0 x2) (mulShoup q J Jq (x1 + q2 - x3)) hqPos hq2 hq4 hd0Lt hd1Lt
  have ⟨hy3Lt, hy3Mod⟩ := mulShoup_spec q w3 wq3 (sub2Q q2 x0 x2 + q2 - mulShoup q J Jq (x1 + q2 - x3)) hqPos hq4 hw3Lt hwq3
  have hsubA : ∀ A B : Nat, (A + q.toNat - B % q.toNat) % q.toNat = (A % q.toNat + q.toNat - B % q.toNat) % q.toNat := by
    intro A B
    have hB : B % q.toNat < q.toNat := Nat.mod_lt B hqPos
    rw [Nat.add_sub_assoc (Nat.le_of_lt hB) A, Nat.add_sub_assoc (Nat.le_of_lt hB) (A % q.toNat),
      Nat.add_mod A, Nat.add_mod (A % q.toNat) (q.toNat - B % q.toNat), Nat.mod_mod]
  refine ⟨hy0Lt, ?_, hy1Lt, ?_, hy2Lt, ?_, hy3Lt, ?_⟩
  · rw [hy0Mod, Nat.add_mod, ha0Mod, ha1Mod, ← Nat.add_mod]
  · rw [hy1Mod, hw2Eq, Nat.mul_mod _ (ω2i % q.toNat), hsubALt, hsubA, ha0Mod, ha1Mod, ← hsubA]
    simp only [Nat.mod_mod]
  · have haddNoOv : (sub2Q q2 x0 x2 + mulShoup q J Jq (x1 + q2 - x3)).toNat =
        (sub2Q q2 x0 x2).toNat + (mulShoup q J Jq (x1 + q2 - x3)).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [hy2Mod, hw1Eq, haddNoOv, Nat.mul_mod _ (ωi % q.toNat),
      Nat.add_mod (sub2Q q2 x0 x2).toNat, hd0Mod, hd1Eq,
      Nat.mul_mod (x0.toNat + q.toNat - x2.toNat % q.toNat + _),
      Nat.add_mod (x0.toNat + q.toNat - x2.toNat % q.toNat)]
    simp only [Nat.mod_mod]
  · rw [hy3Mod, hw3Eq, Nat.mul_mod _ (ω3i % q.toNat), hsubDLt, hsubA, hd0Mod, hd1Eq]
    rw [Nat.mul_mod (((x0.toNat + q.toNat - x2.toNat % q.toNat) % q.toNat + q.toNat - _) % q.toNat)]
    simp only [Nat.mod_mod]

private theorem difFwdR4Inner_spec (q q2 J Jq root : UInt64) (buf pows : Array UInt64)
    (m j0 i0 step rem : Nat) (hstepPos : 1 ≤ step)
    (hremM : rem ≤ m)
    (hb : j0 + 3 * m + rem ≤ buf.size)
    (hp : 3 * (2 * (i0 * step) + rem * (2 * step)) ≤ pows.size)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hJLt : J.toNat < q.toNat) (hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat)
    (hpows : ∀ r, 2 * r + 1 < pows.size →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf : ∀ c r, c < 4 → r < rem → (limbAt buf (j0 + c * m + r)).toNat < 2 * q.toNat) :
    let ω := root.toNat ^ step
    let out := difFwdR4Inner q q2 J Jq buf pows m j0 (2 * (i0 * step)) (2 * step) rem (by omega) hb hp
    (∀ r, r < rem →
      let x0 := (limbAt buf (j0 + r)).toNat
      let x1 := (limbAt buf (j0 + m + r)).toNat
      let x2 := (limbAt buf (j0 + 2 * m + r)).toNat
      let x3 := (limbAt buf (j0 + 3 * m + r)).toNat
      (limbAt out (j0 + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + r)).toNat % q.toNat = (x0 + x2 + (x1 + x3)) % q.toNat ∧
      (limbAt out (j0 + m + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + m + r)).toNat % q.toNat =
        (((x0 + x2 + q.toNat - (x1 + x3) % q.toNat) % q.toNat) * (ω ^ (2 * (i0 + r)) % q.toNat)) % q.toNat ∧
      (limbAt out (j0 + 2 * m + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + 2 * m + r)).toNat % q.toNat =
        (((x0 + q.toNat - x2 % q.toNat) + ((x1 + q.toNat - x3 % q.toNat) * J.toNat) % q.toNat) *
          (ω ^ (i0 + r) % q.toNat)) % q.toNat ∧
      (limbAt out (j0 + 3 * m + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + 3 * m + r)).toNat % q.toNat =
        ((((x0 + q.toNat - x2 % q.toNat) % q.toNat + q.toNat -
          (((x1 + q.toNat - x3 % q.toNat) * J.toNat) % q.toNat) % q.toNat) % q.toNat) *
          (ω ^ (3 * (i0 + r)) % q.toNat)) % q.toNat) ∧
    (∀ t, (∀ c, c < 4 → t < j0 + c * m ∨ j0 + c * m + rem ≤ t) → limbAt out t = limbAt buf t) := by
  induction rem generalizing buf j0 i0 with
  | zero => exact ⟨fun r hr => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold difFwdR4Inner
    dsimp only
    let j1 := j0 + m
    let j2 := j1 + m
    let j3 := j2 + m
    let x0 := buf[j0]'(by omega)
    let x1 := buf[j1]'(by omega)
    let x2 := buf[j2]'(by omega)
    let x3 := buf[j3]'(by omega)
    let idx := 2 * (i0 * step)
    let idx2 := idx + idx
    let idx3 := idx2 + idx
    have hmul : (rem' + 1) * (2 * step) = rem' * (2 * step) + 2 * step := Nat.succ_mul rem' (2 * step)
    let w1 := pows[idx]'(by omega)
    let wq1 := pows[idx + 1]'(by omega)
    let w2 := pows[idx2]'(by omega)
    let wq2 := pows[idx2 + 1]'(by omega)
    let w3 := pows[idx3]'(by omega)
    let wq3 := pows[idx3 + 1]'(by omega)
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let y0 := add2Q q2 a0 a1
    let y1 := mulShoup q w2 wq2 (a0 + q2 - a1)
    let y2 := mulShoup q w1 wq1 (d0 + d1)
    let y3 := mulShoup q w3 wq3 (d0 + q2 - d1)
    let b1 := buf.set j0 y0 (by omega)
    let b2 := b1.set j1 y1 (by rw [Array.size_set]; omega)
    let b3 := b2.set j2 y2 (by rw [Array.size_set, Array.size_set]; omega)
    let b4 := b3.set j3 y3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
    have hidx2Eq : idx2 = 2 * (2 * (i0 * step)) := by dsimp only [idx2, idx]; omega
    have hidx3Eq : idx3 = 2 * (3 * (i0 * step)) := by dsimp only [idx3, idx2, idx]; omega
    have ⟨hw1Lt, hw1Eq, hwq1⟩ := hpows (i0 * step) (by omega)
    have ⟨hw2Lt, hw2Eq, hwq2⟩ := hpows (2 * (i0 * step)) (by omega)
    have ⟨hw3Lt, hw3Eq, hwq3⟩ := hpows (3 * (i0 * step)) (by omega)
    rw [limbAt_of_lt (by omega)] at hw1Lt hw1Eq hwq1
    rw [← hidx2Eq, limbAt_of_lt (by omega)] at hw2Lt hw2Eq
    rw [show 2 * (2 * (i0 * step)) + 1 = idx2 + 1 by omega, limbAt_of_lt (by omega)] at hwq2
    rw [← hidx3Eq, limbAt_of_lt (by omega)] at hw3Lt hw3Eq
    rw [show 2 * (3 * (i0 * step)) + 1 = idx3 + 1 by omega, limbAt_of_lt (by omega)] at hwq3
    have hpow1 : root.toNat ^ (i0 * step) = (root.toNat ^ step) ^ i0 := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have hpow2 : root.toNat ^ (2 * (i0 * step)) = (root.toNat ^ step) ^ (2 * i0) := by
      rw [← Nat.pow_mul]; congr 1; ac_rfl
    have hpow3 : root.toNat ^ (3 * (i0 * step)) = (root.toNat ^ step) ^ (3 * i0) := by
      rw [← Nat.pow_mul]; congr 1; ac_rfl
    have hx0 : x0.toNat < 2 * q.toNat := by have := hbuf 0 0 (by omega) (by omega); simp only [Nat.zero_mul, Nat.add_zero] at this; rwa [limbAt_of_lt (by omega)] at this
    have hx1 : x1.toNat < 2 * q.toNat := by have := hbuf 1 0 (by omega) (by omega); simp only [Nat.one_mul, Nat.add_zero] at this; rwa [limbAt_of_lt (by omega)] at this
    have hx2 : x2.toNat < 2 * q.toNat := by have := hbuf 2 0 (by omega) (by omega); simp only [Nat.add_zero] at this; rwa [show j0 + 2 * m = j2 by omega, limbAt_of_lt (by omega)] at this
    have hx3 : x3.toNat < 2 * q.toNat := by have := hbuf 3 0 (by omega) (by omega); simp only [Nat.add_zero] at this; rwa [show j0 + 3 * m = j3 by omega, limbAt_of_lt (by omega)] at this
    have hbf := difR4_butterfly_spec q q2 J Jq w1 wq1 w2 wq2 w3 wq3 x0 x1 x2 x3
      ((root.toNat ^ step) ^ i0) ((root.toNat ^ step) ^ (2 * i0)) ((root.toNat ^ step) ^ (3 * i0))
      hqPos hq2 hq4 hJLt hJq
      hw1Lt (by rw [hw1Eq, hpow1]) (by rw [hwq1, hw1Eq])
      hw2Lt (by rw [hw2Eq, hpow2]) (by rw [hwq2, hw2Eq])
      hw3Lt (by rw [hw3Eq, hpow3]) (by rw [hwq3, hw3Eq])
      hx0 hx1 hx2 hx3
    dsimp only at hbf
    have hidxNext : 2 * ((i0 + 1) * step) = idx + 2 * step := by
      dsimp only [idx]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have hb4Ne : ∀ t, t ≠ j0 → t ≠ j1 → t ≠ j2 → t ≠ j3 → limbAt b4 t = limbAt buf t := by
      intro t h0 h1 h2 h3
      dsimp only [b4, b3, b2, b1]
      rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) h3.symm,
        limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) h2.symm,
        limbAt_set_ne (by rw [Array.size_set]; omega) h1.symm,
        limbAt_set_ne (by omega) h0.symm]
    have hnextP : 3 * (2 * ((i0 + 1) * step) + rem' * (2 * step)) ≤ pows.size := by
      rw [hidxNext, show idx + 2 * step + rem' * (2 * step) = idx + (rem' + 1) * (2 * step) by rw [hmul]; omega]
      exact hp
    have hb4next : j0 + 1 + 3 * m + rem' ≤ b4.size := by
      rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; omega
    have ⟨hmid, hout⟩ := ih b4 (j0 + 1) (i0 + 1) (by omega) hb4next hnextP
      (fun c r hc hr => by
        have hne : j0 + 1 + c * m + r ≠ j0 ∧ j0 + 1 + c * m + r ≠ j1 ∧
            j0 + 1 + c * m + r ≠ j2 ∧ j0 + 1 + c * m + r ≠ j3 := by
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
            exact ⟨by omega, by omega, by omega, by omega⟩
        rw [hb4Ne _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2]
        have := hbuf c (r + 1) hc (by omega)
        rwa [show j0 + c * m + (r + 1) = j0 + 1 + c * m + r by omega] at this)
    have hrecEq :
        difFwdR4Inner q q2 J Jq b4 pows m (j0 + 1) (idx + 2 * step) (2 * step) rem' (by omega)
          (by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; omega)
          (by rw [show idx + 2 * step + rem' * (2 * step) = idx + (rem' + 1) * (2 * step) by rw [hmul]; omega]; exact hp) =
        difFwdR4Inner q q2 J Jq b4 pows m (j0 + 1) (2 * ((i0 + 1) * step)) (2 * step) rem' (by omega)
          hb4next hnextP := by
      congr 1; exact hidxNext.symm
    rw [hrecEq]
    refine ⟨?_, ?_⟩
    · intro r hr
      cases r with
      | zero =>
        simp only [Nat.add_zero]
        have hkeep : ∀ k, (k = j0 ∨ k = j1 ∨ k = j2 ∨ k = j3) →
            limbAt (difFwdR4Inner q q2 J Jq b4 pows m (j0 + 1) (2 * ((i0 + 1) * step)) (2 * step) rem' (by omega) hb4next hnextP) k =
            limbAt b4 k := by
          intro k hk
          apply hout k
          intro c hc
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
            rcases hk with rfl | rfl | rfl | rfl <;>
            (first | (left; omega) | (right; omega))
        rw [show j0 + 2 * m = j2 by omega, show j0 + 3 * m = j3 by omega]
        rw [hkeep j0 (Or.inl rfl), hkeep j1 (Or.inr (Or.inl rfl)),
          hkeep j2 (Or.inr (Or.inr (Or.inl rfl))), hkeep j3 (Or.inr (Or.inr (Or.inr rfl)))]
        dsimp only [b4, b3, b2, b1]
        rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_eq (by omega)]
        rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_eq (by rw [Array.size_set]; omega)]
        rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_eq (by rw [Array.size_set, Array.size_set]; omega)]
        rw [limbAt_set_eq (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)]
        rw [limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega),
          limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega)]
        exact hbf
      | succ r' =>
        have h := hmid r' (by omega)
        have h0 : j0 + (r' + 1) = j0 + 1 + r' := by omega
        have h1 : j0 + m + (r' + 1) = j0 + 1 + m + r' := by omega
        have h2 : j0 + 2 * m + (r' + 1) = j0 + 1 + 2 * m + r' := by omega
        have h3 : j0 + 3 * m + (r' + 1) = j0 + 1 + 3 * m + r' := by omega
        have hi : i0 + (r' + 1) = i0 + 1 + r' := by omega
        rw [h0, h1, h2, h3, hi]
        rw [hb4Ne (j0 + 1 + r') (by omega) (by omega) (by omega) (by omega),
          hb4Ne (j0 + 1 + m + r') (by omega) (by omega) (by omega) (by omega),
          hb4Ne (j0 + 1 + 2 * m + r') (by omega) (by omega) (by omega) (by omega),
          hb4Ne (j0 + 1 + 3 * m + r') (by omega) (by omega) (by omega) (by omega)] at h
        exact h
    · intro t ht
      have ht' : ∀ c, c < 4 → t < j0 + 1 + c * m ∨ j0 + 1 + c * m + rem' ≤ t := by
        intro c hc
        rcases ht c hc with h1 | h2
        · left; omega
        · right; omega
      rw [hout t ht']
      have hne0 : t ≠ j0 := by rcases ht 0 (by omega) with h1 | h2 <;> omega
      have hne1 : t ≠ j1 := by rcases ht 1 (by omega) with h1 | h2 <;> omega
      have hne2 : t ≠ j2 := by rcases ht 2 (by omega) with h1 | h2 <;> omega
      have hne3 : t ≠ j3 := by rcases ht 3 (by omega) with h1 | h2 <;> omega
      exact hb4Ne t hne0 hne1 hne2 hne3

private theorem difFwdR4Inner_congr_idx {q q2 J Jq : UInt64} {buf pows : Array UInt64}
    {m j0 i1 i2 step2 rem : Nat} {hm1 hm2 hb1 hb2 hp1 hp2} (h : i1 = i2) :
    difFwdR4Inner q q2 J Jq buf pows m j0 i1 step2 rem hm1 hb1 hp1 =
    difFwdR4Inner q q2 J Jq buf pows m j0 i2 step2 rem hm2 hb2 hp2 := by
  subst h; rfl

private theorem difFwdR4Blocks_congr_buf {q q2 J Jq : UInt64} {b1 b2 pows : Array UInt64}
    {m step2 off rem : Nat} {hm hs hb1 hb2 hp} (h : b1 = b2) :
    difFwdR4Blocks q q2 J Jq b1 pows m step2 off rem hm hs hb1 hp =
    difFwdR4Blocks q q2 J Jq b2 pows m step2 off rem hm hs hb2 hp := by
  subst h; rfl

private theorem difFwdR4Blocks_spec (q q2 J Jq root : UInt64) (buf pows : Array UInt64)
    (m step off rem : Nat) (hm : 1 ≤ m) (hstepPos : 1 ≤ step)
    (hb : off + rem * (4 * m) ≤ buf.size)
    (hp : 3 * (m * (2 * step)) ≤ pows.size)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hJLt : J.toNat < q.toNat) (hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat)
    (hpows : ∀ r, 2 * r + 1 < pows.size →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf : ∀ t, off ≤ t → t < off + rem * (4 * m) → (limbAt buf t).toNat < 2 * q.toNat) :
    let ω := root.toNat ^ step
    let out := difFwdR4Blocks q q2 J Jq buf pows m (2 * step) off rem hm (by omega) hb hp
    (∀ b i, b < rem → i < m →
      let base := off + b * (4 * m)
      let x0 := (limbAt buf (base + i)).toNat
      let x1 := (limbAt buf (base + m + i)).toNat
      let x2 := (limbAt buf (base + 2 * m + i)).toNat
      let x3 := (limbAt buf (base + 3 * m + i)).toNat
      (limbAt out (base + i)).toNat < 2 * q.toNat ∧
      (limbAt out (base + i)).toNat % q.toNat = (x0 + x2 + (x1 + x3)) % q.toNat ∧
      (limbAt out (base + m + i)).toNat < 2 * q.toNat ∧
      (limbAt out (base + m + i)).toNat % q.toNat =
        (((x0 + x2 + q.toNat - (x1 + x3) % q.toNat) % q.toNat) * (ω ^ (2 * i) % q.toNat)) % q.toNat ∧
      (limbAt out (base + 2 * m + i)).toNat < 2 * q.toNat ∧
      (limbAt out (base + 2 * m + i)).toNat % q.toNat =
        (((x0 + q.toNat - x2 % q.toNat) + ((x1 + q.toNat - x3 % q.toNat) * J.toNat) % q.toNat) *
          (ω ^ i % q.toNat)) % q.toNat ∧
      (limbAt out (base + 3 * m + i)).toNat < 2 * q.toNat ∧
      (limbAt out (base + 3 * m + i)).toNat % q.toNat =
        ((((x0 + q.toNat - x2 % q.toNat) % q.toNat + q.toNat -
          (((x1 + q.toNat - x3 % q.toNat) * J.toNat) % q.toNat) % q.toNat) % q.toNat) *
          (ω ^ (3 * i) % q.toNat)) % q.toNat) ∧
    (∀ t, t < off ∨ off + rem * (4 * m) ≤ t → limbAt out t = limbAt buf t) := by
  induction rem generalizing buf off with
  | zero => exact ⟨fun b _ hb' _ => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold difFwdR4Blocks
    dsimp only
    have hmul : (rem' + 1) * (4 * m) = rem' * (4 * m) + 4 * m := Nat.succ_mul rem' (4 * m)
    let j1 := off + m
    let j2 := j1 + m
    let j3 := j2 + m
    let x0 := buf[off]'(by omega)
    let x1 := buf[j1]'(by omega)
    let x2 := buf[j2]'(by omega)
    let x3 := buf[j3]'(by omega)
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let b1 := buf.set off (add2Q q2 a0 a1) (by omega)
    let b2 := b1.set j1 (sub2Q q2 a0 a1) (by rw [Array.size_set]; omega)
    let b3 := b2.set j2 (add2Q q2 d0 d1) (by rw [Array.size_set, Array.size_set]; omega)
    let b4 := b3.set j3 (sub2Q q2 d0 d1) (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
    have hsz4 : b4.size = buf.size := by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]
    have hx0 : x0.toNat < 2 * q.toNat := by have := hbuf off (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hx1 : x1.toNat < 2 * q.toNat := by have := hbuf j1 (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hx2 : x2.toNat < 2 * q.toNat := by have := hbuf j2 (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hx3 : x3.toNat < 2 * q.toNat := by have := hbuf j3 (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have ⟨ha0Lt, ha0Mod⟩ := add2Q_spec q q2 x0 x2 hq2 hq4 hx0 hx2
    have ⟨hd0Lt, hd0Mod⟩ := sub2Q_spec q q2 x0 x2 hqPos hq2 hq4 hx0 hx2
    have ⟨ha1Lt, ha1Mod⟩ := add2Q_spec q q2 x1 x3 hq2 hq4 hx1 hx3
    have ⟨_, hsub13Mod⟩ := sub2Q_raw_spec q q2 x1 x3 hqPos hq2 hq4 hx1 hx3
    have ⟨hd1Lt, hd1Mod⟩ := mulShoup_spec q J Jq (x1 + q2 - x3) hqPos hq4 hJLt hJq
    have hd1Eq : d1.toNat % q.toNat = ((x1.toNat + q.toNat - x3.toNat % q.toNat) * J.toNat) % q.toNat := by
      dsimp only [d1]; rw [hd1Mod, Nat.mul_mod _ J.toNat, hsub13Mod, ← Nat.mul_mod]
    have ⟨hy0Lt, hy0Mod⟩ := add2Q_spec q q2 a0 a1 hq2 hq4 ha0Lt ha1Lt
    have ⟨hy1Lt, hy1Mod⟩ := sub2Q_spec q q2 a0 a1 hqPos hq2 hq4 ha0Lt ha1Lt
    have ⟨hy2Lt, hy2Mod⟩ := add2Q_spec q q2 d0 d1 hq2 hq4 hd0Lt hd1Lt
    have ⟨hy3Lt, hy3Mod⟩ := sub2Q_spec q q2 d0 d1 hqPos hq2 hq4 hd0Lt hd1Lt
    have hb4Ne : ∀ t, t ≠ off → t ≠ j1 → t ≠ j2 → t ≠ j3 → limbAt b4 t = limbAt buf t := by
      intro t h0 h1 h2 h3
      dsimp only [b4, b3, b2, b1]
      rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) h3.symm,
        limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) h2.symm,
        limbAt_set_ne (by rw [Array.size_set]; omega) h1.symm,
        limbAt_set_ne (by omega) h0.symm]
    have hp1 : 3 * (2 * (1 * step) + (m - 1) * (2 * step)) ≤ pows.size := by
      have : 2 * (1 * step) + (m - 1) * (2 * step) = m * (2 * step) := by
        rw [Nat.one_mul, Nat.add_comm, ← Nat.succ_mul, show (m - 1).succ = m by omega]
      rw [this]; exact hp
    have hb4Bound : off + 1 + 3 * m + (m - 1) ≤ b4.size := by rw [hsz4]; omega
    let b5 := difFwdR4Inner q q2 J Jq b4 pows m (off + 1) (2 * (1 * step)) (2 * step) (m - 1)
      (by omega) hb4Bound hp1
    have ⟨hinnMid, hinnOut⟩ := difFwdR4Inner_spec q q2 J Jq root b4 pows m (off + 1) 1 step (m - 1)
      hstepPos (by omega) hb4Bound hp1 hqPos hq2 hq4 hJLt hJq hpows
      (fun c r hc hr => by
        have hne : off + 1 + c * m + r ≠ off ∧ off + 1 + c * m + r ≠ j1 ∧
            off + 1 + c * m + r ≠ j2 ∧ off + 1 + c * m + r ≠ j3 := by
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
            exact ⟨by omega, by omega, by omega, by omega⟩
        rw [hb4Ne _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2]
        have hlt : off + 1 + c * m + r < off + (rem' + 1) * (4 * m) := by
          have : c * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
          omega
        exact hbuf _ (by omega) hlt)
    have hsz5 : b5.size = buf.size := by dsimp only [b5]; rw [difFwdR4Inner_size, hsz4]
    have h1mul : 2 * step = 2 * (1 * step) := by rw [Nat.one_mul]
    have hih := ih b5 (off + 4 * m) (by rw [hsz5]; omega)
      (fun t ht1 ht2 => by
        have htOut : ∀ c, c < 4 → t < off + 1 + c * m ∨ off + 1 + c * m + (m - 1) ≤ t := by
          intro c hc
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
            (right; omega)
        rw [hinnOut t htOut, hb4Ne t (by omega) (by omega) (by omega) (by omega)]
        exact hbuf t (by omega) (by omega))
    dsimp only at hih
    obtain ⟨hmid, hout⟩ := hih
    rw [difFwdR4Blocks_congr_buf (b2 := b5) (hb2 := by rw [hsz5]; omega)
      (difFwdR4Inner_congr_idx h1mul)]
    have hmul1 : ∀ x : Nat, (x * (1 % q.toNat)) % q.toNat = x % q.toNat := by
      intro x; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
    refine ⟨?_, ?_⟩
    · intro b i hb' hi
      cases b with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero]
        cases i with
        | zero =>
          simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, hmul1]
          rw [show off + 2 * m = j2 by omega, show off + 3 * m = j3 by omega]
          rw [hout off (Or.inl (by omega)), hout j1 (Or.inl (by omega)),
            hout j2 (Or.inl (by omega)), hout j3 (Or.inl (by omega))]
          have hkeep5 : ∀ k, (k = off ∨ k = j1 ∨ k = j2 ∨ k = j3) → limbAt b5 k = limbAt b4 k := by
            intro k hk; apply hinnOut k; intro c hc
            rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
              rcases hk with rfl | rfl | rfl | rfl <;>
              (first | (left; omega) | (right; omega))
          rw [hkeep5 off (Or.inl rfl), hkeep5 j1 (Or.inr (Or.inl rfl)),
            hkeep5 j2 (Or.inr (Or.inr (Or.inl rfl))), hkeep5 j3 (Or.inr (Or.inr (Or.inr rfl)))]
          dsimp only [b4, b3, b2, b1]
          rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
            limbAt_set_eq (by omega)]
          rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_eq (by rw [Array.size_set]; omega)]
          rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_eq (by rw [Array.size_set, Array.size_set]; omega)]
          rw [limbAt_set_eq (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)]
          rw [limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega),
            limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega)]
          have hsubA : ∀ A B : Nat, (A + q.toNat - B % q.toNat) % q.toNat =
              (A % q.toNat + q.toNat - B % q.toNat) % q.toNat := by
            intro A B
            have hB : B % q.toNat < q.toNat := Nat.mod_lt B hqPos
            rw [Nat.add_sub_assoc (Nat.le_of_lt hB) A, Nat.add_sub_assoc (Nat.le_of_lt hB) (A % q.toNat)]
            conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          refine ⟨hy0Lt, ?_, hy1Lt, ?_, hy2Lt, ?_, hy3Lt, ?_⟩
          · rw [hy0Mod, Nat.add_mod, ha0Mod, ha1Mod, ← Nat.add_mod]
          · rw [hy1Mod, hsubA, ha0Mod, ha1Mod, ← hsubA, Nat.mod_mod]
          · rw [hy2Mod, Nat.add_mod, hd0Mod, hd1Eq]
            conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
          · rw [hy3Mod, hsubA, hd0Mod, hd1Eq, Nat.mod_mod, Nat.mod_mod]
        | succ i' =>
          have h0 : off + (i' + 1) = off + 1 + i' := by omega
          have h1 : off + m + (i' + 1) = off + 1 + m + i' := by omega
          have h2 : off + 2 * m + (i' + 1) = off + 1 + 2 * m + i' := by omega
          have h3 : off + 3 * m + (i' + 1) = off + 1 + 3 * m + i' := by omega
          rw [h0, h1, h2, h3]
          rw [hout (off + 1 + i') (Or.inl (by omega)),
            hout (off + 1 + m + i') (Or.inl (by omega)),
            hout (off + 1 + 2 * m + i') (Or.inl (by omega)),
            hout (off + 1 + 3 * m + i') (Or.inl (by omega))]
          have hi1 : i' + 1 = 1 + i' := by omega
          rw [hi1]
          have h := hinnMid i' (by omega)
          rw [hb4Ne (off + 1 + i') (by omega) (by omega) (by omega) (by omega),
            hb4Ne (off + 1 + m + i') (by omega) (by omega) (by omega) (by omega),
            hb4Ne (off + 1 + 2 * m + i') (by omega) (by omega) (by omega) (by omega),
            hb4Ne (off + 1 + 3 * m + i') (by omega) (by omega) (by omega) (by omega)] at h
          exact h
      | succ b' =>
        have hbase : off + (b' + 1) * (4 * m) = (off + 4 * m) + b' * (4 * m) := by
          rw [Nat.succ_mul]; omega
        rw [hbase]
        have h := hmid b' i (by omega) hi
        have hne : ∀ k, (off + 4 * m) ≤ k → limbAt b5 k = limbAt buf k := by
          intro k hk
          have htOut : ∀ c, c < 4 → k < off + 1 + c * m ∨ off + 1 + c * m + (m - 1) ≤ k := by
            intro c hc
            rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
              (right; omega)
          rw [hinnOut k htOut, hb4Ne k (by omega) (by omega) (by omega) (by omega)]
        rw [hne _ (by omega), hne _ (by omega), hne _ (by omega), hne _ (by omega)] at h
        exact h
    · intro t ht
      rw [hout t (by omega)]
      have htOut : ∀ c, c < 4 → t < off + 1 + c * m ∨ off + 1 + c * m + (m - 1) ≤ t := by
        intro c hc
        rcases ht with h1 | h2
        · left; omega
        · right
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
      rw [hinnOut t htOut, hb4Ne t (by omega) (by omega) (by omega) (by omega)]

private theorem difFwdR4Stages_spec (q q2 J Jq root : UInt64) (buf pows : Array UInt64)
    (pairs numBlocks m step : Nat) (hstepPos : 1 ≤ step)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hm : m = 4 ^ (pairs - 1))
    (hp : 3 * (m * (2 * step)) ≤ pows.size)
    (hpairsPos : 1 ≤ pairs)
    (hq2gt : 2 ≤ q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hJLt : J.toNat < q.toNat) (hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat)
    (hJpow : (root.toNat ^ step) ^ m % q.toNat = J.toNat % q.toNat)
    (hpows : ∀ r, 2 * r + 1 < pows.size →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf : ∀ t, t < buf.size → (limbAt buf t).toNat < 2 * q.toNat) :
    let out := difFwdR4Stages q q2 J Jq buf pows pairs numBlocks m (2 * step) (by omega) hsz hm hp
    ∀ b idx, b < numBlocks → idx < 4 * m →
      (limbAt out (b * (4 * m) + idx)).toNat < 2 * q.toNat ∧
      (limbAt out (b * (4 * m) + idx)).toNat % q.toNat =
        difSpec q.toNat (2 * pairs) (root.toNat ^ step) (fun i => (limbAt buf (b * (4 * m) + i)).toNat) idx := by
  have hqPos : 0 < q.toNat := by omega
  induction pairs generalizing buf numBlocks m step with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
      dsimp only
      unfold difFwdR4Stages
      have hm1 : m = 1 := by simpa using hm
      have ⟨hmid, _⟩ := difFwdLast2_spec q q2 J Jq buf 0 numBlocks (by rw [← hsz, hm1]; omega)
        hq2gt hq2 hq4 hJLt hJq (fun t _ ht => hbuf t (by rw [← hsz, hm1]; omega))
      intro b idx hb' hidx
      have h := hmid b idx hb' (by omega)
      simp only [Nat.zero_add] at h
      have hpos : b * (4 * m) + idx = 4 * b + idx := by rw [hm1]; omega
      rw [hpos]
      refine ⟨h.1, ?_⟩
      rw [h.2]
      have hωEq : (root.toNat ^ step) % q.toNat = J.toNat % q.toNat := by
        rw [hm1, Nat.pow_one] at hJpow; exact hJpow
      rw [difSpec_omega_congr hωEq _ idx (by omega)]
      apply difSpec_congr _ idx (by omega)
      intro r _; congr 3; rw [hm1]; omega
    | succ p' =>
      dsimp only
      unfold difFwdR4Stages
      dsimp only
      have hmPos : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ (by decide)
      have hhb : 0 + numBlocks * (4 * m) ≤ buf.size := by rw [Nat.zero_add, hsz]; exact Nat.le_refl _
      let buf' := difFwdR4Blocks q q2 J Jq buf pows m (2 * step) 0 numBlocks hmPos (by omega) hhb hp
      have ⟨hblk, _⟩ := difFwdR4Blocks_spec q q2 J Jq root buf pows m step 0 numBlocks hmPos hstepPos
        hhb hp hqPos hq2 hq4 hJLt hJq hpows (fun t _ ht => hbuf t (by rw [Nat.zero_add, hsz] at ht; exact ht))
      have hsz' : buf'.size = buf.size := difFwdR4Blocks_size ..
      let m' := m / 4
      have hmEq : 4 * m' = m := by
        have hpow : 4 ^ (p' + 1) = 4 ^ p' * 4 := Nat.pow_succ 4 p'
        have : m = 4 ^ p' * 4 := by simpa [hpow] using hm
        dsimp only [m']; omega
      have hm' : m' = 4 ^ ((p' + 1) - 1) := by
        have hpow : 4 ^ (p' + 1) = 4 ^ p' * 4 := Nat.pow_succ 4 p'
        have : m = 4 ^ p' * 4 := by simpa [hpow] using hm
        dsimp only [m']; simp only [Nat.add_sub_cancel]; omega
      have hnb' : (4 * numBlocks) * (4 * m') = buf'.size := by rw [hsz', ← hsz, hmEq]; ac_rfl
      have hstepEq : 4 * (2 * step) = 2 * (4 * step) := by omega
      have hp' : 3 * (m' * (2 * (4 * step))) ≤ pows.size := by
        have : m' * (2 * (4 * step)) = m * (2 * step) := by
          calc m' * (2 * (4 * step)) = (4 * m') * (2 * step) := by ac_rfl
            _ = m * (2 * step) := by rw [hmEq]
        rw [this]; exact hp
      have hJpow' : (root.toNat ^ (4 * step)) ^ m' % q.toNat = J.toNat % q.toNat := by
        rw [← Nat.pow_mul, show 4 * step * m' = step * (4 * m') by ac_rfl, hmEq, Nat.pow_mul]
        exact hJpow
      have hbuf' : ∀ t, t < buf'.size → (limbAt buf' t).toNat < 2 * q.toNat := by
        intro t ht
        rw [hsz', ← hsz] at ht
        let b := t / (4 * m)
        let remT := t % (4 * m)
        have hbLt : b < numBlocks := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
        have hremLt : remT < 4 * m := Nat.mod_lt t (by omega)
        have htEq : t = 0 + b * (4 * m) + remT := by
          have hdm := Nat.div_add_mod t (4 * m)
          rw [Nat.mul_comm (4 * m)] at hdm; dsimp only [b, remT]; omega
        let c := remT / m
        let i := remT % m
        have hiLt : i < m := Nat.mod_lt remT (by omega)
        have hremEq : remT = c * m + i := by
          have hdm := Nat.div_add_mod remT m
          rw [Nat.mul_comm m] at hdm; exact hdm.symm
        have hcLt : c < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hremLt)
        have h := hblk b i hbLt hiLt
        rw [htEq, hremEq]
        have hcCases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 :=
          match c, hcLt with
          | 0, _ => Or.inl rfl
          | 1, _ => Or.inr (Or.inl rfl)
          | 2, _ => Or.inr (Or.inr (Or.inl rfl))
          | 3, _ => Or.inr (Or.inr (Or.inr rfl))
          | _ + 4, h => absurd h (by omega)
        rcases hcCases with hc0 | hc1 | hc2 | hc3
        · rw [hc0, Nat.zero_mul, Nat.zero_add]; simpa only [Nat.zero_add] using h.1
        · rw [hc1, Nat.one_mul, ← Nat.add_assoc]; simpa only [Nat.zero_add] using h.2.2.1
        · rw [hc2, ← Nat.add_assoc]; simpa only [Nat.zero_add] using h.2.2.2.2.1
        · rw [hc3, ← Nat.add_assoc]; simpa only [Nat.zero_add] using h.2.2.2.2.2.2.1
      have hih := ih buf' (4 * numBlocks) m' (4 * step) (by omega) hnb' hm' hp' (by omega) hJpow' hbuf'
      have hrecEq :
          difFwdR4Stages q q2 J Jq buf' pows (p' + 1) (4 * numBlocks) m' (4 * (2 * step)) (by omega) hnb' hm'
            (by rw [hstepEq]; exact hp') =
          difFwdR4Stages q q2 J Jq buf' pows (p' + 1) (4 * numBlocks) m' (2 * (4 * step)) (by omega) hnb' hm' hp' := by
        congr 1
      rw [hrecEq]
      have hm2pow : m = 2 ^ (2 * (p' + 1)) := by
        have h4 : 4 ^ (p' + 1) = (2 ^ 2) ^ (p' + 1) := rfl
        rw [hm, Nat.add_sub_cancel, h4, ← Nat.pow_mul]
      have hs2 : 2 * (p' + 2) = 2 * (p' + 1) + 2 := by omega
      intro b idx hb' hidx
      let c := idx / m
      let i := idx % m
      have hiLt : i < m := Nat.mod_lt idx (by omega)
      have hcLt : c < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
      have hidxEq : idx = c * m + i := by
        have hdm := Nat.div_add_mod idx m
        rw [Nat.mul_comm m] at hdm; exact hdm.symm
      have hb4Lt : 4 * b + c < 4 * numBlocks := by omega
      have hidx4 : i < 4 * m' := by omega
      have hpos : b * (4 * m) + idx = (4 * b + c) * (4 * m') + i := by
        rw [hidxEq, hmEq, Nat.add_mul, Nat.add_assoc]
        congr 1; ac_rfl
      rw [hpos]
      have ⟨hOutLt, hOutMod⟩ := hih (4 * b + c) i hb4Lt hidx4
      refine ⟨hOutLt, ?_⟩
      rw [hOutMod, hs2]
      have hstep := difSpec_step2 q.toNat (2 * (p' + 1)) (root.toNat ^ step) J.toNat
        (fun j => (limbAt buf (b * (4 * m) + j)).toNat) hqPos (by rw [← hm2pow]; exact hJpow)
        idx (by rw [← hm2pow]; exact hidx)
      rw [hstep]
      have hω4 : (root.toNat ^ (4 * step)) % q.toNat = ((root.toNat ^ step) ^ 4 % q.toNat) % q.toNat := by
        rw [Nat.mod_mod, ← Nat.pow_mul, Nat.mul_comm step 4]
      rw [difSpec_omega_congr hω4 _ i (by rw [← hm2pow]; exact hiLt)]
      have hqBase : (4 * b + c) * (4 * m') = 0 + b * (4 * m) + c * m := by
        rw [Nat.zero_add, hmEq, Nat.add_mul]; congr 1; ac_rfl
      have hShift : ∀ r, b * (4 * m) + m + r = b * (4 * m) + (r + m) ∧
          b * (4 * m) + 2 * m + r = b * (4 * m) + (r + 2 * m) ∧
          b * (4 * m) + 3 * m + r = b * (4 * m) + (r + 3 * m) := fun r => ⟨by omega, by omega, by omega⟩
      have hcCases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 :=
        match c, hcLt with
        | 0, _ => Or.inl rfl
        | 1, _ => Or.inr (Or.inl rfl)
        | 2, _ => Or.inr (Or.inr (Or.inl rfl))
        | 3, _ => Or.inr (Or.inr (Or.inr rfl))
        | _ + 4, h => absurd h (by omega)
      rcases hcCases with hc0 | hc1 | hc2 | hc3
      · have hlt1 : idx < 2 ^ (2 * (p' + 1)) := by rw [← hm2pow, hidxEq, hc0]; omega
        rw [ite_eq_left hlt1, show i = idx by rw [hidxEq, hc0]; omega]
        apply difSpec_congr _ idx hlt1
        intro r hr
        rw [hqBase, hc0, Nat.zero_mul, Nat.add_zero]
        have h := hblk b r hb' (by rw [hm2pow]; exact hr)
        have ⟨hs1, hs2', hs3⟩ := hShift r
        simpa only [Nat.zero_add, Nat.mod_mod, ← hm2pow, hs1, hs2', hs3] using h.2.1
      · have hlt1 : ¬ idx < 2 ^ (2 * (p' + 1)) := by rw [← hm2pow, hidxEq, hc1]; omega
        have hlt2 : idx < 2 * 2 ^ (2 * (p' + 1)) := by rw [← hm2pow, hidxEq, hc1]; omega
        rw [ite_eq_right hlt1, ite_eq_left hlt2, show idx - 2 ^ (2 * (p' + 1)) = i by rw [← hm2pow, hidxEq, hc1]; omega]
        apply difSpec_congr _ i (by rw [← hm2pow]; exact hiLt)
        intro r hr
        rw [hqBase, hc1, Nat.one_mul]
        have h := hblk b r hb' (by rw [hm2pow]; exact hr)
        have ⟨hs1, hs2', hs3⟩ := hShift r
        simpa only [Nat.zero_add, Nat.mod_mod, ← hm2pow, hs1, hs2', hs3] using h.2.2.2.1
      · have hlt1 : ¬ idx < 2 ^ (2 * (p' + 1)) := by rw [← hm2pow, hidxEq, hc2]; omega
        have hlt2 : ¬ idx < 2 * 2 ^ (2 * (p' + 1)) := by rw [← hm2pow, hidxEq, hc2]; omega
        have hlt3 : idx < 3 * 2 ^ (2 * (p' + 1)) := by rw [← hm2pow, hidxEq, hc2]; omega
        rw [ite_eq_right hlt1, ite_eq_right hlt2, ite_eq_left hlt3,
          show idx - 2 * 2 ^ (2 * (p' + 1)) = i by rw [← hm2pow, hidxEq, hc2]; omega]
        apply difSpec_congr _ i (by rw [← hm2pow]; exact hiLt)
        intro r hr
        rw [hqBase, hc2]
        have h := hblk b r hb' (by rw [hm2pow]; exact hr)
        have ⟨hs1, hs2', hs3⟩ := hShift r
        simpa only [Nat.zero_add, Nat.mod_mod, ← hm2pow, hs1, hs2', hs3] using h.2.2.2.2.2.1
      · have hlt1 : ¬ idx < 2 ^ (2 * (p' + 1)) := by rw [← hm2pow, hidxEq, hc3]; omega
        have hlt2 : ¬ idx < 2 * 2 ^ (2 * (p' + 1)) := by rw [← hm2pow, hidxEq, hc3]; omega
        have hlt3 : ¬ idx < 3 * 2 ^ (2 * (p' + 1)) := by rw [← hm2pow, hidxEq, hc3]; omega
        rw [ite_eq_right hlt1, ite_eq_right hlt2, ite_eq_right hlt3,
          show idx - 3 * 2 ^ (2 * (p' + 1)) = i by rw [← hm2pow, hidxEq, hc3]; omega]
        apply difSpec_congr _ i (by rw [← hm2pow]; exact hiLt)
        intro r hr
        rw [hqBase, hc3]
        have h := hblk b r hb' (by rw [hm2pow]; exact hr)
        have ⟨hs1, hs2', hs3⟩ := hShift r
        simpa only [Nat.zero_add, Nat.mod_mod, ← hm2pow, hs1, hs2', hs3] using h.2.2.2.2.2.2.2

/-- **Full DIF forward NTT specification (`difFwdQ_spec`)**. -/
theorem difFwdQ_spec (q q2 J Jq root : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbufSz : buf.size = n) (hpowsSz : pows.size = 2 * n)
    (hk1 : 1 ≤ k)
    (hq2gt : 2 ≤ q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hJLt : J.toNat < q.toNat) (hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat)
    (hJroot : 2 ≤ k → root.toNat ^ (2 ^ (k - 2)) % q.toNat = J.toNat % q.toNat)
    (hpows : ∀ r, r < n →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf : ∀ t, t < n → (limbAt buf t).toNat < 2 * q.toNat) :
    let out := difFwdQ q q2 J Jq buf pows k n hn hbufSz hpowsSz
    ∀ idx, idx < n →
      (limbAt out idx).toNat < 2 * q.toNat ∧
      (limbAt out idx).toNat % q.toNat =
        difSpec q.toNat k root.toNat (fun i => (limbAt buf i).toNat) idx := by
  have hqPos : 0 < q.toNat := by omega
  have hpows' : ∀ r, 2 * r + 1 < pows.size →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat :=
    fun r hr => hpows r (by omega)
  dsimp only
  unfold difFwdQ
  rw [dite_eq_right (by omega : ¬ k = 0)]
  by_cases hk1Eq : k = 1
  · rw [dite_eq_left hk1Eq]
    have hn2 : n = 2 := by rw [hn, hk1Eq]
    have ⟨hmid, _⟩ := difFwdStage1_spec q q2 buf 0 1 (by rw [hbufSz, hn, hk1Eq]; decide)
      hq2gt hq2 hq4 (fun t _ ht => hbuf t (by omega))
    intro idx hidx
    have h := hmid 0 idx (by decide) (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, hk1Eq]
    have hidx2 : idx = 0 ∨ idx = 1 := by omega
    rcases hidx2 with rfl | rfl
    · unfold difSpec; dsimp only
      rw [ite_eq_left (by decide : 0 < 2 ^ 0), ite_eq_left (by decide : 0 < 2 ^ 0)]
      unfold difSpec; rfl
    · unfold difSpec; dsimp only
      rw [ite_eq_right (by decide : ¬ 1 < 2 ^ 0), ite_eq_right (by decide : ¬ 1 < 2 ^ 0)]
      unfold difSpec; simp only [Nat.sub_self, Nat.pow_zero]
  · rw [dite_eq_right hk1Eq]
    have hk2 : 2 ≤ k := by omega
    by_cases hkOdd : k % 2 = 1
    · rw [dite_eq_left hkOdd]
      dsimp only
      let half := n / 2
      have hn2 : 2 * half = n := by
        have : 2 ^ k = 2 ^ (k - 1) * 2 := by
          conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
        dsimp only [half]; omega
      have hhalfPow : half = 2 ^ (k - 1) := by
        have : 2 ^ k = 2 ^ (k - 1) * 2 := by
          conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
        dsimp only [half]; omega
      let b1 := difFwdTopR2Loop q q2 buf pows half 0 half 0 half
        (by rw [hbufSz]; omega) (by rw [hbufSz]; omega) (by rw [hpowsSz]; omega)
      have ⟨hr2Mid, _⟩ := difFwdTopR2Loop_spec q q2 root buf pows half 0 half 0 half
        (by rw [hbufSz]; omega) (by rw [hbufSz]; omega) (by rw [hpowsSz]; omega) (by omega)
        hqPos hq2 hq4 (fun r hr => hpows r (by omega))
        (fun r hr => by simpa only [Nat.zero_add] using hbuf r (by omega))
        (fun r hr => hbuf (half + r) (by omega))
      have hb1Sz : b1.size = n := by dsimp only [b1]; rw [difFwdTopR2Loop_size, hbufSz]
      let pairs := (k - 1) / 2
      let m := half / 4
      have h4m : 4 ^ (pairs - 1) * 4 = half := by
        have hkEq : k - 1 = 2 * pairs := by omega
        have h2 : 2 ^ (2 * (pairs - 1)) = 4 ^ (pairs - 1) := by rw [Nat.pow_mul]
        rw [hhalfPow, hkEq, ← h2, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
        congr 1; omega
      have h4p : 4 ^ (pairs - 1) = m := by
        dsimp only [m]; rw [← h4m, Nat.mul_div_cancel _ (by decide : 0 < 4)]
      have hm2pow : m = 2 ^ (k - 3) := by
        have h2 : 2 ^ (2 * (pairs - 1)) = 4 ^ (pairs - 1) := by rw [Nat.pow_mul]
        rw [← h4p, ← h2]; congr 1; omega
      have hJpow : (root.toNat ^ 2) ^ m % q.toNat = J.toNat % q.toNat := by
        rw [← Nat.pow_mul, hm2pow, show 2 * 2 ^ (k - 3) = 2 ^ (k - 2) by
          rw [show k - 2 = (k - 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]]
        exact hJroot hk2
      have hb1Bound : ∀ t, t < b1.size → (limbAt b1 t).toNat < 2 * q.toNat := by
        intro t ht; rw [hb1Sz] at ht
        by_cases hlt : t < half
        · have h := hr2Mid t hlt; simpa only [Nat.zero_add] using h.1
        · have h := hr2Mid (t - half) (by omega)
          have heq : half + (t - half) = t := by omega
          rw [heq] at h; exact h.2.2.1
      have hst := difFwdR4Stages_spec q q2 J Jq root b1 pows pairs 2 m 2 (by decide)
        (by rw [hb1Sz, ← hn2, ← h4p]; omega) h4p.symm
        (by rw [hpowsSz]; have : 4 * m ≤ half := Nat.mul_div_le half 4; omega)
        (by omega) hq2gt hq2 hq4 hJLt hJq hJpow hpows' hb1Bound
      have h2p : 2 * pairs = k - 1 := by omega
      intro idx hidx
      have h4mEq : 4 * m = half := by rw [← h4p, Nat.mul_comm, h4m]
      have hdifUnf : difSpec q.toNat k root.toNat (fun i => (limbAt buf i).toNat) idx =
          difSpec q.toNat ((k - 1) + 1) root.toNat (fun i => (limbAt buf i).toNat) idx := by
        congr 1; omega
      rw [hdifUnf]
      unfold difSpec; dsimp only
      rw [← hhalfPow]
      by_cases hlt : idx < half
      · rw [ite_eq_left hlt]
        have h := hst 0 idx (by decide) (by omega)
        simp only [Nat.zero_mul, Nat.zero_add] at h
        refine ⟨h.1, ?_⟩
        rw [h.2, h2p]
        have hω2 : (root.toNat ^ 2) % q.toNat = (root.toNat * root.toNat % q.toNat) % q.toNat := by
          rw [Nat.mod_mod, Nat.pow_two]
        rw [difSpec_omega_congr hω2 _ idx (by rw [← hhalfPow]; exact hlt)]
        apply difSpec_congr _ idx (by rw [← hhalfPow]; exact hlt)
        intro r hr
        have h2 := hr2Mid r (by rw [hhalfPow]; exact hr)
        rw [Nat.add_comm r half]
        simpa only [Nat.zero_add, Nat.mod_mod] using h2.2.1
      · rw [ite_eq_right hlt]
        have h := hst 1 (idx - half) (by decide) (by omega)
        have hpos : 1 * (4 * m) + (idx - half) = idx := by omega
        rw [hpos] at h
        refine ⟨h.1, ?_⟩
        rw [h.2, h2p]
        have hω2 : (root.toNat ^ 2) % q.toNat = (root.toNat * root.toNat % q.toNat) % q.toNat := by
          rw [Nat.mod_mod, Nat.pow_two]
        rw [difSpec_omega_congr hω2 _ (idx - half) (by rw [← hhalfPow]; omega)]
        apply difSpec_congr _ (idx - half) (by rw [← hhalfPow]; omega)
        intro r hr
        have h2 := hr2Mid r (by rw [hhalfPow]; exact hr)
        rw [Nat.one_mul, h4mEq, Nat.add_comm r half]
        simpa only [Nat.zero_add, Nat.mod_mod] using h2.2.2.2
    · rw [dite_eq_right hkOdd]
      dsimp only
      let pairs := k / 2
      let m := n / 4
      have h4m : 4 ^ (pairs - 1) * 4 = n := by
        have hkEq : k = 2 * pairs := by omega
        have h2 : 2 ^ (2 * (pairs - 1)) = 4 ^ (pairs - 1) := by rw [Nat.pow_mul]
        rw [hn, hkEq, ← h2, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
        congr 1; omega
      have h4p : 4 ^ (pairs - 1) = m := by
        dsimp only [m]; rw [← h4m, Nat.mul_div_cancel _ (by decide : 0 < 4)]
      have hm2pow : m = 2 ^ (k - 2) := by
        have h2 : 2 ^ (2 * (pairs - 1)) = 4 ^ (pairs - 1) := by rw [Nat.pow_mul]
        rw [← h4p, ← h2]; congr 1; omega
      have hJpow : (root.toNat ^ 1) ^ m % q.toNat = J.toNat % q.toNat := by
        rw [Nat.pow_one, hm2pow]; exact hJroot hk2
      have hst := difFwdR4Stages_spec q q2 J Jq root buf pows pairs 1 m 1 (by decide)
        (by rw [Nat.one_mul, hbufSz, ← h4p]; omega) h4p.symm
        (by rw [hpowsSz]; have : 4 * m ≤ n := Nat.mul_div_le n 4; omega)
        (by omega) hq2gt hq2 hq4 hJLt hJq hJpow hpows' (fun t ht => hbuf t (by omega))
      intro idx hidx
      have h4mEq : 4 * m = n := by rw [← h4p, Nat.mul_comm, h4m]
      have h := hst 0 idx (by decide) (by omega)
      simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_one] at h
      have h2p : 2 * pairs = k := by omega
      rw [h2p] at h
      exact h

/-! ## Section 5: In-Place DIT Inverse NTT (`ditInvQ_spec`) -/

private theorem ditInvStage1_spec (q q2 : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 2 * rem ≤ buf.size)
    (hq2gt : 2 ≤ q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hbuf : ∀ t, j ≤ t → t < j + 2 * rem → (limbAt buf t).toNat < 2 * q.toNat) (ω : Nat) :
    let out := ditInvStage1 q2 buf j rem hb
    (∀ b idx, b < rem → idx < 2 →
      (limbAt out (j + 2 * b + idx)).toNat < 2 * q.toNat ∧
      (limbAt out (j + 2 * b + idx)).toNat % q.toNat =
        ditSpec q.toNat 1 ω (fun i => (limbAt buf (j + 2 * b + i)).toNat) idx) ∧
    (∀ t, t < j ∨ j + 2 * rem ≤ t → limbAt out t = limbAt buf t) := by
  unfold ditInvStage1
  have ⟨hmid, hout⟩ := difFwdStage1_spec q q2 buf j rem hb hq2gt hq2 hq4 hbuf
  refine ⟨?_, hout⟩
  intro b idx hb' hidx
  have ⟨hlt, hmod⟩ := hmid b idx hb' hidx
  refine ⟨hlt, ?_⟩
  rw [hmod]
  have h1lt : 1 < q.toNat := by omega
  rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl
  · unfold difSpec ditSpec; dsimp only
    rw [ite_eq_left (by decide : 0 < 2 ^ 0), ite_eq_left (by decide : 0 < 2 ^ 0)]
    unfold difSpec ditSpec; dsimp only
    simp only [Nat.pow_zero, Nat.mod_eq_of_lt h1lt, Nat.one_mul, Nat.mod_mod]
    rw [Nat.add_mod]
  · unfold difSpec ditSpec; dsimp only
    rw [ite_eq_right (by decide : ¬ 1 < 2 ^ 0), ite_eq_right (by decide : ¬ 1 < 2 ^ 0)]
    unfold difSpec ditSpec; dsimp only
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mod_eq_of_lt h1lt, Nat.one_mul, Nat.mul_one, Nat.mod_mod]
    have hy : (limbAt buf (j + 2 * b + 1)).toNat % q.toNat < q.toNat := Nat.mod_lt _ (by omega)
    rw [Nat.add_sub_assoc (Nat.le_of_lt hy) (limbAt buf (j + 2 * b + 0)).toNat,
      Nat.add_sub_assoc (Nat.le_of_lt hy) ((limbAt buf (j + 2 * b + 0)).toNat % q.toNat),
      Nat.add_mod ((limbAt buf (j + 2 * b + 0)).toNat % q.toNat), Nat.mod_mod, ← Nat.add_mod]

private theorem ditInvFirst2_spec (q q2 iJ iJq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 4 * rem ≤ buf.size)
    (hq2gt : 2 ≤ q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hiJLt : iJ.toNat < q.toNat) (hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (hbuf : ∀ t, j ≤ t → t < j + 4 * rem → (limbAt buf t).toNat < 2 * q.toNat) :
    let out := ditInvFirst2 q q2 iJ iJq buf j rem hb
    (∀ b idx, b < rem → idx < 4 →
      (limbAt out (j + 4 * b + idx)).toNat < 2 * q.toNat ∧
      (limbAt out (j + 4 * b + idx)).toNat % q.toNat =
        ditSpec q.toNat 2 iJ.toNat (fun i => (limbAt buf (j + 4 * b + i)).toNat) idx) ∧
    (∀ t, t < j ∨ j + 4 * rem ≤ t → limbAt out t = limbAt buf t) := by
  have hqPos : 0 < q.toNat := by omega
  have h1lt : 1 < q.toNat := by omega
  induction rem generalizing buf j with
  | zero => exact ⟨fun b _ hb' _ => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold ditInvFirst2
    let y0 := buf[j]'(by omega)
    let y1 := buf[j + 1]'(by omega)
    let y2 := buf[j + 2]'(by omega)
    let y3 := buf[j + 3]'(by omega)
    let a0 := add2Q q2 y0 y1
    let a1 := sub2Q q2 y0 y1
    let b0 := add2Q q2 y2 y3
    let b1 := mulShoup q iJ iJq (y2 + q2 - y3)
    let x0 := add2Q q2 a0 b0
    let x2 := sub2Q q2 a0 b0
    let x1 := add2Q q2 a1 b1
    let x3 := sub2Q q2 a1 b1
    let buf1 := buf.set j x0 (by omega)
    let buf2 := buf1.set (j + 1) x1 (by rw [Array.size_set]; omega)
    let buf3 := buf2.set (j + 2) x2 (by rw [Array.size_set, Array.size_set]; omega)
    let buf4 := buf3.set (j + 3) x3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
    have hy0 : y0.toNat < 2 * q.toNat := by
      have := hbuf j (Nat.le_refl j) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hy1 : y1.toNat < 2 * q.toNat := by
      have := hbuf (j + 1) (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hy2 : y2.toNat < 2 * q.toNat := by
      have := hbuf (j + 2) (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hy3 : y3.toNat < 2 * q.toNat := by
      have := hbuf (j + 3) (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have ⟨ha0Lt, ha0Mod⟩ := add2Q_spec q q2 y0 y1 hq2 hq4 hy0 hy1
    have ⟨ha1Lt, ha1Mod⟩ := sub2Q_spec q q2 y0 y1 hqPos hq2 hq4 hy0 hy1
    have ⟨hb0Lt, hb0Mod⟩ := add2Q_spec q q2 y2 y3 hq2 hq4 hy2 hy3
    have ⟨_, hsub23Mod⟩ := sub2Q_raw_spec q q2 y2 y3 hqPos hq2 hq4 hy2 hy3
    have ⟨hb1Lt, hb1Mod⟩ := mulShoup_spec q iJ iJq (y2 + q2 - y3) hqPos hq4 hiJLt hiJq
    have ⟨hx0Lt, hx0Mod⟩ := add2Q_spec q q2 a0 b0 hq2 hq4 ha0Lt hb0Lt
    have ⟨hx1Lt, hx1Mod⟩ := add2Q_spec q q2 a1 b1 hq2 hq4 ha1Lt hb1Lt
    have ⟨hx2Lt, hx2Mod⟩ := sub2Q_spec q q2 a0 b0 hqPos hq2 hq4 ha0Lt hb0Lt
    have ⟨hx3Lt, hx3Mod⟩ := sub2Q_spec q q2 a1 b1 hqPos hq2 hq4 ha1Lt hb1Lt
    have hb4Ne : ∀ t, t ≠ j → t ≠ j + 1 → t ≠ j + 2 → t ≠ j + 3 → limbAt buf4 t = limbAt buf t := by
      intro t h0 h1 h2 h3
      dsimp only [buf4, buf3, buf2, buf1]
      rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) h3.symm,
        limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) h2.symm,
        limbAt_set_ne (by rw [Array.size_set]; omega) h1.symm,
        limbAt_set_ne (by omega) h0.symm]
    have ⟨hmid, hout⟩ := ih buf4 (j + 4)
      (by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; omega)
      (fun t ht1 ht2 => by
        rw [hb4Ne t (by omega) (by omega) (by omega) (by omega)]
        exact hbuf t (by omega) (by omega))
    have hsubModL : ∀ A B, (A % q.toNat + q.toNat - B % q.toNat) % q.toNat =
        (A + q.toNat - B % q.toNat) % q.toNat := by
      intro A B
      have hB : B % q.toNat < q.toNat := Nat.mod_lt B hqPos
      rw [Nat.add_sub_assoc (Nat.le_of_lt hB) (A % q.toNat),
        Nat.add_sub_assoc (Nat.le_of_lt hB) A, Nat.add_mod (A % q.toNat), Nat.mod_mod, ← Nat.add_mod]
    have ha0Eq : a0.toNat % q.toNat = (y0.toNat % q.toNat + y1.toNat % q.toNat) % q.toNat := by
      dsimp only [a0]; rw [ha0Mod, Nat.add_mod]
    have ha1Eq : a1.toNat % q.toNat = (y0.toNat % q.toNat + q.toNat - (y1.toNat % q.toNat) % q.toNat) % q.toNat := by
      dsimp only [a1]; rw [ha1Mod, Nat.mod_mod, hsubModL]
    have hb0Eq : b0.toNat % q.toNat = (y2.toNat % q.toNat + y3.toNat % q.toNat) % q.toNat := by
      dsimp only [b0]; rw [hb0Mod, Nat.add_mod]
    have hb1Eq : b1.toNat % q.toNat =
        (((y2.toNat % q.toNat + q.toNat - (y3.toNat % q.toNat) % q.toNat) % q.toNat) * iJ.toNat) % q.toNat := by
      dsimp only [b1]
      rw [hb1Mod, Nat.mul_mod _ iJ.toNat, hsub23Mod, ← hsubModL]
      conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
    refine ⟨?_, ?_⟩
    · intro b idx hb' hidx
      cases b with
      | zero =>
        have hpos : j + 4 * 0 + idx = j + idx := by omega
        rw [hpos, hout (j + idx) (Or.inl (by omega))]
        have hstep := ditSpec_step2 q.toNat 0 iJ.toNat iJ.toNat
          (fun i => (limbAt buf (j + 4 * 0 + i)).toNat) hqPos (by rw [Nat.pow_zero, Nat.pow_one]) idx (by omega)
        change _ ∧ _ = ditSpec q.toNat 2 iJ.toNat (fun i => (limbAt buf (j + 4 * 0 + i)).toNat) idx
        rw [hstep]
        simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.mod_eq_of_lt h1lt,
          Nat.one_mul, Nat.add_zero, Nat.mul_one, ditSpec, Nat.mod_mod]
        have hj0 : j < buf.size := by omega
        have hj1 : j + 1 < buf.size := by omega
        have hj2 : j + 2 < buf.size := by omega
        have hj3 : j + 3 < buf.size := by omega
        rw [limbAt_of_lt hj0, limbAt_of_lt hj1, limbAt_of_lt hj2, limbAt_of_lt hj3]
        dsimp only [buf4, buf3, buf2, buf1]
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega) with rfl | rfl | rfl | rfl
        · simp only [Nat.add_zero]
          rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
            limbAt_set_eq (by omega), ite_eq_left (by decide : 0 < 1)]
          refine ⟨hx0Lt, ?_⟩
          rw [hx0Mod, Nat.add_mod a0.toNat b0.toNat, ha0Eq, hb0Eq, ← Nat.add_mod]
        · rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_eq (by rw [Array.size_set]; omega),
            ite_eq_right (by decide : ¬ 1 < 1), ite_eq_left (by decide : 1 < 2)]
          refine ⟨hx1Lt, ?_⟩
          rw [hx1Mod, Nat.add_mod a1.toNat b1.toNat, ha1Eq, hb1Eq, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        · rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_eq (by rw [Array.size_set, Array.size_set]; omega),
            ite_eq_right (by decide : ¬ 2 < 1), ite_eq_right (by decide : ¬ 2 < 2),
            ite_eq_left (by decide : 2 < 3)]
          refine ⟨hx2Lt, ?_⟩
          rw [hx2Mod, ← hsubModL a0.toNat b0.toNat, ha0Eq, hb0Eq]
        · rw [limbAt_set_eq (by rw [Array.size_set, Array.size_set, Array.size_set]; omega),
            ite_eq_right (by decide : ¬ 3 < 1), ite_eq_right (by decide : ¬ 3 < 2),
            ite_eq_right (by decide : ¬ 3 < 3)]
          refine ⟨hx3Lt, ?_⟩
          rw [hx3Mod, ← hsubModL a1.toNat b1.toNat, ha1Eq, hb1Eq, Nat.mod_mod, Nat.mod_mod]
      | succ b' =>
        have hpos : j + 4 * (b' + 1) + idx = (j + 4) + 4 * b' + idx := by omega
        rw [hpos]
        have ⟨h1, h2⟩ := hmid b' idx (by omega) hidx
        refine ⟨h1, ?_⟩
        rw [h2]
        apply ditSpec_congr _ idx hidx
        intro i _
        rw [hb4Ne _ (by omega) (by omega) (by omega) (by omega),
          show j + 4 + 4 * b' + i = j + 4 * (b' + 1) + i by omega]
    · intro t ht
      rw [hout t (by omega)]
      exact hb4Ne t (by omega) (by omega) (by omega) (by omega)

private theorem ditInvTopR2Loop_spec (q q2 rootInv : UInt64) (buf pows : Array UInt64)
    (n j0 j1 r0 rem : Nat)
    (hb0 : j0 + rem ≤ buf.size) (hb1 : j1 + rem ≤ buf.size)
    (hdisj : j0 + rem ≤ j1)
    (hr0Pos : 1 ≤ r0) (hrEnd : r0 + rem ≤ n) (hnSz : 2 * n ≤ pows.size)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hpowsInv : ∀ r, 1 ≤ r → r < n →
      (limbAt pows (2 * (n - r))).toNat < q.toNat ∧
      (limbAt pows (2 * (n - r))).toNat = rootInv.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * (n - r) + 1)).toNat = ((rootInv.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf0 : ∀ r, r < rem → (limbAt buf (j0 + r)).toNat < 2 * q.toNat)
    (hbuf1 : ∀ r, r < rem → (limbAt buf (j1 + r)).toNat < 2 * q.toNat) :
    let out := ditInvTopR2Loop q q2 buf pows j0 j1 (2 * (n - r0)) rem hb0 hb1 (by omega) (by omega)
    (∀ r, r < rem →
      let u := (limbAt buf (j0 + r)).toNat
      let v := (limbAt buf (j1 + r)).toNat
      let t := ((rootInv.toNat ^ (r0 + r) % q.toNat) * v) % q.toNat
      (limbAt out (j0 + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + r)).toNat % q.toNat = (u + t) % q.toNat ∧
      (limbAt out (j1 + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j1 + r)).toNat % q.toNat = (u + q.toNat - t % q.toNat) % q.toNat) ∧
    (∀ t, (t < j0 ∨ j0 + rem ≤ t) → (t < j1 ∨ j1 + rem ≤ t) → limbAt out t = limbAt buf t) := by
  induction rem generalizing buf j0 j1 r0 with
  | zero => exact ⟨fun r hr => by omega, fun _ _ _ => rfl⟩
  | succ rem' ih =>
    unfold ditInvTopR2Loop
    dsimp only
    let u := buf[j0]'(by omega)
    let v := buf[j1]'(by omega)
    let w := pows[2 * (n - r0)]'(by omega)
    let wq := pows[2 * (n - r0) + 1]'(by omega)
    let t := mulShoup q w wq v
    let s := add2Q q2 u t
    let d := sub2Q q2 u t
    let b1 := buf.set j0 s (by omega)
    let b2 := b1.set j1 d (by rw [Array.size_set]; omega)
    have hu : u.toNat < 2 * q.toNat := by have := hbuf0 0 (by omega); rwa [Nat.add_zero, limbAt_of_lt (by omega)] at this
    have hv : v.toNat < 2 * q.toNat := by have := hbuf1 0 (by omega); rwa [Nat.add_zero, limbAt_of_lt (by omega)] at this
    have ⟨hwLt, hwEq, hwqEq⟩ := hpowsInv r0 hr0Pos (by omega)
    rw [limbAt_of_lt (by omega)] at hwLt hwEq
    rw [limbAt_of_lt (by omega)] at hwqEq
    have ⟨htLt, htMod⟩ := mulShoup_spec q w wq v hqPos hq4 hwLt (by rw [hwqEq, hwEq])
    have htEq : t.toNat % q.toNat = ((rootInv.toNat ^ r0 % q.toNat) * v.toNat) % q.toNat := by
      dsimp only [t]; rw [htMod, hwEq, Nat.mul_comm]
    have ⟨hsLt, hsMod⟩ := add2Q_spec q q2 u t hq2 hq4 hu htLt
    have ⟨hdLt, hdMod⟩ := sub2Q_spec q q2 u t hqPos hq2 hq4 hu htLt
    have hb2Ne : ∀ k, k ≠ j0 → k ≠ j1 → limbAt b2 k = limbAt buf k := by
      intro k hk0 hk1; dsimp only [b2, b1]
      rw [limbAt_set_ne (by rw [Array.size_set]; omega) hk1.symm, limbAt_set_ne (by omega) hk0.symm]
    have hidxNext : 2 * (n - r0) - 2 = 2 * (n - (r0 + 1)) := by omega
    have hrecEq : ∀ (p1 : 2 * rem' ≤ 2 * (n - r0) - 2) (p2 : 2 * (n - r0) - 2 + 2 ≤ pows.size),
        ditInvTopR2Loop q q2 b2 pows (j0 + 1) (j1 + 1) (2 * (n - r0) - 2) rem'
          (by rw [Array.size_set, Array.size_set]; omega)
          (by rw [Array.size_set, Array.size_set]; omega) p1 p2 =
        ditInvTopR2Loop q q2 b2 pows (j0 + 1) (j1 + 1) (2 * (n - (r0 + 1))) rem'
          (by rw [Array.size_set, Array.size_set]; omega)
          (by rw [Array.size_set, Array.size_set]; omega) (by omega) (by omega) := by
      intro p1 p2; simp only [hidxNext]
    rw [hrecEq]
    have ⟨hmid, hout⟩ := ih b2 (j0 + 1) (j1 + 1) (r0 + 1)
      (by rw [Array.size_set, Array.size_set]; omega)
      (by rw [Array.size_set, Array.size_set]; omega) (by omega) (by omega) (by omega)
      (fun r hr => by rw [hb2Ne _ (by omega) (by omega), show j0 + 1 + r = j0 + (r + 1) by omega]; exact hbuf0 (r + 1) (by omega))
      (fun r hr => by rw [hb2Ne _ (by omega) (by omega), show j1 + 1 + r = j1 + (r + 1) by omega]; exact hbuf1 (r + 1) (by omega))
    refine ⟨?_, ?_⟩
    · intro r hr
      cases r with
      | zero =>
        simp only [Nat.add_zero]
        rw [hout j0 (Or.inl (by omega)) (Or.inl (by omega)),
          hout j1 (Or.inr (by omega)) (Or.inl (by omega))]
        dsimp only [b2, b1]
        rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_eq (by omega), limbAt_set_eq (by rw [Array.size_set]; omega)]
        rw [limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega)]
        refine ⟨hsLt, ?_, hdLt, ?_⟩
        · rw [hsMod]
          change (u.toNat + t.toNat) % q.toNat =
            (u.toNat + ((rootInv.toNat ^ r0 % q.toNat) * v.toNat) % q.toNat) % q.toNat
          rw [Nat.add_mod u.toNat t.toNat, htEq, Nat.add_mod u.toNat (_ % q.toNat), Nat.mod_mod]
        · rw [hdMod, htEq, Nat.mod_mod]
      | succ r' =>
        have h := hmid r' (by omega)
        have h0 : j0 + (r' + 1) = j0 + 1 + r' := by omega
        have h1 : j1 + (r' + 1) = j1 + 1 + r' := by omega
        have hr1 : r0 + (r' + 1) = r0 + 1 + r' := by omega
        rw [h0, h1, hr1]
        rw [hb2Ne (j0 + 1 + r') (by omega) (by omega), hb2Ne (j1 + 1 + r') (by omega) (by omega)] at h
        exact h
    · intro k hk0 hk1
      rw [hout k (by omega) (by omega)]
      exact hb2Ne k (by omega) (by omega)

private theorem ditR4_butterfly_spec (q q2 iJ iJq : UInt64)
    (y0 y1 y2 y3 w1 wq1 w2 wq2 w3 wq3 : UInt64) (ωi ω2i ω3i : Nat)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hiJLt : iJ.toNat < q.toNat) (hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (hy0 : y0.toNat < 2 * q.toNat) (_hy1 : y1.toNat < 2 * q.toNat)
    (_hy2 : y2.toNat < 2 * q.toNat) (_hy3 : y3.toNat < 2 * q.toNat)
    (hw1Lt : w1.toNat < q.toNat) (hw1Eq : w1.toNat = ωi % q.toNat) (hwq1 : wq1.toNat = (w1.toNat * 2 ^ 64) / q.toNat)
    (hw2Lt : w2.toNat < q.toNat) (hw2Eq : w2.toNat = ω2i % q.toNat) (hwq2 : wq2.toNat = (w2.toNat * 2 ^ 64) / q.toNat)
    (hw3Lt : w3.toNat < q.toNat) (hw3Eq : w3.toNat = ω3i % q.toNat) (hwq3 : wq3.toNat = (w3.toNat * 2 ^ 64) / q.toNat) :
    let t1 := mulShoup q w2 wq2 y1
    let t2 := mulShoup q w1 wq1 y2
    let t3 := mulShoup q w3 wq3 y3
    let a0 := add2Q q2 y0 t1
    let a1 := sub2Q q2 y0 t1
    let b0 := add2Q q2 t2 t3
    let b1 := mulShoup q iJ iJq (t2 + q2 - t3)
    let c0 := y0.toNat % q.toNat
    let c1 := y1.toNat % q.toNat
    let c2 := y2.toNat % q.toNat
    let c3 := y3.toNat % q.toNat
    let mt1 := ((ω2i % q.toNat) * c1) % q.toNat
    let mt2 := ((ωi % q.toNat) * c2) % q.toNat
    let mt3 := ((ω3i % q.toNat) * c3) % q.toNat
    let ma0 := (c0 + mt1) % q.toNat
    let ma1 := (c0 + q.toNat - mt1 % q.toNat) % q.toNat
    let mb0 := (mt2 + mt3) % q.toNat
    let mb1 := (((mt2 + q.toNat - mt3 % q.toNat) % q.toNat) * iJ.toNat) % q.toNat
    (add2Q q2 a0 b0).toNat < 2 * q.toNat ∧
    (add2Q q2 a0 b0).toNat % q.toNat = (ma0 + mb0) % q.toNat ∧
    (add2Q q2 a1 b1).toNat < 2 * q.toNat ∧
    (add2Q q2 a1 b1).toNat % q.toNat = (ma1 + mb1) % q.toNat ∧
    (sub2Q q2 a0 b0).toNat < 2 * q.toNat ∧
    (sub2Q q2 a0 b0).toNat % q.toNat = (ma0 + q.toNat - mb0 % q.toNat) % q.toNat ∧
    (sub2Q q2 a1 b1).toNat < 2 * q.toNat ∧
    (sub2Q q2 a1 b1).toNat % q.toNat = (ma1 + q.toNat - mb1 % q.toNat) % q.toNat := by
  dsimp only
  have ⟨ht1Lt, ht1Mod⟩ := mulShoup_spec q w2 wq2 y1 hqPos hq4 hw2Lt hwq2
  have ⟨ht2Lt, ht2Mod⟩ := mulShoup_spec q w1 wq1 y2 hqPos hq4 hw1Lt hwq1
  have ⟨ht3Lt, ht3Mod⟩ := mulShoup_spec q w3 wq3 y3 hqPos hq4 hw3Lt hwq3
  have ⟨ha0Lt, ha0Mod⟩ := add2Q_spec q q2 y0 (mulShoup q w2 wq2 y1) hq2 hq4 hy0 ht1Lt
  have ⟨ha1Lt, ha1Mod⟩ := sub2Q_spec q q2 y0 (mulShoup q w2 wq2 y1) hqPos hq2 hq4 hy0 ht1Lt
  have ⟨hb0Lt, hb0Mod⟩ := add2Q_spec q q2 (mulShoup q w1 wq1 y2) (mulShoup q w3 wq3 y3) hq2 hq4 ht2Lt ht3Lt
  have ⟨_, hsub23Mod⟩ := sub2Q_raw_spec q q2 (mulShoup q w1 wq1 y2) (mulShoup q w3 wq3 y3) hqPos hq2 hq4 ht2Lt ht3Lt
  have ⟨hb1Lt, hb1Mod⟩ := mulShoup_spec q iJ iJq (mulShoup q w1 wq1 y2 + q2 - mulShoup q w3 wq3 y3) hqPos hq4 hiJLt hiJq
  have ⟨ho0Lt, ho0Mod⟩ := add2Q_spec q q2 _ _ hq2 hq4 ha0Lt hb0Lt
  have ⟨ho1Lt, ho1Mod⟩ := add2Q_spec q q2 _ _ hq2 hq4 ha1Lt hb1Lt
  have ⟨ho2Lt, ho2Mod⟩ := sub2Q_spec q q2 _ _ hqPos hq2 hq4 ha0Lt hb0Lt
  have ⟨ho3Lt, ho3Mod⟩ := sub2Q_spec q q2 _ _ hqPos hq2 hq4 ha1Lt hb1Lt
  have hsubModL : ∀ A B, (A % q.toNat + q.toNat - B % q.toNat) % q.toNat =
      (A + q.toNat - B % q.toNat) % q.toNat := by
    intro A B
    have hB : B % q.toNat < q.toNat := Nat.mod_lt B hqPos
    rw [Nat.add_sub_assoc (Nat.le_of_lt hB) (A % q.toNat),
      Nat.add_sub_assoc (Nat.le_of_lt hB) A, Nat.add_mod (A % q.toNat), Nat.mod_mod, ← Nat.add_mod]
  have ht1Eq : (mulShoup q w2 wq2 y1).toNat % q.toNat = ((ω2i % q.toNat) * (y1.toNat % q.toNat)) % q.toNat := by
    rw [ht1Mod, hw2Eq, Nat.mul_comm, Nat.mul_mod (ω2i % q.toNat) y1.toNat, Nat.mod_mod]
  have ht2Eq : (mulShoup q w1 wq1 y2).toNat % q.toNat = ((ωi % q.toNat) * (y2.toNat % q.toNat)) % q.toNat := by
    rw [ht2Mod, hw1Eq, Nat.mul_comm, Nat.mul_mod (ωi % q.toNat) y2.toNat, Nat.mod_mod]
  have ht3Eq : (mulShoup q w3 wq3 y3).toNat % q.toNat = ((ω3i % q.toNat) * (y3.toNat % q.toNat)) % q.toNat := by
    rw [ht3Mod, hw3Eq, Nat.mul_comm, Nat.mul_mod (ω3i % q.toNat) y3.toNat, Nat.mod_mod]
  have ha0Eq : (add2Q q2 y0 (mulShoup q w2 wq2 y1)).toNat % q.toNat =
      (y0.toNat % q.toNat + ((ω2i % q.toNat) * (y1.toNat % q.toNat)) % q.toNat) % q.toNat := by
    rw [ha0Mod, Nat.add_mod, ht1Eq]
  have ha1Eq : (sub2Q q2 y0 (mulShoup q w2 wq2 y1)).toNat % q.toNat =
      (y0.toNat % q.toNat + q.toNat - (((ω2i % q.toNat) * (y1.toNat % q.toNat)) % q.toNat) % q.toNat) % q.toNat := by
    rw [ha1Mod, ht1Eq, Nat.mod_mod, hsubModL]
  have hb0Eq : (add2Q q2 (mulShoup q w1 wq1 y2) (mulShoup q w3 wq3 y3)).toNat % q.toNat =
      (((ωi % q.toNat) * (y2.toNat % q.toNat)) % q.toNat + ((ω3i % q.toNat) * (y3.toNat % q.toNat)) % q.toNat) % q.toNat := by
    rw [hb0Mod, Nat.add_mod, ht2Eq, ht3Eq]
  have hb1Eq : (mulShoup q iJ iJq (mulShoup q w1 wq1 y2 + q2 - mulShoup q w3 wq3 y3)).toNat % q.toNat =
      (((((ωi % q.toNat) * (y2.toNat % q.toNat)) % q.toNat + q.toNat -
        (((ω3i % q.toNat) * (y3.toNat % q.toNat)) % q.toNat) % q.toNat) % q.toNat) * iJ.toNat) % q.toNat := by
    rw [hb1Mod, Nat.mul_mod _ iJ.toNat, hsub23Mod, ← hsubModL, ht2Eq, ht3Eq]
    conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
  refine ⟨ho0Lt, ?_, ho1Lt, ?_, ho2Lt, ?_, ho3Lt, ?_⟩
  · rw [ho0Mod, Nat.add_mod, ha0Eq, hb0Eq]
  · rw [ho1Mod, Nat.add_mod, ha1Eq, hb1Eq]
  · rw [ho2Mod, ← hsubModL, ha0Eq, hb0Eq]
    simp only [Nat.mod_mod]
  · rw [ho3Mod, ← hsubModL, ha1Eq, hb1Eq]
    simp only [Nat.mod_mod]

private theorem ditInvR4Inner_congr_idx {q q2 iJ iJq : UInt64} {buf pows : Array UInt64}
    {twoN m j0 i1 i2 step2 rem : Nat} {hb hpHi hpLo1 hpLo2 h1 h2} (h : i1 = i2) :
    ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 i1 step2 rem hb hpHi hpLo1 h1 =
    ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 i2 step2 rem hb hpHi hpLo2 h2 := by
  subst h; rfl

private theorem ditInvR4Blocks_congr_buf {q q2 iJ iJq : UInt64} {b1 b2 pows : Array UInt64}
    {twoN m step2 off rem : Nat} {hm hs2 hb1 hb2 hpHi hpLo} (h : b1 = b2) :
    ditInvR4Blocks q q2 iJ iJq b1 pows twoN m step2 off rem hm hs2 hb1 hpHi hpLo =
    ditInvR4Blocks q q2 iJ iJq b2 pows twoN m step2 off rem hm hs2 hb2 hpHi hpLo := by
  subst h; rfl

private theorem ditInvR4Stages_congr_step {q q2 iJ iJq : UInt64} {buf pows : Array UInt64}
    {twoN baseNb bs1 bs2 rem numBlocks m st1 st2 : Nat}
    {hm1 hm2 hbs1 hbs2 hsz hnb hst1 hst2 hpHi hpLo1 hpLo2} (hb : bs1 = bs2) (hs : st1 = st2) :
    ditInvR4Stages q q2 iJ iJq buf pows twoN baseNb bs1 rem numBlocks m st1 hm1 hbs1 hsz hnb hst1 hpHi hpLo1 =
    ditInvR4Stages q q2 iJ iJq buf pows twoN baseNb bs2 rem numBlocks m st2 hm2 hbs2 hsz hnb hst2 hpHi hpLo2 := by
  subst hb; subst hs; rfl

private theorem ditInvR4Inner_spec (q q2 iJ iJq rootInv : UInt64) (buf pows : Array UInt64)
    (n m j0 i0 step rem : Nat) (hstepPos : 1 ≤ step) (hi0Pos : 1 ≤ i0) (hm : rem ≤ m)
    (hb : j0 + 3 * m + rem ≤ buf.size)
    (hpHi : 2 * n ≤ pows.size)
    (hpLo : 3 * (2 * (i0 * step) + rem * (2 * step)) ≤ 2 * n)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hiJLt : iJ.toNat < q.toNat) (hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (hpowsInv : ∀ r, 1 ≤ r → r < n →
      (limbAt pows (2 * (n - r))).toNat < q.toNat ∧
      (limbAt pows (2 * (n - r))).toNat = rootInv.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * (n - r) + 1)).toNat = ((rootInv.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf : ∀ c r, c < 4 → r < rem → (limbAt buf (j0 + c * m + r)).toNat < 2 * q.toNat) :
    let ω := rootInv.toNat ^ step
    let out := ditInvR4Inner q q2 iJ iJq buf pows (2 * n) m j0 (2 * (i0 * step)) (2 * step) rem hb hpHi hpLo
      (by have : 1 ≤ i0 * step := Nat.mul_pos hi0Pos hstepPos; omega)
    (∀ r, r < rem →
      let c0 := (limbAt buf (j0 + r)).toNat % q.toNat
      let c1 := (limbAt buf (j0 + m + r)).toNat % q.toNat
      let c2 := (limbAt buf (j0 + 2 * m + r)).toNat % q.toNat
      let c3 := (limbAt buf (j0 + 3 * m + r)).toNat % q.toNat
      let i := i0 + r
      let mt1 := ((ω ^ (2 * i) % q.toNat) * c1) % q.toNat
      let mt2 := ((ω ^ i % q.toNat) * c2) % q.toNat
      let mt3 := ((ω ^ (3 * i) % q.toNat) * c3) % q.toNat
      let ma0 := (c0 + mt1) % q.toNat
      let ma1 := (c0 + q.toNat - mt1 % q.toNat) % q.toNat
      let mb0 := (mt2 + mt3) % q.toNat
      let mb1 := (((mt2 + q.toNat - mt3 % q.toNat) % q.toNat) * iJ.toNat) % q.toNat
      (limbAt out (j0 + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + r)).toNat % q.toNat = (ma0 + mb0) % q.toNat ∧
      (limbAt out (j0 + m + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + m + r)).toNat % q.toNat = (ma1 + mb1) % q.toNat ∧
      (limbAt out (j0 + 2 * m + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + 2 * m + r)).toNat % q.toNat = (ma0 + q.toNat - mb0 % q.toNat) % q.toNat ∧
      (limbAt out (j0 + 3 * m + r)).toNat < 2 * q.toNat ∧
      (limbAt out (j0 + 3 * m + r)).toNat % q.toNat = (ma1 + q.toNat - mb1 % q.toNat) % q.toNat) ∧
    (∀ t, (∀ c, c < 4 → t < j0 + c * m ∨ j0 + c * m + rem ≤ t) → limbAt out t = limbAt buf t) := by
  induction rem generalizing buf j0 i0 with
  | zero => exact ⟨fun r hr => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold ditInvR4Inner
    dsimp only
    have hmul : (rem' + 1) * (2 * step) = rem' * (2 * step) + 2 * step := Nat.succ_mul rem' (2 * step)
    have h3Lt : 3 * (i0 * step) < n := by
      have : 3 * (2 * (i0 * step) + 2 * step) ≤ 2 * n := by omega
      omega
    have h1Pos : 1 ≤ i0 * step := Nat.mul_pos hi0Pos hstepPos
    let j1 := j0 + m
    let j2 := j1 + m
    let j3 := j2 + m
    let y0 := buf[j0]'(by omega)
    let y1 := buf[j1]'(by omega)
    let y2 := buf[j2]'(by omega)
    let y3 := buf[j3]'(by omega)
    let idx := 2 * (i0 * step)
    let idx2 := idx + idx
    let idx3 := idx2 + idx
    let p1 := 2 * n - idx
    let p2 := 2 * n - idx2
    let p3 := 2 * n - idx3
    have hp1Eq : p1 = 2 * (n - i0 * step) := by dsimp only [p1, idx]; omega
    have hp2Eq : p2 = 2 * (n - 2 * (i0 * step)) := by dsimp only [p2, idx2, idx]; omega
    have hp3Eq : p3 = 2 * (n - 3 * (i0 * step)) := by dsimp only [p3, idx3, idx2, idx]; omega
    have hp1Lt0 : p1 < pows.size := by rw [hp1Eq]; omega
    have hp1Lt1 : p1 + 1 < pows.size := by rw [hp1Eq]; omega
    have hp2Lt0 : p2 < pows.size := by rw [hp2Eq]; omega
    have hp2Lt1 : p2 + 1 < pows.size := by rw [hp2Eq]; omega
    have hp3Lt0 : p3 < pows.size := by rw [hp3Eq]; omega
    have hp3Lt1 : p3 + 1 < pows.size := by rw [hp3Eq]; omega
    let w2 := pows[p2]'hp2Lt0
    let wq2 := pows[p2 + 1]'hp2Lt1
    let t1 := mulShoup q w2 wq2 y1
    let w1 := pows[p1]'hp1Lt0
    let wq1 := pows[p1 + 1]'hp1Lt1
    let t2 := mulShoup q w1 wq1 y2
    let w3 := pows[p3]'hp3Lt0
    let wq3 := pows[p3 + 1]'hp3Lt1
    let t3 := mulShoup q w3 wq3 y3
    let a0 := add2Q q2 y0 t1
    let a1 := sub2Q q2 y0 t1
    let b0 := add2Q q2 t2 t3
    let b1 := mulShoup q iJ iJq (t2 + q2 - t3)
    let buf1 := buf.set j0 (add2Q q2 a0 b0) (by omega)
    let buf2 := buf1.set j1 (add2Q q2 a1 b1) (by rw [Array.size_set]; omega)
    let buf3 := buf2.set j2 (sub2Q q2 a0 b0) (by rw [Array.size_set, Array.size_set]; omega)
    let buf4 := buf3.set j3 (sub2Q q2 a1 b1) (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
    have ⟨hw1Lt, hw1Eq, hwq1⟩ := hpowsInv (i0 * step) h1Pos (by omega)
    have ⟨hw2Lt, hw2Eq, hwq2⟩ := hpowsInv (2 * (i0 * step)) (by omega) (by omega)
    have ⟨hw3Lt, hw3Eq, hwq3⟩ := hpowsInv (3 * (i0 * step)) (by omega) (by omega)
    rw [← hp1Eq, limbAt_of_lt hp1Lt0] at hw1Lt hw1Eq
    rw [← hp1Eq, limbAt_of_lt hp1Lt1] at hwq1
    rw [← hp2Eq, limbAt_of_lt hp2Lt0] at hw2Lt hw2Eq
    rw [← hp2Eq, limbAt_of_lt hp2Lt1] at hwq2
    rw [← hp3Eq, limbAt_of_lt hp3Lt0] at hw3Lt hw3Eq
    rw [← hp3Eq, limbAt_of_lt hp3Lt1] at hwq3
    have hpow1 : rootInv.toNat ^ (i0 * step) = (rootInv.toNat ^ step) ^ i0 := by
      rw [← Nat.pow_mul, Nat.mul_comm step i0]
    have hpow2 : rootInv.toNat ^ (2 * (i0 * step)) = (rootInv.toNat ^ step) ^ (2 * i0) := by
      rw [← Nat.pow_mul, show step * (2 * i0) = 2 * (i0 * step) by ac_rfl]
    have hpow3 : rootInv.toNat ^ (3 * (i0 * step)) = (rootInv.toNat ^ step) ^ (3 * i0) := by
      rw [← Nat.pow_mul, show step * (3 * i0) = 3 * (i0 * step) by ac_rfl]
    rw [hpow1] at hw1Eq hwq1; rw [hpow2] at hw2Eq hwq2; rw [hpow3] at hw3Eq hwq3
    have hy0 : y0.toNat < 2 * q.toNat := by
      have := hbuf 0 0 (by decide) (by omega); simp only [Nat.zero_mul, Nat.add_zero] at this
      rwa [limbAt_of_lt (by omega)] at this
    have hy1 : y1.toNat < 2 * q.toNat := by
      have := hbuf 1 0 (by decide) (by omega); simp only [Nat.one_mul, Nat.add_zero] at this
      rwa [limbAt_of_lt (by omega)] at this
    have hy2 : y2.toNat < 2 * q.toNat := by
      have := hbuf 2 0 (by decide) (by omega); simp only [Nat.add_zero] at this
      have hj2Eq : j0 + 2 * m = j2 := by omega
      rw [hj2Eq, limbAt_of_lt (by omega)] at this; exact this
    have hy3 : y3.toNat < 2 * q.toNat := by
      have := hbuf 3 0 (by decide) (by omega); simp only [Nat.add_zero] at this
      have hj3Eq : j0 + 3 * m = j3 := by omega
      rw [hj3Eq, limbAt_of_lt (by omega)] at this; exact this
    have hbf := ditR4_butterfly_spec q q2 iJ iJq y0 y1 y2 y3 w1 wq1 w2 wq2 w3 wq3
      ((rootInv.toNat ^ step) ^ i0) ((rootInv.toNat ^ step) ^ (2 * i0)) ((rootInv.toNat ^ step) ^ (3 * i0))
      hqPos hq2 hq4 hiJLt hiJq hy0 hy1 hy2 hy3
      hw1Lt hw1Eq (by rw [hwq1, hw1Eq]) hw2Lt hw2Eq (by rw [hwq2, hw2Eq]) hw3Lt hw3Eq (by rw [hwq3, hw3Eq])
    have hb4Ne : ∀ k, k ≠ j0 → k ≠ j1 → k ≠ j2 → k ≠ j3 → limbAt buf4 k = limbAt buf k := by
      intro k hk0 hk1 hk2 hk3
      dsimp only [buf4, buf3, buf2, buf1]
      rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) hk3.symm,
        limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) hk2.symm,
        limbAt_set_ne (by rw [Array.size_set]; omega) hk1.symm,
        limbAt_set_ne (by omega) hk0.symm]
    have hidxNext : 2 * (i0 * step) + 2 * step = 2 * ((i0 + 1) * step) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hnextP : 3 * (2 * ((i0 + 1) * step) + rem' * (2 * step)) ≤ 2 * n := by
      rw [← hidxNext]
      have : 2 * (i0 * step) + 2 * step + rem' * (2 * step) =
          2 * (i0 * step) + (rem' + 1) * (2 * step) := by rw [hmul]; omega
      rw [this]; exact hpLo
    have hb4next : j0 + 1 + 3 * m + rem' ≤ buf4.size := by
      rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; omega
    rw [ditInvR4Inner_congr_idx (i2 := 2 * ((i0 + 1) * step)) (hpLo2 := hnextP)
      (h2 := by have : 1 ≤ (i0 + 1) * step := Nat.mul_pos (by omega) hstepPos; omega) hidxNext]
    have hih := ih buf4 (j0 + 1) (i0 + 1) (by omega) (by omega) hb4next hnextP
      (fun c r hc hr => by
        have hne : j0 + 1 + c * m + r ≠ j0 ∧ j0 + 1 + c * m + r ≠ j1 ∧
            j0 + 1 + c * m + r ≠ j2 ∧ j0 + 1 + c * m + r ≠ j3 := by
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
            exact ⟨by omega, by omega, by omega, by omega⟩
        rw [hb4Ne _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2,
          show j0 + 1 + c * m + r = j0 + c * m + (r + 1) by omega]
        exact hbuf c (r + 1) hc (by omega))
    dsimp only at hih
    obtain ⟨hmid, hout⟩ := hih
    refine ⟨?_, ?_⟩
    · intro r hr
      cases r with
      | zero =>
        simp only [Nat.add_zero]
        have hkeep : ∀ k, (k = j0 ∨ k = j1 ∨ k = j2 ∨ k = j3) →
            limbAt (ditInvR4Inner q q2 iJ iJq buf4 pows (2 * n) m (j0 + 1) (2 * ((i0 + 1) * step)) (2 * step) rem'
              hb4next hpHi hnextP (by have : 1 ≤ (i0 + 1) * step := Nat.mul_pos (by omega) hstepPos; omega)) k =
            limbAt buf4 k := by
          intro k hk
          apply hout k
          intro c hc
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
            rcases hk with rfl | rfl | rfl | rfl <;>
            (first | (left; omega) | (right; omega))
        rw [show j0 + 2 * m = j2 by omega, show j0 + 3 * m = j3 by omega]
        rw [hkeep j0 (Or.inl rfl), hkeep j1 (Or.inr (Or.inl rfl)),
          hkeep j2 (Or.inr (Or.inr (Or.inl rfl))), hkeep j3 (Or.inr (Or.inr (Or.inr rfl)))]
        dsimp only [buf4, buf3, buf2, buf1]
        rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
          limbAt_set_eq (by omega)]
        rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_eq (by rw [Array.size_set]; omega)]
        rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
          limbAt_set_eq (by rw [Array.size_set, Array.size_set]; omega)]
        rw [limbAt_set_eq (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)]
        rw [limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega),
          limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega)]
        exact hbf
      | succ r' =>
        have h := hmid r' (by omega)
        have h0 : j0 + (r' + 1) = j0 + 1 + r' := by omega
        have h1 : j0 + m + (r' + 1) = j0 + 1 + m + r' := by omega
        have h2 : j0 + 2 * m + (r' + 1) = j0 + 1 + 2 * m + r' := by omega
        have h3 : j0 + 3 * m + (r' + 1) = j0 + 1 + 3 * m + r' := by omega
        have hi : i0 + (r' + 1) = i0 + 1 + r' := by omega
        rw [h0, h1, h2, h3, hi]
        rw [hb4Ne (j0 + 1 + r') (by omega) (by omega) (by omega) (by omega),
          hb4Ne (j0 + 1 + m + r') (by omega) (by omega) (by omega) (by omega),
          hb4Ne (j0 + 1 + 2 * m + r') (by omega) (by omega) (by omega) (by omega),
          hb4Ne (j0 + 1 + 3 * m + r') (by omega) (by omega) (by omega) (by omega)] at h
        exact h
    · intro k hk
      have hk' : ∀ c, c < 4 → k < j0 + 1 + c * m ∨ j0 + 1 + c * m + rem' ≤ k := by
        intro c hc
        rcases hk c hc with h1 | h2
        · left; omega
        · right; omega
      rw [hout k hk']
      have hne0 : k ≠ j0 := by rcases hk 0 (by omega) with h1 | h2 <;> omega
      have hne1 : k ≠ j1 := by rcases hk 1 (by omega) with h1 | h2 <;> omega
      have hne2 : k ≠ j2 := by rcases hk 2 (by omega) with h1 | h2 <;> omega
      have hne3 : k ≠ j3 := by rcases hk 3 (by omega) with h1 | h2 <;> omega
      exact hb4Ne k hne0 hne1 hne2 hne3

private theorem ditInvR4Blocks_spec (q q2 iJ iJq rootInv : UInt64) (buf pows : Array UInt64)
    (n m step off rem : Nat) (hm : 1 ≤ m) (hstepPos : 1 ≤ step)
    (hb : off + rem * (4 * m) ≤ buf.size)
    (hpHi : 2 * n ≤ pows.size)
    (hpLo : 3 * (m * (2 * step)) ≤ 2 * n)
    (hq2gt : 2 ≤ q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hiJLt : iJ.toNat < q.toNat) (hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (hpowsInv : ∀ r, 1 ≤ r → r < n →
      (limbAt pows (2 * (n - r))).toNat < q.toNat ∧
      (limbAt pows (2 * (n - r))).toNat = rootInv.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * (n - r) + 1)).toNat = ((rootInv.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf : ∀ t, off ≤ t → t < off + rem * (4 * m) → (limbAt buf t).toNat < 2 * q.toNat) :
    let ω := rootInv.toNat ^ step
    let out := ditInvR4Blocks q q2 iJ iJq buf pows (2 * n) m (2 * step) off rem hm (by omega) hb hpHi hpLo
    (∀ b i, b < rem → i < m →
      let base := off + b * (4 * m)
      let c0 := (limbAt buf (base + i)).toNat % q.toNat
      let c1 := (limbAt buf (base + m + i)).toNat % q.toNat
      let c2 := (limbAt buf (base + 2 * m + i)).toNat % q.toNat
      let c3 := (limbAt buf (base + 3 * m + i)).toNat % q.toNat
      let mt1 := ((ω ^ (2 * i) % q.toNat) * c1) % q.toNat
      let mt2 := ((ω ^ i % q.toNat) * c2) % q.toNat
      let mt3 := ((ω ^ (3 * i) % q.toNat) * c3) % q.toNat
      let ma0 := (c0 + mt1) % q.toNat
      let ma1 := (c0 + q.toNat - mt1 % q.toNat) % q.toNat
      let mb0 := (mt2 + mt3) % q.toNat
      let mb1 := (((mt2 + q.toNat - mt3 % q.toNat) % q.toNat) * iJ.toNat) % q.toNat
      (limbAt out (base + i)).toNat < 2 * q.toNat ∧
      (limbAt out (base + i)).toNat % q.toNat = (ma0 + mb0) % q.toNat ∧
      (limbAt out (base + m + i)).toNat < 2 * q.toNat ∧
      (limbAt out (base + m + i)).toNat % q.toNat = (ma1 + mb1) % q.toNat ∧
      (limbAt out (base + 2 * m + i)).toNat < 2 * q.toNat ∧
      (limbAt out (base + 2 * m + i)).toNat % q.toNat = (ma0 + q.toNat - mb0 % q.toNat) % q.toNat ∧
      (limbAt out (base + 3 * m + i)).toNat < 2 * q.toNat ∧
      (limbAt out (base + 3 * m + i)).toNat % q.toNat = (ma1 + q.toNat - mb1 % q.toNat) % q.toNat) ∧
    (∀ t, t < off ∨ off + rem * (4 * m) ≤ t → limbAt out t = limbAt buf t) := by
  have hqPos : 0 < q.toNat := by omega
  have h1lt : 1 < q.toNat := by omega
  induction rem generalizing buf off with
  | zero => exact ⟨fun b _ hb' _ => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold ditInvR4Blocks
    dsimp only
    have hmul : (rem' + 1) * (4 * m) = rem' * (4 * m) + 4 * m := Nat.succ_mul rem' (4 * m)
    let j1 := off + m
    let j2 := j1 + m
    let j3 := j2 + m
    let y0 := buf[off]'(by omega)
    let y1 := buf[j1]'(by omega)
    let y2 := buf[j2]'(by omega)
    let y3 := buf[j3]'(by omega)
    let a0 := add2Q q2 y0 y1
    let a1 := sub2Q q2 y0 y1
    let b0 := add2Q q2 y2 y3
    let b1 := mulShoup q iJ iJq (y2 + q2 - y3)
    let buf1 := buf.set off (add2Q q2 a0 b0) (by omega)
    let buf2 := buf1.set j1 (add2Q q2 a1 b1) (by rw [Array.size_set]; omega)
    let buf3 := buf2.set j2 (sub2Q q2 a0 b0) (by rw [Array.size_set, Array.size_set]; omega)
    let buf4 := buf3.set j3 (sub2Q q2 a1 b1) (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
    have hsz4 : buf4.size = buf.size := by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]
    have hy0 : y0.toNat < 2 * q.toNat := by have := hbuf off (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hy1 : y1.toNat < 2 * q.toNat := by have := hbuf j1 (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hy2 : y2.toNat < 2 * q.toNat := by have := hbuf j2 (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hy3 : y3.toNat < 2 * q.toNat := by have := hbuf j3 (by omega) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have ⟨ha0Lt, ha0Mod⟩ := add2Q_spec q q2 y0 y1 hq2 hq4 hy0 hy1
    have ⟨ha1Lt, ha1Mod⟩ := sub2Q_spec q q2 y0 y1 hqPos hq2 hq4 hy0 hy1
    have ⟨hb0Lt, hb0Mod⟩ := add2Q_spec q q2 y2 y3 hq2 hq4 hy2 hy3
    have ⟨_, hsub23Mod⟩ := sub2Q_raw_spec q q2 y2 y3 hqPos hq2 hq4 hy2 hy3
    have ⟨hb1Lt, hb1Mod⟩ := mulShoup_spec q iJ iJq (y2 + q2 - y3) hqPos hq4 hiJLt hiJq
    have ⟨ho0Lt, ho0Mod⟩ := add2Q_spec q q2 a0 b0 hq2 hq4 ha0Lt hb0Lt
    have ⟨ho1Lt, ho1Mod⟩ := add2Q_spec q q2 a1 b1 hq2 hq4 ha1Lt hb1Lt
    have ⟨ho2Lt, ho2Mod⟩ := sub2Q_spec q q2 a0 b0 hqPos hq2 hq4 ha0Lt hb0Lt
    have ⟨ho3Lt, ho3Mod⟩ := sub2Q_spec q q2 a1 b1 hqPos hq2 hq4 ha1Lt hb1Lt
    have hsubModL : ∀ A B, (A % q.toNat + q.toNat - B % q.toNat) % q.toNat =
        (A + q.toNat - B % q.toNat) % q.toNat := by
      intro A B
      have hB : B % q.toNat < q.toNat := Nat.mod_lt B hqPos
      rw [Nat.add_sub_assoc (Nat.le_of_lt hB) (A % q.toNat),
        Nat.add_sub_assoc (Nat.le_of_lt hB) A, Nat.add_mod (A % q.toNat), Nat.mod_mod, ← Nat.add_mod]
    have ha0Eq : a0.toNat % q.toNat = (y0.toNat % q.toNat + y1.toNat % q.toNat) % q.toNat := by
      dsimp only [a0]; rw [ha0Mod, Nat.add_mod]
    have ha1Eq : a1.toNat % q.toNat = (y0.toNat % q.toNat + q.toNat - (y1.toNat % q.toNat) % q.toNat) % q.toNat := by
      dsimp only [a1]; rw [ha1Mod, Nat.mod_mod, hsubModL]
    have hb0Eq : b0.toNat % q.toNat = (y2.toNat % q.toNat + y3.toNat % q.toNat) % q.toNat := by
      dsimp only [b0]; rw [hb0Mod, Nat.add_mod]
    have hb1Eq : b1.toNat % q.toNat =
        (((y2.toNat % q.toNat + q.toNat - (y3.toNat % q.toNat) % q.toNat) % q.toNat) * iJ.toNat) % q.toNat := by
      dsimp only [b1]
      rw [hb1Mod, Nat.mul_mod _ iJ.toNat, hsub23Mod, ← hsubModL]
      conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
    have hb4Ne : ∀ t, t ≠ off → t ≠ j1 → t ≠ j2 → t ≠ j3 → limbAt buf4 t = limbAt buf t := by
      intro t h0 h1 h2 h3
      dsimp only [buf4, buf3, buf2, buf1]
      rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) h3.symm,
        limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) h2.symm,
        limbAt_set_ne (by rw [Array.size_set]; omega) h1.symm,
        limbAt_set_ne (by omega) h0.symm]
    have hp1 : 3 * (2 * (1 * step) + (m - 1) * (2 * step)) ≤ 2 * n := by
      have : 2 * (1 * step) + (m - 1) * (2 * step) = m * (2 * step) := by
        rw [Nat.one_mul, Nat.add_comm, ← Nat.succ_mul, show (m - 1).succ = m by omega]
      rw [this]; exact hpLo
    have hb4Bound : off + 1 + 3 * m + (m - 1) ≤ buf4.size := by rw [hsz4]; omega
    let buf5 := ditInvR4Inner q q2 iJ iJq buf4 pows (2 * n) m (off + 1) (2 * (1 * step)) (2 * step) (m - 1)
      hb4Bound hpHi hp1 (by rw [Nat.one_mul]; omega)
    have ⟨hinnMid, hinnOut⟩ := ditInvR4Inner_spec q q2 iJ iJq rootInv buf4 pows n m (off + 1) 1 step (m - 1)
      hstepPos (by decide) (by omega) hb4Bound hpHi hp1 hqPos hq2 hq4 hiJLt hiJq hpowsInv
      (fun c r hc hr => by
        have hne : off + 1 + c * m + r ≠ off ∧ off + 1 + c * m + r ≠ j1 ∧
            off + 1 + c * m + r ≠ j2 ∧ off + 1 + c * m + r ≠ j3 := by
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
            exact ⟨by omega, by omega, by omega, by omega⟩
        rw [hb4Ne _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2]
        have hlt : off + 1 + c * m + r < off + (rem' + 1) * (4 * m) := by
          have : c * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
          omega
        exact hbuf _ (by omega) hlt)
    have hsz5 : buf5.size = buf.size := by dsimp only [buf5]; rw [ditInvR4Inner_size, hsz4]
    have h1mul : 2 * step = 2 * (1 * step) := by rw [Nat.one_mul]
    have hih := ih buf5 (off + 4 * m) (by rw [hsz5]; omega)
      (fun t ht1 ht2 => by
        have htOut : ∀ c, c < 4 → t < off + 1 + c * m ∨ off + 1 + c * m + (m - 1) ≤ t := by
          intro c hc
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
            (right; omega)
        rw [hinnOut t htOut, hb4Ne t (by omega) (by omega) (by omega) (by omega)]
        exact hbuf t (by omega) (by omega))
    dsimp only at hih
    obtain ⟨hmid, hout⟩ := hih
    rw [ditInvR4Blocks_congr_buf (b2 := buf5) (hb2 := by rw [hsz5]; omega)
      (ditInvR4Inner_congr_idx h1mul)]
    refine ⟨?_, ?_⟩
    · intro b i hb' hi
      cases b with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero]
        cases i with
        | zero =>
          simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.mod_eq_of_lt h1lt, Nat.one_mul, Nat.mod_mod]
          have hkeep : ∀ k, (k = off ∨ k = j1 ∨ k = j2 ∨ k = j3) →
              limbAt (ditInvR4Blocks q q2 iJ iJq buf5 pows (2 * n) m (2 * step) (off + 4 * m) rem' hm (by omega) (by rw [hsz5]; omega) hpHi hpLo) k =
              limbAt buf4 k := by
            intro k hk
            rw [hout k (Or.inl (by rcases hk with rfl | rfl | rfl | rfl <;> omega))]
            apply hinnOut k
            intro c hc
            rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
              rcases hk with rfl | rfl | rfl | rfl <;>
              (first | (left; omega) | (right; omega))
          rw [show off + 2 * m = j2 by omega, show off + 3 * m = j3 by omega]
          rw [hkeep off (Or.inl rfl), hkeep j1 (Or.inr (Or.inl rfl)),
            hkeep j2 (Or.inr (Or.inr (Or.inl rfl))), hkeep j3 (Or.inr (Or.inr (Or.inr rfl)))]
          dsimp only [buf4, buf3, buf2, buf1]
          rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set]; omega) (by omega),
            limbAt_set_eq (by omega)]
          rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_ne (by rw [Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_eq (by rw [Array.size_set]; omega)]
          rw [limbAt_set_ne (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) (by omega),
            limbAt_set_eq (by rw [Array.size_set, Array.size_set]; omega)]
          rw [limbAt_set_eq (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)]
          rw [limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega),
            limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega)]
          refine ⟨ho0Lt, ?_, ho1Lt, ?_, ho2Lt, ?_, ho3Lt, ?_⟩
          · rw [ho0Mod, Nat.add_mod a0.toNat b0.toNat, ha0Eq, hb0Eq]
          · rw [ho1Mod, Nat.add_mod a1.toNat b1.toNat, ha1Eq, hb1Eq, Nat.mod_mod, Nat.mod_mod]
          · rw [ho2Mod, ← hsubModL a0.toNat b0.toNat, ha0Eq, hb0Eq]
          · rw [ho3Mod, ← hsubModL a1.toNat b1.toNat, ha1Eq, hb1Eq, Nat.mod_mod, Nat.mod_mod]
        | succ i' =>
          have h := hinnMid i' (by omega)
          have h0 : off + (i' + 1) = off + 1 + i' := by omega
          have h1 : off + m + (i' + 1) = off + 1 + m + i' := by omega
          have h2 : off + 2 * m + (i' + 1) = off + 1 + 2 * m + i' := by omega
          have h3 : off + 3 * m + (i' + 1) = off + 1 + 3 * m + i' := by omega
          rw [h0, h1, h2, h3,
            hout (off + 1 + i') (Or.inl (by omega)),
            hout (off + 1 + m + i') (Or.inl (by omega)),
            hout (off + 1 + 2 * m + i') (Or.inl (by omega)),
            hout (off + 1 + 3 * m + i') (Or.inl (by omega))]
          rw [hb4Ne (off + 1 + i') (by omega) (by omega) (by omega) (by omega),
            hb4Ne (off + 1 + m + i') (by omega) (by omega) (by omega) (by omega),
            hb4Ne (off + 1 + 2 * m + i') (by omega) (by omega) (by omega) (by omega),
            hb4Ne (off + 1 + 3 * m + i') (by omega) (by omega) (by omega) (by omega)] at h
          have hi1 : 1 + i' = i' + 1 := by omega
          rw [hi1] at h
          exact h
      | succ b' =>
        have h := hmid b' i (by omega) hi
        have hbase : off + (b' + 1) * (4 * m) = off + 4 * m + b' * (4 * m) := by
          rw [Nat.succ_mul]; omega
        rw [hbase]
        have hne : ∀ k, off + 4 * m ≤ k → limbAt buf5 k = limbAt buf k := by
          intro k hk
          have htOut : ∀ c, c < 4 → k < off + 1 + c * m ∨ off + 1 + c * m + (m - 1) ≤ k := by
            intro c hc
            rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
              (right; omega)
          rw [hinnOut k htOut, hb4Ne k (by omega) (by omega) (by omega) (by omega)]
        rw [hne _ (by omega), hne _ (by omega), hne _ (by omega), hne _ (by omega)] at h
        exact h
    · intro t ht
      rw [hout t (by omega)]
      have htOut : ∀ c, c < 4 → t < off + 1 + c * m ∨ off + 1 + c * m + (m - 1) ≤ t := by
        intro c hc
        rcases ht with h1 | h2
        · left; omega
        · right
          rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
      rw [hinnOut t htOut, hb4Ne t (by omega) (by omega) (by omega) (by omega)]

private theorem ditInvR4Stages_spec (q q2 iJ iJq rootInv : UInt64) (buf pows : Array UInt64)
    (orig : Nat → Nat)
    (n baseNb baseH s rem numBlocks m step : Nat)
    (hremPos : 1 ≤ rem) (hbaseH : 1 ≤ baseH) (hm : m = 2 ^ s)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hnbEq : numBlocks = baseNb * 4 ^ (rem - 1))
    (hstEq : step = baseH * 4 ^ (rem - 1))
    (hpHi : 2 * n ≤ pows.size)
    (hpLo : 3 * (m * (2 * step)) ≤ 2 * n)
    (hq2gt : 2 ≤ q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hiJLt : iJ.toNat < q.toNat) (hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (hiJpow : (rootInv.toNat ^ baseH) ^ (2 ^ (s + 2 * (rem - 1))) % q.toNat = iJ.toNat % q.toNat)
    (hpowsInv : ∀ r, 1 ≤ r → r < n →
      (limbAt pows (2 * (n - r))).toNat < q.toNat ∧
      (limbAt pows (2 * (n - r))).toNat = rootInv.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * (n - r) + 1)).toNat = ((rootInv.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf : ∀ b i, b < 4 * numBlocks → i < m →
      (limbAt buf (b * m + i)).toNat < 2 * q.toNat ∧
      (limbAt buf (b * m + i)).toNat % q.toNat =
        ditSpec q.toNat s (rootInv.toNat ^ (4 * step)) (fun r => orig (b * m + r)) i) :
    let out := ditInvR4Stages q q2 iJ iJq buf pows (2 * n) baseNb (2 * baseH) rem numBlocks m (2 * step)
      (by rw [hm]; exact Nat.two_pow_pos s) (by omega) hsz (Or.inr hnbEq)
      (Or.inr (by rw [hstEq, Nat.mul_assoc])) hpHi hpLo
    ∀ b idx, b < baseNb → idx < 2 ^ (s + 2 * rem) →
      (limbAt out (b * 2 ^ (s + 2 * rem) + idx)).toNat < 2 * q.toNat ∧
      (limbAt out (b * 2 ^ (s + 2 * rem) + idx)).toNat % q.toNat =
        ditSpec q.toNat (s + 2 * rem) (rootInv.toNat ^ baseH) (fun r => orig (b * 2 ^ (s + 2 * rem) + r)) idx := by
  have hqPos : 0 < q.toNat := by omega
  induction rem generalizing buf s numBlocks m step with
  | zero => omega
  | succ rem' ih =>
    dsimp only
    unfold ditInvR4Stages
    dsimp only
    have hmPos : 1 ≤ m := by rw [hm]; exact Nat.two_pow_pos s
    have hstepPos : 1 ≤ step := by
      rw [hstEq]; exact Nat.mul_pos hbaseH (Nat.one_le_pow _ _ (by decide))
    have hhb : 0 + numBlocks * (4 * m) ≤ buf.size := by rw [Nat.zero_add, hsz]; exact Nat.le_refl _
    have hbufFlat : ∀ t, 0 ≤ t → t < 0 + numBlocks * (4 * m) → (limbAt buf t).toNat < 2 * q.toNat := by
      intro t _ ht
      rw [Nat.zero_add] at ht
      let b0 := t / m
      let i0 := t % m
      have hi0 : i0 < m := Nat.mod_lt t hmPos
      have hb0 : b0 < 4 * numBlocks := Nat.div_lt_of_lt_mul (by
        have : (4 * numBlocks) * m = numBlocks * (4 * m) := by ac_rfl
        rw [Nat.mul_comm, this]; exact ht)
      have htEq : t = b0 * m + i0 := by
        have hdm := Nat.div_add_mod t m; rw [Nat.mul_comm m] at hdm; exact hdm.symm
      rw [htEq]; exact (hbuf b0 i0 hb0 hi0).1
    let buf' := ditInvR4Blocks q q2 iJ iJq buf pows (2 * n) m (2 * step) 0 numBlocks hmPos (by omega) hhb hpHi hpLo
    have ⟨hblk, _⟩ := ditInvR4Blocks_spec q q2 iJ iJq rootInv buf pows n m step 0 numBlocks hmPos hstepPos
      hhb hpHi hpLo hq2gt hq2 hq4 hiJLt hiJq hpowsInv hbufFlat
    have hsz' : buf'.size = buf.size := ditInvR4Blocks_size ..
    have hiJstep : (rootInv.toNat ^ step) ^ (2 ^ s) % q.toNat = iJ.toNat % q.toNat := by
      rw [hstEq, Nat.add_sub_cancel, ← Nat.pow_mul]
      have hexp : baseH * 4 ^ rem' * 2 ^ s = baseH * 2 ^ (s + 2 * rem') := by
        have h42 : 4 ^ rem' = 2 ^ (2 * rem') := by rw [Nat.pow_mul]
        rw [h42, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (2 * rem') s]
      rw [hexp, Nat.pow_mul]; simpa only [Nat.add_sub_cancel] using hiJpow
    have hpass : ∀ b idx, b < numBlocks → idx < 4 * m →
        (limbAt buf' (b * (4 * m) + idx)).toNat < 2 * q.toNat ∧
        (limbAt buf' (b * (4 * m) + idx)).toNat % q.toNat =
          ditSpec q.toNat (s + 2) (rootInv.toNat ^ step) (fun r => orig (b * (4 * m) + r)) idx := by
      intro b idx hb' hidx
      let c := idx / m
      let i := idx % m
      have hiLt : i < m := Nat.mod_lt idx hmPos
      have hcLt : c < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
      have hidxEq : idx = c * m + i := by
        have hdm := Nat.div_add_mod idx m; rw [Nat.mul_comm m] at hdm; exact hdm.symm
      have hstep := ditSpec_step2 q.toNat s (rootInv.toNat ^ step) iJ.toNat
        (fun r => orig (b * (4 * m) + r)) hqPos hiJstep idx (by rw [← hm]; exact hidx)
      dsimp only at hstep
      have hω4 : ((rootInv.toNat ^ step) ^ 4 % q.toNat) % q.toNat = (rootInv.toNat ^ (4 * step)) % q.toNat := by
        rw [Nat.mod_mod, ← Nat.pow_mul, Nat.mul_comm step 4]
      have hcEq : ∀ k, k < 4 →
          (limbAt buf (0 + b * (4 * m) + k * m + i)).toNat % q.toNat =
          ditSpec q.toNat s ((rootInv.toNat ^ step) ^ 4 % q.toNat)
            (fun r => orig (b * (4 * m) + (r + k * m))) i := by
        intro k hk
        have hpos : 0 + b * (4 * m) + k * m + i = (4 * b + k) * m + i := by
          rw [Nat.zero_add, Nat.add_mul]; congr 1; ac_rfl
        rw [hpos, (hbuf (4 * b + k) i (by omega) hiLt).2,
          ditSpec_omega_congr hω4.symm _ i (by rw [← hm]; exact hiLt)]
        apply ditSpec_congr _ i (by rw [← hm]; exact hiLt)
        intro r _; congr 2
        calc (4 * b + k) * m + r = 4 * b * m + k * m + r := by rw [Nat.add_mul]
          _ = b * (4 * m) + (r + k * m) := by
              have h1 : 4 * b * m = b * (4 * m) := by ac_rfl
              omega
      have h0 := hcEq 0 (by decide); simp only [Nat.zero_mul, Nat.add_zero] at h0
      have h1 := hcEq 1 (by decide); simp only [Nat.one_mul] at h1
      have h2 := hcEq 2 (by decide)
      have h3 := hcEq 3 (by decide)
      have h := hblk b i hb' hiLt
      dsimp only at h
      have hpos0 : b * (4 * m) + idx = 0 + b * (4 * m) + c * m + i := by rw [Nat.zero_add, hidxEq, Nat.add_assoc]
      rw [hpos0]
      have hcCases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 :=
        match c, hcLt with
        | 0, _ => Or.inl rfl
        | 1, _ => Or.inr (Or.inl rfl)
        | 2, _ => Or.inr (Or.inr (Or.inl rfl))
        | 3, _ => Or.inr (Or.inr (Or.inr rfl))
        | _ + 4, h => absurd h (by omega)
      rcases hcCases with hc0 | hc1 | hc2 | hc3
      · rw [hc0, Nat.zero_mul, Nat.add_zero]
        refine ⟨h.1, ?_⟩
        rw [h.2.1, hstep, ite_eq_left (by rw [← hm, hidxEq, hc0]; omega)]
        rw [h0, h1, h2, h3]
        simp only [← hm]; rfl
      · rw [hc1, Nat.one_mul]
        refine ⟨h.2.2.1, ?_⟩
        rw [h.2.2.2.1, hstep, ite_eq_right (by rw [← hm, hidxEq, hc1]; omega),
          ite_eq_left (by rw [← hm, hidxEq, hc1]; omega)]
        rw [h0, h1, h2, h3]
        simp only [← hm]; rfl
      · rw [hc2]
        refine ⟨h.2.2.2.2.1, ?_⟩
        rw [h.2.2.2.2.2.1, hstep, ite_eq_right (by rw [← hm, hidxEq, hc2]; omega),
          ite_eq_right (by rw [← hm, hidxEq, hc2]; omega),
          ite_eq_left (by rw [← hm, hidxEq, hc2]; omega)]
        rw [h0, h1, h2, h3]
        simp only [← hm]; rfl
      · rw [hc3]
        refine ⟨h.2.2.2.2.2.2.1, ?_⟩
        rw [h.2.2.2.2.2.2.2, hstep, ite_eq_right (by rw [← hm, hidxEq, hc3]; omega),
          ite_eq_right (by rw [← hm, hidxEq, hc3]; omega),
          ite_eq_right (by rw [← hm, hidxEq, hc3]; omega)]
        rw [h0, h1, h2, h3]
        simp only [← hm]; rfl
    cases rem' with
    | zero =>
      dsimp only
      simp only [Nat.add_sub_cancel, Nat.pow_zero, Nat.mul_one] at hnbEq hstEq
      have h4m : 4 * m = 2 ^ (s + 2 * 1) := by
        rw [hm, show s + 2 * 1 = s + 2 by omega, Nat.pow_add, Nat.mul_comm]
      intro b idx hb' hidx
      rw [← h4m]
      have h := hpass b idx (by omega) (by rw [h4m]; exact hidx)
      rw [hstEq] at h
      exact h
    | succ rem'' =>
      dsimp only
      have hnbDiv : numBlocks / 4 = baseNb * 4 ^ rem'' := by
        simp only [Nat.add_sub_cancel] at hnbEq
        rw [hnbEq, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 4)]
      have hstDiv : step / 4 = baseH * 4 ^ rem'' := by
        simp only [Nat.add_sub_cancel] at hstEq
        rw [hstEq, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 4)]
      have hnb4 : 4 * (numBlocks / 4) = numBlocks := by
        simp only [Nat.add_sub_cancel] at hnbEq
        rw [hnbDiv, hnbEq, Nat.pow_succ]; ac_rfl
      have hst4 : 4 * (step / 4) = step := by
        simp only [Nat.add_sub_cancel] at hstEq
        rw [hstDiv, hstEq, Nat.pow_succ]; ac_rfl
      have h2stDiv : (2 * step) / 4 = 2 * (step / 4) := by
        calc (2 * step) / 4 = (2 * (4 * (step / 4))) / 4 := by rw [hst4]
          _ = ((2 * (step / 4)) * 4) / 4 := by congr 1; ac_rfl
          _ = 2 * (step / 4) := Nat.mul_div_cancel _ (by decide : 0 < 4)
      have hm' : 4 * m = 2 ^ (s + 2) := by
        rw [hm, Nat.pow_add, Nat.mul_comm]
      have hszNext : (numBlocks / 4) * (4 * (4 * m)) = buf'.size := by
        have h1 : (numBlocks / 4) * (4 * (4 * m)) = (4 * (numBlocks / 4)) * (4 * m) := by ac_rfl
        rw [h1, hnb4, hsz, hsz']
      have hpNext : 3 * ((4 * m) * (2 * (step / 4))) ≤ 2 * n := by
        have : (4 * m) * (2 * (step / 4)) = m * (2 * step) := by
          calc (4 * m) * (2 * (step / 4)) = m * (2 * (4 * (step / 4))) := by ac_rfl
            _ = m * (2 * step) := by rw [hst4]
        rw [this]; exact hpLo
      have hiJnext : (rootInv.toNat ^ baseH) ^ (2 ^ (s + 2 + 2 * ((rem'' + 1) - 1))) % q.toNat = iJ.toNat % q.toNat := by
        have : s + 2 + 2 * ((rem'' + 1) - 1) = s + 2 * ((rem'' + 1 + 1) - 1) := by omega
        rw [this]; exact hiJpow
      have hbufNext : ∀ b i, b < 4 * (numBlocks / 4) → i < 4 * m →
          (limbAt buf' (b * (4 * m) + i)).toNat < 2 * q.toNat ∧
          (limbAt buf' (b * (4 * m) + i)).toNat % q.toNat =
            ditSpec q.toNat (s + 2) (rootInv.toNat ^ (4 * (step / 4))) (fun r => orig (b * (4 * m) + r)) i := by
        intro b i hb' hi
        rw [hst4]; exact hpass b i (by omega) hi
      have hih := ih buf' (s + 2) (numBlocks / 4) (4 * m) (step / 4) (by omega) hm' hszNext
        (by simpa using hnbDiv) (by simpa using hstDiv) hpNext hiJnext hbufNext
      rw [ditInvR4Stages_congr_step (bs2 := 2 * baseH) (st2 := 2 * (step / 4))
        (hm2 := by rw [hm']; exact Nat.two_pow_pos (s + 2)) (hbs2 := by omega)
        (hst2 := Or.inr (by rw [hstDiv, Nat.mul_assoc]; simp)) (hpLo2 := hpNext) rfl h2stDiv]
      have hsEq : s + 2 + 2 * (rem'' + 1) = s + 2 * (rem'' + 2) := by omega
      intro b idx hb' hidx
      rw [← hsEq]
      exact hih b idx hb' (by rw [hsEq]; exact hidx)

/-- **Full DIT inverse NTT specification (`ditInvQ_spec`)**. -/
theorem ditInvQ_spec (q q2 iJ iJq root rootInv : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbufSz : buf.size = n) (hpowsSz : pows.size = 2 * n)
    (hk1 : 1 ≤ k)
    (hq2gt : 2 ≤ q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hiJLt : iJ.toNat < q.toNat) (hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (hrHalf : root.toNat ^ (n / 2) % q.toNat = q.toNat - 1)
    (hpair : (root.toNat * rootInv.toNat) % q.toNat = 1)
    (hiJroot : 2 ≤ k → rootInv.toNat ^ (2 ^ (k - 2)) % q.toNat = iJ.toNat % q.toNat)
    (hpows : ∀ r, r < n →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat)
    (hbuf : ∀ t, t < n → (limbAt buf t).toNat < 2 * q.toNat) :
    let out := ditInvQ q q2 iJ iJq buf pows k n hn hbufSz hpowsSz
    ∀ idx, idx < n →
      (limbAt out idx).toNat < 2 * q.toNat ∧
      (limbAt out idx).toNat % q.toNat =
        ditSpec q.toNat k rootInv.toNat (fun i => (limbAt buf i).toNat) idx := by
  have hqPos : 0 < q.toNat := by omega
  have h1lt : 1 < q.toNat := by omega
  have hnEven : 2 * (n / 2) = n := by
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hpowsInv : ∀ r, 1 ≤ r → r < n →
      (limbAt pows (2 * (n - r))).toNat < q.toNat ∧
      (limbAt pows (2 * (n - r))).toNat = rootInv.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * (n - r) + 1)).toNat = ((rootInv.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat := by
    intro r hr1 hrLt
    have ⟨h1, h2, h3⟩ := hpows (n - r) (by omega)
    have hinv := pow_inv_eq q.toNat n root.toNat rootInv.toNat r hq2gt hrHalf hnEven hpair hr1 hrLt
    rw [hinv] at h2 h3
    exact ⟨h1, h2, h3⟩
  dsimp only
  unfold ditInvQ
  rw [dite_eq_right (by omega : ¬ k = 0)]
  by_cases hk1Eq : k = 1
  · rw [dite_eq_left hk1Eq]
    have hn2 : n = 2 := by rw [hn, hk1Eq]
    have ⟨hmid, _⟩ := ditInvStage1_spec q q2 buf 0 1 (by rw [hbufSz, hn, hk1Eq]; decide)
      hq2gt hq2 hq4 (fun t _ ht => hbuf t (by omega)) rootInv.toNat
    intro idx hidx
    have h := hmid 0 idx (by decide) (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at h
    refine ⟨h.1, ?_⟩
    rw [h.2]; congr 1; exact hk1Eq.symm
  · rw [dite_eq_right hk1Eq]
    have hk2 : 2 ≤ k := by omega
    by_cases hkOdd : k % 2 = 1
    · rw [dite_eq_left hkOdd]
      dsimp only
      let half := n / 2
      let pairs := (k - 1) / 2
      let nb0 := n / 4
      have hhalfPow : half = 2 ^ (k - 1) := by
        have : 2 ^ k = 2 ^ (k - 1) * 2 := by
          conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
        dsimp only [half]; omega
      have h4nb : 4 * nb0 = n := by
        have h2k : 2 ^ k = 2 ^ (k - 2) * 4 := by
          conv => lhs; rw [show k = (k - 2) + 2 by omega, Nat.pow_add]; rfl
        dsimp only [nb0]; omega
      let b1 := ditInvFirst2 q q2 iJ iJq buf 0 nb0 (by rw [hbufSz]; omega)
      have ⟨hb1Mid, _⟩ := ditInvFirst2_spec q q2 iJ iJq buf 0 nb0 (by rw [hbufSz]; omega)
        hq2gt hq2 hq4 hiJLt hiJq (fun t _ ht => hbuf t (by omega))
      have hb1Sz : b1.size = n := by dsimp only [b1]; rw [ditInvFirst2_size, hbufSz]
      -- Show b2 holds ditSpec (k - 1) (rootInv^2) on both halves b ∈ {0, 1}
      let b2 :=
        if hp2 : 2 ≤ pairs then
          let rem := pairs - 1
          let nb := nb0 / 4
          let step2 := 2 * nb
          have hkEq : k = 2 * pairs + 1 := by omega
          have hnPow : n = 2 * 4 ^ (rem - 1) * 16 := by
            have h2 : 2 ^ (2 * (rem - 1)) = 4 ^ (rem - 1) := by rw [Nat.pow_mul]
            rw [hn, hkEq, show 2 * pairs + 1 = 1 + 2 * (rem - 1) + 4 by omega,
              Nat.pow_add, Nat.pow_add, h2]
          have hnbPow : nb = 2 * 4 ^ (rem - 1) := by dsimp only [nb, nb0]; omega
          have hsz1 : nb * (4 * 4) = b1.size := by rw [hb1Sz, hnbPow, hnPow]
          have hpLo : 3 * (4 * step2) ≤ 2 * n := by dsimp only [step2]; omega
          ditInvR4Stages q q2 iJ iJq b1 pows (2 * n) 2 4 rem nb 4 step2
            (by decide) (by decide) hsz1 (Or.inr hnbPow) (Or.inr (by dsimp only [step2]; omega)) (by rw [hpowsSz]; exact Nat.le_refl _) hpLo
        else b1
      have hb2Sz : b2.size = n := by
        dsimp only [b2]; split
        · rw [ditInvR4Stages_size, hb1Sz]
        · exact hb1Sz
      have hb2Spec : ∀ b i, b < 2 → i < half →
          (limbAt b2 (b * half + i)).toNat < 2 * q.toNat ∧
          (limbAt b2 (b * half + i)).toNat % q.toNat =
            ditSpec q.toNat (k - 1) (rootInv.toNat ^ 2) (fun r => (limbAt buf (b * half + r)).toNat) i := by
        dsimp only [b2]
        by_cases hp2 : 2 ≤ pairs
        · rw [dite_eq_left hp2]
          let rem := pairs - 1
          let nb := nb0 / 4
          let step := 2 * 4 ^ (rem - 1)
          have hkEq : k = 2 * pairs + 1 := by omega
          have hnPow : n = 2 * 4 ^ (rem - 1) * 16 := by
            have h2 : 2 ^ (2 * (rem - 1)) = 4 ^ (rem - 1) := by rw [Nat.pow_mul]
            rw [hn, hkEq, show 2 * pairs + 1 = 1 + 2 * (rem - 1) + 4 by omega,
              Nat.pow_add, Nat.pow_add, h2]
          have hnbPow : nb = 2 * 4 ^ (rem - 1) := by dsimp only [nb, nb0]; omega
          have h4st : 4 * step = 2 ^ (k - 2) := by
            have h2 : 2 ^ (2 * (rem - 1)) = 4 ^ (rem - 1) := by rw [Nat.pow_mul]
            dsimp only [step]; rw [← h2, show 4 * (2 * 2 ^ (2 * (rem - 1))) = 2 ^ 3 * 2 ^ (2 * (rem - 1)) by rw [← Nat.mul_assoc],
              ← Nat.pow_add]
            congr 1; omega
          have hstep2 : 2 * step = 2 * nb := by dsimp only [step]; omega
          have hsz1 : nb * (4 * 4) = b1.size := by rw [hb1Sz, hnbPow, hnPow]
          have hpLo : 3 * (4 * (2 * step)) ≤ 2 * n := by omega
          have hiJpow : (rootInv.toNat ^ 2) ^ (2 ^ (2 + 2 * (rem - 1))) % q.toNat = iJ.toNat % q.toNat := by
            rw [← Nat.pow_mul, show 2 * 2 ^ (2 + 2 * (rem - 1)) = 2 ^ (k - 2) by
              rw [show k - 2 = (2 + 2 * (rem - 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]]
            exact hiJroot hk2
          have hb1In : ∀ b0 i0, b0 < 4 * nb → i0 < 4 →
              (limbAt b1 (b0 * 4 + i0)).toNat < 2 * q.toNat ∧
              (limbAt b1 (b0 * 4 + i0)).toNat % q.toNat =
                ditSpec q.toNat 2 (rootInv.toNat ^ (4 * step))
                  (fun r => (limbAt buf (b0 * 4 + r)).toNat) i0 := by
            intro b0 i0 hb0 hi0
            have h := hb1Mid b0 i0 (by omega) hi0
            simp only [Nat.zero_add, Nat.mul_comm 4 b0] at h
            have hω : iJ.toNat % q.toNat = rootInv.toNat ^ (4 * step) % q.toNat := by
              rw [h4st]; exact (hiJroot hk2).symm
            refine ⟨h.1, ?_⟩
            rw [h.2, ditSpec_omega_congr hω _ i0 hi0]
          have hst := ditInvR4Stages_spec q q2 iJ iJq rootInv b1 pows
            (fun r => (limbAt buf r).toNat) n 2 2 2 rem nb 4 step
            (by omega) (by decide) (by decide) hsz1 hnbPow rfl
            (by rw [hpowsSz]; exact Nat.le_refl _) hpLo hq2gt hq2 hq4 hiJLt hiJq hiJpow hpowsInv hb1In
          have h2rem : 2 + 2 * rem = k - 1 := by omega
          intro b i hb' hi
          have h := hst b i hb' (by rw [h2rem, ← hhalfPow]; exact hi)
          rw [h2rem, ← hhalfPow] at h
          rw [ditInvR4Stages_congr_step (bs2 := 2 * 2) (st2 := 2 * step)
            (hm2 := by decide) (hbs2 := by decide) (hst2 := Or.inr (by rw [Nat.mul_assoc]))
            (hpLo2 := hpLo) rfl hstep2.symm]
          exact h
        · rw [dite_eq_right hp2]
          have hk3 : k = 3 := by omega
          have hn8 : n = 8 := by rw [hn, hk3]
          have hnb2 : nb0 = 2 := by omega
          have hhalf4 : half = 4 := by rw [hhalfPow, hk3]
          intro b i hb' hi
          have h := hb1Mid b i (by rw [hnb2]; exact hb') (by rw [hhalf4] at hi; exact hi)
          simp only [Nat.zero_add] at h
          have hpos : b * half + i = 4 * b + i := by rw [hhalf4]; omega
          rw [hpos]
          refine ⟨h.1, ?_⟩
          rw [h.2, show k - 1 = 2 by omega]
          have hω : iJ.toNat % q.toNat = (rootInv.toNat ^ 2) % q.toNat := by
            have := hiJroot hk2
            rw [hk3] at this; simpa using this.symm
          rw [ditSpec_omega_congr hω _ i (by rw [hhalf4] at hi; exact hi)]
          apply ditSpec_congr _ i (by rw [hhalf4] at hi; exact hi)
          intro r _; congr 2; rw [hhalf4, Nat.mul_comm]
      have hsplit :
          (if hp2 : 2 ≤ pairs then
            let rem := pairs - 1
            let nb := nb0 / 4
            let step2 := 2 * nb
            let b2' := ditInvR4Stages q q2 iJ iJq b1 pows (2 * n) 2 4 rem nb 4 step2
              (by decide) (by decide)
              (by have hkEq : k = 2 * pairs + 1 := by omega
                  have h2 : 2 ^ (2 * (rem - 1)) = 4 ^ (rem - 1) := by rw [Nat.pow_mul]
                  have hnPow : n = 2 * 4 ^ (rem - 1) * 16 := by
                    rw [hn, hkEq, show 2 * pairs + 1 = 1 + 2 * (rem - 1) + 4 by omega,
                      Nat.pow_add, Nat.pow_add, h2]
                  have hnbPow : nb = 2 * 4 ^ (rem - 1) := by dsimp only [nb, nb0]; omega
                  rw [hb1Sz, hnbPow, hnPow])
              (Or.inr (by have hkEq : k = 2 * pairs + 1 := by omega
                          have h2 : 2 ^ (2 * (rem - 1)) = 4 ^ (rem - 1) := by rw [Nat.pow_mul]
                          have hnPow : n = 2 * 4 ^ (rem - 1) * 16 := by
                            rw [hn, hkEq, show 2 * pairs + 1 = 1 + 2 * (rem - 1) + 4 by omega,
                              Nat.pow_add, Nat.pow_add, h2]
                          dsimp only [nb, nb0]; omega))
              (Or.inr (by have hkEq : k = 2 * pairs + 1 := by omega
                          have h2 : 2 ^ (2 * (rem - 1)) = 4 ^ (rem - 1) := by rw [Nat.pow_mul]
                          have hnPow : n = 2 * 4 ^ (rem - 1) * 16 := by
                            rw [hn, hkEq, show 2 * pairs + 1 = 1 + 2 * (rem - 1) + 4 by omega,
                              Nat.pow_add, Nat.pow_add, h2]
                          dsimp only [step2, nb, nb0]; omega))
              (by rw [hpowsSz]; exact Nat.le_refl _)
              (by have hkEq : k = 2 * pairs + 1 := by omega
                  have h2 : 2 ^ (2 * (rem - 1)) = 4 ^ (rem - 1) := by rw [Nat.pow_mul]
                  have hnPow : n = 2 * 4 ^ (rem - 1) * 16 := by
                    rw [hn, hkEq, show 2 * pairs + 1 = 1 + 2 * (rem - 1) + 4 by omega,
                      Nat.pow_add, Nat.pow_add, h2]
                  dsimp only [step2, nb, nb0]; omega)
            ditInvQ_oddTop q q2 b2' pows k n hn (by omega)
              (by rw [ditInvR4Stages_size, hb1Sz]) hpowsSz
          else
            ditInvQ_oddTop q q2 b1 pows k n hn (by omega) hb1Sz hpowsSz) =
          ditInvQ_oddTop q q2 b2 pows k n hn (by omega) hb2Sz hpowsSz := by
        by_cases hp2 : 2 ≤ pairs
        · simp only [dite_eq_left hp2, b2]
        · simp only [dite_eq_right hp2, b2]
      rw [hsplit]
      unfold ditInvQ_oddTop
      dsimp only
      have hhalfPos : 1 ≤ half := by rw [hhalfPow]; exact Nat.two_pow_pos (k - 1)
      let u0 := b2[0]'(by rw [hb2Sz]; omega)
      let v0 := b2[half]'(by rw [hb2Sz]; omega)
      let b3 := (b2.set 0 (add2Q q2 u0 v0) (by rw [hb2Sz]; omega)).set half (sub2Q q2 u0 v0)
        (by rw [Array.size_set, hb2Sz]; omega)
      have hb3Sz : b3.size = n := by dsimp only [b3]; rw [Array.size_set, Array.size_set, hb2Sz]
      have hu0 : u0.toNat < 2 * q.toNat := by
        have := (hb2Spec 0 0 (by decide) hhalfPos).1
        simp only [Nat.zero_mul, Nat.zero_add] at this; rwa [limbAt_of_lt (by rw [hb2Sz]; omega)] at this
      have hv0 : v0.toNat < 2 * q.toNat := by
        have := (hb2Spec 1 0 (by decide) hhalfPos).1
        simp only [Nat.one_mul, Nat.add_zero] at this; rwa [limbAt_of_lt (by rw [hb2Sz]; omega)] at this
      have ⟨hs0Lt, hs0Mod⟩ := add2Q_spec q q2 u0 v0 hq2 hq4 hu0 hv0
      have ⟨hd0Lt, hd0Mod⟩ := sub2Q_spec q q2 u0 v0 hqPos hq2 hq4 hu0 hv0
      have hb3Ne : ∀ t, t ≠ 0 → t ≠ half → limbAt b3 t = limbAt b2 t := by
        intro t h0 hh; dsimp only [b3]
        rw [limbAt_set_ne (by rw [Array.size_set, hb2Sz]; omega) hh.symm,
          limbAt_set_ne (by rw [hb2Sz]; omega) h0.symm]
      have ⟨hr2Mid, hr2Out⟩ := ditInvTopR2Loop_spec q q2 rootInv b3 pows n 1 (half + 1) 1 (half - 1)
        (by rw [hb3Sz]; omega) (by rw [hb3Sz]; omega) (by omega) (by decide) (by omega)
        (by rw [hpowsSz]; exact Nat.le_refl _) hqPos hq2 hq4 hpowsInv
        (fun r hr => by
          rw [hb3Ne (1 + r) (by omega) (by omega)]
          have := (hb2Spec 0 (1 + r) (by decide) (by omega)).1
          simpa only [Nat.zero_mul, Nat.zero_add] using this)
        (fun r hr => by
          rw [hb3Ne (half + 1 + r) (by omega) (by omega)]
          have := (hb2Spec 1 (1 + r) (by decide) (by omega)).1
          simpa only [Nat.one_mul, show half + (1 + r) = half + 1 + r by omega] using this)
      have hidxEq : 2 * n - 2 = 2 * (n - 1) := by omega
      have hloopEq : ∀ p1 p2 p3 p4,
          ditInvTopR2Loop q q2 b3 pows 1 (half + 1) (2 * n - 2) (half - 1) p1 p2 p3 p4 =
          ditInvTopR2Loop q q2 b3 pows 1 (half + 1) (2 * (n - 1)) (half - 1)
            (by rw [hb3Sz]; omega) (by rw [hb3Sz]; omega) (by omega) (by omega) := by
        intro p1 p2 p3 p4; simp only [hidxEq]
      rw [hloopEq]
      have hω2Eq : (rootInv.toNat ^ 2) % q.toNat = (rootInv.toNat * rootInv.toNat % q.toNat) % q.toNat := by
        rw [Nat.mod_mod, Nat.pow_two]
      have hditUnf : ∀ idx, ditSpec q.toNat k rootInv.toNat (fun i => (limbAt buf i).toNat) idx =
          ditSpec q.toNat ((k - 1) + 1) rootInv.toNat (fun i => (limbAt buf i).toNat) idx := by
        intro idx; congr 1; omega
      have hsubModL : ∀ A B, (A % q.toNat + q.toNat - B % q.toNat) % q.toNat =
          (A + q.toNat - B % q.toNat) % q.toNat := by
        intro A B
        have hB : B % q.toNat < q.toNat := Nat.mod_lt B hqPos
        rw [Nat.add_sub_assoc (Nat.le_of_lt hB) (A % q.toNat),
          Nat.add_sub_assoc (Nat.le_of_lt hB) A, Nat.add_mod (A % q.toNat), Nat.mod_mod, ← Nat.add_mod]
      intro idx hidx
      rw [hditUnf idx]; unfold ditSpec; dsimp only; rw [← hhalfPow]
      by_cases hlt : idx < half
      · rw [ite_eq_left hlt]
        cases idx with
        | zero =>
          rw [hr2Out 0 (Or.inl (by omega)) (Or.inl (by omega))]
          dsimp only [b3]
          rw [limbAt_set_ne (by rw [Array.size_set, hb2Sz]; omega) (by omega),
            limbAt_set_eq (by rw [hb2Sz]; omega)]
          refine ⟨hs0Lt, ?_⟩
          have hl0 := (hb2Spec 0 0 (by decide) hhalfPos).2
          have hr0 := (hb2Spec 1 0 (by decide) hhalfPos).2
          simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_zero] at hl0 hr0
          rw [limbAt_of_lt (a := b2) (by rw [hb2Sz]; omega)] at hl0 hr0
          rw [hs0Mod, Nat.add_mod u0.toNat v0.toNat, hl0, hr0, Nat.pow_zero, Nat.mod_eq_of_lt h1lt,
            Nat.one_mul, ditSpec_omega_congr hω2Eq _ 0 (by rw [← hhalfPow]; exact hhalfPos),
            ditSpec_omega_congr hω2Eq _ 0 (by rw [← hhalfPow]; exact hhalfPos)]
          congr 2; apply ditSpec_congr _ 0 (by rw [← hhalfPow]; exact hhalfPos)
          intro r _; rw [Nat.add_comm]
        | succ idx' =>
          have h := hr2Mid idx' (by omega)
          have h1 : 1 + idx' = idx' + 1 := by omega
          rw [← h1]
          refine ⟨h.1, ?_⟩
          rw [h.2.1, hb3Ne (1 + idx') (by omega) (by omega), hb3Ne (half + 1 + idx') (by omega) (by omega)]
          have hl := (hb2Spec 0 (1 + idx') (by decide) (by omega)).2
          have hr := (hb2Spec 1 (1 + idx') (by decide) (by omega)).2
          simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, show half + (1 + idx') = half + 1 + idx' by omega] at hl hr
          have hl2 : (limbAt b2 (1 + idx')).toNat % q.toNat =
              ditSpec q.toNat (k - 1) (rootInv.toNat * rootInv.toNat % q.toNat) (fun i => (limbAt buf i).toNat) (1 + idx') := by
            rw [hl, ditSpec_omega_congr hω2Eq _ (1 + idx') (by rw [← hhalfPow]; omega)]
          have hr2 : (limbAt b2 (half + 1 + idx')).toNat % q.toNat =
              ditSpec q.toNat (k - 1) (rootInv.toNat * rootInv.toNat % q.toNat) (fun i => (limbAt buf (i + half)).toNat) (1 + idx') := by
            rw [hr, ditSpec_omega_congr hω2Eq _ (1 + idx') (by rw [← hhalfPow]; omega)]
            apply ditSpec_congr _ (1 + idx') (by rw [← hhalfPow]; omega)
            intro r _; rw [Nat.add_comm]
          rw [Nat.add_mod, hl2, Nat.mod_mod, Nat.mul_mod (rootInv.toNat ^ (1 + idx') % q.toNat), hr2,
            Nat.mod_mod (rootInv.toNat ^ (1 + idx'))]
          conv => rhs; rw [Nat.add_mod, Nat.mod_eq_of_lt (ditSpec_lt hqPos _ _),
            Nat.mul_mod (rootInv.toNat ^ (1 + idx') % q.toNat), Nat.mod_mod (rootInv.toNat ^ (1 + idx')),
            Nat.mod_eq_of_lt (ditSpec_lt hqPos _ _)]
      · rw [ite_eq_right hlt]
        by_cases h0 : idx = half
        · subst h0
          rw [hr2Out half (Or.inr (by omega)) (Or.inl (by omega))]
          dsimp only [b3]
          rw [limbAt_set_eq (by rw [Array.size_set, hb2Sz]; omega), Nat.sub_self]
          refine ⟨hd0Lt, ?_⟩
          have hl0 := (hb2Spec 0 0 (by decide) hhalfPos).2
          have hr0 := (hb2Spec 1 0 (by decide) hhalfPos).2
          simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_zero] at hl0 hr0
          rw [limbAt_of_lt (a := b2) (by rw [hb2Sz]; omega)] at hl0 hr0
          have hr0' : v0.toNat % q.toNat =
              ditSpec q.toNat (k - 1) (rootInv.toNat * rootInv.toNat % q.toNat) (fun i => (limbAt buf (i + half)).toNat) 0 := by
            rw [hr0, ditSpec_omega_congr hω2Eq _ 0 (by rw [← hhalfPow]; exact hhalfPos)]
            apply ditSpec_congr _ 0 (by rw [← hhalfPow]; exact hhalfPos)
            intro r _; rw [Nat.add_comm]
          rw [hd0Mod, ← hsubModL u0.toNat v0.toNat, hl0, hr0', Nat.pow_zero, Nat.mod_eq_of_lt h1lt,
            Nat.one_mul, ditSpec_omega_congr hω2Eq _ 0 (by rw [← hhalfPow]; exact hhalfPos),
            Nat.mod_eq_of_lt (ditSpec_lt hqPos _ _)]
        · let r := idx - half - 1
          have hrLt : r < half - 1 := by omega
          have h := hr2Mid r hrLt
          have hidxPos : half + 1 + r = idx := by omega
          rw [← hidxPos]
          refine ⟨h.2.2.1, ?_⟩
          have hsubEq : half + 1 + r - half = 1 + r := by omega
          rw [h.2.2.2, hsubEq, hb3Ne (1 + r) (by omega) (by omega), hb3Ne (half + 1 + r) (by omega) (by omega)]
          have hl := (hb2Spec 0 (1 + r) (by decide) (by omega)).2
          have hr := (hb2Spec 1 (1 + r) (by decide) (by omega)).2
          simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, show half + (1 + r) = half + 1 + r by omega] at hl hr
          have hl2 : (limbAt b2 (1 + r)).toNat % q.toNat =
              ditSpec q.toNat (k - 1) (rootInv.toNat * rootInv.toNat % q.toNat) (fun i => (limbAt buf i).toNat) (1 + r) := by
            rw [hl, ditSpec_omega_congr hω2Eq _ (1 + r) (by rw [← hhalfPow]; omega)]
          have hr2 : (limbAt b2 (half + 1 + r)).toNat % q.toNat =
              ditSpec q.toNat (k - 1) (rootInv.toNat * rootInv.toNat % q.toNat) (fun i => (limbAt buf (i + half)).toNat) (1 + r) := by
            rw [hr, ditSpec_omega_congr hω2Eq _ (1 + r) (by rw [← hhalfPow]; omega)]
            apply ditSpec_congr _ (1 + r) (by rw [← hhalfPow]; omega)
            intro j _; rw [Nat.add_comm]
          rw [← hsubModL, hl2, Nat.mod_mod, Nat.mul_mod (rootInv.toNat ^ (1 + r) % q.toNat), hr2,
            Nat.mod_mod (rootInv.toNat ^ (1 + r))]
    · rw [dite_eq_right hkOdd]
      dsimp only
      let pairs := k / 2
      let nb0 := n / 4
      have h4nb : 4 * nb0 = n := by
        have h2k : 2 ^ k = 2 ^ (k - 2) * 4 := by
          conv => lhs; rw [show k = (k - 2) + 2 by omega, Nat.pow_add]; rfl
        dsimp only [nb0]; omega
      let b1 := ditInvFirst2 q q2 iJ iJq buf 0 nb0 (by rw [hbufSz]; omega)
      have ⟨hb1Mid, _⟩ := ditInvFirst2_spec q q2 iJ iJq buf 0 nb0 (by rw [hbufSz]; omega)
        hq2gt hq2 hq4 hiJLt hiJq (fun t _ ht => hbuf t (by omega))
      have hb1Sz : b1.size = n := by dsimp only [b1]; rw [ditInvFirst2_size, hbufSz]
      by_cases hp2 : 2 ≤ pairs
      · rw [dite_eq_left hp2]
        let rem := pairs - 1
        let nb := nb0 / 4
        let step := 1 * 4 ^ (rem - 1)
        have hkEq : k = 2 * pairs := by omega
        have hnPow : n = 4 ^ (rem - 1) * 16 := by
          have h2 : 2 ^ (2 * (rem - 1)) = 4 ^ (rem - 1) := by rw [Nat.pow_mul]
          rw [hn, hkEq, show 2 * pairs = 2 * (rem - 1) + 4 by omega, Nat.pow_add, h2]
        have hnbPow : nb = 1 * 4 ^ (rem - 1) := by dsimp only [nb, nb0]; omega
        have h4st : 4 * step = 2 ^ (k - 2) := by
          have h2 : 2 ^ (2 * (rem - 1)) = 4 ^ (rem - 1) := by rw [Nat.pow_mul]
          dsimp only [step]; rw [Nat.one_mul, ← h2, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
          congr 1; omega
        have hstep2 : 2 * step = 2 * nb := by dsimp only [step]; omega
        have hsz1 : nb * (4 * 4) = b1.size := by rw [hb1Sz, hnbPow, Nat.one_mul, hnPow]
        have hpLo : 3 * (4 * (2 * step)) ≤ 2 * n := by omega
        have hiJpow : (rootInv.toNat ^ 1) ^ (2 ^ (2 + 2 * (rem - 1))) % q.toNat = iJ.toNat % q.toNat := by
          rw [Nat.pow_one, show 2 + 2 * (rem - 1) = k - 2 by omega]; exact hiJroot hk2
        have hb1In : ∀ b0 i0, b0 < 4 * nb → i0 < 4 →
            (limbAt b1 (b0 * 4 + i0)).toNat < 2 * q.toNat ∧
            (limbAt b1 (b0 * 4 + i0)).toNat % q.toNat =
              ditSpec q.toNat 2 (rootInv.toNat ^ (4 * step))
                (fun r => (limbAt buf (b0 * 4 + r)).toNat) i0 := by
          intro b0 i0 hb0 hi0
          have h := hb1Mid b0 i0 (by omega) hi0
          simp only [Nat.zero_add, Nat.mul_comm 4 b0] at h
          have hω : iJ.toNat % q.toNat = rootInv.toNat ^ (4 * step) % q.toNat := by
            rw [h4st]; exact (hiJroot hk2).symm
          refine ⟨h.1, ?_⟩
          rw [h.2, ditSpec_omega_congr hω _ i0 hi0]
        have hst := ditInvR4Stages_spec q q2 iJ iJq rootInv b1 pows
          (fun r => (limbAt buf r).toNat) n 1 1 2 rem nb 4 step
          (by omega) (by decide) (by decide) hsz1 hnbPow rfl
          (by rw [hpowsSz]; exact Nat.le_refl _) hpLo hq2gt hq2 hq4 hiJLt hiJq hiJpow hpowsInv hb1In
        have h2rem : 2 + 2 * rem = k := by omega
        intro idx hidx
        have h := hst 0 idx (by decide) (by rw [h2rem, ← hn]; exact hidx)
        simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_one, h2rem] at h
        rw [ditInvR4Stages_congr_step (bs2 := 2 * 1) (st2 := 2 * step)
          (hm2 := by decide) (hbs2 := by decide) (hst2 := Or.inr (by rw [Nat.mul_assoc]))
          (hpLo2 := hpLo) rfl hstep2.symm]
        exact h
      · rw [dite_eq_right hp2]
        have hk2Eq : k = 2 := by omega
        have hn4 : n = 4 := by rw [hn, hk2Eq]
        intro idx hidx
        have h := hb1Mid 0 idx (by omega) (by omega)
        simp only [Nat.mul_zero, Nat.zero_add] at h
        refine ⟨h.1, ?_⟩
        rw [h.2, hk2Eq]
        have hω : iJ.toNat % q.toNat = rootInv.toNat % q.toNat := by
          have := hiJroot hk2
          rw [hk2Eq] at this; simpa using this.symm
        exact ditSpec_omega_congr hω _ idx (by omega)

/-! ## Section 5b: Bitwise Equality of Raw `UInt32`-Indexed Runtime Kernels -/

private theorem u32p_0 : (0 : UInt32).toNat = 0 := rfl
private theorem u32p_1 : (1 : UInt32).toNat = 1 := rfl
private theorem u32p_2 : (2 : UInt32).toNat = 2 := rfl
private theorem u32p_3 : (3 : UInt32).toNat = 3 := rfl
private theorem u32p_4 : (4 : UInt32).toNat = 4 := rfl

private theorem u32p_add {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem u32p_sub {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h)]

private theorem u32p_ofNat {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem getElem_idx_eq {a : Array UInt64} {i j : Nat} {hi : i < a.size} {hj : j < a.size}
    (h : i = j) : a[i]'hi = a[j]'hj := by subst h; rfl

private theorem set2_idx_eq {a : Array UInt64}
    {i0 i1 j0 j1 : Nat} {v0 v1 w0 w1 : UInt64}
    {hi0 : i0 < a.size} {hi1 : i1 < (a.set i0 v0 hi0).size}
    {hj0 : j0 < a.size} {hj1 : j1 < (a.set j0 w0 hj0).size}
    (h0 : i0 = j0) (h1 : i1 = j1) (hv0 : v0 = w0) (hv1 : v1 = w1) :
    (a.set i0 v0 hi0).set i1 v1 hi1 = (a.set j0 w0 hj0).set j1 w1 hj1 := by
  subst h0; subst h1; subst hv0; subst hv1; rfl

private theorem set4_idx_eq {a : Array UInt64}
    {i0 i1 i2 i3 j0 j1 j2 j3 : Nat} {v0 v1 v2 v3 w0 w1 w2 w3 : UInt64}
    {hi0 : i0 < a.size} {hi1 : i1 < (a.set i0 v0 hi0).size}
    {hi2 : i2 < ((a.set i0 v0 hi0).set i1 v1 hi1).size}
    {hi3 : i3 < (((a.set i0 v0 hi0).set i1 v1 hi1).set i2 v2 hi2).size}
    {hj0 : j0 < a.size} {hj1 : j1 < (a.set j0 w0 hj0).size}
    {hj2 : j2 < ((a.set j0 w0 hj0).set j1 w1 hj1).size}
    {hj3 : j3 < (((a.set j0 w0 hj0).set j1 w1 hj1).set j2 w2 hj2).size}
    (h0 : i0 = j0) (h1 : i1 = j1) (h2 : i2 = j2) (h3 : i3 = j3)
    (hv0 : v0 = w0) (hv1 : v1 = w1) (hv2 : v2 = w2) (hv3 : v3 = w3) :
    (((a.set i0 v0 hi0).set i1 v1 hi1).set i2 v2 hi2).set i3 v3 hi3 =
    (((a.set j0 w0 hj0).set j1 w1 hj1).set j2 w2 hj2).set j3 w3 hj3 := by
  subst h0; subst h1; subst h2; subst h3; subst hv0; subst hv1; subst hv2; subst hv3; rfl

private theorem loadModPushU32_eq (q qInv125 : UInt64) (a : Array UInt64) :
    ∀ (rem : Nat) (dst : Array UInt64) (i : UInt32)
      (ha : i.toNat + rem ≤ a.size) (h32 : i.toNat + rem < 2 ^ 32),
      loadModPushU32 q qInv125 a dst i rem ha h32 =
        loadModPush q qInv125 a dst i.toNat rem ha
  | 0, _, _, _, _ => rfl
  | rem' + 1, dst, i, ha, h32 => by
    unfold loadModPushU32 loadModPush
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    rw [loadModPushU32_eq q qInv125 a rem']
    have hcongr : ∀ {k1 k2 : Nat} {hk1 : k1 + rem' ≤ a.size} {hk2 : k2 + rem' ≤ a.size},
        k1 = k2 → loadModPush q qInv125 a (dst.push (reduceLimbQ q qInv125 (a[i.toNat]'(by omega)))) k1 rem' hk1 =
          loadModPush q qInv125 a (dst.push (reduceLimbQ q qInv125 (a[i.toNat]'(by omega)))) k2 rem' hk2 := by
      intro _ _ _ _ h; subst h; rfl
    exact hcongr hi1

private theorem loadModQU32_eq (q qInv125 : UInt64) (a : Array UInt64) (n : Nat)
    (ha : a.size ≤ n) (h32 : n < 2 ^ 32) :
    loadModQU32 q qInv125 a n ha h32 = loadModQ q qInv125 a n ha := by
  unfold loadModQU32 loadModQ
  rw [loadModPushU32_eq]
  rfl

private theorem fillPowsHiPushU32_eq (q : UInt64) :
    ∀ (rem : Nat) (pows : Array UInt64) (pos : UInt32)
      (hlo : pos.toNat + 2 * rem ≤ pows.size) (h32 : pos.toNat + 2 * rem < 2 ^ 32),
      fillPowsHiPushU32 q pows pos rem hlo h32 =
        fillPowsHiPush q pows pos.toNat rem hlo
  | 0, _, _, _, _ => rfl
  | rem' + 1, pows, pos, hlo, h32 => by
    unfold fillPowsHiPushU32 fillPowsHiPush
    have hp1 : (pos + 1).toNat = pos.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hp2 : (pos + 2).toNat = pos.toNat + 2 := by rw [u32p_add (by rw [u32p_2]; omega), u32p_2]
    have hwq : pows[(pos + 1).toNat]'(by omega) = pows[pos.toNat + 1]'(by omega) := getElem_idx_eq hp1
    rw [fillPowsHiPushU32_eq q rem']
    have hcongr : ∀ {v1 v2 : UInt64} {k1 k2 : Nat}
        {hk1 : k1 + 2 * rem' ≤ ((pows.push (q - pows[pos.toNat]'(by omega))).push v1).size}
        {hk2 : k2 + 2 * rem' ≤ ((pows.push (q - pows[pos.toNat]'(by omega))).push v2).size},
        v1 = v2 → k1 = k2 →
        fillPowsHiPush q ((pows.push (q - pows[pos.toNat]'(by omega))).push v1) k1 rem' hk1 =
        fillPowsHiPush q ((pows.push (q - pows[pos.toNat]'(by omega))).push v2) k2 rem' hk2 := by
      intro _ _ _ _ _ _ hv hk; subst hv; subst hk; rfl
    exact hcongr (congrArg ((0 - 1) - ·) hwq) hp2

private theorem buildPowsU32_eq (q qNorm qRecip root : UInt64) (half : Nat) (h32 : 4 * half < 2 ^ 32) :
    buildPowsU32 q qNorm qRecip root half h32 = buildPows q qNorm qRecip root half := by
  unfold buildPowsU32 buildPows
  rw [fillPowsHiPushU32_eq]
  rfl

private theorem pointwiseMulQLoopU32_eq (q qInv : UInt64) (buf2 : Array UInt64) :
    ∀ (rem : Nat) (buf1 : Array UInt64) (i : UInt32)
      (h1 : i.toNat + rem ≤ buf1.size) (h2 : i.toNat + rem ≤ buf2.size) (h32 : i.toNat + rem < 2 ^ 32),
      pointwiseMulQLoopU32 q qInv buf1 buf2 i rem h1 h2 h32 =
        pointwiseMulQLoop q qInv buf1 buf2 i.toNat rem h1 h2
  | 0, _, _, _, _, _ => rfl
  | rem' + 1, buf1, i, h1, h2, h32 => by
    unfold pointwiseMulQLoopU32 pointwiseMulQLoop
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    rw [pointwiseMulQLoopU32_eq q qInv buf2 rem']
    have hcongr : ∀ {b : Array UInt64} {k1 k2 : Nat}
        {a1 : k1 + rem' ≤ b.size} {a2 : k1 + rem' ≤ buf2.size}
        {c1 : k2 + rem' ≤ b.size} {c2 : k2 + rem' ≤ buf2.size}, k1 = k2 →
        pointwiseMulQLoop q qInv b buf2 k1 rem' a1 a2 =
        pointwiseMulQLoop q qInv b buf2 k2 rem' c1 c2 := by
      intro _ _ _ _ _ _ _ h; subst h; rfl
    exact hcongr hi1

private theorem pointwiseSqrQLoopU32_eq (q qInv : UInt64) :
    ∀ (rem : Nat) (buf : Array UInt64) (i : UInt32)
      (h : i.toNat + rem ≤ buf.size) (h32 : i.toNat + rem < 2 ^ 32),
      pointwiseSqrQLoopU32 q qInv buf i rem h h32 =
        pointwiseSqrQLoop q qInv buf i.toNat rem h
  | 0, _, _, _, _ => rfl
  | rem' + 1, buf, i, h, h32 => by
    unfold pointwiseSqrQLoopU32 pointwiseSqrQLoop
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    rw [pointwiseSqrQLoopU32_eq q qInv rem']
    have hcongr : ∀ {b : Array UInt64} {k1 k2 : Nat}
        {a1 : k1 + rem' ≤ b.size} {c1 : k2 + rem' ≤ b.size}, k1 = k2 →
        pointwiseSqrQLoop q qInv b k1 rem' a1 =
        pointwiseSqrQLoop q qInv b k2 rem' c1 := by
      intro _ _ _ _ _ h; subst h; rfl
    exact hcongr hi1

private theorem pointwiseMulPushQU32_eq (q qInv : UInt64) (f1 f2 : Array UInt64) :
    ∀ (rem : Nat) (dst : Array UInt64) (i : UInt32)
      (h1 : i.toNat + rem ≤ f1.size) (h2 : i.toNat + rem ≤ f2.size) (h32 : i.toNat + rem < 2 ^ 32),
      pointwiseMulPushQU32 q qInv f1 f2 dst i rem h1 h2 h32 =
        pointwiseMulPushQ q qInv f1 f2 dst i.toNat rem h1 h2
  | 0, _, _, _, _, _ => rfl
  | rem' + 1, dst, i, h1, h2, h32 => by
    unfold pointwiseMulPushQU32 pointwiseMulPushQ
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    rw [pointwiseMulPushQU32_eq q qInv f1 f2 rem']
    have hcongr : ∀ {d : Array UInt64} {k1 k2 : Nat}
        {a1 : k1 + rem' ≤ f1.size} {a2 : k1 + rem' ≤ f2.size}
        {c1 : k2 + rem' ≤ f1.size} {c2 : k2 + rem' ≤ f2.size}, k1 = k2 →
        pointwiseMulPushQ q qInv f1 f2 d k1 rem' a1 a2 =
        pointwiseMulPushQ q qInv f1 f2 d k2 rem' c1 c2 := by
      intro _ _ _ _ _ _ _ h; subst h; rfl
    exact hcongr hi1

private theorem difFwdLast2U32_eq (q q2 J Jq : UInt64) :
    ∀ (rem : Nat) (buf : Array UInt64) (j : UInt32)
      (hb : j.toNat + 4 * rem ≤ buf.size) (h32 : j.toNat + 4 * rem < 2 ^ 32),
      difFwdLast2U32 q q2 J Jq buf j rem hb h32 =
        difFwdLast2 q q2 J Jq buf j.toNat rem hb
  | 0, _, _, _, _ => rfl
  | rem' + 1, buf, j, hb, h32 => by
    unfold difFwdLast2U32 difFwdLast2
    dsimp only
    have hj1 : (j + 1).toNat = j.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hj2 : (j + 2).toNat = j.toNat + 2 := by rw [u32p_add (by rw [u32p_2]; omega), u32p_2]
    have hj3 : (j + 3).toNat = j.toNat + 3 := by rw [u32p_add (by rw [u32p_3]; omega), u32p_3]
    have hj4 : (j + 4).toNat = j.toNat + 4 := by rw [u32p_add (by rw [u32p_4]; omega), u32p_4]
    have hx1 : buf[(j + 1).toNat]'(by omega) = buf[j.toNat + 1]'(by omega) := getElem_idx_eq hj1
    have hx2 : buf[(j + 2).toNat]'(by omega) = buf[j.toNat + 2]'(by omega) := getElem_idx_eq hj2
    have hx3 : buf[(j + 3).toNat]'(by omega) = buf[j.toNat + 3]'(by omega) := getElem_idx_eq hj3
    rw [difFwdLast2U32_eq q q2 J Jq rem']
    have hcongr : ∀ {b1 b2 : Array UInt64} {k1 k2 : Nat}
        {h1 : k1 + 4 * rem' ≤ b1.size} {h2 : k2 + 4 * rem' ≤ b2.size},
        b1 = b2 → k1 = k2 → difFwdLast2 q q2 J Jq b1 k1 rem' h1 = difFwdLast2 q q2 J Jq b2 k2 rem' h2 := by
      intro _ _ _ _ _ _ eb ek; subst eb; subst ek; rfl
    refine hcongr (set4_idx_eq rfl hj1 hj2 hj3 ?_ ?_ ?_ ?_) hj4 <;> simp only [hx1, hx2, hx3]

private theorem ditInvFirst2U32_eq (q q2 iJ iJq : UInt64) :
    ∀ (rem : Nat) (buf : Array UInt64) (j : UInt32)
      (hb : j.toNat + 4 * rem ≤ buf.size) (h32 : j.toNat + 4 * rem < 2 ^ 32),
      ditInvFirst2U32 q q2 iJ iJq buf j rem hb h32 =
        ditInvFirst2 q q2 iJ iJq buf j.toNat rem hb
  | 0, _, _, _, _ => rfl
  | rem' + 1, buf, j, hb, h32 => by
    unfold ditInvFirst2U32 ditInvFirst2
    dsimp only
    have hj1 : (j + 1).toNat = j.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hj2 : (j + 2).toNat = j.toNat + 2 := by rw [u32p_add (by rw [u32p_2]; omega), u32p_2]
    have hj3 : (j + 3).toNat = j.toNat + 3 := by rw [u32p_add (by rw [u32p_3]; omega), u32p_3]
    have hj4 : (j + 4).toNat = j.toNat + 4 := by rw [u32p_add (by rw [u32p_4]; omega), u32p_4]
    have hy1 : buf[(j + 1).toNat]'(by omega) = buf[j.toNat + 1]'(by omega) := getElem_idx_eq hj1
    have hy2 : buf[(j + 2).toNat]'(by omega) = buf[j.toNat + 2]'(by omega) := getElem_idx_eq hj2
    have hy3 : buf[(j + 3).toNat]'(by omega) = buf[j.toNat + 3]'(by omega) := getElem_idx_eq hj3
    rw [ditInvFirst2U32_eq q q2 iJ iJq rem']
    have hcongr : ∀ {b1 b2 : Array UInt64} {k1 k2 : Nat}
        {h1 : k1 + 4 * rem' ≤ b1.size} {h2 : k2 + 4 * rem' ≤ b2.size},
        b1 = b2 → k1 = k2 → ditInvFirst2 q q2 iJ iJq b1 k1 rem' h1 = ditInvFirst2 q q2 iJ iJq b2 k2 rem' h2 := by
      intro _ _ _ _ _ _ eb ek; subst eb; subst ek; rfl
    refine hcongr (set4_idx_eq rfl hj1 hj2 hj3 ?_ ?_ ?_ ?_) hj4 <;> simp only [hy1, hy2, hy3]

private theorem difFwdTopR2LoopU32_eq (q q2 : UInt64) (pows : Array UInt64) (half : Nat) :
    ∀ (rem : Nat) (buf : Array UInt64) (j0 j1 twIdx : UInt32)
      (hb0 : j0.toNat + rem ≤ buf.size) (hb1 : j1.toNat + rem ≤ buf.size)
      (hp : twIdx.toNat + 2 * rem ≤ pows.size)
      (h032 : j0.toNat + rem < 2 ^ 32) (h132 : j1.toNat + rem < 2 ^ 32)
      (hp32 : twIdx.toNat + 2 * rem < 2 ^ 32),
      difFwdTopR2LoopU32 q q2 buf pows j0 j1 twIdx rem hb0 hb1 hp h032 h132 hp32 =
        difFwdTopR2Loop q q2 buf pows half j0.toNat j1.toNat twIdx.toNat rem hb0 hb1 hp
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | rem' + 1, buf, j0, j1, twIdx, hb0, hb1, hp, h032, h132, hp32 => by
    unfold difFwdTopR2LoopU32 difFwdTopR2Loop
    dsimp only
    have ha0 : (j0 + 1).toNat = j0.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have ha1 : (j1 + 1).toNat = j1.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have ht1 : (twIdx + 1).toNat = twIdx.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have ht2 : (twIdx + 2).toNat = twIdx.toNat + 2 := by rw [u32p_add (by rw [u32p_2]; omega), u32p_2]
    have hwq : pows[(twIdx + 1).toNat]'(by omega) = pows[twIdx.toNat + 1]'(by omega) := getElem_idx_eq ht1
    rw [difFwdTopR2LoopU32_eq q q2 pows half rem']
    have hcongr : ∀ {b1 b2 : Array UInt64} {k0 k0' k1 k1' t t' : Nat} {x0 x1 x2 y0 y1 y2},
        b1 = b2 → k0 = k0' → k1 = k1' → t = t' →
        difFwdTopR2Loop q q2 b1 pows half k0 k1 t rem' x0 x1 x2 =
        difFwdTopR2Loop q q2 b2 pows half k0' k1' t' rem' y0 y1 y2 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ eb e0 e1 et; subst eb; subst e0; subst e1; subst et; rfl
    refine hcongr (set2_idx_eq rfl rfl rfl ?_) ha0 ha1 ht2
    simp only [hwq]

private theorem ditInvTopR2LoopU32_eq (q q2 : UInt64) (pows : Array UInt64) :
    ∀ (rem : Nat) (buf : Array UInt64) (j0 j1 invIdx : UInt32)
      (hb0 : j0.toNat + rem ≤ buf.size) (hb1 : j1.toNat + rem ≤ buf.size)
      (hinvLo : 2 * rem ≤ invIdx.toNat) (hinvHi : invIdx.toNat + 2 ≤ pows.size)
      (h032 : j0.toNat + rem < 2 ^ 32) (h132 : j1.toNat + rem < 2 ^ 32)
      (hinv32 : invIdx.toNat + 2 < 2 ^ 32),
      ditInvTopR2LoopU32 q q2 buf pows j0 j1 invIdx rem hb0 hb1 hinvLo hinvHi h032 h132 hinv32 =
        ditInvTopR2Loop q q2 buf pows j0.toNat j1.toNat invIdx.toNat rem hb0 hb1 hinvLo hinvHi
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | rem' + 1, buf, j0, j1, invIdx, hb0, hb1, hinvLo, hinvHi, h032, h132, hinv32 => by
    unfold ditInvTopR2LoopU32 ditInvTopR2Loop
    dsimp only
    have ha0 : (j0 + 1).toNat = j0.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have ha1 : (j1 + 1).toNat = j1.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hi1 : (invIdx + 1).toNat = invIdx.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hi2 : (invIdx - 2).toNat = invIdx.toNat - 2 := by rw [u32p_sub (by rw [u32p_2]; omega), u32p_2]
    have hwq : pows[(invIdx + 1).toNat]'(by omega) = pows[invIdx.toNat + 1]'(by omega) := getElem_idx_eq hi1
    rw [ditInvTopR2LoopU32_eq q q2 pows rem']
    have hcongr : ∀ {b1 b2 : Array UInt64} {k0 k0' k1 k1' t t' : Nat} {x0 x1 x2 x3 y0 y1 y2 y3},
        b1 = b2 → k0 = k0' → k1 = k1' → t = t' →
        ditInvTopR2Loop q q2 b1 pows k0 k1 t rem' x0 x1 x2 x3 =
        ditInvTopR2Loop q q2 b2 pows k0' k1' t' rem' y0 y1 y2 y3 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eb e0 e1 et; subst eb; subst e0; subst e1; subst et; rfl
    refine hcongr (set2_idx_eq rfl rfl ?_ ?_) ha0 ha1 hi2 <;> simp only [hwq]

private theorem difFwdR4InnerU32_eq (q q2 J Jq : UInt64) (pows : Array UInt64) (m step2 : UInt32)
    (hs2 : 2 ≤ step2.toNat) :
    ∀ (rem : Nat) (buf : Array UInt64) (j0 idx : UInt32)
      (hb : j0.toNat + 3 * m.toNat + rem ≤ buf.size)
      (hb32 : j0.toNat + 3 * m.toNat + rem < 2 ^ 32)
      (hp : 3 * (idx.toNat + rem * step2.toNat) ≤ pows.size)
      (hp32 : 3 * (idx.toNat + rem * step2.toNat) < 2 ^ 32),
      difFwdR4InnerU32 q q2 J Jq buf pows m j0 idx step2 rem hs2 hb hb32 hp hp32 =
        difFwdR4Inner q q2 J Jq buf pows m.toNat j0.toNat idx.toNat step2.toNat rem hs2 hb hp
  | 0, _, _, _, _, _, _, _ => rfl
  | rem' + 1, buf, j0, idx, hb, hb32, hp, hp32 => by
    unfold difFwdR4InnerU32 difFwdR4Inner
    dsimp only
    have hmul : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
    have hj1 : (j0 + m).toNat = j0.toNat + m.toNat := u32p_add (by omega)
    have hj2 : (j0 + m + m).toNat = j0.toNat + m.toNat + m.toNat := by rw [u32p_add (by omega), hj1]
    have hj3 : (j0 + m + m + m).toNat = j0.toNat + m.toNat + m.toNat + m.toNat := by rw [u32p_add (by omega), hj2]
    have hjN : (j0 + 1).toNat = j0.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hi1 : (idx + 1).toNat = idx.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hi2 : (idx + idx).toNat = idx.toNat + idx.toNat := u32p_add (by omega)
    have hi2s : (idx + idx + 1).toNat = idx.toNat + idx.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), hi2, u32p_1]
    have hi3 : (idx + idx + idx).toNat = idx.toNat + idx.toNat + idx.toNat := by rw [u32p_add (by omega), hi2]
    have hi3s : (idx + idx + idx + 1).toNat = idx.toNat + idx.toNat + idx.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), hi3, u32p_1]
    have hiN : (idx + step2).toNat = idx.toNat + step2.toNat := u32p_add (by omega)
    have hx1 : buf[(j0 + m).toNat]'(by omega) = buf[j0.toNat + m.toNat]'(by omega) := getElem_idx_eq hj1
    have hx2 : buf[(j0 + m + m).toNat]'(by omega) = buf[j0.toNat + m.toNat + m.toNat]'(by omega) := getElem_idx_eq hj2
    have hx3 : buf[(j0 + m + m + m).toNat]'(by omega) = buf[j0.toNat + m.toNat + m.toNat + m.toNat]'(by omega) := getElem_idx_eq hj3
    have hq1 : pows[(idx + 1).toNat]'(by omega) = pows[idx.toNat + 1]'(by omega) := getElem_idx_eq hi1
    have hw2 : pows[(idx + idx).toNat]'(by omega) = pows[idx.toNat + idx.toNat]'(by omega) := getElem_idx_eq hi2
    have hq2 : pows[(idx + idx + 1).toNat]'(by omega) = pows[idx.toNat + idx.toNat + 1]'(by omega) := getElem_idx_eq hi2s
    have hw3 : pows[(idx + idx + idx).toNat]'(by omega) = pows[idx.toNat + idx.toNat + idx.toNat]'(by omega) := getElem_idx_eq hi3
    have hq3 : pows[(idx + idx + idx + 1).toNat]'(by omega) = pows[idx.toNat + idx.toNat + idx.toNat + 1]'(by omega) := getElem_idx_eq hi3s
    rw [difFwdR4InnerU32_eq q q2 J Jq pows m step2 hs2 rem']
    have hcongr : ∀ {b1 b2 : Array UInt64} {k1 k2 d1 d2 : Nat} {x1 x2 y1 y2},
        b1 = b2 → k1 = k2 → d1 = d2 →
        difFwdR4Inner q q2 J Jq b1 pows m.toNat k1 d1 step2.toNat rem' hs2 x1 x2 =
        difFwdR4Inner q q2 J Jq b2 pows m.toNat k2 d2 step2.toNat rem' hs2 y1 y2 := by
      intro _ _ _ _ _ _ _ _ _ _ eb ek ed; subst eb; subst ek; subst ed; rfl
    refine hcongr (set4_idx_eq rfl hj1 hj2 hj3 ?_ ?_ ?_ ?_) hjN hiN <;>
      simp only [hx1, hx2, hx3, hq1, hw2, hq2, hw3, hq3]

private theorem difFwdR4BlocksU32_eq (q q2 J Jq : UInt64) (pows : Array UInt64) (m step2 : UInt32)
    (hm : 1 ≤ m.toNat) (hs2 : 2 ≤ step2.toNat) :
    ∀ (rem : Nat) (buf : Array UInt64) (off : UInt32)
      (hb : off.toNat + rem * (4 * m.toNat) ≤ buf.size)
      (hb32 : off.toNat + rem * (4 * m.toNat) < 2 ^ 32)
      (hp : 3 * (m.toNat * step2.toNat) ≤ pows.size)
      (hp32 : 3 * (m.toNat * step2.toNat) < 2 ^ 32),
      difFwdR4BlocksU32 q q2 J Jq buf pows m step2 off rem hm hs2 hb hb32 hp hp32 =
        difFwdR4Blocks q q2 J Jq buf pows m.toNat step2.toNat off.toNat rem hm hs2 hb hp
  | 0, _, _, _, _, _, _ => rfl
  | rem' + 1, buf, off, hb, hb32, hp, hp32 => by
    unfold difFwdR4BlocksU32 difFwdR4Blocks
    dsimp only
    have hmul : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..
    have hj1 : (off + m).toNat = off.toNat + m.toNat := u32p_add (by omega)
    have hj2 : (off + m + m).toNat = off.toNat + m.toNat + m.toNat := by rw [u32p_add (by omega), hj1]
    have hj3 : (off + m + m + m).toNat = off.toNat + m.toNat + m.toNat + m.toNat := by rw [u32p_add (by omega), hj2]
    have ho1 : (off + 1).toNat = off.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hm2 : (m + m).toNat = 2 * m.toNat := by rw [u32p_add (by omega)]; omega
    have hm4 : (m + m + (m + m)).toNat = 4 * m.toNat := by rw [u32p_add (by omega), hm2]; omega
    have ho4 : (off + (m + m + (m + m))).toNat = off.toNat + 4 * m.toNat := by rw [u32p_add (by omega), hm4]
    have hx1 : buf[(off + m).toNat]'(by omega) = buf[off.toNat + m.toNat]'(by omega) := getElem_idx_eq hj1
    have hx2 : buf[(off + m + m).toNat]'(by omega) = buf[off.toNat + m.toNat + m.toNat]'(by omega) := getElem_idx_eq hj2
    have hx3 : buf[(off + m + m + m).toNat]'(by omega) = buf[off.toNat + m.toNat + m.toNat + m.toNat]'(by omega) := getElem_idx_eq hj3
    rw [difFwdR4BlocksU32_eq q q2 J Jq pows m step2 hm hs2 rem']
    have hb5 : ∀ {b1 b2 : Array UInt64} {k1 k2 : Nat} {x1 x2 y1 y2},
        b1 = b2 → k1 = k2 →
        difFwdR4Inner q q2 J Jq b1 pows m.toNat k1 step2.toNat step2.toNat (m.toNat - 1) hs2 x1 x2 =
        difFwdR4Inner q q2 J Jq b2 pows m.toNat k2 step2.toNat step2.toNat (m.toNat - 1) hs2 y1 y2 := by
      intro _ _ _ _ _ _ _ _ eb ek; subst eb; subst ek; rfl
    have hcongr : ∀ {b1 b2 : Array UInt64} {k1 k2 : Nat} {x1 y1},
        b1 = b2 → k1 = k2 →
        difFwdR4Blocks q q2 J Jq b1 pows m.toNat step2.toNat k1 rem' hm hs2 x1 hp =
        difFwdR4Blocks q q2 J Jq b2 pows m.toNat step2.toNat k2 rem' hm hs2 y1 hp := by
      intro _ _ _ _ _ _ eb ek; subst eb; subst ek; rfl
    refine hcongr ((difFwdR4InnerU32_eq ..).trans (hb5 (set4_idx_eq rfl hj1 hj2 hj3 ?_ ?_ ?_ ?_) ho1)) ho4 <;>
      simp only [hx1, hx2, hx3]

private theorem difFwdR4StagesU32_eq (q q2 J Jq : UInt64) (pows : Array UInt64) :
    ∀ (pairs : Nat) (buf : Array UInt64) (numBlocks m step2 : Nat) (hs2 : 2 ≤ step2)
      (hsz : numBlocks * (4 * m) = buf.size) (hm : m = 4 ^ (pairs - 1))
      (hp : 3 * (m * step2) ≤ pows.size) (hsz32 : buf.size < 2 ^ 32) (hps32 : pows.size < 2 ^ 32),
      difFwdR4StagesU32 q q2 J Jq buf pows pairs numBlocks m step2 hs2 hsz hm hp hsz32 hps32 =
        difFwdR4Stages q q2 J Jq buf pows pairs numBlocks m step2 hs2 hsz hm hp
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | p1 + 1, buf, numBlocks, m, step2, hs2, hsz, hm, hp, hsz32, hps32 => by
    unfold difFwdR4StagesU32
    cases p1 with
    | zero =>
      rw [dite_eq_left rfl]; unfold difFwdR4Stages
      have hm1 : m = 1 := by simpa using hm
      have hnb32 : (UInt32.ofNat numBlocks).toNat = numBlocks := u32p_ofNat (by rw [hm1] at hsz; omega)
      rw [difFwdLast2U32_eq]
      have hcongr : ∀ {r1 r2 : Nat} {x y}, r1 = r2 →
          difFwdLast2 q q2 J Jq buf 0 r1 x = difFwdLast2 q q2 J Jq buf 0 r2 y := by
        intro _ _ _ _ er; subst er; rfl
      exact hcongr hnb32
    | succ p' =>
      rw [dite_eq_right (Nat.succ_ne_zero p')]; unfold difFwdR4Stages
      dsimp only
      have hmPos : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ (by decide)
      have hm32 : m < 2 ^ 32 := by have := Nat.le_mul_of_pos_right m (show 0 < step2 by omega); omega
      have hs32 : step2 < 2 ^ 32 := by have := Nat.le_mul_of_pos_left step2 hmPos; omega
      have hmo : (UInt32.ofNat m).toNat = m := u32p_ofNat hm32
      have hso : (UInt32.ofNat step2).toNat = step2 := u32p_ofNat hs32
      rw [difFwdR4StagesU32_eq q q2 J Jq pows (p' + 1)]
      have hblk : ∀ {m1 m2 s1 s2 o1 o2 : Nat} {a1 a2 a3 a4 b1 b2 b3 b4},
          m1 = m2 → s1 = s2 → o1 = o2 →
          difFwdR4Blocks q q2 J Jq buf pows m1 s1 o1 numBlocks a1 a2 a3 a4 =
          difFwdR4Blocks q q2 J Jq buf pows m2 s2 o2 numBlocks b1 b2 b3 b4 := by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ em es eo; subst em; subst es; subst eo; rfl
      have hstg : ∀ {b1 b2 : Array UInt64} {x1 x2 x3 x4 y1 y2 y3 y4},
          b1 = b2 →
          difFwdR4Stages q q2 J Jq b1 pows (p' + 1) (4 * numBlocks) (m / 4) (4 * step2) x1 x2 x3 x4 =
          difFwdR4Stages q q2 J Jq b2 pows (p' + 1) (4 * numBlocks) (m / 4) (4 * step2) y1 y2 y3 y4 := by
        intro _ _ _ _ _ _ _ _ _ _ eb; subst eb; rfl
      exact hstg ((difFwdR4BlocksU32_eq ..).trans (hblk hmo hso u32p_0))

private theorem difFwdQU32_eq (q q2 J Jq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n) (h32 : 2 * n < 2 ^ 32) :
    difFwdQU32 q q2 J Jq buf pows k n hn hbuf hpows h32 =
      difFwdQ q q2 J Jq buf pows k n hn hbuf hpows := by
  unfold difFwdQU32 difFwdQ
  by_cases hk0 : k = 0
  · rw [dite_eq_left hk0, dite_eq_left hk0]
  · rw [dite_eq_right hk0, dite_eq_right hk0]
    by_cases hk1 : k = 1
    · rw [dite_eq_left hk1, dite_eq_left hk1]
    · rw [dite_eq_right hk1, dite_eq_right hk1]
      by_cases hkOdd : k % 2 = 1
      · rw [dite_eq_left hkOdd, dite_eq_left hkOdd]
        dsimp only
        rw [difFwdR4StagesU32_eq]
        have htop : ∀ {k0 k0' k1 k1' t t' r r' : Nat} {x0 x1 x2 y0 y1 y2},
            k0 = k0' → k1 = k1' → t = t' → r = r' →
            difFwdTopR2Loop q q2 buf pows (n / 2) k0 k1 t r x0 x1 x2 =
            difFwdTopR2Loop q q2 buf pows (n / 2) k0' k1' t' r' y0 y1 y2 := by
          intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 et er; subst e0; subst e1; subst et; subst er; rfl
        have hstg : ∀ {b1 b2 : Array UInt64} {x1 x2 x3 x4 y1 y2 y3 y4}, b1 = b2 →
            difFwdR4Stages q q2 J Jq b1 pows ((k - 1) / 2) 2 (n / 2 / 4) 4 x1 x2 x3 x4 =
            difFwdR4Stages q q2 J Jq b2 pows ((k - 1) / 2) 2 (n / 2 / 4) 4 y1 y2 y3 y4 := by
          intro _ _ _ _ _ _ _ _ _ _ eb; subst eb; rfl
        exact hstg ((difFwdTopR2LoopU32_eq (half := n / 2) ..).trans
          (htop u32p_0 (u32p_ofNat (by omega)) u32p_0 (u32p_ofNat (by omega))))
      · rw [dite_eq_right hkOdd, dite_eq_right hkOdd]
        exact difFwdR4StagesU32_eq ..

private theorem ditInvR4InnerU32_eq (q q2 iJ iJq : UInt64) (pows : Array UInt64)
    (twoN m step2 : UInt32) (hpHi : twoN.toNat ≤ pows.size) (ht32 : twoN.toNat < 2 ^ 32) :
    ∀ (rem : Nat) (buf : Array UInt64) (j0 idx : UInt32)
      (hb : j0.toNat + 3 * m.toNat + rem ≤ buf.size)
      (hb32 : j0.toNat + 3 * m.toNat + rem < 2 ^ 32)
      (hpLo : 3 * (idx.toNat + rem * step2.toNat) ≤ twoN.toNat)
      (hidxPos : 2 ≤ idx.toNat),
      ditInvR4InnerU32 q q2 iJ iJq buf pows twoN m j0 idx step2 rem hb hb32 hpHi hpLo hidxPos ht32 =
        ditInvR4Inner q q2 iJ iJq buf pows twoN.toNat m.toNat j0.toNat idx.toNat step2.toNat rem hb hpHi hpLo hidxPos
  | 0, _, _, _, _, _, _, _ => rfl
  | rem' + 1, buf, j0, idx, hb, hb32, hpLo, hidxPos => by
    unfold ditInvR4InnerU32 ditInvR4Inner
    dsimp only
    have hmul : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
    have hj1 : (j0 + m).toNat = j0.toNat + m.toNat := u32p_add (by omega)
    have hj2 : (j0 + m + m).toNat = j0.toNat + m.toNat + m.toNat := by rw [u32p_add (by omega), hj1]
    have hj3 : (j0 + m + m + m).toNat = j0.toNat + m.toNat + m.toNat + m.toNat := by rw [u32p_add (by omega), hj2]
    have hjN : (j0 + 1).toNat = j0.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hi2 : (idx + idx).toNat = idx.toNat + idx.toNat := u32p_add (by omega)
    have hi3 : (idx + idx + idx).toNat = idx.toNat + idx.toNat + idx.toNat := by rw [u32p_add (by omega), hi2]
    have hp1 : (twoN - idx).toNat = twoN.toNat - idx.toNat := u32p_sub (by omega)
    have hp1s : (twoN - idx + 1).toNat = twoN.toNat - idx.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), hp1, u32p_1]
    have hp2 : (twoN - (idx + idx)).toNat = twoN.toNat - (idx.toNat + idx.toNat) := by rw [u32p_sub (by omega), hi2]
    have hp2s : (twoN - (idx + idx) + 1).toNat = twoN.toNat - (idx.toNat + idx.toNat) + 1 := by rw [u32p_add (by rw [u32p_1]; omega), hp2, u32p_1]
    have hp3 : (twoN - (idx + idx + idx)).toNat = twoN.toNat - (idx.toNat + idx.toNat + idx.toNat) := by rw [u32p_sub (by omega), hi3]
    have hp3s : (twoN - (idx + idx + idx) + 1).toNat = twoN.toNat - (idx.toNat + idx.toNat + idx.toNat) + 1 := by rw [u32p_add (by rw [u32p_1]; omega), hp3, u32p_1]
    have hiN : (idx + step2).toNat = idx.toNat + step2.toNat := u32p_add (by omega)
    have hy1 : buf[(j0 + m).toNat]'(by omega) = buf[j0.toNat + m.toNat]'(by omega) := getElem_idx_eq hj1
    have hy2 : buf[(j0 + m + m).toNat]'(by omega) = buf[j0.toNat + m.toNat + m.toNat]'(by omega) := getElem_idx_eq hj2
    have hy3 : buf[(j0 + m + m + m).toNat]'(by omega) = buf[j0.toNat + m.toNat + m.toNat + m.toNat]'(by omega) := getElem_idx_eq hj3
    have hw1 : pows[(twoN - idx).toNat]'(by omega) = pows[twoN.toNat - idx.toNat]'(by omega) := getElem_idx_eq hp1
    have hq1 : pows[(twoN - idx + 1).toNat]'(by omega) = pows[twoN.toNat - idx.toNat + 1]'(by omega) := getElem_idx_eq hp1s
    have hw2 : pows[(twoN - (idx + idx)).toNat]'(by omega) = pows[twoN.toNat - (idx.toNat + idx.toNat)]'(by omega) := getElem_idx_eq hp2
    have hq2 : pows[(twoN - (idx + idx) + 1).toNat]'(by omega) = pows[twoN.toNat - (idx.toNat + idx.toNat) + 1]'(by omega) := getElem_idx_eq hp2s
    have hw3 : pows[(twoN - (idx + idx + idx)).toNat]'(by omega) = pows[twoN.toNat - (idx.toNat + idx.toNat + idx.toNat)]'(by omega) := getElem_idx_eq hp3
    have hq3 : pows[(twoN - (idx + idx + idx) + 1).toNat]'(by omega) = pows[twoN.toNat - (idx.toNat + idx.toNat + idx.toNat) + 1]'(by omega) := getElem_idx_eq hp3s
    rw [ditInvR4InnerU32_eq q q2 iJ iJq pows twoN m step2 hpHi ht32 rem']
    have hcongr : ∀ {b1 b2 : Array UInt64} {k1 k2 d1 d2 : Nat} {x1 x2 x3 y1 y2 y3},
        b1 = b2 → k1 = k2 → d1 = d2 →
        ditInvR4Inner q q2 iJ iJq b1 pows twoN.toNat m.toNat k1 d1 step2.toNat rem' x1 hpHi x2 x3 =
        ditInvR4Inner q q2 iJ iJq b2 pows twoN.toNat m.toNat k2 d2 step2.toNat rem' y1 hpHi y2 y3 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ eb ek ed; subst eb; subst ek; subst ed; rfl
    refine hcongr (set4_idx_eq rfl hj1 hj2 hj3 ?_ ?_ ?_ ?_) hjN hiN <;>
      simp only [hy1, hy2, hy3, hw1, hq1, hw2, hq2, hw3, hq3]

private theorem ditInvR4BlocksU32_eq (q q2 iJ iJq : UInt64) (pows : Array UInt64)
    (twoN m step2 : UInt32) (hm : 1 ≤ m.toNat) (hs2 : 2 ≤ step2.toNat)
    (hpHi : twoN.toNat ≤ pows.size) (hpLo : 3 * (m.toNat * step2.toNat) ≤ twoN.toNat)
    (ht32 : twoN.toNat < 2 ^ 32) :
    ∀ (rem : Nat) (buf : Array UInt64) (off : UInt32)
      (hb : off.toNat + rem * (4 * m.toNat) ≤ buf.size)
      (hb32 : off.toNat + rem * (4 * m.toNat) < 2 ^ 32),
      ditInvR4BlocksU32 q q2 iJ iJq buf pows twoN m step2 off rem hm hs2 hb hb32 hpHi hpLo ht32 =
        ditInvR4Blocks q q2 iJ iJq buf pows twoN.toNat m.toNat step2.toNat off.toNat rem hm hs2 hb hpHi hpLo
  | 0, _, _, _, _ => rfl
  | rem' + 1, buf, off, hb, hb32 => by
    unfold ditInvR4BlocksU32 ditInvR4Blocks
    dsimp only
    have hmul : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..
    have hj1 : (off + m).toNat = off.toNat + m.toNat := u32p_add (by omega)
    have hj2 : (off + m + m).toNat = off.toNat + m.toNat + m.toNat := by rw [u32p_add (by omega), hj1]
    have hj3 : (off + m + m + m).toNat = off.toNat + m.toNat + m.toNat + m.toNat := by rw [u32p_add (by omega), hj2]
    have ho1 : (off + 1).toNat = off.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hm2 : (m + m).toNat = 2 * m.toNat := by rw [u32p_add (by omega)]; omega
    have hm4 : (m + m + (m + m)).toNat = 4 * m.toNat := by rw [u32p_add (by omega), hm2]; omega
    have ho4 : (off + (m + m + (m + m))).toNat = off.toNat + 4 * m.toNat := by rw [u32p_add (by omega), hm4]
    have hy1 : buf[(off + m).toNat]'(by omega) = buf[off.toNat + m.toNat]'(by omega) := getElem_idx_eq hj1
    have hy2 : buf[(off + m + m).toNat]'(by omega) = buf[off.toNat + m.toNat + m.toNat]'(by omega) := getElem_idx_eq hj2
    have hy3 : buf[(off + m + m + m).toNat]'(by omega) = buf[off.toNat + m.toNat + m.toNat + m.toNat]'(by omega) := getElem_idx_eq hj3
    rw [ditInvR4BlocksU32_eq q q2 iJ iJq pows twoN m step2 hm hs2 hpHi hpLo ht32 rem']
    have hb5 : ∀ {b1 b2 : Array UInt64} {k1 k2 : Nat} {x1 x2 x3 y1 y2 y3},
        b1 = b2 → k1 = k2 →
        ditInvR4Inner q q2 iJ iJq b1 pows twoN.toNat m.toNat k1 step2.toNat step2.toNat (m.toNat - 1) x1 hpHi x2 x3 =
        ditInvR4Inner q q2 iJ iJq b2 pows twoN.toNat m.toNat k2 step2.toNat step2.toNat (m.toNat - 1) y1 hpHi y2 y3 := by
      intro _ _ _ _ _ _ _ _ _ _ eb ek; subst eb; subst ek; rfl
    have hcongr : ∀ {b1 b2 : Array UInt64} {k1 k2 : Nat} {x1 y1},
        b1 = b2 → k1 = k2 →
        ditInvR4Blocks q q2 iJ iJq b1 pows twoN.toNat m.toNat step2.toNat k1 rem' hm hs2 x1 hpHi hpLo =
        ditInvR4Blocks q q2 iJ iJq b2 pows twoN.toNat m.toNat step2.toNat k2 rem' hm hs2 y1 hpHi hpLo := by
      intro _ _ _ _ _ _ eb ek; subst eb; subst ek; rfl
    refine hcongr ((ditInvR4InnerU32_eq ..).trans (hb5 (set4_idx_eq rfl hj1 hj2 hj3 ?_ ?_ ?_ ?_) ho1)) ho4 <;>
      simp only [hy1, hy2, hy3]

private theorem ditInvR4StagesU32_eq (q q2 iJ iJq : UInt64) (pows : Array UInt64)
    (twoN baseNb baseStep : Nat) (hbs : 2 ≤ baseStep) (hpHi : twoN ≤ pows.size) (ht32 : twoN < 2 ^ 32) :
    ∀ (rem : Nat) (buf : Array UInt64) (numBlocks m step2 : Nat)
      (hm : 1 ≤ m) (hsz : numBlocks * (4 * m) = buf.size)
      (hnbEq : rem = 0 ∨ numBlocks = baseNb * 4 ^ (rem - 1))
      (hstEq : rem = 0 ∨ step2 = baseStep * 4 ^ (rem - 1))
      (hpLo : 3 * (m * step2) ≤ twoN) (hsz32 : buf.size < 2 ^ 32),
      ditInvR4StagesU32 q q2 iJ iJq buf pows twoN baseNb baseStep rem numBlocks m step2
        hm hbs hsz hnbEq hstEq hpHi hpLo hsz32 ht32 =
      ditInvR4Stages q q2 iJ iJq buf pows twoN baseNb baseStep rem numBlocks m step2
        hm hbs hsz hnbEq hstEq hpHi hpLo
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | rem' + 1, buf, numBlocks, m, step2, hm, hsz, hnbEq, hstEq, hpLo, hsz32 => by
    unfold ditInvR4StagesU32 ditInvR4Stages
    dsimp only
    have hs2 : 2 ≤ step2 := by
      rcases hstEq with h0 | heq
      · cases h0
      · simp only [Nat.add_sub_cancel] at heq
        have := Nat.le_mul_of_pos_right baseStep (Nat.one_le_pow rem' 4 (by decide)); omega
    have hm32 : m < 2 ^ 32 := by have := Nat.le_mul_of_pos_right m (show 0 < step2 by omega); omega
    have hs32 : step2 < 2 ^ 32 := by have := Nat.le_mul_of_pos_left step2 hm; omega
    have hto : (UInt32.ofNat twoN).toNat = twoN := u32p_ofNat ht32
    have hmo : (UInt32.ofNat m).toNat = m := u32p_ofNat hm32
    have hso : (UInt32.ofNat step2).toNat = step2 := u32p_ofNat hs32
    have hblk : ∀ {t1 t2 m1 m2 s1 s2 o1 o2 : Nat} {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5},
        t1 = t2 → m1 = m2 → s1 = s2 → o1 = o2 →
        ditInvR4Blocks q q2 iJ iJq buf pows t1 m1 s1 o1 numBlocks a1 a2 a3 a4 a5 =
        ditInvR4Blocks q q2 iJ iJq buf pows t2 m2 s2 o2 numBlocks b1 b2 b3 b4 b5 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ et em es eo; subst et; subst em; subst es; subst eo; rfl
    have hbEq : ditInvR4BlocksU32 q q2 iJ iJq buf pows (UInt32.ofNat twoN) (UInt32.ofNat m) (UInt32.ofNat step2) 0 numBlocks
        (by rw [hmo]; exact hm) (by rw [hso]; exact hs2) (by rw [u32p_0, hmo]; omega) (by rw [u32p_0, hmo]; omega)
        (by rw [hto]; exact hpHi) (by rw [hto, hmo, hso]; exact hpLo) (by rw [hto]; exact ht32) =
      ditInvR4Blocks q q2 iJ iJq buf pows twoN m step2 0 numBlocks hm hs2 (by omega) hpHi hpLo := by
      rw [ditInvR4BlocksU32_eq]
      exact hblk hto hmo hso u32p_0
    cases rem' with
    | zero =>
      rw [dite_eq_left rfl]; exact hbEq
    | succ rem'' =>
      rw [dite_eq_right (Nat.succ_ne_zero rem'')]
      rw [ditInvR4StagesU32_eq q q2 iJ iJq pows twoN baseNb baseStep hbs hpHi ht32 (rem'' + 1)]
      have hstg : ∀ {b1 b2 : Array UInt64} {x1 x2 x3 x4 x5 y1 y2 y3 y4 y5}, b1 = b2 →
          ditInvR4Stages q q2 iJ iJq b1 pows twoN baseNb baseStep (rem'' + 1)
            (numBlocks / 4) (4 * m) (step2 / 4) x1 hbs x2 x3 x4 hpHi x5 =
          ditInvR4Stages q q2 iJ iJq b2 pows twoN baseNb baseStep (rem'' + 1)
            (numBlocks / 4) (4 * m) (step2 / 4) y1 hbs y2 y3 y4 hpHi y5 := by
        intro _ _ _ _ _ _ _ _ _ _ _ _ eb; subst eb; rfl
      exact hstg hbEq

private theorem ditInvQ_oddTopU32_eq (q q2 : UInt64) (b2 pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hb2 : b2.size = n) (hpows : pows.size = 2 * n)
    (h32 : 2 * n < 2 ^ 32) :
    ditInvQ_oddTopU32 q q2 b2 pows k n hn hk0 hb2 hpows h32 =
      ditInvQ_oddTop q q2 b2 pows k n hn hk0 hb2 hpows := by
  unfold ditInvQ_oddTopU32 ditInvQ_oddTop
  dsimp only
  rw [ditInvTopR2LoopU32_eq]
  have hcongr : ∀ {b : Array UInt64} {k0 k0' k1 k1' t t' r r' : Nat} {x0 x1 x2 x3 y0 y1 y2 y3},
      k0 = k0' → k1 = k1' → t = t' → r = r' →
      ditInvTopR2Loop q q2 b pows k0 k1 t r x0 x1 x2 x3 =
      ditInvTopR2Loop q q2 b pows k0' k1' t' r' y0 y1 y2 y3 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 et er; subst e0; subst e1; subst et; subst er; rfl
  exact hcongr u32p_1 (u32p_ofNat (by omega)) (u32p_ofNat (by omega)) (u32p_ofNat (by omega))

private theorem ditInvQU32_eq (q q2 iJ iJq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n) (h32 : 2 * n < 2 ^ 32) :
    ditInvQU32 q q2 iJ iJq buf pows k n hn hbuf hpows h32 =
      ditInvQ q q2 iJ iJq buf pows k n hn hbuf hpows := by
  unfold ditInvQU32 ditInvQ
  by_cases hk0 : k = 0
  · rw [dite_eq_left hk0, dite_eq_left hk0]
  · rw [dite_eq_right hk0, dite_eq_right hk0]
    by_cases hk1 : k = 1
    · rw [dite_eq_left hk1, dite_eq_left hk1]
    · rw [dite_eq_right hk1, dite_eq_right hk1]
      have h4n : 4 * (n / 4) = n := by
        have h2k : 2 ^ k = 2 ^ (k - 2) * 4 := by
          have hk : k = (k - 2) + 2 := by omega
          rw [hk, Nat.pow_add]; rfl
        omega
      have hnb0 : (UInt32.ofNat (n / 4)).toNat = n / 4 := u32p_ofNat (by omega)
      have hb1Eq : ditInvFirst2U32 q q2 iJ iJq buf 0 (UInt32.ofNat (n / 4)).toNat
          (by rw [u32p_0, hnb0]; omega) (by rw [u32p_0, hnb0]; omega) =
          ditInvFirst2 q q2 iJ iJq buf 0 (n / 4) (by omega) := by
        rw [ditInvFirst2U32_eq]
        have hc : ∀ {r1 r2 : Nat} {x y}, r1 = r2 →
            ditInvFirst2 q q2 iJ iJq buf 0 r1 x = ditInvFirst2 q q2 iJ iJq buf 0 r2 y := by
          intro _ _ _ _ er; subst er; rfl
        exact hc hnb0
      by_cases hkOdd : k % 2 = 1
      · rw [dite_eq_left hkOdd, dite_eq_left hkOdd]
        dsimp only
        by_cases hp2 : 2 ≤ (k - 1) / 2
        · rw [dite_eq_left hp2, dite_eq_left hp2]
          rw [ditInvQ_oddTopU32_eq]
          have htop : ∀ {b1 b2 : Array UInt64} {x1 y1}, b1 = b2 →
              ditInvQ_oddTop q q2 b1 pows k n hn hk0 x1 hpows =
              ditInvQ_oddTop q q2 b2 pows k n hn hk0 y1 hpows := by
            intro _ _ _ _ eb; subst eb; rfl
          have hstg : ∀ {b1 b2 : Array UInt64} {x1 x2 x3 x4 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7}, b1 = b2 →
              ditInvR4Stages q q2 iJ iJq b1 pows (2 * n) 2 4 ((k - 1) / 2 - 1) (n / 4 / 4) 4 (2 * (n / 4 / 4)) x1 x2 x3 x4 x5 x6 x7 =
              ditInvR4Stages q q2 iJ iJq b2 pows (2 * n) 2 4 ((k - 1) / 2 - 1) (n / 4 / 4) 4 (2 * (n / 4 / 4)) y1 y2 y3 y4 y5 y6 y7 := by
            intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eb; subst eb; rfl
          exact htop ((ditInvR4StagesU32_eq ..).trans (hstg hb1Eq))
        · rw [dite_eq_right hp2, dite_eq_right hp2]
          rw [ditInvQ_oddTopU32_eq]
          have htop : ∀ {b1 b2 : Array UInt64} {x1 y1}, b1 = b2 →
              ditInvQ_oddTop q q2 b1 pows k n hn hk0 x1 hpows =
              ditInvQ_oddTop q q2 b2 pows k n hn hk0 y1 hpows := by
            intro _ _ _ _ eb; subst eb; rfl
          exact htop hb1Eq
      · rw [dite_eq_right hkOdd, dite_eq_right hkOdd]
        dsimp only
        by_cases hp2 : 2 ≤ k / 2
        · rw [dite_eq_left hp2, dite_eq_left hp2]
          rw [ditInvR4StagesU32_eq]
          have hstg : ∀ {b1 b2 : Array UInt64} {x1 x2 x3 x4 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7}, b1 = b2 →
              ditInvR4Stages q q2 iJ iJq b1 pows (2 * n) 1 2 (k / 2 - 1) (n / 4 / 4) 4 (2 * (n / 4 / 4)) x1 x2 x3 x4 x5 x6 x7 =
              ditInvR4Stages q q2 iJ iJq b2 pows (2 * n) 1 2 (k / 2 - 1) (n / 4 / 4) 4 (2 * (n / 4 / 4)) y1 y2 y3 y4 y5 y6 y7 := by
            intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eb; subst eb; rfl
          exact hstg hb1Eq
        · rw [dite_eq_right hp2, dite_eq_right hp2]; exact hb1Eq

private theorem garnerScaleLoopQU32_eq (gs : GarnerScales) (b1 b2 b3 : Array UInt64) :
    ∀ (rem : Nat) (out : Array UInt64) (i : UInt32) (cy0 cy1 : UInt64)
      (h1 : i.toNat + rem ≤ b1.size) (h2 : i.toNat + rem ≤ b2.size) (h3 : i.toNat + rem ≤ b3.size)
      (h32 : i.toNat + rem < 2 ^ 32),
      garnerScaleLoopQU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 out i rem cy0 cy1 h1 h2 h3 h32 =
        garnerScaleLoopQ gs b1 b2 b3 out i.toNat rem cy0 cy1 h1 h2 h3
  | 0, _, _, _, _, _, _, _, _ => rfl
  | rem' + 1, out, i, cy0, cy1, h1, h2, h3, h32 => by
    unfold garnerScaleLoopQU32 garnerScaleLoopQ garnerDigitsQ garnerSum3Q
    dsimp only
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    rw [garnerScaleLoopQU32_eq gs b1 b2 b3 rem']
    have hcongr : ∀ {k1 k2 : Nat} {x1 x2 x3 y1 y2 y3} {o : Array UInt64} {c0 c1 : UInt64},
        k1 = k2 →
        garnerScaleLoopQ gs b1 b2 b3 o k1 rem' c0 c1 x1 x2 x3 =
        garnerScaleLoopQ gs b1 b2 b3 o k2 rem' c0 c1 y1 y2 y3 := by
      intro _ _ _ _ _ _ _ _ _ _ _ ek; subst ek; rfl
    exact hcongr hi1

private theorem garnerScaleLoopQU32_eq0 (gs : GarnerScales) (b1 b2 b3 out : Array UInt64)
    (rem : Nat) (cy0 cy1 : UInt64)
    (h1 : (0 : UInt32).toNat + rem ≤ b1.size) (h2 : (0 : UInt32).toNat + rem ≤ b2.size)
    (h3 : (0 : UInt32).toNat + rem ≤ b3.size) (h32 : (0 : UInt32).toNat + rem < 2 ^ 32) :
    garnerScaleLoopQU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 out 0 rem cy0 cy1 h1 h2 h3 h32 =
      garnerScaleLoopQ gs b1 b2 b3 out 0 rem cy0 cy1 h1 h2 h3 :=
  garnerScaleLoopQU32_eq gs b1 b2 b3 rem out 0 cy0 cy1 h1 h2 h3 h32

private theorem garnerScaleLoopQCarryU32_out_eq_loop (gs : GarnerScales) (b1Ref b2 b3 : Array UInt64) :
    ∀ (rem : Nat) (b1 out : Array UInt64) (i : UInt32) (cy0 cy1 : UInt64)
      (_h1 : i.toNat + rem ≤ b1.size) (h1r : i.toNat + rem ≤ b1Ref.size)
      (h2 : i.toNat + rem ≤ b2.size) (h3 : i.toNat + rem ≤ b3.size)
      (h32 : i.toNat + rem < 2 ^ 32),
      b1.size = i.toNat + rem → out.size = i.toNat →
      (∀ j, j < i.toNat → limbAt b1 j = limbAt out j) →
      (∀ j, i.toNat ≤ j → j < i.toNat + rem → limbAt b1 j = limbAt b1Ref j) →
      (garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 i rem cy0 cy1 h2 h3 h32).out =
        garnerScaleLoopQ gs b1Ref b2 b3 out i.toNat rem cy0 cy1 h1r h2 h3
  | 0, b1, out, i, _, _, _, _, _, _, _, hb1Sz, houtSz, hlt, _ => by
    unfold garnerScaleLoopQCarryU32 garnerScaleLoopQ
    dsimp only
    apply Array.ext
    · omega
    · intro j hj1 hj2
      have := hlt j (by omega)
      rwa [limbAt_of_lt hj1, limbAt_of_lt hj2] at this
  | rem' + 1, b1, out, i, cy0, cy1, h1, h1r, h2, h3, h32, hb1Sz, houtSz, hlt, hge => by
    unfold garnerScaleLoopQCarryU32 garnerScaleLoopQ garnerDigitsQ garnerSum3Q
    rw [dite_eq_left (by omega : i.toNat < b1.size)]
    dsimp only
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    have hb1i : b1[i.toNat]'(by omega) = b1Ref[i.toNat]'(by omega) := by
      have h := hge i.toNat (Nat.le_refl _) (by omega)
      rwa [limbAt_of_lt (by omega), limbAt_of_lt (by omega)] at h
    simp only [hb1i]
    let r1 := canonQ q1 (mulShoup q1 gs.s1 gs.s1q (b1Ref[i.toNat]'(by omega)))
    let r2 := canonQ q2 (mulShoup q2 gs.s2 gs.s2q (b2[i.toNat]'(by omega)))
    let r3 := canonQ q3 (mulShoup q3 gs.s3 gs.s3q (b3[i.toNat]'(by omega)))
    let d12 := r2 + q2 - r1
    let x2 := canonQ q2 (mulShoup q2 inv12 inv12q d12)
    let p1x2 := mulShoup q3 q1 q1q3 x2
    let t12 := add2Q q3_2 r1 p1x2
    let d123 := r3 + q3_2 - t12
    let x3 := canonQ q3 (mulShoup q3 inv123 inv123q d123)
    let p1x2Lo := mulWideLo q1 x2
    let p1x2Hi := mulWideHi q1 x2
    let s0 := addCarryLo p1x2Lo r1 0
    let s1w := addCarryLo p1x2Hi (addCarryOut p1x2Lo r1 0) 0
    let aLo := mulWideLo q1q2Lo x3
    let aHi := mulWideHi q1q2Lo x3
    let bLo := mulWideLo q1q2Hi x3
    let bHi := mulWideHi q1q2Hi x3
    let t1 := addCarryLo aHi bLo 0
    let t2 := bHi + addCarryOut aHi bLo 0
    let u0 := addCarryLo s0 aLo 0
    let uc0 := addCarryOut s0 aLo 0
    let u1 := addCarryLo s1w t1 uc0
    let u2 := addCarryLo t2 (addCarryOut s1w t1 uc0) 0
    let d0 := addCarryLo u0 cy0 0
    let c0 := addCarryOut u0 cy0 0
    let d1 := addCarryLo u1 cy1 c0
    let c1 := addCarryOut u1 cy1 c0
    let d2 := u2 + c1
    have hrec := garnerScaleLoopQCarryU32_out_eq_loop gs b1Ref b2 b3 rem'
      (b1.set i.toNat d0 (by omega)) (out.push d0) (i + 1) d1 d2
      (by rw [Array.size_set]; omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [Array.size_set]; omega) (by rw [Array.size_push]; omega)
      (fun j hj => by
        by_cases hji : j = i.toNat
        · subst hji; rw [limbAt_set_self, ← houtSz]; exact limbAt_push_eq.symm
        · rw [limbAt_set_ne (by omega) (by omega), limbAt_push_lt (by omega)]; exact hlt j (by omega))
      (fun j hj1 hj2 => by
        rw [limbAt_set_ne (by omega) (by omega)]; exact hge j (by omega) (by omega))
    have hcongr : ∀ {k1 k2 : Nat} {x1 x2 x3 y1 y2 y3}, k1 = k2 →
        garnerScaleLoopQ gs b1Ref b2 b3 (out.push d0) k1 rem' d1 d2 x1 x2 x3 =
        garnerScaleLoopQ gs b1Ref b2 b3 (out.push d0) k2 rem' d1 d2 y1 y2 y3 := by
      intro _ _ _ _ _ _ _ _ ek; subst ek; rfl
    exact hrec.trans (hcongr hi1)

private theorem garnerScaleLoopQCarryU32_out_eq0 (gs : GarnerScales) (b1 b2 b3 : Array UInt64)
    (n : Nat) (cy0 cy1 : UInt64) (hb1Sz : b1.size = n)
    (h1 : (0 : UInt32).toNat + n ≤ b1.size) (h2 : (0 : UInt32).toNat + n ≤ b2.size)
    (h3 : (0 : UInt32).toNat + n ≤ b3.size) (h32 : (0 : UInt32).toNat + n < 2 ^ 32) :
    (garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 n cy0 cy1 h2 h3 h32).out =
      garnerScaleLoopQ gs b1 b2 b3 (Array.emptyWithCapacity n) 0 n cy0 cy1 h1 h2 h3 :=
  garnerScaleLoopQCarryU32_out_eq_loop gs b1 b2 b3 n b1 (Array.emptyWithCapacity n) 0 cy0 cy1
    h1 h1 h2 h3 h32 (by rw [u32p_0, Nat.zero_add]; exact hb1Sz) rfl
    (fun j hj => by rw [u32p_0] at hj; omega) (fun _ _ _ => rfl)

/-! ## Section 6: Convolution, Fused Scaling + Garner CRT, & End-to-End Proofs -/

private theorem ditSpec_mul_const (p k ω c : Nat) (f : Nat → Nat) (hp : 0 < p) :
    ∀ idx, idx < 2 ^ k →
      (c * ditSpec p k ω f idx) % p = ditSpec p k ω (fun i => (c * f i) % p) idx := by
  induction k generalizing ω f with
  | zero =>
    intro idx _
    unfold ditSpec
    rw [Nat.mul_mod c (f idx % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod]
  | succ k' ih =>
    intro idx hidx
    have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ]; omega
    unfold ditSpec; dsimp only
    by_cases hlt : idx < 2 ^ k'
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      rw [Nat.mul_mod c (_ % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
      rw [ih (ω * ω % p) f idx hlt]
      rw [show c * ((ω ^ idx % p) * ditSpec p k' (ω * ω % p) (fun i => f (i + 2 ^ k')) idx) =
          (ω ^ idx % p) * (c * ditSpec p k' (ω * ω % p) (fun i => f (i + 2 ^ k')) idx) by ac_rfl]
      rw [Nat.mul_mod (ω ^ idx % p), ih (ω * ω % p) (fun i => f (i + 2 ^ k')) idx hlt,
        Nat.mod_mod (ω ^ idx)]
      conv => rhs; rw [Nat.add_mod, Nat.mod_eq_of_lt (ditSpec_lt hp _ _),
        Nat.mul_mod (ω ^ idx % p), Nat.mod_mod (ω ^ idx), Nat.mod_eq_of_lt (ditSpec_lt hp _ _)]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      have hsub : idx - 2 ^ k' < 2 ^ k' := by omega
      rw [Nat.mul_comm c, Nat.mul_mod _ c, Nat.mod_mod, ← Nat.mul_mod, ← mod_sub_mod_distrib p _ _ c hp]
      rw [Nat.mul_comm (ditSpec p k' (ω * ω % p) f (idx - 2 ^ k')) c,
        ih (ω * ω % p) f (idx - 2 ^ k') hsub]
      rw [show (ω ^ (idx - 2 ^ k') % p) * ditSpec p k' (ω * ω % p) (fun i => f (i + 2 ^ k')) (idx - 2 ^ k') * c =
          (ω ^ (idx - 2 ^ k') % p) * (c * ditSpec p k' (ω * ω % p) (fun i => f (i + 2 ^ k')) (idx - 2 ^ k')) by ac_rfl]
      rw [Nat.mul_mod (ω ^ (idx - 2 ^ k') % p), ih (ω * ω % p) (fun i => f (i + 2 ^ k')) (idx - 2 ^ k') hsub,
        Nat.mod_mod (ω ^ (idx - 2 ^ k'))]
      conv => rhs; rw [Nat.mul_mod (ω ^ (idx - 2 ^ k') % p) (ditSpec ..),
        Nat.mod_mod (ω ^ (idx - 2 ^ k')), Nat.mod_eq_of_lt (ditSpec_lt hp _ _)]
      simp only [Nat.mod_mod]

private theorem convolvePrimeQ_eq_nat (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 : UInt64)
    (a b : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (ha : a.size ≤ n) (hb : b.size ≤ n)
    (hpows : (buildPows q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2)).size = 2 * n) :
    convolvePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a b k n hn hk1 ha hb =
      ditInvQ q q2 iJ iJq
        (pointwiseMulQLoop q qInv
          (difFwdQ q q2 J Jq (loadModQ q qInv125 a n ha)
            (buildPows q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2)) k n hn (loadModQ_size ..) hpows)
          (difFwdQ q q2 J Jq (loadModQ q qInv125 b n hb)
            (buildPows q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2)) k n hn (loadModQ_size ..) hpows)
          0 n (by rw [difFwdQ_size]; omega) (by rw [difFwdQ_size]; omega))
        (buildPows q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2))
        k n hn (by rw [pointwiseMulQLoop_size, difFwdQ_size]) hpows := by
  unfold convolvePrimeQ
  dsimp only
  by_cases h32 : 2 * n < 2 ^ 32
  · rw [dite_eq_left h32]
    rw [ditInvQU32_eq]
    have hp := buildPowsU32_eq q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega)
    have hb1 := loadModQU32_eq q qInv125 a n ha (by omega)
    have hb2 := loadModQU32_eq q qInv125 b n hb (by omega)
    have hdit : ∀ {x y p1 p2 : Array UInt64} {hx : x.size = n} {hy : y.size = n}
        {hp1 : p1.size = 2 * n} {hp2 : p2.size = 2 * n},
        x = y → p1 = p2 → ditInvQ q q2 iJ iJq x p1 k n hn hx hp1 = ditInvQ q q2 iJ iJq y p2 k n hn hy hp2 := by
      intro _ _ _ _ _ _ _ _ ex ep; subst ex; subst ep; rfl
    have hpm : ∀ {f1 f1' f2 f2' : Array UInt64} {i1 i2 r1 r2 : Nat} {x1 x2 y1 y2},
        f1 = f1' → f2 = f2' → i1 = i2 → r1 = r2 →
        pointwiseMulQLoop q qInv f1 f2 i1 r1 x1 x2 = pointwiseMulQLoop q qInv f1' f2' i2 r2 y1 y2 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 ei er; subst e1; subst e2; subst ei; subst er; rfl
    have hfwd : ∀ {u1 u2 p1 p2 : Array UInt64} {hu1 : u1.size = n} {hu2 : u2.size = n}
        {hp1 : p1.size = 2 * n} {hp2 : p2.size = 2 * n},
        u1 = u2 → p1 = p2 → difFwdQ q q2 J Jq u1 p1 k n hn hu1 hp1 = difFwdQ q q2 J Jq u2 p2 k n hn hu2 hp2 := by
      intro _ _ _ _ _ _ _ _ eu ep; subst eu; subst ep; rfl
    exact hdit
      ((pointwiseMulQLoopU32_eq ..).trans
        (hpm ((difFwdQU32_eq ..).trans (hfwd hb1 hp)) ((difFwdQU32_eq ..).trans (hfwd hb2 hp)) u32p_0 (u32p_ofNat (by omega))))
      hp
  · rw [dite_eq_right h32]

private theorem squarePrimeQ_eq_nat (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 : UInt64)
    (a : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (ha : a.size ≤ n)
    (hpows : (buildPows q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2)).size = 2 * n) :
    squarePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a k n hn hk1 ha =
      ditInvQ q q2 iJ iJq
        (pointwiseSqrQLoop q qInv
          (difFwdQ q q2 J Jq (loadModQ q qInv125 a n ha)
            (buildPows q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2)) k n hn (loadModQ_size ..) hpows)
          0 n (by rw [difFwdQ_size]; omega))
        (buildPows q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2))
        k n hn (by rw [pointwiseSqrQLoop_size, difFwdQ_size]) hpows := by
  unfold squarePrimeQ
  dsimp only
  by_cases h32 : 2 * n < 2 ^ 32
  · rw [dite_eq_left h32]
    rw [ditInvQU32_eq]
    have hp := buildPowsU32_eq q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega)
    have hb1 := loadModQU32_eq q qInv125 a n ha (by omega)
    have hdit : ∀ {x y p1 p2 : Array UInt64} {hx : x.size = n} {hy : y.size = n}
        {hp1 : p1.size = 2 * n} {hp2 : p2.size = 2 * n},
        x = y → p1 = p2 → ditInvQ q q2 iJ iJq x p1 k n hn hx hp1 = ditInvQ q q2 iJ iJq y p2 k n hn hy hp2 := by
      intro _ _ _ _ _ _ _ _ ex ep; subst ex; subst ep; rfl
    have hps : ∀ {f1 f1' : Array UInt64} {i1 i2 r1 r2 : Nat} {x1 y1},
        f1 = f1' → i1 = i2 → r1 = r2 →
        pointwiseSqrQLoop q qInv f1 i1 r1 x1 = pointwiseSqrQLoop q qInv f1' i2 r2 y1 := by
      intro _ _ _ _ _ _ _ _ e1 ei er; subst e1; subst ei; subst er; rfl
    have hfwd : ∀ {u1 u2 p1 p2 : Array UInt64} {hu1 : u1.size = n} {hu2 : u2.size = n}
        {hp1 : p1.size = 2 * n} {hp2 : p2.size = 2 * n},
        u1 = u2 → p1 = p2 → difFwdQ q q2 J Jq u1 p1 k n hn hu1 hp1 = difFwdQ q q2 J Jq u2 p2 k n hn hu2 hp2 := by
      intro _ _ _ _ _ _ _ _ eu ep; subst eu; subst ep; rfl
    exact hdit
      ((pointwiseSqrQLoopU32_eq ..).trans
        (hps ((difFwdQU32_eq ..).trans (hfwd hb1 hp)) u32p_0 (u32p_ofNat (by omega))))
      hp
  · rw [dite_eq_right h32]

/-- Cyclic convolution of `a` and `b` at period `n`: `cycConv a b n i = linConv a b i + linConv a b (i + n)`. -/
def cycConv (a b : Array UInt64) (n i : Nat) : Nat :=
  linConv a b i + linConv a b (i + n)

private theorem pow157_lt_q1q2q3 : 2 ^ 157 < Q1 * Q2 * Q3 := by decide

private theorem cycConv_lt_bound (a b : Array UInt64) (n i : Nat)
    (ha : a.size ≤ n) (hn : n ≤ 2 ^ 28) : cycConv a b n i < 2 ^ 157 := by
  have hsumLe : ∀ (f : Nat → Nat) (m c : Nat), (∀ j, j < m → f j ≤ c) → sumRange f m ≤ m * c := by
    intro f m c hf
    induction m with
    | zero => exact Nat.zero_le _
    | succ m' ih =>
      unfold sumRange
      have h1 := ih (fun j hj => hf j (by omega))
      have h2 := hf m' (by omega)
      have : (m' + 1) * c = m' * c + c := Nat.succ_mul ..
      omega
  have hlin : ∀ m, linConv a b m < 2 ^ 156 := by
    intro m
    have hterm : ∀ j, (if j ≤ m then (limbAt a j).toNat * (limbAt b (m - j)).toNat else 0) ≤ (2 ^ 64 - 1) ^ 2 := by
      intro j
      split
      · have h1 := UInt64.toNat_lt (limbAt a j)
        have h2 := UInt64.toNat_lt (limbAt b (m - j))
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      · exact Nat.zero_le _
    have hle : linConv a b m ≤ a.size * (2 ^ 64 - 1) ^ 2 := by
      rw [linConv_eq_sumRange_a]
      exact hsumLe _ _ _ (fun j _ => hterm j)
    have hlt1 : a.size * (2 ^ 64 - 1) ^ 2 ≤ 2 ^ 28 * (2 ^ 64 - 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have hlt2 : 2 ^ 28 * (2 ^ 64 - 1) ^ 2 < 2 ^ 156 := by decide
    omega
  unfold cycConv
  have h1 := hlin i
  have h2 := hlin (i + n)
  have h157 : 2 ^ 156 + 2 ^ 156 = 2 ^ 157 := by rw [Nat.pow_succ, Nat.mul_two]
  omega

private theorem cycConv_evalMod (p : Nat) (a b : Array UInt64) (n x : Nat)
    (ha : a.size ≤ n) (hb : b.size ≤ n) (hxn : x ^ n % p = 1) :
    evalMod p (cycConv a b n) n x =
      (evalMod p (fun j => (limbAt a j).toNat) n x *
       evalMod p (fun l => (limbAt b l).toNat) n x) % p := by
  have hlin2 := linConv_evalMod p a b (2 * n) x (by omega)
  have htrim : ∀ (c : Array UInt64), c.size ≤ n →
      evalMod p (fun j => (limbAt c j).toNat) (2 * n) x = evalMod p (fun j => (limbAt c j).toNat) n x := by
    intro c hc
    unfold evalMod
    have hsp : 2 * n = n + n := by omega
    rw [hsp, sumRange_split]
    have ht : sumRange (fun j => (limbAt c (n + j)).toNat * x ^ (n + j)) n = 0 := by
      rw [sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero_fun _
      · intro j _
        rw [limbAt_of_le (by omega), UInt64.toNat_zero, Nat.zero_mul]
    rw [ht, Nat.add_zero]
  rw [htrim a ha, htrim b hb] at hlin2
  rw [← hlin2]
  unfold evalMod cycConv
  have hsp : 2 * n = n + n := by omega
  rw [hsp, sumRange_split]
  have hsumAdd : ∀ m, sumRange (fun i => (linConv a b i + linConv a b (i + n)) * x ^ i) m =
      sumRange (fun i => linConv a b i * x ^ i) m +
      sumRange (fun i => linConv a b (i + n) * x ^ i) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih =>
      unfold sumRange
      rw [ih, Nat.add_mul]
      omega
  rw [hsumAdd n, Nat.add_mod, Nat.add_mod (sumRange (fun i => linConv a b i * x ^ i) n)]
  congr 2
  have hmodEq : ∀ (f g : Nat → Nat) (m : Nat),
      (∀ i, i < m → f i % p = g i % p) → sumRange f m % p = sumRange g m % p := by
    intro f g m hfg
    induction m with
    | zero => rfl
    | succ m' ih =>
      simp only [sumRange]
      rw [Nat.add_mod, ih (fun i hi => hfg i (by omega)), hfg m' (by omega), ← Nat.add_mod]
  apply hmodEq
  intro i _
  rw [Nat.add_comm i n, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_mod (linConv a b (n + i) * x ^ n) (x ^ i),
    Nat.mul_mod (linConv a b (n + i)) (x ^ n), hxn,
    Nat.mul_one, Nat.mod_mod, ← Nat.mul_mod]

/-- **Cyclic single-prime convolution specification**: for ANY `a.size ≤ n`, `b.size ≤ n` (without
requiring `a.size + b.size ≤ n`!), `convolvePrimeQ` computes `n · cycConv a b n idx` in Montgomery
form mod `q`. -/
theorem convolvePrimeQ_cyclic_spec (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip r1ModQ inv2 w32 iw32 : UInt64)
    (hp : PrimeQParams q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip r1ModQ inv2 w32 iw32)
    (a b : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (ha : a.size ≤ n) (hb : b.size ≤ n) :
    let out := convolvePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a b k n hn hk1 ha hb
    ∀ idx, idx < n →
      (limbAt out idx).toNat < 2 * q.toNat ∧
      ((limbAt out idx).toNat * 2 ^ 64) % q.toNat = (n * cycConv a b n idx) % q.toNat := by
  have hp64 := pow2_64_eq
  have hp62 := pow2_62_eq
  have hp61 := pow2_61_eq
  have hqLo := hp.hqLo; have hqHi := hp.hqHi
  have hqPos : 0 < q.toNat := by omega
  have hq2gt : 2 ≤ q.toNat := by omega
  have hq4 : 4 * q.toNat < 2 ^ 64 := by omega
  dsimp only
  let root := sqrNShoup q qNorm qRecip w32 (32 - k)
  let rootInv := sqrNShoup q qNorm qRecip iw32 (32 - k)
  have ⟨hrootLt, hrootEq⟩ := sqrNShoup_spec q qNorm qRecip w32 (32 - k)
    hp.hqLo hp.hqHi hp.hqNorm hp.hr1 hp.hr2 (by have := hp.hwLt; omega)
  have ⟨hrootInvLt, hrootInvEq⟩ := sqrNShoup_spec q qNorm qRecip iw32 (32 - k)
    hp.hqLo hp.hqHi hp.hqNorm hp.hr1 hp.hr2 (by have := hp.hiwLt; omega)
  have hrootHalf : 0 < k → root.toNat ^ (2 ^ (k - 1)) % q.toNat = q.toNat - 1 := by
    intro _
    calc root.toNat ^ (2 ^ (k - 1)) % q.toNat
        = (w32.toNat ^ (2 ^ (32 - k)) % q.toNat) ^ (2 ^ (k - 1)) % q.toNat := by rw [hrootEq]
      _ = (w32.toNat ^ (2 ^ (32 - k))) ^ (2 ^ (k - 1)) % q.toNat := (Nat.pow_mod ..).symm
      _ = w32.toNat ^ (2 ^ (32 - k) * 2 ^ (k - 1)) % q.toNat := by rw [← Nat.pow_mul]
      _ = w32.toNat ^ (2 ^ (32 - k + (k - 1))) % q.toNat := by rw [← Nat.pow_add]
      _ = w32.toNat ^ (2 ^ 31) % q.toNat := by rw [show 32 - k + (k - 1) = 31 by omega]
      _ = q.toNat - 1 := hp.hwHalf
  have hpair : (root.toNat * rootInv.toNat) % q.toNat = 1 := by
    rw [Nat.mul_mod, hrootEq, hrootInvEq, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.mul_pow, Nat.pow_mod, hp.hwInv, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  have hJroot : 2 ≤ k → root.toNat ^ (2 ^ (k - 2)) % q.toNat = J.toNat % q.toNat := by
    intro hk2
    calc root.toNat ^ (2 ^ (k - 2)) % q.toNat
        = (w32.toNat ^ (2 ^ (32 - k)) % q.toNat) ^ (2 ^ (k - 2)) % q.toNat := by rw [hrootEq]
      _ = (w32.toNat ^ (2 ^ (32 - k))) ^ (2 ^ (k - 2)) % q.toNat := (Nat.pow_mod ..).symm
      _ = w32.toNat ^ (2 ^ (32 - k) * 2 ^ (k - 2)) % q.toNat := by rw [← Nat.pow_mul]
      _ = w32.toNat ^ (2 ^ (32 - k + (k - 2))) % q.toNat := by rw [← Nat.pow_add]
      _ = w32.toNat ^ (2 ^ 30) % q.toNat := by rw [show 32 - k + (k - 2) = 30 by omega]
      _ = J.toNat := hp.hJEq
      _ = J.toNat % q.toNat := (Nat.mod_eq_of_lt hp.hJLt).symm
  have hiJroot : 2 ≤ k → rootInv.toNat ^ (2 ^ (k - 2)) % q.toNat = iJ.toNat % q.toNat := by
    intro hk2
    calc rootInv.toNat ^ (2 ^ (k - 2)) % q.toNat
        = (iw32.toNat ^ (2 ^ (32 - k)) % q.toNat) ^ (2 ^ (k - 2)) % q.toNat := by rw [hrootInvEq]
      _ = (iw32.toNat ^ (2 ^ (32 - k))) ^ (2 ^ (k - 2)) % q.toNat := (Nat.pow_mod ..).symm
      _ = iw32.toNat ^ (2 ^ (32 - k) * 2 ^ (k - 2)) % q.toNat := by rw [← Nat.pow_mul]
      _ = iw32.toNat ^ (2 ^ (32 - k + (k - 2))) % q.toNat := by rw [← Nat.pow_add]
      _ = iw32.toNat ^ (2 ^ 30) % q.toNat := by rw [show 32 - k + (k - 2) = 30 by omega]
      _ = iJ.toNat := hp.hiJEq
      _ = iJ.toNat % q.toNat := (Nat.mod_eq_of_lt hp.hiJLt).symm
  let half := n / 2
  have hn2 : 2 * half = n := by
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
    dsimp only [half]; omega
  have hhalfPow : half = 2 ^ (k - 1) := by
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
    dsimp only [half]; omega
  let pows := buildPows q qNorm qRecip root half
  have hpowsSz : pows.size = 2 * n := by dsimp only [pows]; rw [buildPows_size]; omega
  rw [convolvePrimeQ_eq_nat q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a b k n hn hk1 ha hb hpowsSz]
  have hpowsSpec : ∀ r, r < n →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat := by
    intro r hr
    exact buildPows_spec q qNorm qRecip root half hp.hqLo hp.hqHi hp.hqOdd hp.hqNorm
      hp.hr1 hp.hr2 hrootLt (by rw [hhalfPow]; exact hrootHalf (by omega)) r (by omega)
  let buf1 := loadModQ q qInv125 a n ha
  let buf2 := loadModQ q qInv125 b n hb
  have hbuf1 := loadModQ_spec q qInv125 a n ha hp.hqLo hp.hqHi hp.hqInv125
  have hbuf2 := loadModQ_spec q qInv125 b n hb hp.hqLo hp.hqHi hp.hqInv125
  let f1 := difFwdQ q q2 J Jq buf1 pows k n hn (loadModQ_size ..) hpowsSz
  let f2 := difFwdQ q q2 J Jq buf2 pows k n hn (loadModQ_size ..) hpowsSz
  have hf1Sz : f1.size = n := difFwdQ_size ..
  have hf2Sz : f2.size = n := difFwdQ_size ..
  have hf1 := difFwdQ_spec q q2 J Jq root buf1 pows k n hn (loadModQ_size ..) hpowsSz hk1
    hq2gt hp.hq2 hq4 hp.hJLt hp.hJq hJroot hpowsSpec (fun t ht => (hbuf1 t ht).1)
  have hf2 := difFwdQ_spec q q2 J Jq root buf2 pows k n hn (loadModQ_size ..) hpowsSz hk1
    hq2gt hp.hq2 hq4 hp.hJLt hp.hJq hJroot hpowsSpec (fun t ht => (hbuf2 t ht).1)
  let prod := pointwiseMulQLoop q qInv f1 f2 0 n (by omega) (by omega)
  have hprodSz : prod.size = n := by dsimp only [prod]; rw [pointwiseMulQLoop_size, hf1Sz]
  have ⟨hprodMid, _⟩ := pointwiseMulQLoop_spec q qInv f1 f2 0 n (by omega) (by omega)
    hqPos hq4 hp.hqInv (fun j _ hj => (hf1 j (by omega)).1) (fun j _ hj => (hf2 j (by omega)).1)
  have hinv := ditInvQ_spec q q2 iJ iJq root rootInv prod pows k n hn hprodSz hpowsSz hk1
    hq2gt hp.hq2 hq4 hp.hiJLt hp.hiJq (by change root.toNat ^ half % q.toNat = q.toNat - 1; rw [hhalfPow]; exact hrootHalf (by omega)) hpair hiJroot hpowsSpec
    (fun t ht => (hprodMid t (Nat.zero_le t) (by omega)).1)
  have hrootN : root.toNat ^ n % q.toNat = 1 := by
    have hsp : n = 2 ^ (k - 1) + 2 ^ (k - 1) := by omega
    rw [hsp, Nat.pow_add, Nat.mul_mod, hrootHalf (by omega)]
    have hq1 : (q.toNat - 1) * (q.toNat - 1) = (q.toNat - 2) * q.toNat + 1 := by
      obtain ⟨q', hq'⟩ : ∃ q', q.toNat = q' + 2 := ⟨q.toNat - 2, by omega⟩
      rw [hq']
      simp only [show q' + 2 - 1 = q' + 1 by omega, show q' + 2 - 2 = q' by omega,
        Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [hq1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hprodEqDif : ∀ j, j < 2 ^ k →
      ((2 ^ 64 * (limbAt prod j).toNat) % q.toNat) % q.toNat =
      difSpec q.toNat k root.toNat (cycConv a b n) j % q.toNat := by
    intro j hj
    have hjN : j < n := by omega
    rw [Nat.mod_mod, Nat.mul_comm (2 ^ 64), (hprodMid j (Nat.zero_le j) (by omega)).2]
    rw [Nat.mul_mod (limbAt f1 j).toNat (limbAt f2 j).toNat, (hf1 j hjN).2, (hf2 j hjN).2]
    rw [difSpec_eq_evalMod q.toNat k root.toNat _ hq2gt hrootHalf j hj]
    rw [difSpec_eq_evalMod q.toNat k root.toNat _ hq2gt hrootHalf j hj]
    rw [difSpec_eq_evalMod q.toNat k root.toNat _ hq2gt hrootHalf j hj]
    rw [evalMod_congr (f := fun i => (limbAt buf1 i).toNat) (g := fun i => (limbAt a i).toNat)
      (fun i hi => (hbuf1 i (by omega)).2)]
    rw [evalMod_congr (f := fun i => (limbAt buf2 i).toNat) (g := fun i => (limbAt b i).toNat)
      (fun i hi => (hbuf2 i (by omega)).2)]
    rw [← hn]
    have hxn : (root.toNat ^ bitRev k j) ^ n % q.toNat = 1 := by
      rw [← Nat.pow_mul, Nat.mul_comm (bitRev k j) n, Nat.pow_mul, Nat.pow_mod, hrootN,
        Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
    have hconv := cycConv_evalMod q.toNat a b n (root.toNat ^ bitRev k j) ha hb hxn
    rw [hconv, Nat.mod_mod]
  intro idx hidx
  have ⟨hlt, hmod⟩ := hinv idx hidx
  refine ⟨hlt, ?_⟩
  have hmulMod : ((limbAt (ditInvQ q q2 iJ iJq prod pows k n hn hprodSz hpowsSz) idx).toNat * 2 ^ 64) % q.toNat =
      (2 ^ 64 * ditSpec q.toNat k rootInv.toNat (fun i => (limbAt prod i).toNat) idx) % q.toNat := by
    rw [Nat.mul_comm, Nat.mul_mod (2 ^ 64), hmod, Nat.mul_mod (2 ^ 64) (ditSpec ..),
      Nat.mod_eq_of_lt (ditSpec_lt hqPos _ _)]
  rw [hmulMod, ditSpec_mul_const q.toNat k rootInv.toNat (2 ^ 64) (fun i => (limbAt prod i).toNat) hqPos idx (by omega)]
  rw [ditSpec_difSpec_cancel q.toNat k root.toNat rootInv.toNat (cycConv a b n)
    (fun i => (2 ^ 64 * (limbAt prod i).toNat) % q.toNat) hq2gt hpair hprodEqDif idx (by omega), ← hn]

theorem convolvePrimeQ_spec (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip r1ModQ inv2 w32 iw32 : UInt64)
    (hp : PrimeQParams q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip r1ModQ inv2 w32 iw32)
    (a b : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (ha : a.size ≤ n) (hb : b.size ≤ n) (hsum : a.size + b.size ≤ n) :
    let out := convolvePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a b k n hn hk1 ha hb
    ∀ idx, idx < n →
      (limbAt out idx).toNat < 2 * q.toNat ∧
      ((limbAt out idx).toNat * 2 ^ 64) % q.toNat = (n * linConv a b idx) % q.toNat := by
  dsimp only
  intro idx hidx
  have ⟨hlt, hmod⟩ := convolvePrimeQ_cyclic_spec q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip r1ModQ inv2 w32 iw32
    hp a b k n hn hk1 hk32 ha hb idx hidx
  refine ⟨hlt, ?_⟩
  have h0 : linConv a b (idx + n) = 0 := linConv_zero_of_ge a b (idx + n) (by omega)
  rwa [cycConv, h0, Nat.add_zero] at hmod

theorem squarePrimeQ_spec (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip r1ModQ inv2 w32 iw32 : UInt64)
    (hp : PrimeQParams q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip r1ModQ inv2 w32 iw32)
    (a : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (ha : a.size ≤ n) (hsum : a.size + a.size ≤ n) :
    let out := squarePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a k n hn hk1 ha
    ∀ idx, idx < n →
      (limbAt out idx).toNat < 2 * q.toNat ∧
      ((limbAt out idx).toNat * 2 ^ 64) % q.toNat = (n * linConv a a idx) % q.toNat := by
  have hp64 := pow2_64_eq
  have hp62 := pow2_62_eq
  have hp61 := pow2_61_eq
  have hqLo := hp.hqLo; have hqHi := hp.hqHi
  have hqPos : 0 < q.toNat := by omega
  have hq2gt : 2 ≤ q.toNat := by omega
  have hq4 : 4 * q.toNat < 2 ^ 64 := by omega
  dsimp only
  let root := sqrNShoup q qNorm qRecip w32 (32 - k)
  let rootInv := sqrNShoup q qNorm qRecip iw32 (32 - k)
  have ⟨hrootLt, hrootEq⟩ := sqrNShoup_spec q qNorm qRecip w32 (32 - k)
    hp.hqLo hp.hqHi hp.hqNorm hp.hr1 hp.hr2 (by have := hp.hwLt; omega)
  have ⟨hrootInvLt, hrootInvEq⟩ := sqrNShoup_spec q qNorm qRecip iw32 (32 - k)
    hp.hqLo hp.hqHi hp.hqNorm hp.hr1 hp.hr2 (by have := hp.hiwLt; omega)
  have hrootHalf : 0 < k → root.toNat ^ (2 ^ (k - 1)) % q.toNat = q.toNat - 1 := by
    intro _
    calc root.toNat ^ (2 ^ (k - 1)) % q.toNat
        = (w32.toNat ^ (2 ^ (32 - k)) % q.toNat) ^ (2 ^ (k - 1)) % q.toNat := by rw [hrootEq]
      _ = (w32.toNat ^ (2 ^ (32 - k))) ^ (2 ^ (k - 1)) % q.toNat := (Nat.pow_mod ..).symm
      _ = w32.toNat ^ (2 ^ (32 - k) * 2 ^ (k - 1)) % q.toNat := by rw [← Nat.pow_mul]
      _ = w32.toNat ^ (2 ^ (32 - k + (k - 1))) % q.toNat := by rw [← Nat.pow_add]
      _ = w32.toNat ^ (2 ^ 31) % q.toNat := by rw [show 32 - k + (k - 1) = 31 by omega]
      _ = q.toNat - 1 := hp.hwHalf
  have hpair : (root.toNat * rootInv.toNat) % q.toNat = 1 := by
    rw [Nat.mul_mod, hrootEq, hrootInvEq, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.mul_pow, Nat.pow_mod, hp.hwInv, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  have hJroot : 2 ≤ k → root.toNat ^ (2 ^ (k - 2)) % q.toNat = J.toNat % q.toNat := by
    intro hk2
    calc root.toNat ^ (2 ^ (k - 2)) % q.toNat
        = (w32.toNat ^ (2 ^ (32 - k)) % q.toNat) ^ (2 ^ (k - 2)) % q.toNat := by rw [hrootEq]
      _ = (w32.toNat ^ (2 ^ (32 - k))) ^ (2 ^ (k - 2)) % q.toNat := (Nat.pow_mod ..).symm
      _ = w32.toNat ^ (2 ^ (32 - k) * 2 ^ (k - 2)) % q.toNat := by rw [← Nat.pow_mul]
      _ = w32.toNat ^ (2 ^ (32 - k + (k - 2))) % q.toNat := by rw [← Nat.pow_add]
      _ = w32.toNat ^ (2 ^ 30) % q.toNat := by rw [show 32 - k + (k - 2) = 30 by omega]
      _ = J.toNat := hp.hJEq
      _ = J.toNat % q.toNat := (Nat.mod_eq_of_lt hp.hJLt).symm
  have hiJroot : 2 ≤ k → rootInv.toNat ^ (2 ^ (k - 2)) % q.toNat = iJ.toNat % q.toNat := by
    intro hk2
    calc rootInv.toNat ^ (2 ^ (k - 2)) % q.toNat
        = (iw32.toNat ^ (2 ^ (32 - k)) % q.toNat) ^ (2 ^ (k - 2)) % q.toNat := by rw [hrootInvEq]
      _ = (iw32.toNat ^ (2 ^ (32 - k))) ^ (2 ^ (k - 2)) % q.toNat := (Nat.pow_mod ..).symm
      _ = iw32.toNat ^ (2 ^ (32 - k) * 2 ^ (k - 2)) % q.toNat := by rw [← Nat.pow_mul]
      _ = iw32.toNat ^ (2 ^ (32 - k + (k - 2))) % q.toNat := by rw [← Nat.pow_add]
      _ = iw32.toNat ^ (2 ^ 30) % q.toNat := by rw [show 32 - k + (k - 2) = 30 by omega]
      _ = iJ.toNat := hp.hiJEq
      _ = iJ.toNat % q.toNat := (Nat.mod_eq_of_lt hp.hiJLt).symm
  let half := n / 2
  have hn2 : 2 * half = n := by
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
    dsimp only [half]; omega
  have hhalfPow : half = 2 ^ (k - 1) := by
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
    dsimp only [half]; omega
  let pows := buildPows q qNorm qRecip root half
  have hpowsSz : pows.size = 2 * n := by dsimp only [pows]; rw [buildPows_size]; omega
  rw [squarePrimeQ_eq_nat q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a k n hn hk1 ha hpowsSz]
  have hpowsSpec : ∀ r, r < n →
      (limbAt pows (2 * r)).toNat < q.toNat ∧
      (limbAt pows (2 * r)).toNat = root.toNat ^ r % q.toNat ∧
      (limbAt pows (2 * r + 1)).toNat = ((root.toNat ^ r % q.toNat) * 2 ^ 64) / q.toNat := by
    intro r hr
    exact buildPows_spec q qNorm qRecip root half hp.hqLo hp.hqHi hp.hqOdd hp.hqNorm
      hp.hr1 hp.hr2 hrootLt (by rw [hhalfPow]; exact hrootHalf (by omega)) r (by omega)
  let buf := loadModQ q qInv125 a n ha
  have hbuf := loadModQ_spec q qInv125 a n ha hp.hqLo hp.hqHi hp.hqInv125
  let f := difFwdQ q q2 J Jq buf pows k n hn (loadModQ_size ..) hpowsSz
  have hfSz : f.size = n := difFwdQ_size ..
  have hf := difFwdQ_spec q q2 J Jq root buf pows k n hn (loadModQ_size ..) hpowsSz hk1
    hq2gt hp.hq2 hq4 hp.hJLt hp.hJq hJroot hpowsSpec (fun t ht => (hbuf t ht).1)
  let sq := pointwiseSqrQLoop q qInv f 0 n (by omega)
  have hsqSz : sq.size = n := by dsimp only [sq]; rw [pointwiseSqrQLoop_size, hfSz]
  have ⟨hsqMid, _⟩ := pointwiseSqrQLoop_spec q qInv f 0 n (by omega)
    hqPos hq4 hp.hqInv (fun j _ hj => (hf j (by omega)).1)
  have hinv := ditInvQ_spec q q2 iJ iJq root rootInv sq pows k n hn hsqSz hpowsSz hk1
    hq2gt hp.hq2 hq4 hp.hiJLt hp.hiJq (by change root.toNat ^ half % q.toNat = q.toNat - 1; rw [hhalfPow]; exact hrootHalf (by omega)) hpair hiJroot hpowsSpec
    (fun t ht => (hsqMid t (Nat.zero_le t) (by omega)).1)
  have hsqEqDif : ∀ j, j < 2 ^ k →
      ((2 ^ 64 * (limbAt sq j).toNat) % q.toNat) % q.toNat =
      difSpec q.toNat k root.toNat (linConv a a) j % q.toNat := by
    intro j hj
    have hjN : j < n := by omega
    rw [Nat.mod_mod, Nat.mul_comm (2 ^ 64), (hsqMid j (Nat.zero_le j) (by omega)).2]
    rw [Nat.mul_mod (limbAt f j).toNat (limbAt f j).toNat, (hf j hjN).2]
    rw [difSpec_eq_evalMod q.toNat k root.toNat _ hq2gt hrootHalf j hj]
    rw [difSpec_eq_evalMod q.toNat k root.toNat _ hq2gt hrootHalf j hj]
    rw [evalMod_congr (f := fun i => (limbAt buf i).toNat) (g := fun i => (limbAt a i).toNat)
      (fun i hi => (hbuf i (by omega)).2)]
    rw [← hn]
    have hconv := linConv_evalMod q.toNat a a n (root.toNat ^ bitRev k j) hsum
    rw [hconv, Nat.mod_mod]
  intro idx hidx
  have ⟨hlt, hmod⟩ := hinv idx hidx
  refine ⟨hlt, ?_⟩
  have hmulMod : ((limbAt (ditInvQ q q2 iJ iJq sq pows k n hn hsqSz hpowsSz) idx).toNat * 2 ^ 64) % q.toNat =
      (2 ^ 64 * ditSpec q.toNat k rootInv.toNat (fun i => (limbAt sq i).toNat) idx) % q.toNat := by
    rw [Nat.mul_comm, Nat.mul_mod (2 ^ 64), hmod, Nat.mul_mod (2 ^ 64) (ditSpec ..),
      Nat.mod_eq_of_lt (ditSpec_lt hqPos _ _)]
  rw [hmulMod, ditSpec_mul_const q.toNat k rootInv.toNat (2 ^ 64) (fun i => (limbAt sq i).toNat) hqPos idx (by omega)]
  rw [ditSpec_difSpec_cancel q.toNat k root.toNat rootInv.toNat (linConv a a)
    (fun i => (2 ^ 64 * (limbAt sq i).toNat) % q.toNat) hq2gt hpair hsqEqDif idx (by omega), ← hn]

private theorem scale_cancel_spec (q s sq v : UInt64) (k C : Nat)
    (hqPos : 0 < q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64) (hqOdd : q.toNat % 2 = 1)
    (hsLt : s.toNat < q.toNat) (hsq : sq.toNat = (s.toNat * 2 ^ 64) / q.toNat)
    (hsSpec : (2 ^ k * s.toNat) % q.toNat = 2 ^ 64 % q.toNat)
    (hvEq : (v.toNat * 2 ^ 64) % q.toNat = (2 ^ k * C) % q.toNat) :
    (canonQ q (mulShoup q s sq v)).toNat = C % q.toNat := by
  have ⟨hmLt, hmMod⟩ := mulShoup_spec q s sq v hqPos hq4 hsLt hsq
  have ⟨hcLt, hcEq⟩ := canonQ_spec q (mulShoup q s sq v) (by omega) hmLt
  let r := (canonQ q (mulShoup q s sq v)).toNat
  change r = C % q.toNat
  have hrEq : r = (v.toNat * s.toNat) % q.toNat := by dsimp only [r]; rw [hcEq, hmMod]
  have hmulEq : (2 ^ (k + 64) * r) % q.toNat = (2 ^ (k + 64) * (C % q.toNat)) % q.toNat := by
    calc (2 ^ (k + 64) * r) % q.toNat
        = (2 ^ (k + 64) * (v.toNat * s.toNat)) % q.toNat := by
            rw [hrEq, Nat.mul_mod (2 ^ (k + 64)), Nat.mod_mod, ← Nat.mul_mod]
      _ = ((2 ^ k * s.toNat) * (v.toNat * 2 ^ 64)) % q.toNat := by
            rw [Nat.pow_add]; congr 1; ac_rfl
      _ = ((2 ^ k * s.toNat % q.toNat) * (v.toNat * 2 ^ 64 % q.toNat)) % q.toNat := Nat.mul_mod ..
      _ = ((2 ^ 64 % q.toNat) * (2 ^ k * C % q.toNat)) % q.toNat := by rw [hsSpec, hvEq]
      _ = (2 ^ 64 * (2 ^ k * C)) % q.toNat := (Nat.mul_mod ..).symm
      _ = (2 ^ (k + 64) * C) % q.toNat := by rw [Nat.pow_add]; congr 1; ac_rfl
      _ = (2 ^ (k + 64) * (C % q.toNat)) % q.toNat := by
            rw [Nat.mul_mod (2 ^ (k + 64)) C, Nat.mul_mod (2 ^ (k + 64)) (C % q.toNat), Nat.mod_mod]
  have hcop : Nat.Coprime q.toNat (2 ^ (k + 64)) := by
    have h2 : Nat.Coprime q.toNat 2 := by
      unfold Nat.Coprime
      have hle : Nat.gcd q.toNat 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right q.toNat 2)
      have hpos : 0 < Nat.gcd q.toNat 2 := Nat.gcd_pos_of_pos_right q.toNat (by decide)
      have hne2 : Nat.gcd q.toNat 2 ≠ 2 := by
        intro h2eq
        have hd : 2 ∣ q.toNat := h2eq ▸ Nat.gcd_dvd_left q.toNat 2
        have hm := Nat.mod_eq_zero_of_dvd hd; omega
      omega
    exact h2.pow_right (k + 64)
  have hdvdEq : ∀ a b, a < q.toNat → b < q.toNat → b ≤ a →
      (2 ^ (k + 64) * a) % q.toNat = (2 ^ (k + 64) * b) % q.toNat → a = b := by
    intro a b ha hb hle hm
    have hmulLe : 2 ^ (k + 64) * b ≤ 2 ^ (k + 64) * a := Nat.mul_le_mul_left _ hle
    have hd : q.toNat ∣ 2 ^ (k + 64) * (a - b) := by
      rw [Nat.mul_sub]; exact dvd_sub_of_mod_eq hmulLe hm
    have hda : q.toNat ∣ a - b := hcop.dvd_of_dvd_mul_left hd
    by_cases hz : a - b = 0
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hda; omega
  have hCLt : C % q.toNat < q.toNat := Nat.mod_lt C hqPos
  by_cases hle : C % q.toNat ≤ r
  · exact hdvdEq r (C % q.toNat) hcLt hCLt hle hmulEq
  · exact (hdvdEq (C % q.toNat) r hCLt hcLt (Nat.le_of_not_le hle) hmulEq.symm).symm

private theorem sub_add_cancel_ge {M a b : Nat} (hab : a ≤ b) (ha : a ≤ M) :
    M - a + b = (b - a) + M := by omega

private theorem add_two_mul_sub {a b M : Nat} (hb : b ≤ M) :
    a + 2 * M - b = (a + M - b) + 1 * M := by omega

private theorem sub_add_one_mul {a M : Nat} (h : M ≤ a) :
    a = (a - M) + 1 * M := by omega

private theorem sub_lt_of_lt_two_mul {a M : Nat} (h : a < 2 * M) : a - M < M := by omega

private theorem garnerDigitsQ_spec (r1 r2 r3 : UInt64) (C : Nat)
    (hC : C < Q1 * Q2 * Q3)
    (hr1 : r1.toNat = C % Q1) (hr2 : r2.toNat = C % Q2) (hr3 : r3.toNat = C % Q3) :
    let (x2, x3) := garnerDigitsQ r1 r2 r3
    x2.toNat < Q2 ∧ x3.toNat < Q3 ∧
    r1.toNat + Q1 * x2.toNat + Q1 * Q2 * x3.toNat = C := by
  have hq1Eq : q1.toNat = Q1 := rfl
  have hq2Eq : q2.toNat = Q2 := rfl
  have hq3Eq : q3.toNat = Q3 := rfl
  have hq3_2Eq : q3_2.toNat = 2 * Q3 := by decide
  have hr1Lt : r1.toNat < Q1 := by rw [hr1]; exact Nat.mod_lt C (by decide)
  have hr2Lt : r2.toNat < Q2 := by rw [hr2]; exact Nat.mod_lt C (by decide)
  have hr3Lt : r3.toNat < Q3 := by rw [hr3]; exact Nat.mod_lt C (by decide)
  have hQ1ltQ2 : Q1 < Q2 := by decide
  have hQ2ltQ3 : Q2 < Q3 := by decide
  have h2Q2Lt : 2 * Q2 < 2 ^ 64 := by decide
  have h3Q3Lt : 3 * Q3 < 2 ^ 64 := by decide
  unfold garnerDigitsQ
  dsimp only
  -- d12 = r2 + q2 - r1
  have hd12Nat : (r2 + q2 - r1).toNat = r2.toNat + Q2 - r1.toNat := by
    have haddLt : r2.toNat + Q2 < 2 ^ 64 := Nat.lt_trans (by omega : r2.toNat + Q2 < 2 * Q2) h2Q2Lt
    have hadd : (r2 + q2).toNat = r2.toNat + Q2 := by
      rw [UInt64.toNat_add, hq2Eq, Nat.mod_eq_of_lt haddLt]
    rw [UInt64.toNat_sub, hadd]
    have h1 : r1.toNat ≤ r2.toNat + Q2 := by omega
    have h2 : r2.toNat + Q2 - r1.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) haddLt
    rw [sub_add_cancel_ge h1 (Nat.le_of_lt (UInt64.toNat_lt r1)), Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  have ⟨hx2MLt, hx2MMod⟩ := mulShoup_spec q2 inv12 inv12q (r2 + q2 - r1)
    (by decide) (by decide) (by decide) (by decide)
  have ⟨hx2Lt, hx2Eq⟩ := canonQ_spec q2 _ (by decide) hx2MLt
  have hx2Val : (canonQ q2 (mulShoup q2 inv12 inv12q (r2 + q2 - r1))).toNat =
      (((C % Q2 + Q2 - (C % Q1) % Q2) % Q2) * inv12.toNat) % Q2 := by
    rw [hx2Eq, hx2MMod, hd12Nat, hq2Eq, hr1, hr2, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt C (by decide)) hQ1ltQ2)]
    rw [Nat.mul_mod _ inv12.toNat, Nat.mul_mod (_ % Q2) inv12.toNat, Nat.mod_mod]
  let x2 := canonQ q2 (mulShoup q2 inv12 inv12q (r2 + q2 - r1))
  have ⟨hp1Lt, hp1Mod⟩ := mulShoup_spec q3 q1 q1q3 x2 (by decide) (by decide) (by decide) (by decide)
  have ⟨ht12Lt, ht12Mod⟩ := add2Q_spec q3 q3_2 r1 (mulShoup q3 q1 q1q3 x2)
    hq3_2Eq (by decide) (by omega) hp1Lt
  let t12 := add2Q q3_2 r1 (mulShoup q3 q1 q1q3 x2)
  have ht12Val : t12.toNat % Q3 = (r1.toNat + Q1 * x2.toNat) % Q3 := by
    dsimp only [t12]
    rw [← hq3Eq, ht12Mod, Nat.add_mod, hp1Mod, hq3Eq, hq1Eq, Nat.mul_comm x2.toNat Q1, ← Nat.add_mod]
  have hd123Nat : (r3 + q3_2 - t12).toNat = r3.toNat + 2 * Q3 - t12.toNat := by
    have haddLt : r3.toNat + 2 * Q3 < 2 ^ 64 := Nat.lt_trans (by omega : r3.toNat + 2 * Q3 < 3 * Q3) h3Q3Lt
    have hadd : (r3 + q3_2).toNat = r3.toNat + 2 * Q3 := by
      rw [UInt64.toNat_add, hq3_2Eq, Nat.mod_eq_of_lt haddLt]
    rw [UInt64.toNat_sub, hadd]
    have h1 : t12.toNat ≤ r3.toNat + 2 * Q3 := by have : t12.toNat < 2 * Q3 := ht12Lt; omega
    have h2 : r3.toNat + 2 * Q3 - t12.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) haddLt
    rw [sub_add_cancel_ge h1 (Nat.le_of_lt (UInt64.toNat_lt t12)), Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  have hd123Mod : (r3 + q3_2 - t12).toNat % Q3 = (r3.toNat + Q3 - (r1.toNat + Q1 * x2.toNat) % Q3) % Q3 := by
    rw [hd123Nat, ← ht12Val]
    have h1 : t12.toNat < 2 * Q3 := ht12Lt
    by_cases hlt : t12.toNat < Q3
    · rw [Nat.mod_eq_of_lt hlt, add_two_mul_sub (Nat.le_of_lt hlt), Nat.add_mul_mod_self_right]
    · have hm : t12.toNat % Q3 = t12.toNat - Q3 := by
        conv => lhs; rw [sub_add_one_mul (Nat.le_of_not_lt hlt)]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (sub_lt_of_lt_two_mul h1)]
      rw [hm]
      have hge : Q3 ≤ t12.toNat := Nat.le_of_not_lt hlt
      exact congrArg (· % Q3) ((show ∀ a b M : Nat, M ≤ b → b < 2 * M → a + 2 * M - b = a + M - (b - M) by intro a b M _ _; omega)
        r3.toNat t12.toNat Q3 hge h1)
  have ⟨hx3MLt, hx3MMod⟩ := mulShoup_spec q3 inv123 inv123q (r3 + q3_2 - t12)
    (by decide) (by decide) (by decide) (by decide)
  have ⟨hx3Lt, hx3Eq⟩ := canonQ_spec q3 _ (by decide) hx3MLt
  have hx3Val : (canonQ q3 (mulShoup q3 inv123 inv123q (r3 + q3_2 - t12))).toNat =
      (((C % Q3 + Q3 - (C % Q1 + Q1 * x2.toNat) % Q3) % Q3) * inv123.toNat) % Q3 := by
    rw [hx3Eq, hx3MMod, hq3Eq, Nat.mul_mod _ inv123.toNat, hd123Mod, hr3, hr1, ← Nat.mul_mod]
    rw [Nat.mul_mod _ inv123.toNat, Nat.mul_mod (_ % Q3) inv123.toNat, Nat.mod_mod]
  refine ⟨hx2Lt, hx3Lt, ?_⟩
  rw [hr1, hx3Val, hx2Val]
  exact garner3Q_exact C hC

private theorem garnerSum3Q_spec (r1 x2 x3 : UInt64)
    (hr1 : r1.toNat < Q1) (hx2 : x2.toNat < Q2) (hx3 : x3.toNat < Q3) :
    let (u0, u1, u2) := garnerSum3Q r1 x2 x3
    u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat =
      r1.toNat + Q1 * x2.toNat + Q1 * Q2 * x3.toNat := by
  have hp128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (Nat.pow_add 2 64 64).symm
  have hq1Eq : q1.toNat = Q1 := rfl
  have hq1q2 : q1q2Lo.toNat + 2 ^ 64 * q1q2Hi.toNat = Q1 * Q2 := by decide
  unfold garnerSum3Q
  dsimp only
  have hp1x2 : (mulWideLo q1 x2).toNat + (mulWideHi q1 x2).toNat * 2 ^ 64 = Q1 * x2.toNat := by
    rw [← hq1Eq]; exact mulWide_spec q1 x2
  have ha : (mulWideLo q1q2Lo x3).toNat + (mulWideHi q1q2Lo x3).toNat * 2 ^ 64 = q1q2Lo.toNat * x3.toNat :=
    mulWide_spec q1q2Lo x3
  have hb : (mulWideLo q1q2Hi x3).toNat + (mulWideHi q1q2Hi x3).toNat * 2 ^ 64 = q1q2Hi.toNat * x3.toNat :=
    mulWide_spec q1q2Hi x3
  have hco0 : carryOf (0 : UInt64).toNat = 0 := by decide
  have hcoLe1 : ∀ x : UInt64, x.toNat ≤ 1 → carryOf x.toNat = x.toNat := by
    intro x hx; unfold carryOf
    by_cases hz : x.toNat = 0
    · rw [hz, ite_eq_left rfl]
    · rw [ite_eq_right hz]; omega
  have hs0 := addCarry_spec (mulWideLo q1 x2) r1 0; rw [hco0, Nat.add_zero] at hs0
  have hs1 := addCarry_spec (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0; rw [hco0, Nat.add_zero] at hs1
  have ht1 := addCarry_spec (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0; rw [hco0, Nat.add_zero] at ht1
  have hu0 := addCarry_spec (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0; rw [hco0, Nat.add_zero] at hu0
  have hc0Le := addCarryOut_le_one (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0
  have hu1 := addCarry_spec (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0)
    (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
    (addCarryOut (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0)
  rw [hcoLe1 _ hc0Le] at hu1
  have hu2 := addCarry_spec
    (mulWideHi q1q2Hi x3 + addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
    (addCarryOut (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0)
      (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
      (addCarryOut (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0))
    0
  rw [hco0, Nat.add_zero] at hu2
  -- No carry out from s1: r1 + Q1 * x2 < Q1 * Q2 < 2^128
  have h12Lt : r1.toNat + Q1 * x2.toNat < 2 ^ 128 := by
    have hmul : Q1 * (x2.toNat + 1) ≤ Q1 * Q2 := Nat.mul_le_mul_left Q1 hx2
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact Nat.lt_trans (by omega : r1.toNat + Q1 * x2.toNat < Q1 * Q2) q1q2_lt_pow128
  have hs1Cy0 : (addCarryOut (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat = 0 := by
    have hsum : (addCarryLo (mulWideLo q1 x2) r1 0).toNat +
        2 ^ 64 * (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat +
        2 ^ 128 * (addCarryOut (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat =
        r1.toNat + Q1 * x2.toNat := by
      calc (addCarryLo (mulWideLo q1 x2) r1 0).toNat +
              2 ^ 64 * (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat +
              2 ^ 128 * (addCarryOut (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat
          = (addCarryLo (mulWideLo q1 x2) r1 0).toNat +
              2 ^ 64 * ((addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat +
                (addCarryOut (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat * 2 ^ 64) := by
              rw [hp128]; rw [Nat.mul_add, Nat.add_assoc]; congr 2; ac_rfl
        _ = (addCarryLo (mulWideLo q1 x2) r1 0).toNat +
              2 ^ 64 * ((mulWideHi q1 x2).toNat + (addCarryOut (mulWideLo q1 x2) r1 0).toNat) := by rw [hs1]
        _ = ((addCarryLo (mulWideLo q1 x2) r1 0).toNat + (addCarryOut (mulWideLo q1 x2) r1 0).toNat * 2 ^ 64) +
              (mulWideHi q1 x2).toNat * 2 ^ 64 := by
              rw [Nat.mul_add, Nat.mul_comm (2 ^ 64) (mulWideHi q1 x2).toNat,
                Nat.mul_comm (2 ^ 64) (addCarryOut ..).toNat]; ac_rfl
        _ = ((mulWideLo q1 x2).toNat + r1.toNat) + (mulWideHi q1 x2).toNat * 2 ^ 64 := by rw [hs0]
        _ = r1.toNat + ((mulWideLo q1 x2).toNat + (mulWideHi q1 x2).toNat * 2 ^ 64) := by ac_rfl
        _ = r1.toNat + Q1 * x2.toNat := by rw [hp1x2]
    by_cases h0 : (addCarryOut (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat = 0
    · exact h0
    · exfalso
      have hge1 : 2 ^ 128 ≤ 2 ^ 128 * (addCarryOut (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
      have hge2 : 2 ^ 128 ≤ r1.toNat + Q1 * x2.toNat :=
        Nat.le_trans hge1 (by rw [← hsum]; exact Nat.le_add_left _ _)
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hge2 h12Lt)
  have hsEq : (addCarryLo (mulWideLo q1 x2) r1 0).toNat +
      2 ^ 64 * (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat =
      r1.toNat + Q1 * x2.toNat := by
    rw [hs1Cy0, Nat.zero_mul, Nat.add_zero] at hs1
    calc (addCarryLo (mulWideLo q1 x2) r1 0).toNat +
            2 ^ 64 * (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0).toNat
        = (addCarryLo (mulWideLo q1 x2) r1 0).toNat +
            2 ^ 64 * ((mulWideHi q1 x2).toNat + (addCarryOut (mulWideLo q1 x2) r1 0).toNat) := by rw [hs1]
      _ = ((addCarryLo (mulWideLo q1 x2) r1 0).toNat + (addCarryOut (mulWideLo q1 x2) r1 0).toNat * 2 ^ 64) +
            (mulWideHi q1 x2).toNat * 2 ^ 64 := by
            rw [Nat.mul_add, Nat.mul_comm (2 ^ 64) (mulWideHi q1 x2).toNat,
              Nat.mul_comm (2 ^ 64) (addCarryOut ..).toNat]; ac_rfl
      _ = ((mulWideLo q1 x2).toNat + r1.toNat) + (mulWideHi q1 x2).toNat * 2 ^ 64 := by rw [hs0]
      _ = r1.toNat + ((mulWideLo q1 x2).toNat + (mulWideHi q1 x2).toNat * 2 ^ 64) := by ac_rfl
      _ = r1.toNat + Q1 * x2.toNat := by rw [hp1x2]
  -- No overflow in t2 = bHi + carry(aHi + bLo)
  have h123Lt : r1.toNat + Q1 * x2.toNat + Q1 * Q2 * x3.toNat < 2 ^ 192 := by
    have h1 : r1.toNat + Q1 * x2.toNat < Q1 * Q2 := by
      have hmul : Q1 * (x2.toNat + 1) ≤ Q1 * Q2 := Nat.mul_le_mul_left Q1 hx2
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hlt1 : r1.toNat + Q1 * x2.toNat < Q1 * x2.toNat + Q1 := by
        rw [Nat.add_comm (Q1 * x2.toNat) Q1]; exact Nat.add_lt_add_right hr1 (Q1 * x2.toNat)
      exact Nat.lt_of_lt_of_le hlt1 hmul
    have h2 : Q1 * Q2 * (x3.toNat + 1) ≤ Q1 * Q2 * Q3 := Nat.mul_le_mul_left (Q1 * Q2) hx3
    rw [Nat.mul_add, Nat.mul_one] at h2
    have h3 : r1.toNat + Q1 * x2.toNat + Q1 * Q2 * x3.toNat < Q1 * Q2 * Q3 :=
      Nat.lt_of_lt_of_le (by rw [Nat.add_comm (Q1 * Q2 * x3.toNat)]; exact Nat.add_lt_add_right h1 _) h2
    exact Nat.lt_trans h3 q1q2q3_lt_pow192
  have hbHiBound : (mulWideHi q1q2Hi x3).toNat + (addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat < 2 ^ 64 := by
    have hbHiLt : (mulWideHi q1q2Hi x3).toNat < 2 ^ 62 := by
      have hq1q2HiLt : q1q2Hi.toNat < 2 ^ 60 := by decide
      have hx3Lt : x3.toNat < 2 ^ 62 := Nat.lt_trans hx3 (by decide)
      have hprod : q1q2Hi.toNat * x3.toNat < 2 ^ 60 * 2 ^ 62 := Nat.mul_lt_mul_of_lt_of_lt hq1q2HiLt hx3Lt
      have hlt2 : 2 ^ 60 * 2 ^ 62 < 2 ^ 62 * 2 ^ 64 := by
        rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) (by decide)
      have hle : (mulWideHi q1q2Hi x3).toNat * 2 ^ 64 ≤ q1q2Hi.toNat * x3.toNat := by
        rw [← hb]; exact Nat.le_add_left _ _
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hle (Nat.lt_trans hprod hlt2))
    have hcLe := addCarryOut_le_one (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0
    have hlt64 : 2 ^ 62 + 1 < 2 ^ 64 := by decide
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt hbHiLt) hcLe) hlt64
  have ht2Nat : (mulWideHi q1q2Hi x3 + addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat =
      (mulWideHi q1q2Hi x3).toNat + (addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hbHiBound]
  have htEq : (mulWideLo q1q2Lo x3).toNat +
      2 ^ 64 * (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat +
      2 ^ 128 * (mulWideHi q1q2Hi x3 + addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat =
      Q1 * Q2 * x3.toNat := by
    rw [ht2Nat, ← hq1q2, Nat.add_mul]
    calc (mulWideLo q1q2Lo x3).toNat +
            2 ^ 64 * (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat +
            2 ^ 128 * ((mulWideHi q1q2Hi x3).toNat + (addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat)
        = (mulWideLo q1q2Lo x3).toNat +
            2 ^ 64 * ((addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat +
              (addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat * 2 ^ 64) +
            2 ^ 128 * (mulWideHi q1q2Hi x3).toNat := by
            rw [Nat.mul_add (2 ^ 128), hp128, Nat.mul_add (2 ^ 64)]
            have : (2 ^ 64 * 2 ^ 64) * (addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat =
                2 ^ 64 * ((addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0).toNat * 2 ^ 64) := by ac_rfl
            rw [this]; ac_rfl
      _ = (mulWideLo q1q2Lo x3).toNat +
            2 ^ 64 * ((mulWideHi q1q2Lo x3).toNat + (mulWideLo q1q2Hi x3).toNat) +
            2 ^ 128 * (mulWideHi q1q2Hi x3).toNat := by rw [ht1]
      _ = ((mulWideLo q1q2Lo x3).toNat + (mulWideHi q1q2Lo x3).toNat * 2 ^ 64) +
            2 ^ 64 * ((mulWideLo q1q2Hi x3).toNat + (mulWideHi q1q2Hi x3).toNat * 2 ^ 64) := by
            rw [Nat.mul_add (2 ^ 64), Nat.mul_add (2 ^ 64), hp128]
            have h1 : 2 ^ 64 * (mulWideHi q1q2Lo x3).toNat = (mulWideHi q1q2Lo x3).toNat * 2 ^ 64 := Nat.mul_comm ..
            have h2 : (2 ^ 64 * 2 ^ 64) * (mulWideHi q1q2Hi x3).toNat =
                2 ^ 64 * ((mulWideHi q1q2Hi x3).toNat * 2 ^ 64) := by ac_rfl
            rw [h1, h2]; ac_rfl
      _ = q1q2Lo.toNat * x3.toNat + 2 ^ 64 * (q1q2Hi.toNat * x3.toNat) := by rw [ha, hb]
      _ = q1q2Lo.toNat * x3.toNat + 2 ^ 64 * q1q2Hi.toNat * x3.toNat := by rw [Nat.mul_assoc]
  -- Combine s + t into (u0, u1, u2) and check u2 carry-out is 0
  have hcomb :
      (addCarryLo (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0).toNat +
      2 ^ 64 * (addCarryLo (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0)
        (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
        (addCarryOut (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0)).toNat +
      2 ^ 128 * (addCarryLo (mulWideHi q1q2Hi x3 + addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
        (addCarryOut (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0)
          (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
          (addCarryOut (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0)) 0).toNat +
      2 ^ 192 * (addCarryOut (mulWideHi q1q2Hi x3 + addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
        (addCarryOut (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0)
          (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
          (addCarryOut (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0)) 0).toNat =
      r1.toNat + Q1 * x2.toNat + Q1 * Q2 * x3.toNat := by
    rw [← hsEq, ← htEq]
    have hp192 : 2 ^ 192 = 2 ^ 128 * 2 ^ 64 := (Nat.pow_add 2 128 64).symm
    let s0 := addCarryLo (mulWideLo q1 x2) r1 0
    let s1 := addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0
    let aLo := mulWideLo q1q2Lo x3
    let t1 := addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0
    let t2 := mulWideHi q1q2Hi x3 + addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0
    let u0 := addCarryLo s0 aLo 0
    let uc0 := addCarryOut s0 aLo 0
    let u1 := addCarryLo s1 t1 uc0
    let uc1 := addCarryOut s1 t1 uc0
    let u2 := addCarryLo t2 uc1 0
    let uc2 := addCarryOut t2 uc1 0
    change u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat + 2 ^ 192 * uc2.toNat =
      s0.toNat + 2 ^ 64 * s1.toNat + (aLo.toNat + 2 ^ 64 * t1.toNat + 2 ^ 128 * t2.toNat)
    change u0.toNat + uc0.toNat * 2 ^ 64 = s0.toNat + aLo.toNat at hu0
    change u1.toNat + uc1.toNat * 2 ^ 64 = s1.toNat + t1.toNat + uc0.toNat at hu1
    change u2.toNat + uc2.toNat * 2 ^ 64 = t2.toNat + uc1.toNat at hu2
    calc u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat + 2 ^ 192 * uc2.toNat
        = u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * (u2.toNat + uc2.toNat * 2 ^ 64) := by
            rw [hp192, Nat.mul_add (2 ^ 128), Nat.add_assoc]
            have : (2 ^ 128 * 2 ^ 64) * uc2.toNat = 2 ^ 128 * (uc2.toNat * 2 ^ 64) := by ac_rfl
            rw [this]
      _ = u0.toNat + 2 ^ 64 * (u1.toNat + uc1.toNat * 2 ^ 64) + 2 ^ 128 * t2.toNat := by
            rw [hu2, Nat.mul_add (2 ^ 128), hp128, Nat.mul_add (2 ^ 64)]
            have : (2 ^ 64 * 2 ^ 64) * uc1.toNat = 2 ^ 64 * (uc1.toNat * 2 ^ 64) := by ac_rfl
            rw [this]; ac_rfl
      _ = (u0.toNat + uc0.toNat * 2 ^ 64) + 2 ^ 64 * (s1.toNat + t1.toNat) + 2 ^ 128 * t2.toNat := by
            rw [hu1, Nat.mul_add (2 ^ 64), Nat.mul_comm (2 ^ 64) uc0.toNat]; ac_rfl
      _ = (s0.toNat + aLo.toNat) + 2 ^ 64 * (s1.toNat + t1.toNat) + 2 ^ 128 * t2.toNat := by rw [hu0]
      _ = s0.toNat + 2 ^ 64 * s1.toNat + (aLo.toNat + 2 ^ 64 * t1.toNat + 2 ^ 128 * t2.toNat) := by
            rw [Nat.mul_add (2 ^ 64)]; ac_rfl
  have huc2Zero : (addCarryOut (mulWideHi q1q2Hi x3 + addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
      (addCarryOut (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0)
        (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
        (addCarryOut (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0)) 0).toNat = 0 := by
    by_cases h0 : (addCarryOut (mulWideHi q1q2Hi x3 + addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
        (addCarryOut (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0)
          (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
          (addCarryOut (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0)) 0).toNat = 0
    · exact h0
    · exfalso
      have hge1 : 2 ^ 192 ≤ 2 ^ 192 * (addCarryOut (mulWideHi q1q2Hi x3 + addCarryOut (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
          (addCarryOut (addCarryLo (mulWideHi q1 x2) (addCarryOut (mulWideLo q1 x2) r1 0) 0)
            (addCarryLo (mulWideHi q1q2Lo x3) (mulWideLo q1q2Hi x3) 0)
            (addCarryOut (addCarryLo (mulWideLo q1 x2) r1 0) (mulWideLo q1q2Lo x3) 0)) 0).toNat :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
      have hge2 : 2 ^ 192 ≤ r1.toNat + Q1 * x2.toNat + Q1 * Q2 * x3.toNat :=
        Nat.le_trans hge1 (by rw [← hcomb]; exact Nat.le_add_left _ _)
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hge2 h123Lt)
  rw [huc2Zero, Nat.mul_zero, Nat.add_zero] at hcomb
  exact hcomb

private theorem garnerScaleLoopQ_spec_off (a b : Array UInt64)
    (gs : GarnerScales)
    (b1 b2 b3 out : Array UInt64) (k dstOff i rem : Nat) (cy0 cy1 : UInt64)
    (h1 : i + rem ≤ b1.size) (h2 : i + rem ≤ b2.size) (h3 : i + rem ≤ b3.size)
    (hszOut : out.size = dstOff) (hbound : a.size + b.size ≤ 2 ^ 28)
    (hs1Lt : gs.s1.toNat < Q1) (hs1q : gs.s1q.toNat = (gs.s1.toNat * 2 ^ 64) / Q1)
    (hs1 : (2 ^ k * gs.s1.toNat) % Q1 = 2 ^ 64 % Q1)
    (hs2Lt : gs.s2.toNat < Q2) (hs2q : gs.s2q.toNat = (gs.s2.toNat * 2 ^ 64) / Q2)
    (hs2 : (2 ^ k * gs.s2.toNat) % Q2 = 2 ^ 64 % Q2)
    (hs3Lt : gs.s3.toNat < Q3) (hs3q : gs.s3q.toNat = (gs.s3.toNat * 2 ^ 64) / Q3)
    (hs3 : (2 ^ k * gs.s3.toNat) % Q3 = 2 ^ 64 % Q3)
    (hb1 : ∀ j, i ≤ j → j < i + rem → ((limbAt b1 j).toNat * 2 ^ 64) % Q1 = (2 ^ k * linConv a b j) % Q1)
    (hb2 : ∀ j, i ≤ j → j < i + rem → ((limbAt b2 j).toNat * 2 ^ 64) % Q2 = (2 ^ k * linConv a b j) % Q2)
    (hb3 : ∀ j, i ≤ j → j < i + rem → ((limbAt b3 j).toNat * 2 ^ 64) % Q3 = (2 ^ k * linConv a b j) % Q3)
    (hcy : cy0.toNat + cy1.toNat * 2 ^ 64 < 2 ^ 92) :
    let res := garnerScaleLoopQ gs b1 b2 b3 out i rem cy0 cy1 h1 h2 h3
    ∃ cy0' cy1' : UInt64,
      (∀ j, j < dstOff → limbAt res j = limbAt out j) ∧
      natOfWindow res dstOff rem + (cy0'.toNat + cy1'.toNat * 2 ^ 64) * (2 ^ 64) ^ rem =
        sumRange (fun j => linConv a b (i + j) * (2 ^ 64) ^ j) rem +
          (cy0.toNat + cy1.toNat * 2 ^ 64) := by
  have hp128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (Nat.pow_add 2 64 64).symm
  induction rem generalizing out dstOff i cy0 cy1 with
  | zero =>
    refine ⟨cy0, cy1, fun _ _ => rfl, ?_⟩
    simp only [natOfWindow, sumRange, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
  | succ rem' ih =>
    unfold garnerScaleLoopQ
    dsimp only
    let r1 := canonQ q1 (mulShoup q1 gs.s1 gs.s1q (b1[i]'(by omega)))
    let r2 := canonQ q2 (mulShoup q2 gs.s2 gs.s2q (b2[i]'(by omega)))
    let r3 := canonQ q3 (mulShoup q3 gs.s3 gs.s3q (b3[i]'(by omega)))
    have hr1 : r1.toNat = linConv a b i % Q1 := by
      apply scale_cancel_spec q1 gs.s1 gs.s1q (b1[i]'(by omega)) k (linConv a b i)
        (by decide) (by decide) (by decide) hs1Lt hs1q hs1
      have h := hb1 i (Nat.le_refl i) (by omega); rwa [limbAt_of_lt (by omega)] at h
    have hr2 : r2.toNat = linConv a b i % Q2 := by
      apply scale_cancel_spec q2 gs.s2 gs.s2q (b2[i]'(by omega)) k (linConv a b i)
        (by decide) (by decide) (by decide) hs2Lt hs2q hs2
      have h := hb2 i (Nat.le_refl i) (by omega); rwa [limbAt_of_lt (by omega)] at h
    have hr3 : r3.toNat = linConv a b i % Q3 := by
      apply scale_cancel_spec q3 gs.s3 gs.s3q (b3[i]'(by omega)) k (linConv a b i)
        (by decide) (by decide) (by decide) hs3Lt hs3q hs3
      have h := hb3 i (Nat.le_refl i) (by omega); rwa [limbAt_of_lt (by omega)] at h
    have hCLt155 : linConv a b i < 2 ^ 155 := linConv_lt_bound a b i hbound
    have hCLt : linConv a b i < Q1 * Q2 * Q3 := Nat.lt_trans hCLt155 pow155_lt_q1q2q3
    have hdig := garnerDigitsQ_spec r1 r2 r3 (linConv a b i) hCLt hr1 hr2 hr3
    rcases hgd : garnerDigitsQ r1 r2 r3 with ⟨x2, x3⟩
    rw [hgd] at hdig
    dsimp only at hdig
    obtain ⟨hx2Lt, hx3Lt, hrecC⟩ := hdig
    have hsum3 := garnerSum3Q_spec r1 x2 x3 (by rw [hr1]; exact Nat.mod_lt _ (by decide)) hx2Lt hx3Lt
    rcases hgs : garnerSum3Q r1 x2 x3 with ⟨u0, u1, u2⟩
    rw [hgs] at hsum3
    dsimp only at hsum3
    have huSum : u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat = linConv a b i :=
      hsum3.trans hrecC
    let d0 := addCarryLo u0 cy0 0
    let c0 := addCarryOut u0 cy0 0
    let d1 := addCarryLo u1 cy1 c0
    let c1 := addCarryOut u1 cy1 c0
    let d2 := u2 + c1
    have hco0 : carryOf (0 : UInt64).toNat = 0 := by decide
    have hcoLe1 : ∀ x : UInt64, x.toNat ≤ 1 → carryOf x.toNat = x.toNat := by
      intro x hx; unfold carryOf
      by_cases hz : x.toNat = 0
      · rw [hz, ite_eq_left rfl]
      · rw [ite_eq_right hz]; omega
    have hd0Spec := addCarry_spec u0 cy0 0; rw [hco0, Nat.add_zero] at hd0Spec
    have hc0Le := addCarryOut_le_one u0 cy0 0
    have hd1Spec := addCarry_spec u1 cy1 c0; rw [hcoLe1 _ hc0Le] at hd1Spec
    have hc1Le := addCarryOut_le_one u1 cy1 c0
    have hu2Lt : u2.toNat < 2 ^ 27 := by
      have hle : 2 ^ 128 * u2.toNat ≤ linConv a b i := by rw [← huSum]; exact Nat.le_add_left _ _
      have hmul : 2 ^ 128 * u2.toNat < 2 ^ 128 * 2 ^ 27 := by
        rw [← Nat.pow_add]; exact Nat.lt_of_le_of_lt hle hCLt155
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hd0Spec' : d0.toNat + c0.toNat * 2 ^ 64 = u0.toNat + cy0.toNat := hd0Spec
    have hd1Spec' : d1.toNat + c1.toNat * 2 ^ 64 = u1.toNat + cy1.toNat + c0.toNat := hd1Spec
    have hc1Le' : c1.toNat ≤ 1 := hc1Le
    have hd2Nat : d2.toNat = u2.toNat + c1.toNat := by
      dsimp only [d2]
      have h27 : 2 ^ 27 + 1 < 2 ^ 64 := by decide
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hstepFull :
        d0.toNat + 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) =
        linConv a b i + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
      rw [← huSum, hd2Nat]
      calc d0.toNat + 2 ^ 64 * (d1.toNat + (u2.toNat + c1.toNat) * 2 ^ 64)
          = d0.toNat + 2 ^ 64 * (d1.toNat + c1.toNat * 2 ^ 64) + 2 ^ 128 * u2.toNat := by
              rw [Nat.add_mul, Nat.mul_add (2 ^ 64), Nat.mul_add (2 ^ 64), hp128]
              have : (2 ^ 64 * 2 ^ 64) * u2.toNat = 2 ^ 64 * (u2.toNat * 2 ^ 64) := by ac_rfl
              omega
        _ = (d0.toNat + c0.toNat * 2 ^ 64) + 2 ^ 64 * (u1.toNat + cy1.toNat) + 2 ^ 128 * u2.toNat := by
              rw [hd1Spec', Nat.mul_add (2 ^ 64), Nat.mul_add (2 ^ 64), Nat.mul_comm (2 ^ 64) c0.toNat]
              omega
        _ = (u0.toNat + cy0.toNat) + 2 ^ 64 * (u1.toNat + cy1.toNat) + 2 ^ 128 * u2.toNat := by
              rw [hd0Spec']
        _ = u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
              rw [Nat.mul_add (2 ^ 64), Nat.mul_comm (2 ^ 64) cy1.toNat]
              omega
    have hsumLt156 : linConv a b i + (cy0.toNat + cy1.toNat * 2 ^ 64) < 2 ^ 156 := by
      have hlt92 : 2 ^ 92 < 2 ^ 155 := Nat.pow_lt_pow_right (by decide) (by decide)
      have h156 : 2 ^ 155 + 2 ^ 155 = 2 ^ 156 := by rw [Nat.pow_succ, Nat.mul_two]
      rw [← h156]
      exact Nat.add_lt_add hCLt155 (Nat.lt_trans hcy hlt92)
    have hcy'Bound : d1.toNat + d2.toNat * 2 ^ 64 < 2 ^ 92 := by
      have hle : 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) ≤ linConv a b i + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
        rw [← hstepFull]; exact Nat.le_add_left _ _
      have hmul : 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) < 2 ^ 64 * 2 ^ 92 := by
        rw [← Nat.pow_add]; exact Nat.lt_of_le_of_lt hle hsumLt156
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hszOut1 : (out.push d0).size = dstOff + 1 := by rw [Array.size_push, hszOut]
    obtain ⟨cy0', cy1', hkeep', hwin'⟩ := ih (out.push d0) (dstOff + 1) (i + 1) d1 d2
      (by omega) (by omega) (by omega) hszOut1
      (fun j hj1 hj2 => hb1 j (by omega) (by omega))
      (fun j hj1 hj2 => hb2 j (by omega) (by omega))
      (fun j hj1 hj2 => hb3 j (by omega) (by omega))
      hcy'Bound
    refine ⟨cy0', cy1', ?_, ?_⟩
    · intro j hj
      rw [hkeep' j (by omega), limbAt_push_lt (by omega)]
    · have hli : limbAt (out.push d0) dstOff = d0 := by rw [← hszOut]; exact limbAt_push_eq
      rw [natOfWindow_succ, hkeep' dstOff (by omega), hli]
      have hpow_succ : (2 ^ 64) ^ (rem' + 1) = 2 ^ 64 * (2 ^ 64) ^ rem' := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hsumShift :
          sumRange (fun j => linConv a b (i + j) * (2 ^ 64) ^ j) (rem' + 1) =
            linConv a b i + 2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' := by
        have hsp : rem' + 1 = 1 + rem' := by omega
        rw [hsp, sumRange_split]
        simp only [sumRange, Nat.zero_add, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
        congr 1
        rw [← sumRange_mul_left]
        apply sumRange_congr
        intro j _
        have hidx : i + (1 + j) = i + 1 + j := by omega
        have hpow1 : (2 ^ 64) ^ (1 + j) = 2 ^ 64 * (2 ^ 64) ^ j := by rw [Nat.pow_add, Nat.pow_one]
        rw [hidx, hpow1, Nat.mul_left_comm]
      rw [Nat.add_assoc, hpow_succ, ← Nat.mul_assoc,
          Nat.mul_comm (cy0'.toNat + cy1'.toNat * 2 ^ 64) (2 ^ 64),
          Nat.mul_assoc, ← Nat.mul_add, hwin', hsumShift]
      calc d0.toNat + 2 ^ 64 *
              (sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' +
                (d1.toNat + d2.toNat * 2 ^ 64))
          = d0.toNat + 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) +
              2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' := by
            rw [Nat.mul_add, Nat.add_assoc,
              Nat.add_comm (2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem'),
              ← Nat.add_assoc]
        _ = linConv a b i + (cy0.toNat + cy1.toNat * 2 ^ 64) +
              2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' := by
            rw [hstepFull]
        _ = linConv a b i +
              2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' +
              (cy0.toNat + cy1.toNat * 2 ^ 64) := by
            rw [Nat.add_right_comm]

private theorem garnerScaleLoopQ_spec (a b : Array UInt64)
    (gs : GarnerScales)
    (b1 b2 b3 out : Array UInt64) (k i rem : Nat) (cy0 cy1 : UInt64)
    (h1 : i + rem ≤ b1.size) (h2 : i + rem ≤ b2.size) (h3 : i + rem ≤ b3.size)
    (hszOut : out.size = i) (hbound : a.size + b.size ≤ 2 ^ 28)
    (hs1Lt : gs.s1.toNat < Q1) (hs1q : gs.s1q.toNat = (gs.s1.toNat * 2 ^ 64) / Q1)
    (hs1 : (2 ^ k * gs.s1.toNat) % Q1 = 2 ^ 64 % Q1)
    (hs2Lt : gs.s2.toNat < Q2) (hs2q : gs.s2q.toNat = (gs.s2.toNat * 2 ^ 64) / Q2)
    (hs2 : (2 ^ k * gs.s2.toNat) % Q2 = 2 ^ 64 % Q2)
    (hs3Lt : gs.s3.toNat < Q3) (hs3q : gs.s3q.toNat = (gs.s3.toNat * 2 ^ 64) / Q3)
    (hs3 : (2 ^ k * gs.s3.toNat) % Q3 = 2 ^ 64 % Q3)
    (hb1 : ∀ j, i ≤ j → j < i + rem → ((limbAt b1 j).toNat * 2 ^ 64) % Q1 = (2 ^ k * linConv a b j) % Q1)
    (hb2 : ∀ j, i ≤ j → j < i + rem → ((limbAt b2 j).toNat * 2 ^ 64) % Q2 = (2 ^ k * linConv a b j) % Q2)
    (hb3 : ∀ j, i ≤ j → j < i + rem → ((limbAt b3 j).toNat * 2 ^ 64) % Q3 = (2 ^ k * linConv a b j) % Q3)
    (hcy : cy0.toNat + cy1.toNat * 2 ^ 64 < 2 ^ 92) :
    let res := garnerScaleLoopQ gs b1 b2 b3 out i rem cy0 cy1 h1 h2 h3
    ∃ cy0' cy1' : UInt64,
      (∀ j, j < i → limbAt res j = limbAt out j) ∧
      natOfWindow res i rem + (cy0'.toNat + cy1'.toNat * 2 ^ 64) * (2 ^ 64) ^ rem =
        sumRange (fun j => linConv a b (i + j) * (2 ^ 64) ^ j) rem +
          (cy0.toNat + cy1.toNat * 2 ^ 64) :=
  garnerScaleLoopQ_spec_off a b gs b1 b2 b3 out k i i rem cy0 cy1 h1 h2 h3 hszOut hbound
    hs1Lt hs1q hs1 hs2Lt hs2q hs2 hs3Lt hs3q hs3 hb1 hb2 hb3 hcy

/-- **End-to-end correctness of 3-prime 62-bit radix-4 Harvey/Shoup NTT multiplication (`nttFastMulLimbs`).** -/
theorem nttFastMulLimbs_spec (a b : Array UInt64) (h : a.size + b.size ≤ 2 ^ 28) :
    (nttFastMulLimbs a b).size = a.size + b.size ∧
    natOfLimbs (nttFastMulLimbs a b).toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  unfold nttFastMulLimbs
  by_cases hempty : (a.size = 0 || b.size = 0) = true
  · rw [dite_eq_left hempty, zeroArr_eq_replicate]
    have hz : a.size = 0 ∨ b.size = 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hempty; exact hempty
    refine ⟨Array.size_replicate .., ?_⟩
    have hzero : natOfLimbs (Array.replicate (a.size + b.size) (0 : UInt64)).toList = 0 := by
      rw [← sumRange_limbs_eq_natOfLimbs, sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero_fun _
      · intro j hj
        rw [limbAt_of_lt hj, Array.getElem_replicate, UInt64.toNat_zero, Nat.zero_mul]
    rw [hzero]
    rcases hz with ha0 | hb0
    · have hae : a.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact ha0)
      rw [hae, natOfLimbs_nil, Nat.zero_mul]
    · have hbe : b.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact hb0)
      rw [hbe, natOfLimbs_nil, Nat.mul_zero]
  · rw [dite_eq_right hempty]
    have hne : 0 < a.size ∧ 0 < b.size := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hempty; omega
    have hcap : a.size + b.size ≤ 268435456 := by
      have : (268435456 : Nat) = 2 ^ 28 := by decide
      omega
    rw [dite_eq_left hcap]
    let outLen := a.size + b.size
    let k := nextLog2 outLen
    let n := pow2Nat k
    have hn : n = 2 ^ k := pow2Nat_eq k
    have ⟨hk28, hge'⟩ := nextLog2_spec outLen h
    have hge : outLen ≤ n := by rw [hn]; exact hge'
    have hk1 : 1 ≤ k := by
      by_cases h0 : k = 0
      · change outLen ≤ 2 ^ k at hge'
        rw [h0, Nat.pow_zero] at hge'; omega
      · omega
    have hk32 : k ≤ 32 := by omega
    have ha : a.size ≤ n := by omega
    have hb : b.size ≤ n := by omega
    let b1 := convolvePrimeQ q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1 a b k n hn hk1 ha hb
    let b2 := convolvePrimeQ q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2 a b k n hn hk1 ha hb
    let b3 := convolvePrimeQ q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3 a b k n hn hk1 ha hb
    have hb1Spec := convolvePrimeQ_spec q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip r1ModQ1 inv2Q1 w1 iw1
      q1_params a b k n hn hk1 hk32 ha hb hge
    have hb2Spec := convolvePrimeQ_spec q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip r1ModQ2 inv2Q2 w2 iw2
      q2_params a b k n hn hk1 hk32 ha hb hge
    have hb3Spec := convolvePrimeQ_spec q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip r1ModQ3 inv2Q3 w3 iw3
      q3_params a b k n hn hk1 hk32 ha hb hge
    let s1 := scaleMontInvN q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
    let s1q := shoupQ q1Norm q1Recip s1
    let s2 := scaleMontInvN q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
    let s2q := shoupQ q2Norm q2Recip s2
    let s3 := scaleMontInvN q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
    let s3q := shoupQ q3Norm q3Recip s3
    have ⟨hs1Lt, hs1Eq⟩ := scaleMontInvN_spec q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
      q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2
      q1_params.hr1Mod q1_params.hinv2Lt q1_params.hinv2
    have hs1q := shoupQ_spec q1 q1Norm q1Recip s1
      q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2 hs1Lt
    have ⟨hs2Lt, hs2Eq⟩ := scaleMontInvN_spec q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
      q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2
      q2_params.hr1Mod q2_params.hinv2Lt q2_params.hinv2
    have hs2q := shoupQ_spec q2 q2Norm q2Recip s2
      q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2 hs2Lt
    have ⟨hs3Lt, hs3Eq⟩ := scaleMontInvN_spec q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
      q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2
      q3_params.hr1Mod q3_params.hinv2Lt q3_params.hinv2
    have hs3q := shoupQ_spec q3 q3Norm q3Recip s3
      q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2 hs3Lt
    have h1 : 0 + outLen ≤ b1.size := by rw [Nat.zero_add, convolvePrimeQ_size]; exact hge
    have h2 : 0 + outLen ≤ b2.size := by rw [Nat.zero_add, convolvePrimeQ_size]; exact hge
    have h3 : 0 + outLen ≤ b3.size := by rw [Nat.zero_add, convolvePrimeQ_size]; exact hge
    let gs : GarnerScales := ⟨s1, s1q, s2, s2q, s3, s3q⟩
    let out0 : Array UInt64 := Array.emptyWithCapacity outLen
    have hszOut0 : out0.size = 0 := rfl
    have hgarEq :
        (if houtEq : outLen = n then
          (garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 0 (UInt32.ofNat n).toNat 0 0
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size, u32p_ofNat (by omega)]; exact Nat.le_refl n)
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size, u32p_ofNat (by omega)]; exact Nat.le_refl n)
            (by rw [u32p_0, u32p_ofNat (by omega)]; omega)).out
        else
          garnerScaleLoopQU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 out0 0 (UInt32.ofNat outLen).toNat 0 0
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size, u32p_ofNat (by omega)]; exact hge)
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size, u32p_ofNat (by omega)]; exact hge)
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size, u32p_ofNat (by omega)]; exact hge)
            (by rw [u32p_0, u32p_ofNat (by omega)]; omega)) =
        garnerScaleLoopQ gs b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3 := by
      have hgc : ∀ {r1 r2 : Nat} {o1 o2 : Array UInt64} {a1 a2 a3 c1 c2 c3},
          r1 = r2 → o1 = o2 →
          garnerScaleLoopQ gs b1 b2 b3 o1 0 r1 0 0 a1 a2 a3 =
          garnerScaleLoopQ gs b1 b2 b3 o2 0 r2 0 0 c1 c2 c3 := by
        intro _ _ _ _ _ _ _ _ _ _ er eo; subst er; subst eo; rfl
      by_cases houtEq : outLen = n
      · rw [dite_eq_left houtEq]
        have hn32 : (UInt32.ofNat n).toNat = n := u32p_ofNat (by omega)
        have hcar : (garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 (UInt32.ofNat n).toNat 0 0
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size, hn32]; exact Nat.le_refl n)
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size, hn32]; exact Nat.le_refl n)
            (by rw [u32p_0, hn32]; omega)).out =
            garnerScaleLoopQ gs b1 b2 b3 (Array.emptyWithCapacity n) 0 n 0 0
              (by rw [Nat.zero_add, convolvePrimeQ_size]; exact Nat.le_refl n)
              (by rw [Nat.zero_add, convolvePrimeQ_size]; exact Nat.le_refl n)
              (by rw [Nat.zero_add, convolvePrimeQ_size]; exact Nat.le_refl n) := by
          have hc2 : ∀ {r1 r2 : Nat} {a2 a3 a32 c2 c3 c32}, r1 = r2 →
              garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 r1 0 0 a2 a3 a32 =
              garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 r2 0 0 c2 c3 c32 := by
            intro _ _ _ _ _ _ _ _ er; subst er; rfl
          rw [hc2 hn32]
          exact garnerScaleLoopQCarryU32_out_eq0 gs b1 b2 b3 n 0 0 (convolvePrimeQ_size ..)
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size]; exact Nat.le_refl n)
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size]; exact Nat.le_refl n)
            (by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size]; exact Nat.le_refl n)
            (by rw [u32p_0]; omega)
        exact hcar.trans (hgc houtEq.symm (by dsimp only [out0]; rw [houtEq]))
      · rw [dite_eq_right houtEq]
        exact (garnerScaleLoopQU32_eq0 gs b1 b2 b3 out0 ..).trans (hgc (u32p_ofNat (by omega)) rfl)
    rw [hgarEq]
    have hsz : (garnerScaleLoopQ gs b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3).size = outLen := by
      rw [garnerScaleLoopQ_size, hszOut0, Nat.zero_add]
    refine ⟨hsz, ?_⟩
    obtain ⟨cy0', cy1', _, hwin⟩ := garnerScaleLoopQ_spec a b gs b1 b2 b3 out0 k 0 outLen 0 0
      h1 h2 h3 hszOut0 h hs1Lt hs1q hs1Eq hs2Lt hs2q hs2Eq hs3Lt hs3q hs3Eq
      (fun j _ hj => (hb1Spec j (by omega)).2.trans (by rw [hn]; rfl))
      (fun j _ hj => (hb2Spec j (by omega)).2.trans (by rw [hn]; rfl))
      (fun j _ hj => (hb3Spec j (by omega)).2.trans (by rw [hn]; rfl))
      (by show 0 + 0 * 2 ^ 64 < 2 ^ 92; decide)
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hwin
    have hprodLt : natOfLimbs a.toList * natOfLimbs b.toList < (2 ^ 64) ^ outLen := by
      have haLt := natOfLimbs_lt a.toList
      have hbLt := natOfLimbs_lt b.toList
      rw [Array.length_toList] at haLt hbLt
      have hmul := Nat.mul_lt_mul_of_lt_of_lt haLt hbLt
      rwa [← Nat.pow_add] at hmul
    rw [linConv_weighted_sum a b] at hwin
    have hcy0 : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0 := by
      by_cases hz : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0
      · exact hz
      · have hpos : 1 ≤ cy0'.toNat + cy1'.toNat * 2 ^ 64 := Nat.pos_of_ne_zero hz
        have hgeP : (2 ^ 64) ^ outLen ≤
            (cy0'.toNat + cy1'.toNat * 2 ^ 64) * (2 ^ 64) ^ outLen :=
          Nat.le_mul_of_pos_left _ hpos
        omega
    rw [hcy0, Nat.zero_mul, Nat.add_zero] at hwin
    rw [natOfLimbs_toList, hsz, hwin]

/-- **End-to-end correctness of 3-prime 62-bit radix-4 Harvey/Shoup NTT squaring (`nttFastSqrLimbs`).** -/
theorem nttFastSqrLimbs_spec (a : Array UInt64) (h : 2 * a.size ≤ 2 ^ 28) :
    (nttFastSqrLimbs a).size = 2 * a.size ∧
    natOfLimbs (nttFastSqrLimbs a).toList = natOfLimbs a.toList * natOfLimbs a.toList := by
  have h' : a.size + a.size ≤ 2 ^ 28 := by omega
  have hsz2 : a.size + a.size = 2 * a.size := by omega
  unfold nttFastSqrLimbs
  by_cases ha0 : a.size = 0
  · rw [dite_eq_left ha0]
    have hae : a.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact ha0)
    rw [hae, natOfLimbs_nil, ha0]; decide
  · rw [dite_eq_right ha0]
    have hcap : a.size + a.size ≤ 268435456 := by
      have : (268435456 : Nat) = 2 ^ 28 := by decide
      omega
    rw [dite_eq_left hcap]
    let outLen := a.size + a.size
    let k := nextLog2 outLen
    let n := pow2Nat k
    have hn : n = 2 ^ k := pow2Nat_eq k
    have ⟨hk28, hge'⟩ := nextLog2_spec outLen h'
    have hge : outLen ≤ n := by rw [hn]; exact hge'
    have hk1 : 1 ≤ k := by
      by_cases h0 : k = 0
      · change outLen ≤ 2 ^ k at hge'
        rw [h0, Nat.pow_zero] at hge'; omega
      · omega
    have hk32 : k ≤ 32 := by omega
    have ha : a.size ≤ n := by omega
    let b1 := squarePrimeQ q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1 a k n hn hk1 ha
    let b2 := squarePrimeQ q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2 a k n hn hk1 ha
    let b3 := squarePrimeQ q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3 a k n hn hk1 ha
    have hb1Spec := squarePrimeQ_spec q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip r1ModQ1 inv2Q1 w1 iw1
      q1_params a k n hn hk1 hk32 ha hge
    have hb2Spec := squarePrimeQ_spec q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip r1ModQ2 inv2Q2 w2 iw2
      q2_params a k n hn hk1 hk32 ha hge
    have hb3Spec := squarePrimeQ_spec q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip r1ModQ3 inv2Q3 w3 iw3
      q3_params a k n hn hk1 hk32 ha hge
    let s1 := scaleMontInvN q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
    let s1q := shoupQ q1Norm q1Recip s1
    let s2 := scaleMontInvN q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
    let s2q := shoupQ q2Norm q2Recip s2
    let s3 := scaleMontInvN q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
    let s3q := shoupQ q3Norm q3Recip s3
    have ⟨hs1Lt, hs1Eq⟩ := scaleMontInvN_spec q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
      q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2
      q1_params.hr1Mod q1_params.hinv2Lt q1_params.hinv2
    have hs1q := shoupQ_spec q1 q1Norm q1Recip s1
      q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2 hs1Lt
    have ⟨hs2Lt, hs2Eq⟩ := scaleMontInvN_spec q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
      q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2
      q2_params.hr1Mod q2_params.hinv2Lt q2_params.hinv2
    have hs2q := shoupQ_spec q2 q2Norm q2Recip s2
      q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2 hs2Lt
    have ⟨hs3Lt, hs3Eq⟩ := scaleMontInvN_spec q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
      q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2
      q3_params.hr1Mod q3_params.hinv2Lt q3_params.hinv2
    have hs3q := shoupQ_spec q3 q3Norm q3Recip s3
      q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2 hs3Lt
    have h1 : 0 + outLen ≤ b1.size := by rw [Nat.zero_add, squarePrimeQ_size]; exact hge
    have h2 : 0 + outLen ≤ b2.size := by rw [Nat.zero_add, squarePrimeQ_size]; exact hge
    have h3 : 0 + outLen ≤ b3.size := by rw [Nat.zero_add, squarePrimeQ_size]; exact hge
    let gs : GarnerScales := ⟨s1, s1q, s2, s2q, s3, s3q⟩
    let out0 : Array UInt64 := Array.emptyWithCapacity outLen
    have hszOut0 : out0.size = 0 := rfl
    have hgarEq :
        (if houtEq : outLen = n then
          (garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 0 (UInt32.ofNat n).toNat 0 0
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size, u32p_ofNat (by omega)]; exact Nat.le_refl n)
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size, u32p_ofNat (by omega)]; exact Nat.le_refl n)
            (by rw [u32p_0, u32p_ofNat (by omega)]; omega)).out
        else
          garnerScaleLoopQU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 out0 0 (UInt32.ofNat outLen).toNat 0 0
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size, u32p_ofNat (by omega)]; exact hge)
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size, u32p_ofNat (by omega)]; exact hge)
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size, u32p_ofNat (by omega)]; exact hge)
            (by rw [u32p_0, u32p_ofNat (by omega)]; omega)) =
        garnerScaleLoopQ gs b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3 := by
      have hgc : ∀ {r1 r2 : Nat} {o1 o2 : Array UInt64} {a1 a2 a3 c1 c2 c3},
          r1 = r2 → o1 = o2 →
          garnerScaleLoopQ gs b1 b2 b3 o1 0 r1 0 0 a1 a2 a3 =
          garnerScaleLoopQ gs b1 b2 b3 o2 0 r2 0 0 c1 c2 c3 := by
        intro _ _ _ _ _ _ _ _ _ _ er eo; subst er; subst eo; rfl
      by_cases houtEq : outLen = n
      · rw [dite_eq_left houtEq]
        have hn32 : (UInt32.ofNat n).toNat = n := u32p_ofNat (by omega)
        have hcar : (garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 (UInt32.ofNat n).toNat 0 0
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size, hn32]; exact Nat.le_refl n)
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size, hn32]; exact Nat.le_refl n)
            (by rw [u32p_0, hn32]; omega)).out =
            garnerScaleLoopQ gs b1 b2 b3 (Array.emptyWithCapacity n) 0 n 0 0
              (by rw [Nat.zero_add, squarePrimeQ_size]; exact Nat.le_refl n)
              (by rw [Nat.zero_add, squarePrimeQ_size]; exact Nat.le_refl n)
              (by rw [Nat.zero_add, squarePrimeQ_size]; exact Nat.le_refl n) := by
          have hc2 : ∀ {r1 r2 : Nat} {a2 a3 a32 c2 c3 c32}, r1 = r2 →
              garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 r1 0 0 a2 a3 a32 =
              garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 r2 0 0 c2 c3 c32 := by
            intro _ _ _ _ _ _ _ _ er; subst er; rfl
          rw [hc2 hn32]
          exact garnerScaleLoopQCarryU32_out_eq0 gs b1 b2 b3 n 0 0 (squarePrimeQ_size ..)
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size]; exact Nat.le_refl n)
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size]; exact Nat.le_refl n)
            (by rw [u32p_0, Nat.zero_add, squarePrimeQ_size]; exact Nat.le_refl n)
            (by rw [u32p_0]; omega)
        exact hcar.trans (hgc houtEq.symm (by dsimp only [out0]; rw [houtEq]))
      · rw [dite_eq_right houtEq]
        exact (garnerScaleLoopQU32_eq0 gs b1 b2 b3 out0 ..).trans (hgc (u32p_ofNat (by omega)) rfl)
    rw [hgarEq]
    have hsz : (garnerScaleLoopQ gs b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3).size = outLen := by
      rw [garnerScaleLoopQ_size, hszOut0, Nat.zero_add]
    refine ⟨hsz.trans hsz2, ?_⟩
    obtain ⟨cy0', cy1', _, hwin⟩ := garnerScaleLoopQ_spec a a gs b1 b2 b3 out0 k 0 outLen 0 0
      h1 h2 h3 hszOut0 h' hs1Lt hs1q hs1Eq hs2Lt hs2q hs2Eq hs3Lt hs3q hs3Eq
      (fun j _ hj => (hb1Spec j (by omega)).2.trans (by rw [hn]; rfl))
      (fun j _ hj => (hb2Spec j (by omega)).2.trans (by rw [hn]; rfl))
      (fun j _ hj => (hb3Spec j (by omega)).2.trans (by rw [hn]; rfl))
      (by show 0 + 0 * 2 ^ 64 < 2 ^ 92; decide)
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hwin
    have hprodLt : natOfLimbs a.toList * natOfLimbs a.toList < (2 ^ 64) ^ outLen := by
      have haLt := natOfLimbs_lt a.toList
      rw [Array.length_toList] at haLt
      have hmul := Nat.mul_lt_mul_of_lt_of_lt haLt haLt
      rwa [← Nat.pow_add] at hmul
    rw [linConv_weighted_sum a a] at hwin
    have hcy0 : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0 := by
      by_cases hz : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0
      · exact hz
      · have hpos : 1 ≤ cy0'.toNat + cy1'.toNat * 2 ^ 64 := Nat.pos_of_ne_zero hz
        have hgeP : (2 ^ 64) ^ outLen ≤
            (cy0'.toNat + cy1'.toNat * 2 ^ 64) * (2 ^ 64) ^ outLen :=
          Nat.le_mul_of_pos_left _ hpos
        omega
    rw [hcy0, Nat.zero_mul, Nat.add_zero] at hwin
    rw [natOfLimbs_toList, hsz, hwin]

/-! ## Reusable Context & Shared Forward NTT Soundness -/

private theorem pointwiseMulPushQ_limbAt (q qInv : UInt64) (f1 f2 : Array UInt64) :
    ∀ (rem i : Nat) (dst : Array UInt64) (h1 : i + rem ≤ f1.size) (h2 : i + rem ≤ f2.size),
      (∀ r (hr : r < rem),
        limbAt (pointwiseMulPushQ q qInv f1 f2 dst i rem h1 h2) (dst.size + r) =
          mulMont q qInv (f1[i + r]'(by omega)) (f2[i + r]'(by omega))) ∧
      (∀ j, j < dst.size →
        limbAt (pointwiseMulPushQ q qInv f1 f2 dst i rem h1 h2) j = limbAt dst j)
  | 0, _, _, _, _ => ⟨fun _ hr => by omega, fun _ _ => rfl⟩
  | rem' + 1, i, dst, h1, h2 => by
    unfold pointwiseMulPushQ
    let p := mulMont q qInv (f1[i]'(by omega)) (f2[i]'(by omega))
    let dst' := dst.push p
    have ⟨hmid, hout⟩ := pointwiseMulPushQ_limbAt q qInv f1 f2 rem' (i + 1) dst' (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro r hr
      cases r with
      | zero =>
        simp only [Nat.add_zero]
        have hlt : dst.size < dst'.size := by dsimp only [dst']; rw [Array.size_push]; omega
        rw [hout dst.size hlt, limbAt_push_eq]
      | succ r' =>
        have hsz : dst.size + (r' + 1) = dst'.size + r' := by
          dsimp only [dst']; rw [Array.size_push]; omega
        have hi : i + (r' + 1) = (i + 1) + r' := by omega
        rw [hsz]
        simpa only [hi] using hmid r' (by omega)
    · intro j hj
      have hlt : j < dst'.size := by dsimp only [dst']; rw [Array.size_push]; omega
      rw [hout j hlt, limbAt_push_lt hj]

private theorem pointwiseMulQLoop_limbAt (q qInv : UInt64) (f2 : Array UInt64) :
    ∀ (rem i : Nat) (f1 : Array UInt64) (h1 : i + rem ≤ f1.size) (h2 : i + rem ≤ f2.size),
      (∀ r (hr : r < rem),
        limbAt (pointwiseMulQLoop q qInv f1 f2 i rem h1 h2) (i + r) =
          mulMont q qInv (f1[i + r]'(by omega)) (f2[i + r]'(by omega))) ∧
      (∀ j, j < i →
        limbAt (pointwiseMulQLoop q qInv f1 f2 i rem h1 h2) j = limbAt f1 j)
  | 0, _, _, _, _ => ⟨fun _ hr => by omega, fun _ _ => rfl⟩
  | rem' + 1, i, f1, h1, h2 => by
    unfold pointwiseMulQLoop
    let p := mulMont q qInv (f1[i]'(by omega)) (f2[i]'(by omega))
    let f1' := f1.set i p (by omega)
    have ⟨hmid, hout⟩ := pointwiseMulQLoop_limbAt q qInv f2 rem' (i + 1) f1'
      (by dsimp only [f1']; rw [Array.size_set]; omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro r hr
      cases r with
      | zero =>
        simp only [Nat.add_zero]
        rw [hout i (by omega), limbAt_set_self]
      | succ r' =>
        have hi : i + (r' + 1) = (i + 1) + r' := by omega
        have hm := hmid r' (by omega)
        have hget : f1'[i + 1 + r']'(by dsimp only [f1']; rw [Array.size_set]; omega) =
            f1[i + 1 + r']'(by omega) :=
          Array.getElem_set_ne (by omega) (by omega) (by omega)
        rw [hget] at hm
        simpa only [hi] using hm
    · intro j hj
      rw [hout j (by omega)]
      exact limbAt_set_ne (by omega) (by omega)

private theorem pointwiseMulPushQ_eq_loop (q qInv : UInt64) (f1 f2 : Array UInt64) (n : Nat)
    (h1 : f1.size = n) (h2 : f2.size = n) :
    pointwiseMulPushQ q qInv f1 f2 (Array.emptyWithCapacity n) 0 n (by omega) (by omega) =
      pointwiseMulQLoop q qInv f1 f2 0 n (by omega) (by omega) := by
  have he : (Array.emptyWithCapacity (α := UInt64) n).size = 0 := rfl
  have hsz1 : (pointwiseMulPushQ q qInv f1 f2 (Array.emptyWithCapacity n) 0 n (by omega) (by omega)).size = n := by
    rw [pointwiseMulPushQ_size, he, Nat.zero_add]
  have hsz2 : (pointwiseMulQLoop q qInv f1 f2 0 n (by omega) (by omega)).size = n := by
    rw [pointwiseMulQLoop_size, h1]
  apply Array.ext
  · rw [hsz1, hsz2]
  · intro i hi1 hi2
    have hi : i < n := by omega
    have hl1 := (pointwiseMulPushQ_limbAt q qInv f1 f2 n 0 (Array.emptyWithCapacity n) (by omega) (by omega)).1 i hi
    have hl2 := (pointwiseMulQLoop_limbAt q qInv f2 n 0 f1 (by omega) (by omega)).1 i hi
    simp only [he, Nat.zero_add] at hl1 hl2
    rw [limbAt_of_lt hi1] at hl1
    rw [limbAt_of_lt hi2] at hl2
    rw [hl1, hl2]

private theorem ditInvQU32_pointwisePush_eq_convolvePrimeQ
    (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 : UInt64)
    (a b : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (ha : a.size ≤ n) (hb : b.size ≤ n)
    (h32 : 2 * n < 2 ^ 32)
    (hpows : (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega)).size = 2 * n)
    (hpmSz : (pointwiseMulPushQU32 q qInv
      (difFwdQU32 q q2 J Jq (loadModQU32 q qInv125 a n ha (by omega))
        (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
        k n hn (loadModQU32_size ..) hpows h32)
      (difFwdQU32 q q2 J Jq (loadModQU32 q qInv125 b n hb (by omega))
        (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
        k n hn (loadModQU32_size ..) hpows h32)
      (Array.emptyWithCapacity n) 0 (UInt32.ofNat n).toNat
      (by rw [u32p_0, difFwdQU32_size, u32p_ofNat (by omega)]; omega)
      (by rw [u32p_0, difFwdQU32_size, u32p_ofNat (by omega)]; omega)
      (by rw [u32p_0, u32p_ofNat (by omega)]; omega)).size = n) :
    ditInvQU32 q q2 iJ iJq
      (pointwiseMulPushQU32 q qInv
        (difFwdQU32 q q2 J Jq (loadModQU32 q qInv125 a n ha (by omega))
          (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
          k n hn (loadModQU32_size ..) hpows h32)
        (difFwdQU32 q q2 J Jq (loadModQU32 q qInv125 b n hb (by omega))
          (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
          k n hn (loadModQU32_size ..) hpows h32)
        (Array.emptyWithCapacity n) 0 (UInt32.ofNat n).toNat
        (by rw [u32p_0, difFwdQU32_size, u32p_ofNat (by omega)]; omega)
        (by rw [u32p_0, difFwdQU32_size, u32p_ofNat (by omega)]; omega)
        (by rw [u32p_0, u32p_ofNat (by omega)]; omega))
      (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
      k n hn hpmSz hpows h32 =
    convolvePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a b k n hn hk1 ha hb := by
  unfold convolvePrimeQ
  dsimp only
  rw [dite_eq_left h32]
  have hcongr : ∀ {buf1 buf2 : Array UInt64} {hb1 : buf1.size = n} {hb2 : buf2.size = n},
      buf1 = buf2 →
      ditInvQU32 q q2 iJ iJq buf1
        (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
        k n hn hb1 hpows h32 =
      ditInvQU32 q q2 iJ iJq buf2
        (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
        k n hn hb2 hpows h32 := by
    intro _ _ _ _ heq; subst heq; rfl
  apply hcongr
  rw [pointwiseMulPushQU32_eq, pointwiseMulQLoopU32_eq]
  have hn32 : (UInt32.ofNat n).toNat = n := u32p_ofNat (by omega)
  have hpc : ∀ {f1 f2 : Array UInt64} {i1 i2 r1 r2 : Nat} {a1 a2 b1 b2}, i1 = i2 → r1 = r2 →
      pointwiseMulPushQ q qInv f1 f2 (Array.emptyWithCapacity n) i1 r1 a1 a2 =
      pointwiseMulPushQ q qInv f1 f2 (Array.emptyWithCapacity n) i2 r2 b1 b2 := by
    intro _ _ _ _ _ _ _ _ _ _ ei er; subst ei; subst er; rfl
  have hlc : ∀ {f1 f2 : Array UInt64} {i1 i2 r1 r2 : Nat} {a1 a2 b1 b2}, i1 = i2 → r1 = r2 →
      pointwiseMulQLoop q qInv f1 f2 i1 r1 a1 a2 =
      pointwiseMulQLoop q qInv f1 f2 i2 r2 b1 b2 := by
    intro _ _ _ _ _ _ _ _ _ _ ei er; subst ei; subst er; rfl
  rw [hpc u32p_0 hn32, hlc u32p_0 hn32]
  exact pointwiseMulPushQ_eq_loop q qInv _ _ n (difFwdQU32_size ..) (difFwdQU32_size ..)

private theorem garnerScaleLoopQ_congr_bufs {gs : GarnerScales}
    {b1 b1' b2 b2' b3 b3' out : Array UInt64} {i rem : Nat} {cy0 cy1 : UInt64}
    {h1 : i + rem ≤ b1.size} {h2 : i + rem ≤ b2.size} {h3 : i + rem ≤ b3.size}
    {h1' : i + rem ≤ b1'.size} {h2' : i + rem ≤ b2'.size} {h3' : i + rem ≤ b3'.size}
    (e1 : b1 = b1') (e2 : b2 = b2') (e3 : b3 = b3') :
    garnerScaleLoopQ gs b1 b2 b3 out i rem cy0 cy1 h1 h2 h3 =
      garnerScaleLoopQ gs b1' b2' b3' out i rem cy0 cy1 h1' h2' h3' := by
  subst e1; subst e2; subst e3; rfl

/-- **End-to-end correctness of shared-context NTT multiplication (`nttMulFwdWithCtx`).**
Given `1 ≤ k ≤ 28` and `a.size + b.size ≤ 2^k`, reusing `ctx := makeNttCtx k` and precomputed
forward NTTs `nttFwdWithCtx ctx a`, `nttFwdWithCtx ctx b` computes the exact product limbs of
`a * b` (identical to `convolvePrimeQ` + `garnerScaleLoopQ`). -/
theorem nttMulFwdWithCtx_spec (k : Nat) (a b : Array UInt64)
    (hk1 : 1 ≤ k) (hk28 : k ≤ 28) (hle : a.size + b.size ≤ 2 ^ k) :
    let ctx := makeNttCtx k
    let out := nttMulFwdWithCtx ctx (nttFwdWithCtx ctx a) (nttFwdWithCtx ctx b)
    out.size = a.size + b.size ∧
    natOfLimbs out.toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  have hnPow : pow2Nat k = 2 ^ k := pow2Nat_eq k
  have hk32 : k ≤ 32 := by omega
  have h2k28 : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hk28
  have h32 : 2 * pow2Nat k < 2 ^ 32 := by omega
  have hcap28 : a.size + b.size ≤ 2 ^ 28 := by omega
  have ha : a.size ≤ pow2Nat k := by omega
  have hb : b.size ≤ pow2Nat k := by omega
  have hge : a.size + b.size ≤ pow2Nat k := by omega
  have hctxCond : (decide (1 ≤ k) && decide (k ≤ 28)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hk1, hk28⟩
  have hhalf : 2 * (pow2Nat k / 2) = pow2Nat k := by
    rw [hnPow]
    have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
      cases k with
      | zero => omega
      | succ k' => rw [Nat.pow_succ]; simp
    omega
  have hp1Sz : (buildPowsU32 q1 q1Norm q1Recip (sqrNShoup q1 q1Norm q1Recip w1 (32 - k)) (pow2Nat k / 2) (by omega)).size = 2 * pow2Nat k := by
    rw [buildPowsU32_size]; omega
  have hp2Sz : (buildPowsU32 q2 q2Norm q2Recip (sqrNShoup q2 q2Norm q2Recip w2 (32 - k)) (pow2Nat k / 2) (by omega)).size = 2 * pow2Nat k := by
    rw [buildPowsU32_size]; omega
  have hp3Sz : (buildPowsU32 q3 q3Norm q3Recip (sqrNShoup q3 q3Norm q3Recip w3 (32 - k)) (pow2Nat k / 2) (by omega)).size = 2 * pow2Nat k := by
    rw [buildPowsU32_size]; omega
  dsimp only
  unfold makeNttCtx
  rw [dite_eq_left hctxCond]
  dsimp only
  unfold nttFwdWithCtx
  rw [dite_eq_left rfl, dite_eq_left h32, dite_eq_left ha, dite_eq_left hp1Sz, dite_eq_left hp2Sz, dite_eq_left hp3Sz,
    dite_eq_left rfl, dite_eq_left h32, dite_eq_left hb, dite_eq_left hp1Sz, dite_eq_left hp2Sz, dite_eq_left hp3Sz]
  dsimp only
  unfold nttMulFwdWithCtx
  rw [dite_eq_left rfl, dite_eq_left h32, dite_eq_left hge,
    dite_eq_left (difFwdQU32_size ..), dite_eq_left (difFwdQU32_size ..),
    dite_eq_left (difFwdQU32_size ..), dite_eq_left (difFwdQU32_size ..),
    dite_eq_left (difFwdQU32_size ..), dite_eq_left (difFwdQU32_size ..),
    dite_eq_left hp1Sz, dite_eq_left hp2Sz, dite_eq_left hp3Sz]
  dsimp only
  let b1 := convolvePrimeQ q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1 a b k (pow2Nat k) hnPow hk1 ha hb
  let b2 := convolvePrimeQ q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2 a b k (pow2Nat k) hnPow hk1 ha hb
  let b3 := convolvePrimeQ q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3 a b k (pow2Nat k) hnPow hk1 ha hb
  have hb1Eq := ditInvQU32_pointwisePush_eq_convolvePrimeQ q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1
    a b k (pow2Nat k) hnPow hk1 ha hb h32 hp1Sz (by rw [pointwiseMulPushQU32_size, u32p_ofNat (by omega)]; exact Nat.zero_add _)
  have hb2Eq := ditInvQU32_pointwisePush_eq_convolvePrimeQ q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2
    a b k (pow2Nat k) hnPow hk1 ha hb h32 hp2Sz (by rw [pointwiseMulPushQU32_size, u32p_ofNat (by omega)]; exact Nat.zero_add _)
  have hb3Eq := ditInvQU32_pointwisePush_eq_convolvePrimeQ q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3
    a b k (pow2Nat k) hnPow hk1 ha hb h32 hp3Sz (by rw [pointwiseMulPushQU32_size, u32p_ofNat (by omega)]; exact Nat.zero_add _)
  let outLen := a.size + b.size
  let out0 : Array UInt64 := Array.emptyWithCapacity outLen
  have h1 : 0 + outLen ≤ b1.size := by rw [Nat.zero_add, convolvePrimeQ_size]; exact hge
  have h2 : 0 + outLen ≤ b2.size := by rw [Nat.zero_add, convolvePrimeQ_size]; exact hge
  have h3 : 0 + outLen ≤ b3.size := by rw [Nat.zero_add, convolvePrimeQ_size]; exact hge
  have hgarSwitch : ∀ (gs : GarnerScales) {x1 x2 x3 : Array UInt64}
      (hx1 : x1.size = pow2Nat k) (hx2 : x2.size = pow2Nat k) (hx3 : x3.size = pow2Nat k)
      (e1 : x1 = b1) (e2 : x2 = b2) (e3 : x3 = b3),
      (if houtEq : outLen = pow2Nat k then
        (garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q x1 x2 x3 0 (UInt32.ofNat (pow2Nat k)).toNat 0 0
          (by rw [u32p_0, Nat.zero_add, hx2, u32p_ofNat (by omega)]; exact Nat.le_refl _)
          (by rw [u32p_0, Nat.zero_add, hx3, u32p_ofNat (by omega)]; exact Nat.le_refl _)
          (by rw [u32p_0, u32p_ofNat (by omega)]; omega)).out
      else
        garnerScaleLoopQU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q x1 x2 x3 out0 0 (UInt32.ofNat outLen).toNat 0 0
          (by rw [u32p_0, Nat.zero_add, hx1, u32p_ofNat (by omega)]; exact hge)
          (by rw [u32p_0, Nat.zero_add, hx2, u32p_ofNat (by omega)]; exact hge)
          (by rw [u32p_0, Nat.zero_add, hx3, u32p_ofNat (by omega)]; exact hge)
          (by rw [u32p_0, u32p_ofNat (by omega)]; omega)) =
      garnerScaleLoopQ gs b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3 := by
    intro gs x1 x2 x3 hx1 hx2 hx3 e1 e2 e3
    subst e1; subst e2; subst e3
    have hgc : ∀ {r1 r2 : Nat} {o1 o2 : Array UInt64} {a1 a2 a3 c1 c2 c3},
        r1 = r2 → o1 = o2 →
        garnerScaleLoopQ gs b1 b2 b3 o1 0 r1 0 0 a1 a2 a3 =
        garnerScaleLoopQ gs b1 b2 b3 o2 0 r2 0 0 c1 c2 c3 := by
      intro _ _ _ _ _ _ _ _ _ _ er eo; subst er; subst eo; rfl
    by_cases houtEq : outLen = pow2Nat k
    · rw [dite_eq_left houtEq]
      have hn32 : (UInt32.ofNat (pow2Nat k)).toNat = pow2Nat k := u32p_ofNat (by omega)
      have hc2 : ∀ {r1 r2 : Nat} {a2 a3 a32 c2 c3 c32}, r1 = r2 →
          garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 r1 0 0 a2 a3 a32 =
          garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 r2 0 0 c2 c3 c32 := by
        intro _ _ _ _ _ _ _ _ er; subst er; rfl
      rw [hc2 hn32]
      exact (garnerScaleLoopQCarryU32_out_eq0 gs b1 b2 b3 (pow2Nat k) 0 0 hx1
          (by rw [u32p_0, Nat.zero_add, hx1]; exact Nat.le_refl _)
          (by rw [u32p_0, Nat.zero_add, hx2]; exact Nat.le_refl _)
          (by rw [u32p_0, Nat.zero_add, hx3]; exact Nat.le_refl _)
          (by rw [u32p_0]; omega)).trans
        (hgc houtEq.symm (by dsimp only [out0]; rw [houtEq]))
    · rw [dite_eq_right houtEq]
      exact (garnerScaleLoopQU32_eq0 gs b1 b2 b3 out0 ..).trans (hgc (u32p_ofNat (by omega)) rfl)
  rw [hgarSwitch ⟨_, _, _, _, _, _⟩ (ditInvQU32_size ..) (ditInvQU32_size ..) (ditInvQU32_size ..) hb1Eq hb2Eq hb3Eq]
  have hb1Spec := convolvePrimeQ_spec q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip r1ModQ1 inv2Q1 w1 iw1
    q1_params a b k (pow2Nat k) hnPow hk1 hk32 ha hb hge
  have hb2Spec := convolvePrimeQ_spec q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip r1ModQ2 inv2Q2 w2 iw2
    q2_params a b k (pow2Nat k) hnPow hk1 hk32 ha hb hge
  have hb3Spec := convolvePrimeQ_spec q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip r1ModQ3 inv2Q3 w3 iw3
    q3_params a b k (pow2Nat k) hnPow hk1 hk32 ha hb hge
  let s1 := scaleMontInvN q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
  let s1q := shoupQ q1Norm q1Recip s1
  let s2 := scaleMontInvN q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
  let s2q := shoupQ q2Norm q2Recip s2
  let s3 := scaleMontInvN q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
  let s3q := shoupQ q3Norm q3Recip s3
  let gs : GarnerScales := ⟨s1, s1q, s2, s2q, s3, s3q⟩
  have ⟨hs1Lt, hs1Eq⟩ := scaleMontInvN_spec q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
    q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2
    q1_params.hr1Mod q1_params.hinv2Lt q1_params.hinv2
  have hs1q := shoupQ_spec q1 q1Norm q1Recip s1
    q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2 hs1Lt
  have ⟨hs2Lt, hs2Eq⟩ := scaleMontInvN_spec q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
    q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2
    q2_params.hr1Mod q2_params.hinv2Lt q2_params.hinv2
  have hs2q := shoupQ_spec q2 q2Norm q2Recip s2
    q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2 hs2Lt
  have ⟨hs3Lt, hs3Eq⟩ := scaleMontInvN_spec q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
    q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2
    q3_params.hr1Mod q3_params.hinv2Lt q3_params.hinv2
  have hs3q := shoupQ_spec q3 q3Norm q3Recip s3
    q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2 hs3Lt
  have hszOut0 : out0.size = 0 := rfl
  have hsz : (garnerScaleLoopQ gs b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3).size = outLen := by
    rw [garnerScaleLoopQ_size, hszOut0, Nat.zero_add]
  refine ⟨hsz, ?_⟩
  obtain ⟨cy0', cy1', _, hwin⟩ := garnerScaleLoopQ_spec a b gs b1 b2 b3 out0 k 0 outLen 0 0
    h1 h2 h3 hszOut0 hcap28 hs1Lt hs1q hs1Eq hs2Lt hs2q hs2Eq hs3Lt hs3q hs3Eq
    (fun j _ hj => (hb1Spec j (by omega)).2.trans (by rw [hnPow]; rfl))
    (fun j _ hj => (hb2Spec j (by omega)).2.trans (by rw [hnPow]; rfl))
    (fun j _ hj => (hb3Spec j (by omega)).2.trans (by rw [hnPow]; rfl))
    (by show 0 + 0 * 2 ^ 64 < 2 ^ 92; decide)
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hwin
  have hprodLt : natOfLimbs a.toList * natOfLimbs b.toList < (2 ^ 64) ^ outLen := by
    have haLt := natOfLimbs_lt a.toList
    have hbLt := natOfLimbs_lt b.toList
    rw [Array.length_toList] at haLt hbLt
    have hmul := Nat.mul_lt_mul_of_lt_of_lt haLt hbLt
    rwa [← Nat.pow_add] at hmul
  rw [linConv_weighted_sum a b] at hwin
  have hcy0 : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0 := by
    by_cases hz : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0
    · exact hz
    · have hpos : 1 ≤ cy0'.toNat + cy1'.toNat * 2 ^ 64 := Nat.pos_of_ne_zero hz
      have hgeP : (2 ^ 64) ^ outLen ≤
          (cy0'.toNat + cy1'.toNat * 2 ^ 64) * (2 ^ 64) ^ outLen :=
        Nat.le_mul_of_pos_left _ hpos
      omega
  rw [hcy0, Nat.zero_mul, Nat.add_zero] at hwin
  rw [natOfLimbs_toList, hsz, hwin]

/-- **Bitwise equality of `nttMulFwdConsumeWithCtx` and `nttMulFwdWithCtx`.** -/
theorem nttMulFwdConsumeWithCtx_eq (ctx : NttCtx) (fa fb : NttFwd) :
    nttMulFwdConsumeWithCtx ctx fa fb = nttMulFwdWithCtx ctx fa fb := by
  unfold nttMulFwdConsumeWithCtx nttMulFwdWithCtx
  dsimp only
  have hd : ∀ {P : Prop} [Decidable P] {α : Type} {f g : P → α} {e : α},
      (∀ h : P, f h = g h) → (if h : P then f h else e) = (if h : P then g h else e) := by
    intro P _ α f g e hfg
    by_cases h : P
    · rw [dite_eq_left h, dite_eq_left h]; exact hfg h
    · rw [dite_eq_right h, dite_eq_right h]
  apply hd; intro hn; apply hd; intro h32; apply hd; intro hout; apply hd; intro ha1; apply hd; intro hb1
  apply hd; intro ha2; apply hd; intro hb2; apply hd; intro ha3; apply hd; intro hb3
  apply hd; intro hp1; apply hd; intro hp2; apply hd; intro hp3
  have hn2 : ctx.n = 2 ^ ctx.k := hn.trans (pow2Nat_eq ctx.k)
  have hcongr : ∀ {q q2 iJ iJq : UInt64} {p1 p2 pows : Array UInt64}
      {hp1Sz : p1.size = ctx.n} {hp2Sz : p2.size = ctx.n} {hpw : pows.size = 2 * ctx.n}, p1 = p2 →
      ditInvQU32 q q2 iJ iJq p1 pows ctx.k ctx.n hn2 hp1Sz hpw h32 =
      ditInvQU32 q q2 iJ iJq p2 pows ctx.k ctx.n hn2 hp2Sz hpw h32 := by
    intro _ _ _ _ _ _ _ _ _ _ h; subst h; rfl
  have hpm : ∀ (q qInv : UInt64) {f1 f2 : Array UInt64} (h1 : f1.size = ctx.n) (h2 : f2.size = ctx.n)
      {a1 a2 a3 b1 b2 b3},
      pointwiseMulQLoopU32 q qInv f1 f2 0 (UInt32.ofNat ctx.n).toNat a1 a2 a3 =
      pointwiseMulPushQU32 q qInv f1 f2 (Array.emptyWithCapacity ctx.n) 0 (UInt32.ofNat ctx.n).toNat b1 b2 b3 := by
    intro q qInv f1 f2 h1 h2 _ _ _ _ _ _
    rw [pointwiseMulQLoopU32_eq, pointwiseMulPushQU32_eq]
    have hn32 : (UInt32.ofNat ctx.n).toNat = ctx.n := u32p_ofNat (by omega)
    have hpc : ∀ {i1 i2 r1 r2 : Nat} {x1 x2 y1 y2}, i1 = i2 → r1 = r2 →
        pointwiseMulPushQ q qInv f1 f2 (Array.emptyWithCapacity ctx.n) i1 r1 x1 x2 =
        pointwiseMulPushQ q qInv f1 f2 (Array.emptyWithCapacity ctx.n) i2 r2 y1 y2 := by
      intro _ _ _ _ _ _ _ _ ei er; subst ei; subst er; rfl
    have hlc : ∀ {i1 i2 r1 r2 : Nat} {x1 x2 y1 y2}, i1 = i2 → r1 = r2 →
        pointwiseMulQLoop q qInv f1 f2 i1 r1 x1 x2 =
        pointwiseMulQLoop q qInv f1 f2 i2 r2 y1 y2 := by
      intro _ _ _ _ _ _ _ _ ei er; subst ei; subst er; rfl
    rw [hpc u32p_0 hn32, hlc u32p_0 hn32]
    exact (pointwiseMulPushQ_eq_loop q qInv f1 f2 ctx.n h1 h2).symm
  by_cases houtEq : fa.len + fb.len = ctx.n
  · rw [dite_eq_left houtEq, dite_eq_left houtEq]
    have hcar : ∀ {x1 x2 x3 y1 y2 y3 : Array UInt64} {a2 a3 a32 c2 c3 c32},
        x1 = y1 → x2 = y2 → x3 = y3 →
        garnerScaleLoopQCarryU32 ctx.gs.s1 ctx.gs.s1q ctx.gs.s2 ctx.gs.s2q ctx.gs.s3 ctx.gs.s3q
          x1 x2 x3 0 (UInt32.ofNat ctx.n).toNat 0 0 a2 a3 a32 =
        garnerScaleLoopQCarryU32 ctx.gs.s1 ctx.gs.s1q ctx.gs.s2 ctx.gs.s2q ctx.gs.s3 ctx.gs.s3q
          y1 y2 y3 0 (UInt32.ofNat ctx.n).toNat 0 0 c2 c3 c32 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3; subst e1; subst e2; subst e3; rfl
    exact congrArg GarnerOut.out
      (hcar (hcongr (hpm q1 q1Inv ha1 hb1)) (hcongr (hpm q2 q2Inv ha2 hb2)) (hcongr (hpm q3 q3Inv ha3 hb3)))
  · rw [dite_eq_right houtEq, dite_eq_right houtEq]
    rw [garnerScaleLoopQU32_eq0, garnerScaleLoopQU32_eq0]
    exact garnerScaleLoopQ_congr_bufs
      (hcongr (hpm q1 q1Inv ha1 hb1))
      (hcongr (hpm q2 q2Inv ha2 hb2))
      (hcongr (hpm q3 q3Inv ha3 hb3))

/-- **End-to-end correctness of in-place consuming shared-context NTT multiplication.** -/
theorem nttMulFwdConsumeWithCtx_spec (k : Nat) (a b : Array UInt64)
    (hk1 : 1 ≤ k) (hk28 : k ≤ 28) (hle : a.size + b.size ≤ 2 ^ k) :
    let ctx := makeNttCtx k
    let out := nttMulFwdConsumeWithCtx ctx (nttFwdWithCtx ctx a) (nttFwdWithCtx ctx b)
    out.size = a.size + b.size ∧
    natOfLimbs out.toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  dsimp only
  rw [nttMulFwdConsumeWithCtx_eq]
  exact nttMulFwdWithCtx_spec k a b hk1 hk28 hle

private theorem nttMulFwdHi_bounds {P Wlo Whi Clo Chi start count outLen : Nat}
    (hsp : start + count = outLen)
    (hprodEq : P = (Wlo + Clo * (2 ^ 64) ^ start) + (2 ^ 64) ^ start * (Whi + Chi * (2 ^ 64) ^ count))
    (hprodLt : P < (2 ^ 64) ^ outLen)
    (hloWinLt : Wlo < (2 ^ 64) ^ start)
    (hloCyLe : Clo ≤ (2 ^ 64) ^ 2 - 1) :
    Whi * (2 ^ 64) ^ start ≤ P ∧ P < Whi * (2 ^ 64) ^ start + (2 ^ 64) ^ (start + 2) := by
  have hfull : P = Wlo + Clo * (2 ^ 64) ^ start + Whi * (2 ^ 64) ^ start + Chi * (2 ^ 64) ^ outLen := by
    rw [hprodEq, Nat.mul_add, Nat.mul_comm ((2 ^ 64) ^ start) Whi,
      Nat.mul_left_comm ((2 ^ 64) ^ start) Chi, ← Nat.pow_add, hsp]
    omega
  have hhiCy0 : Chi = 0 := by
    by_cases hz : Chi = 0
    · exact hz
    · have hpos : 1 ≤ Chi := Nat.pos_of_ne_zero hz
      have hgeP : (2 ^ 64) ^ outLen ≤ Chi * (2 ^ 64) ^ outLen := Nat.le_mul_of_pos_left _ hpos
      omega
  rw [hhiCy0, Nat.zero_mul, Nat.add_zero] at hfull
  have herrLt : Wlo + Clo * (2 ^ 64) ^ start < (2 ^ 64) ^ (start + 2) := by
    have hmulLe := Nat.mul_le_mul_right ((2 ^ 64) ^ start) hloCyLe
    have hpow2 : (2 ^ 64) ^ (start + 2) = (2 ^ 64) ^ 2 * (2 ^ 64) ^ start := by
      rw [Nat.pow_add, Nat.mul_comm]
    have hsub : ((2 ^ 64) ^ 2 - 1) * (2 ^ 64) ^ start + (2 ^ 64) ^ start =
        (2 ^ 64) ^ 2 * (2 ^ 64) ^ start := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [hpow2]; omega
  constructor <;> omega

private theorem linConv_weighted_split (a b : Array UInt64) (start : Nat) (hst : start ≤ a.size + b.size) :
    natOfLimbs a.toList * natOfLimbs b.toList =
      sumRange (fun j => linConv a b j * (2 ^ 64) ^ j) start +
      (2 ^ 64) ^ start * sumRange (fun j => linConv a b (start + j) * (2 ^ 64) ^ j) (a.size + b.size - start) := by
  rw [← linConv_weighted_sum a b]
  have hsp : a.size + b.size = start + (a.size + b.size - start) := by omega
  conv => lhs; rw [hsp, sumRange_split]
  congr 1
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro j _
  rw [Nat.pow_add, Nat.mul_left_comm]

/-- **End-to-end correctness of certified high-slice consuming NTT multiplication (`nttMulFwdHiConsumeWithCtx`).**
Computing Garner CRT only from limb `start` upward (`count = a.size + b.size - start`) satisfies
`natOfLimbs out * B^start ≤ a * b < natOfLimbs out * B^start + B^(start + 2)`. -/
theorem nttMulFwdHiConsumeWithCtx_spec (k : Nat) (a b : Array UInt64) (start : Nat)
    (hk1 : 1 ≤ k) (hk28 : k ≤ 28) (hle : a.size + b.size ≤ 2 ^ k) (hst : start ≤ a.size + b.size) :
    let ctx := makeNttCtx k
    let out := nttMulFwdHiConsumeWithCtx ctx (nttFwdWithCtx ctx a) (nttFwdWithCtx ctx b) start
    out.size = a.size + b.size - start ∧
    natOfLimbs out.toList * (2 ^ 64) ^ start ≤ natOfLimbs a.toList * natOfLimbs b.toList ∧
    natOfLimbs a.toList * natOfLimbs b.toList <
      natOfLimbs out.toList * (2 ^ 64) ^ start + (2 ^ 64) ^ (start + 2) := by
  have hprodEq := linConv_weighted_split a b start hst
  have hprodLt : natOfLimbs a.toList * natOfLimbs b.toList < (2 ^ 64) ^ (a.size + b.size) := by
    have haLt := natOfLimbs_lt a.toList
    have hbLt := natOfLimbs_lt b.toList
    rw [Array.length_toList] at haLt hbLt
    have hmul := Nat.mul_lt_mul_of_lt_of_lt haLt hbLt
    rwa [← Nat.pow_add] at hmul
  have hnPow : pow2Nat k = 2 ^ k := pow2Nat_eq k
  have hk32 : k ≤ 32 := by omega
  have h2k28 : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hk28
  have h32 : 2 * pow2Nat k < 2 ^ 32 := by omega
  have hcap28 : a.size + b.size ≤ 2 ^ 28 := by omega
  have ha : a.size ≤ pow2Nat k := by omega
  have hb : b.size ≤ pow2Nat k := by omega
  have hge : a.size + b.size ≤ pow2Nat k := by omega
  have hctxCond : (decide (1 ≤ k) && decide (k ≤ 28)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hk1, hk28⟩
  have hhalf : 2 * (pow2Nat k / 2) = pow2Nat k := by
    rw [hnPow]
    have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
      cases k with
      | zero => omega
      | succ k' => rw [Nat.pow_succ]; simp
    omega
  have hp1Sz : (buildPowsU32 q1 q1Norm q1Recip (sqrNShoup q1 q1Norm q1Recip w1 (32 - k)) (pow2Nat k / 2) (by omega)).size = 2 * pow2Nat k := by
    rw [buildPowsU32_size]; omega
  have hp2Sz : (buildPowsU32 q2 q2Norm q2Recip (sqrNShoup q2 q2Norm q2Recip w2 (32 - k)) (pow2Nat k / 2) (by omega)).size = 2 * pow2Nat k := by
    rw [buildPowsU32_size]; omega
  have hp3Sz : (buildPowsU32 q3 q3Norm q3Recip (sqrNShoup q3 q3Norm q3Recip w3 (32 - k)) (pow2Nat k / 2) (by omega)).size = 2 * pow2Nat k := by
    rw [buildPowsU32_size]; omega
  dsimp only
  unfold makeNttCtx
  rw [dite_eq_left hctxCond]
  dsimp only
  unfold nttFwdWithCtx
  rw [dite_eq_left rfl, dite_eq_left h32, dite_eq_left ha, dite_eq_left hp1Sz, dite_eq_left hp2Sz, dite_eq_left hp3Sz,
    dite_eq_left rfl, dite_eq_left h32, dite_eq_left hb, dite_eq_left hp1Sz, dite_eq_left hp2Sz, dite_eq_left hp3Sz]
  dsimp only
  unfold nttMulFwdHiConsumeWithCtx
  rw [dite_eq_left rfl, dite_eq_left h32, dite_eq_left hge, dite_eq_left hst,
    dite_eq_left (difFwdQU32_size ..), dite_eq_left (difFwdQU32_size ..),
    dite_eq_left (difFwdQU32_size ..), dite_eq_left (difFwdQU32_size ..),
    dite_eq_left (difFwdQU32_size ..), dite_eq_left (difFwdQU32_size ..),
    dite_eq_left hp1Sz, dite_eq_left hp2Sz, dite_eq_left hp3Sz]
  dsimp only
  let n := pow2Nat k
  let outLen := a.size + b.size
  let count := outLen - start
  let b1 := convolvePrimeQ q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1 a b k n hnPow hk1 ha hb
  let b2 := convolvePrimeQ q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2 a b k n hnPow hk1 ha hb
  let b3 := convolvePrimeQ q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3 a b k n hnPow hk1 ha hb
  have hconvEq : ∀ (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 : UInt64)
      (hpSz : (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega)).size = 2 * n),
      ditInvQU32 q q2 iJ iJq
        (pointwiseMulQLoopU32 q qInv
          (difFwdQU32 q q2 J Jq (loadModQU32 q qInv125 a n ha (by omega))
            (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
            k n hnPow (loadModQU32_size ..) hpSz h32)
          (difFwdQU32 q q2 J Jq (loadModQU32 q qInv125 b n hb (by omega))
            (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
            k n hnPow (loadModQU32_size ..) hpSz h32)
          0 (UInt32.ofNat n).toNat
          (by rw [u32p_0, difFwdQU32_size, u32p_ofNat (by omega)]; omega)
          (by rw [u32p_0, difFwdQU32_size, u32p_ofNat (by omega)]; omega)
          (by rw [u32p_0, u32p_ofNat (by omega)]; omega))
        (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
        k n hnPow (by rw [pointwiseMulQLoopU32_size, difFwdQU32_size]) hpSz h32 =
      convolvePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a b k n hnPow hk1 ha hb := by
    intro q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 hpSz
    unfold convolvePrimeQ; dsimp only; rw [dite_eq_left h32]
  have hb1Eq := hconvEq q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1 hp1Sz
  have hb2Eq := hconvEq q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2 hp2Sz
  have hb3Eq := hconvEq q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3 hp3Sz
  let s1 := scaleMontInvN q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
  let s1q := shoupQ q1Norm q1Recip s1
  let s2 := scaleMontInvN q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
  let s2q := shoupQ q2Norm q2Recip s2
  let s3 := scaleMontInvN q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
  let s3q := shoupQ q3Norm q3Recip s3
  let gs : GarnerScales := ⟨s1, s1q, s2, s2q, s3, s3q⟩
  let out0 : Array UInt64 := Array.emptyWithCapacity count
  have h1 : start + count ≤ b1.size := by rw [convolvePrimeQ_size]; omega
  have h2 : start + count ≤ b2.size := by rw [convolvePrimeQ_size]; omega
  have h3 : start + count ≤ b3.size := by rw [convolvePrimeQ_size]; omega
  have hst32 : (UInt32.ofNat start).toNat = start := u32p_ofNat (by omega)
  have hct32 : (UInt32.ofNat count).toNat = count := u32p_ofNat (by omega)
  have hgc : ∀ {x1 x2 x3 : Array UInt64} {i1 i2 r1 r2 : Nat} {a1 a2 a3 c1 c2 c3},
      x1 = b1 → x2 = b2 → x3 = b3 → i1 = i2 → r1 = r2 →
      garnerScaleLoopQ gs x1 x2 x3 out0 i1 r1 0 0 a1 a2 a3 =
      garnerScaleLoopQ gs b1 b2 b3 out0 i2 r2 0 0 c1 c2 c3 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3 ei er; subst e1; subst e2; subst e3; subst ei; subst er; rfl
  rw [garnerScaleLoopQU32_eq gs, hgc (c1 := h1) (c2 := h2) (c3 := h3) hb1Eq hb2Eq hb3Eq hst32 hct32]
  have hb1Spec := convolvePrimeQ_spec q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip r1ModQ1 inv2Q1 w1 iw1
    q1_params a b k n hnPow hk1 hk32 ha hb hge
  have hb2Spec := convolvePrimeQ_spec q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip r1ModQ2 inv2Q2 w2 iw2
    q2_params a b k n hnPow hk1 hk32 ha hb hge
  have hb3Spec := convolvePrimeQ_spec q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip r1ModQ3 inv2Q3 w3 iw3
    q3_params a b k n hnPow hk1 hk32 ha hb hge
  have ⟨hs1Lt, hs1Eq⟩ := scaleMontInvN_spec q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
    q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2
    q1_params.hr1Mod q1_params.hinv2Lt q1_params.hinv2
  have hs1q := shoupQ_spec q1 q1Norm q1Recip s1
    q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2 hs1Lt
  have ⟨hs2Lt, hs2Eq⟩ := scaleMontInvN_spec q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
    q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2
    q2_params.hr1Mod q2_params.hinv2Lt q2_params.hinv2
  have hs2q := shoupQ_spec q2 q2Norm q2Recip s2
    q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2 hs2Lt
  have ⟨hs3Lt, hs3Eq⟩ := scaleMontInvN_spec q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
    q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2
    q3_params.hr1Mod q3_params.hinv2Lt q3_params.hinv2
  have hs3q := shoupQ_spec q3 q3Norm q3Recip s3
    q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2 hs3Lt
  have hszOut0 : out0.size = 0 := rfl
  have hsz : (garnerScaleLoopQ gs b1 b2 b3 out0 start count 0 0 h1 h2 h3).size = count := by
    rw [garnerScaleLoopQ_size, hszOut0, Nat.zero_add]
  refine ⟨hsz, ?_⟩
  obtain ⟨hiCy0, hiCy1, _, hHiWin⟩ := garnerScaleLoopQ_spec_off a b gs b1 b2 b3 out0 k 0 start count 0 0
    h1 h2 h3 hszOut0 hcap28 hs1Lt hs1q hs1Eq hs2Lt hs2q hs2Eq hs3Lt hs3q hs3Eq
    (fun j _ hj => (hb1Spec j (by omega)).2.trans (by dsimp only [n]; rw [hnPow]; rfl))
    (fun j _ hj => (hb2Spec j (by omega)).2.trans (by dsimp only [n]; rw [hnPow]; rfl))
    (fun j _ hj => (hb3Spec j (by omega)).2.trans (by dsimp only [n]; rw [hnPow]; rfl))
    (by show 0 + 0 * 2 ^ 64 < 2 ^ 92; decide)
  let lo0 : Array UInt64 := Array.emptyWithCapacity start
  have h1lo : 0 + start ≤ b1.size := by rw [Nat.zero_add, convolvePrimeQ_size]; omega
  have h2lo : 0 + start ≤ b2.size := by rw [Nat.zero_add, convolvePrimeQ_size]; omega
  have h3lo : 0 + start ≤ b3.size := by rw [Nat.zero_add, convolvePrimeQ_size]; omega
  obtain ⟨loCy0, loCy1, _, hLoWin⟩ := garnerScaleLoopQ_spec_off a b gs b1 b2 b3 lo0 k 0 0 start 0 0
    h1lo h2lo h3lo rfl hcap28 hs1Lt hs1q hs1Eq hs2Lt hs2q hs2Eq hs3Lt hs3q hs3Eq
    (fun j _ hj => (hb1Spec j (by omega)).2.trans (by dsimp only [n]; rw [hnPow]; rfl))
    (fun j _ hj => (hb2Spec j (by omega)).2.trans (by dsimp only [n]; rw [hnPow]; rfl))
    (fun j _ hj => (hb3Spec j (by omega)).2.trans (by dsimp only [n]; rw [hnPow]; rfl))
    (by show 0 + 0 * 2 ^ 64 < 2 ^ 92; decide)
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hHiWin hLoWin
  have hnatOut : natOfLimbs (garnerScaleLoopQ gs b1 b2 b3 out0 start count 0 0 h1 h2 h3).toList =
      natOfWindow (garnerScaleLoopQ gs b1 b2 b3 out0 start count 0 0 h1 h2 h3) 0 count := by
    rw [natOfLimbs_toList, hsz]
  rw [hnatOut]
  have hloWinLt : natOfWindow (garnerScaleLoopQ gs b1 b2 b3 lo0 0 start 0 0 h1lo h2lo h3lo) 0 start <
      (2 ^ 64) ^ start := natOfWindow_lt _ 0 start
  have hloCyLe : loCy0.toNat + loCy1.toNat * 2 ^ 64 ≤ (2 ^ 64) ^ 2 - 1 := by
    have h0 := UInt64.toNat_lt loCy0
    have h1' := UInt64.toNat_lt loCy1
    have hp2 : (2 ^ 64) ^ 2 = 2 ^ 64 * 2 ^ 64 := Nat.pow_two _
    omega
  rw [← hLoWin, ← hHiWin] at hprodEq
  exact nttMulFwdHi_bounds (show start + count = outLen by dsimp only [count, outLen]; omega)
    hprodEq hprodLt hloWinLt hloCyLe

/-! ## Section 7: Certified Cyclic Convolution mod `B^n - 1` (`mulmod_bnm1`) -/

private theorem garnerScaleLoopQCarryU32_step (s1 s1q s2 s2q s3 s3q : UInt64)
    (b1 b2 b3 : Array UInt64) (i : UInt32) (rem' : Nat) (cy0 cy1 : UInt64)
    (h1 : i.toNat + (rem' + 1) ≤ b1.size) (h2 : i.toNat + (rem' + 1) ≤ b2.size)
    (h3 : i.toNat + (rem' + 1) ≤ b3.size) (h32 : i.toNat + (rem' + 1) < 2 ^ 32) :
    garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 i (rem' + 1) cy0 cy1 h2 h3 h32 =
      let r1 := canonQ q1 (mulShoup q1 s1 s1q (b1[i.toNat]'(by omega)))
      let r2 := canonQ q2 (mulShoup q2 s2 s2q (b2[i.toNat]'(by omega)))
      let r3 := canonQ q3 (mulShoup q3 s3 s3q (b3[i.toNat]'(by omega)))
      let (x2, x3) := garnerDigitsQ r1 r2 r3
      let (u0, u1, u2) := garnerSum3Q r1 x2 x3
      let d0 := addCarryLo u0 cy0 0
      let c0 := addCarryOut u0 cy0 0
      let d1 := addCarryLo u1 cy1 c0
      let c1 := addCarryOut u1 cy1 c0
      let d2 := u2 + c1
      let b1' := b1.set i.toNat d0 (by omega)
      garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q b1' b2 b3 (i + 1) rem' d1 d2
        (by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]; omega)
        (by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]; omega)
        (by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]; omega) := by
  conv => lhs; unfold garnerScaleLoopQCarryU32
  rw [dite_eq_left (by omega : i.toNat < b1.size)]
  unfold garnerDigitsQ garnerSum3Q; rfl

private theorem garnerScaleLoopQCarryU32_spec (C : Nat → Nat)
    (gs : GarnerScales) (b2 b3 : Array UInt64) (k : Nat)
    (hs1Lt : gs.s1.toNat < Q1) (hs1q : gs.s1q.toNat = (gs.s1.toNat * 2 ^ 64) / Q1)
    (hs1 : (2 ^ k * gs.s1.toNat) % Q1 = 2 ^ 64 % Q1)
    (hs2Lt : gs.s2.toNat < Q2) (hs2q : gs.s2q.toNat = (gs.s2.toNat * 2 ^ 64) / Q2)
    (hs2 : (2 ^ k * gs.s2.toNat) % Q2 = 2 ^ 64 % Q2)
    (hs3Lt : gs.s3.toNat < Q3) (hs3q : gs.s3q.toNat = (gs.s3.toNat * 2 ^ 64) / Q3)
    (hs3 : (2 ^ k * gs.s3.toNat) % Q3 = 2 ^ 64 % Q3) :
    ∀ (rem : Nat) (b1 : Array UInt64) (i : UInt32) (cy0 cy1 : UInt64)
      (_h1 : i.toNat + rem ≤ b1.size) (h2 : i.toNat + rem ≤ b2.size) (h3 : i.toNat + rem ≤ b3.size)
      (h32 : i.toNat + rem < 2 ^ 32),
      (∀ j, i.toNat ≤ j → j < i.toNat + rem → C j < 2 ^ 157) →
      (∀ j, i.toNat ≤ j → j < i.toNat + rem → ((limbAt b1 j).toNat * 2 ^ 64) % Q1 = (2 ^ k * C j) % Q1) →
      (∀ j, i.toNat ≤ j → j < i.toNat + rem → ((limbAt b2 j).toNat * 2 ^ 64) % Q2 = (2 ^ k * C j) % Q2) →
      (∀ j, i.toNat ≤ j → j < i.toNat + rem → ((limbAt b3 j).toNat * 2 ^ 64) % Q3 = (2 ^ k * C j) % Q3) →
      cy0.toNat + cy1.toNat * 2 ^ 64 < 2 ^ 94 →
      let res := garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 i rem cy0 cy1 h2 h3 h32
      (∀ j, j < i.toNat → limbAt res.out j = limbAt b1 j) ∧
      res.cy0.toNat + res.cy1.toNat * 2 ^ 64 < 2 ^ 94 ∧
      natOfWindow res.out i.toNat rem + (res.cy0.toNat + res.cy1.toNat * 2 ^ 64) * (2 ^ 64) ^ rem =
        sumRange (fun j => C (i.toNat + j) * (2 ^ 64) ^ j) rem + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
  have hp128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (Nat.pow_add 2 64 64).symm
  intro rem
  induction rem with
  | zero =>
    intro b1 i cy0 cy1 _ _ _ _ _ _ _ _ hcy
    refine ⟨fun _ _ => rfl, hcy, ?_⟩
    simp only [garnerScaleLoopQCarryU32, natOfWindow, sumRange, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
  | succ rem' ih =>
    intro b1 i cy0 cy1 h1 h2 h3 h32 hCB hb1 hb2 hb3 hcy
    dsimp only
    rw [garnerScaleLoopQCarryU32_step (h1 := h1)]
    dsimp only
    let r1 := canonQ q1 (mulShoup q1 gs.s1 gs.s1q (b1[i.toNat]'(by omega)))
    let r2 := canonQ q2 (mulShoup q2 gs.s2 gs.s2q (b2[i.toNat]'(by omega)))
    let r3 := canonQ q3 (mulShoup q3 gs.s3 gs.s3q (b3[i.toNat]'(by omega)))
    have hr1 : r1.toNat = C i.toNat % Q1 := by
      apply scale_cancel_spec q1 gs.s1 gs.s1q (b1[i.toNat]'(by omega)) k (C i.toNat)
        (by decide) (by decide) (by decide) hs1Lt hs1q hs1
      have h := hb1 i.toNat (Nat.le_refl _) (by omega); rwa [limbAt_of_lt (by omega)] at h
    have hr2 : r2.toNat = C i.toNat % Q2 := by
      apply scale_cancel_spec q2 gs.s2 gs.s2q (b2[i.toNat]'(by omega)) k (C i.toNat)
        (by decide) (by decide) (by decide) hs2Lt hs2q hs2
      have h := hb2 i.toNat (Nat.le_refl _) (by omega); rwa [limbAt_of_lt (by omega)] at h
    have hr3 : r3.toNat = C i.toNat % Q3 := by
      apply scale_cancel_spec q3 gs.s3 gs.s3q (b3[i.toNat]'(by omega)) k (C i.toNat)
        (by decide) (by decide) (by decide) hs3Lt hs3q hs3
      have h := hb3 i.toNat (Nat.le_refl _) (by omega); rwa [limbAt_of_lt (by omega)] at h
    have hCLt157 : C i.toNat < 2 ^ 157 := hCB i.toNat (Nat.le_refl _) (by omega)
    have hCLt : C i.toNat < Q1 * Q2 * Q3 := Nat.lt_trans hCLt157 pow157_lt_q1q2q3
    have hdig := garnerDigitsQ_spec r1 r2 r3 (C i.toNat) hCLt hr1 hr2 hr3
    rcases hgd : garnerDigitsQ r1 r2 r3 with ⟨x2, x3⟩
    rw [hgd] at hdig; dsimp only at hdig
    obtain ⟨hx2Lt, hx3Lt, hrecC⟩ := hdig
    have hsum3 := garnerSum3Q_spec r1 x2 x3 (by rw [hr1]; exact Nat.mod_lt _ (by decide)) hx2Lt hx3Lt
    rcases hgs : garnerSum3Q r1 x2 x3 with ⟨u0, u1, u2⟩
    rw [hgs] at hsum3; dsimp only at hsum3
    have huSum : u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat = C i.toNat := hsum3.trans hrecC
    let d0 := addCarryLo u0 cy0 0
    let c0 := addCarryOut u0 cy0 0
    let d1 := addCarryLo u1 cy1 c0
    let c1 := addCarryOut u1 cy1 c0
    let d2 := u2 + c1
    have hco0 : carryOf (0 : UInt64).toNat = 0 := by decide
    have hcoLe1 : ∀ x : UInt64, x.toNat ≤ 1 → carryOf x.toNat = x.toNat := by
      intro x hx; unfold carryOf
      by_cases hz : x.toNat = 0
      · rw [hz, ite_eq_left rfl]
      · rw [ite_eq_right hz]; omega
    have hd0Spec := addCarry_spec u0 cy0 0; rw [hco0, Nat.add_zero] at hd0Spec
    have hc0Le := addCarryOut_le_one u0 cy0 0
    have hd1Spec := addCarry_spec u1 cy1 c0; rw [hcoLe1 _ hc0Le] at hd1Spec
    have hc1Le := addCarryOut_le_one u1 cy1 c0
    have hu2Lt : u2.toNat < 2 ^ 29 := by
      have hle : 2 ^ 128 * u2.toNat ≤ C i.toNat := by rw [← huSum]; exact Nat.le_add_left _ _
      have hmul : 2 ^ 128 * u2.toNat < 2 ^ 128 * 2 ^ 29 := by
        rw [← Nat.pow_add]; exact Nat.lt_of_le_of_lt hle hCLt157
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hd0Spec' : d0.toNat + c0.toNat * 2 ^ 64 = u0.toNat + cy0.toNat := hd0Spec
    have hd1Spec' : d1.toNat + c1.toNat * 2 ^ 64 = u1.toNat + cy1.toNat + c0.toNat := hd1Spec
    have hc1Le' : c1.toNat ≤ 1 := hc1Le
    have hd2Nat : d2.toNat = u2.toNat + c1.toNat := by
      dsimp only [d2]
      have h29 : 2 ^ 29 + 1 < 2 ^ 64 := by decide
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hstepFull :
        d0.toNat + 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) =
        C i.toNat + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
      rw [← huSum, hd2Nat]
      calc d0.toNat + 2 ^ 64 * (d1.toNat + (u2.toNat + c1.toNat) * 2 ^ 64)
          = d0.toNat + 2 ^ 64 * (d1.toNat + c1.toNat * 2 ^ 64) + 2 ^ 128 * u2.toNat := by
              rw [Nat.add_mul, Nat.mul_add (2 ^ 64), Nat.mul_add (2 ^ 64), hp128]
              have : (2 ^ 64 * 2 ^ 64) * u2.toNat = 2 ^ 64 * (u2.toNat * 2 ^ 64) := by ac_rfl
              omega
        _ = (d0.toNat + c0.toNat * 2 ^ 64) + 2 ^ 64 * (u1.toNat + cy1.toNat) + 2 ^ 128 * u2.toNat := by
              rw [hd1Spec', Nat.mul_add (2 ^ 64), Nat.mul_add (2 ^ 64), Nat.mul_comm (2 ^ 64) c0.toNat]
              omega
        _ = (u0.toNat + cy0.toNat) + 2 ^ 64 * (u1.toNat + cy1.toNat) + 2 ^ 128 * u2.toNat := by
              rw [hd0Spec']
        _ = u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
              rw [Nat.mul_add (2 ^ 64), Nat.mul_comm (2 ^ 64) cy1.toNat]
              omega
    have hsumLt158 : C i.toNat + (cy0.toNat + cy1.toNat * 2 ^ 64) < 2 ^ 158 := by
      have hlt94 : 2 ^ 94 < 2 ^ 157 := Nat.pow_lt_pow_right (by decide) (by decide)
      have h158 : 2 ^ 157 + 2 ^ 157 = 2 ^ 158 := by rw [Nat.pow_succ, Nat.mul_two]
      rw [← h158]
      exact Nat.add_lt_add hCLt157 (Nat.lt_trans hcy hlt94)
    have hcy'Bound : d1.toNat + d2.toNat * 2 ^ 64 < 2 ^ 94 := by
      have hle : 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) ≤ C i.toNat + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
        rw [← hstepFull]; exact Nat.le_add_left _ _
      have hmul : 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) < 2 ^ 64 * 2 ^ 94 := by
        rw [← Nat.pow_add]; exact Nat.lt_of_le_of_lt hle hsumLt158
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [u32p_add (by rw [u32p_1]; omega), u32p_1]
    let b1' := b1.set i.toNat d0 (by omega)
    obtain ⟨hkeep', hcyFinal, hwin'⟩ := ih b1' (i + 1) d1 d2
      (by dsimp only [b1']; rw [Array.size_set]; omega) (by omega) (by omega) (by omega)
      (fun j hj1 hj2 => hCB j (by omega) (by omega))
      (fun j hj1 hj2 => by
        dsimp only [b1']; rw [limbAt_set_ne (by omega) (by omega)]; exact hb1 j (by omega) (by omega))
      (fun j hj1 hj2 => hb2 j (by omega) (by omega))
      (fun j hj1 hj2 => hb3 j (by omega) (by omega))
      hcy'Bound
    generalize garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1' b2 b3 (i + 1) rem' d1 d2
      (by omega) (by omega) (by omega) = nxt at hkeep' hcyFinal hwin' ⊢
    refine ⟨?_, hcyFinal, ?_⟩
    · intro j hj
      rw [hkeep' j (by omega)]
      dsimp only [b1']
      exact limbAt_set_ne (by omega) (by omega)
    · have hli : limbAt b1' i.toNat = d0 := by dsimp only [b1']; exact limbAt_set_self b1 i.toNat d0 (by omega)
      rw [natOfWindow_succ, hkeep' i.toNat (by omega), hli]
      rw [hi1] at hwin'
      have hpow_succ : (2 ^ 64) ^ (rem' + 1) = 2 ^ 64 * (2 ^ 64) ^ rem' := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hsumShift :
          sumRange (fun j => C (i.toNat + j) * (2 ^ 64) ^ j) (rem' + 1) =
            C i.toNat + 2 ^ 64 * sumRange (fun j => C (i.toNat + 1 + j) * (2 ^ 64) ^ j) rem' := by
        have hsp : rem' + 1 = 1 + rem' := by omega
        rw [hsp, sumRange_split]
        simp only [sumRange, Nat.zero_add, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
        congr 1
        rw [← sumRange_mul_left]
        apply sumRange_congr
        intro j _
        have hidx : i.toNat + (1 + j) = i.toNat + 1 + j := by omega
        have hpow1 : (2 ^ 64) ^ (1 + j) = 2 ^ 64 * (2 ^ 64) ^ j := by rw [Nat.pow_add, Nat.pow_one]
        rw [hidx, hpow1, Nat.mul_left_comm]
      rw [Nat.add_assoc, hpow_succ, ← Nat.mul_assoc,
          Nat.mul_comm (_ + _ * 2 ^ 64) (2 ^ 64),
          Nat.mul_assoc, ← Nat.mul_add, hwin', hsumShift]
      calc d0.toNat + 2 ^ 64 *
              (sumRange (fun j => C (i.toNat + 1 + j) * (2 ^ 64) ^ j) rem' +
                (d1.toNat + d2.toNat * 2 ^ 64))
          = d0.toNat + 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) +
              2 ^ 64 * sumRange (fun j => C (i.toNat + 1 + j) * (2 ^ 64) ^ j) rem' := by
            rw [Nat.mul_add, Nat.add_assoc,
              Nat.add_comm (2 ^ 64 * sumRange (fun j => C (i.toNat + 1 + j) * (2 ^ 64) ^ j) rem'),
              ← Nat.add_assoc]
        _ = C i.toNat + (cy0.toNat + cy1.toNat * 2 ^ 64) +
              2 ^ 64 * sumRange (fun j => C (i.toNat + 1 + j) * (2 ^ 64) ^ j) rem' := by
            rw [hstepFull]
        _ = C i.toNat +
              2 ^ 64 * sumRange (fun j => C (i.toNat + 1 + j) * (2 ^ 64) ^ j) rem' +
              (cy0.toNat + cy1.toNat * 2 ^ 64) := by
            rw [Nat.add_right_comm]

private theorem cycConv_weighted_sum_mod (a b : Array UInt64) (n : Nat)
    (ha : a.size ≤ n) (hb : b.size ≤ n) :
    (natOfLimbs a.toList * natOfLimbs b.toList) % ((2 ^ 64) ^ n - 1) =
      sumRange (fun j => cycConv a b n j * (2 ^ 64) ^ j) n % ((2 ^ 64) ^ n - 1) := by
  let M := (2 ^ 64) ^ n - 1
  have hBnPos : 1 ≤ (2 ^ 64) ^ n := Nat.one_le_pow _ _ (by decide)
  have hBnEq : (2 ^ 64) ^ n = M + 1 := (Nat.sub_add_cancel hBnPos).symm
  have hLsum : sumRange (fun j => cycConv a b n j * (2 ^ 64) ^ j) n =
      sumRange (fun j => linConv a b j * (2 ^ 64) ^ j) n +
      sumRange (fun j => linConv a b (n + j) * (2 ^ 64) ^ j) n := by
    unfold cycConv
    have hadd : ∀ m, sumRange (fun j => (linConv a b j + linConv a b (j + n)) * (2 ^ 64) ^ j) m =
        sumRange (fun j => linConv a b j * (2 ^ 64) ^ j) m +
        sumRange (fun j => linConv a b (n + j) * (2 ^ 64) ^ j) m := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ih =>
        unfold sumRange
        rw [ih, Nat.add_mul, Nat.add_comm m' n]
        omega
    exact hadd n
  have hprodEq : natOfLimbs a.toList * natOfLimbs b.toList =
      sumRange (fun j => linConv a b j * (2 ^ 64) ^ j) n +
      (2 ^ 64) ^ n * sumRange (fun j => linConv a b (n + j) * (2 ^ 64) ^ j) n := by
    rw [← linConv_weighted_sum a b]
    have hpad : sumRange (fun i => linConv a b i * (2 ^ 64) ^ i) (a.size + b.size) =
        sumRange (fun i => linConv a b i * (2 ^ 64) ^ i) (n + n) := by
      have hsp : n + n = (a.size + b.size) + (n + n - (a.size + b.size)) := by omega
      conv => rhs; rw [hsp, sumRange_split]
      have hz : sumRange (fun j => linConv a b (a.size + b.size + j) * (2 ^ 64) ^ (a.size + b.size + j))
          (n + n - (a.size + b.size)) = 0 := by
        rw [sumRange_congr (g := fun _ => 0)]
        · exact sumRange_zero_fun _
        · intro j _; rw [linConv_zero_of_ge a b (a.size + b.size + j) (by omega), Nat.zero_mul]
      rw [hz, Nat.add_zero]
    rw [hpad, sumRange_split]
    congr 1
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro j _
    rw [Nat.pow_add, Nat.mul_left_comm]
  change (natOfLimbs a.toList * natOfLimbs b.toList) % M = _
  rw [hprodEq, hLsum]
  generalize sumRange (fun j => linConv a b j * (2 ^ 64) ^ j) n = L
  generalize sumRange (fun j => linConv a b (n + j) * (2 ^ 64) ^ j) n = H
  rw [hBnEq, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_right_comm L (M * H) H,
    Nat.mul_comm M H, Nat.add_mul_mod_self_right, Nat.add_sub_cancel]

/-- **End-to-end correctness of certified cyclic convolution mod `B^n - 1` (`mulmod_bnm1`).**
For `1 ≤ k ≤ 28`, `n = 2^k`, and ANY `a.size ≤ n`, `b.size ≤ n`, returns `res = ⟨out, cy0, cy1⟩`
with `out.size = n`, `cy0 + cy1 * B < 2^94`, and
`(natOfLimbs out.toList + cy0 + cy1 * B) % (B^n - 1) = (natOfLimbs a * natOfLimbs b) % (B^n - 1)`. -/
theorem nttCyclicModBnm1ConsumeWithCtx_spec (k : Nat) (a b : Array UInt64)
    (hk1 : 1 ≤ k) (hk28 : k ≤ 28) (ha : a.size ≤ 2 ^ k) (hb : b.size ≤ 2 ^ k) :
    let ctx := makeNttCtx k
    let res := nttCyclicModBnm1ConsumeWithCtx ctx (nttFwdWithCtx ctx a) (nttFwdWithCtx ctx b)
    res.out.size = 2 ^ k ∧
    res.cy0.toNat + res.cy1.toNat * 2 ^ 64 < 2 ^ 94 ∧
    (natOfLimbs res.out.toList + res.cy0.toNat + res.cy1.toNat * 2 ^ 64) % ((2 ^ 64) ^ (2 ^ k) - 1) =
      (natOfLimbs a.toList * natOfLimbs b.toList) % ((2 ^ 64) ^ (2 ^ k) - 1) := by
  have hnPow : pow2Nat k = 2 ^ k := pow2Nat_eq k
  have hk32 : k ≤ 32 := by omega
  have h2k28 : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hk28
  have h32 : 2 * pow2Nat k < 2 ^ 32 := by omega
  have ha' : a.size ≤ pow2Nat k := by omega
  have hb' : b.size ≤ pow2Nat k := by omega
  have hctxCond : (decide (1 ≤ k) && decide (k ≤ 28)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hk1, hk28⟩
  have hhalf : 2 * (pow2Nat k / 2) = pow2Nat k := by
    rw [hnPow]
    have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
      cases k with
      | zero => omega
      | succ k' => rw [Nat.pow_succ]; simp
    omega
  have hp1Sz : (buildPowsU32 q1 q1Norm q1Recip (sqrNShoup q1 q1Norm q1Recip w1 (32 - k)) (pow2Nat k / 2) (by omega)).size = 2 * pow2Nat k := by
    rw [buildPowsU32_size]; omega
  have hp2Sz : (buildPowsU32 q2 q2Norm q2Recip (sqrNShoup q2 q2Norm q2Recip w2 (32 - k)) (pow2Nat k / 2) (by omega)).size = 2 * pow2Nat k := by
    rw [buildPowsU32_size]; omega
  have hp3Sz : (buildPowsU32 q3 q3Norm q3Recip (sqrNShoup q3 q3Norm q3Recip w3 (32 - k)) (pow2Nat k / 2) (by omega)).size = 2 * pow2Nat k := by
    rw [buildPowsU32_size]; omega
  dsimp only
  unfold makeNttCtx
  rw [dite_eq_left hctxCond]
  dsimp only
  unfold nttFwdWithCtx
  rw [dite_eq_left rfl, dite_eq_left h32, dite_eq_left ha', dite_eq_left hp1Sz, dite_eq_left hp2Sz, dite_eq_left hp3Sz,
    dite_eq_left rfl, dite_eq_left h32, dite_eq_left hb', dite_eq_left hp1Sz, dite_eq_left hp2Sz, dite_eq_left hp3Sz]
  dsimp only
  unfold nttCyclicModBnm1ConsumeWithCtx
  rw [dite_eq_left rfl, dite_eq_left h32,
    dite_eq_left (difFwdQU32_size ..), dite_eq_left (difFwdQU32_size ..),
    dite_eq_left (difFwdQU32_size ..), dite_eq_left (difFwdQU32_size ..),
    dite_eq_left (difFwdQU32_size ..), dite_eq_left (difFwdQU32_size ..),
    dite_eq_left hp1Sz, dite_eq_left hp2Sz, dite_eq_left hp3Sz]
  dsimp only
  let n := pow2Nat k
  let b1 := convolvePrimeQ q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1 a b k n hnPow hk1 ha' hb'
  let b2 := convolvePrimeQ q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2 a b k n hnPow hk1 ha' hb'
  let b3 := convolvePrimeQ q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3 a b k n hnPow hk1 ha' hb'
  have hconvEq : ∀ (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 : UInt64)
      (hpSz : (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega)).size = 2 * n),
      ditInvQU32 q q2 iJ iJq
        (pointwiseMulQLoopU32 q qInv
          (difFwdQU32 q q2 J Jq (loadModQU32 q qInv125 a n ha' (by omega))
            (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
            k n hnPow (loadModQU32_size ..) hpSz h32)
          (difFwdQU32 q q2 J Jq (loadModQU32 q qInv125 b n hb' (by omega))
            (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
            k n hnPow (loadModQU32_size ..) hpSz h32)
          0 (UInt32.ofNat n).toNat
          (by rw [u32p_0, difFwdQU32_size, u32p_ofNat (by omega)]; omega)
          (by rw [u32p_0, difFwdQU32_size, u32p_ofNat (by omega)]; omega)
          (by rw [u32p_0, u32p_ofNat (by omega)]; omega))
        (buildPowsU32 q qNorm qRecip (sqrNShoup q qNorm qRecip w32 (32 - k)) (n / 2) (by omega))
        k n hnPow (by rw [pointwiseMulQLoopU32_size, difFwdQU32_size]) hpSz h32 =
      convolvePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a b k n hnPow hk1 ha' hb' := by
    intro q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 hpSz
    unfold convolvePrimeQ; dsimp only; rw [dite_eq_left h32]
  have hb1Eq := hconvEq q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1 hp1Sz
  have hb2Eq := hconvEq q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2 hp2Sz
  have hb3Eq := hconvEq q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3 hp3Sz
  have hn32 : (UInt32.ofNat n).toNat = n := u32p_ofNat (by omega)
  have hgarCongr : ∀ {s1 s1q s2 s2q s3 s3q : UInt64} {x1 x2 x3 y1 y2 y3 : Array UInt64} {r1 r2 : Nat}
      {a2 a3 a32 c2 c3 c32}, x1 = y1 → x2 = y2 → x3 = y3 → r1 = r2 →
      garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q x1 x2 x3 0 r1 0 0 a2 a3 a32 =
      garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q y1 y2 y3 0 r2 0 0 c2 c3 c32 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3 er; subst e1; subst e2; subst e3; subst er; rfl
  have h1 : (0 : UInt32).toNat + n ≤ b1.size := by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size]; exact Nat.le_refl n
  have h2 : (0 : UInt32).toNat + n ≤ b2.size := by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size]; exact Nat.le_refl n
  have h3 : (0 : UInt32).toNat + n ≤ b3.size := by rw [u32p_0, Nat.zero_add, convolvePrimeQ_size]; exact Nat.le_refl n
  rw [hgarCongr (c2 := h2) (c3 := h3) (c32 := by rw [u32p_0]; omega) hb1Eq hb2Eq hb3Eq hn32]
  have hb1Spec := convolvePrimeQ_cyclic_spec q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip r1ModQ1 inv2Q1 w1 iw1
    q1_params a b k n hnPow hk1 hk32 ha' hb'
  have hb2Spec := convolvePrimeQ_cyclic_spec q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip r1ModQ2 inv2Q2 w2 iw2
    q2_params a b k n hnPow hk1 hk32 ha' hb'
  have hb3Spec := convolvePrimeQ_cyclic_spec q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip r1ModQ3 inv2Q3 w3 iw3
    q3_params a b k n hnPow hk1 hk32 ha' hb'
  let s1 := scaleMontInvN q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
  let s1q := shoupQ q1Norm q1Recip s1
  let s2 := scaleMontInvN q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
  let s2q := shoupQ q2Norm q2Recip s2
  let s3 := scaleMontInvN q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
  let s3q := shoupQ q3Norm q3Recip s3
  let gs : GarnerScales := ⟨s1, s1q, s2, s2q, s3, s3q⟩
  have ⟨hs1Lt, hs1Eq⟩ := scaleMontInvN_spec q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
    q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2
    q1_params.hr1Mod q1_params.hinv2Lt q1_params.hinv2
  have hs1q := shoupQ_spec q1 q1Norm q1Recip s1
    q1_params.hqLo q1_params.hqHi q1_params.hqNorm q1_params.hr1 q1_params.hr2 hs1Lt
  have ⟨hs2Lt, hs2Eq⟩ := scaleMontInvN_spec q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
    q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2
    q2_params.hr1Mod q2_params.hinv2Lt q2_params.hinv2
  have hs2q := shoupQ_spec q2 q2Norm q2Recip s2
    q2_params.hqLo q2_params.hqHi q2_params.hqNorm q2_params.hr1 q2_params.hr2 hs2Lt
  have ⟨hs3Lt, hs3Eq⟩ := scaleMontInvN_spec q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
    q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2
    q3_params.hr1Mod q3_params.hinv2Lt q3_params.hinv2
  have hs3q := shoupQ_spec q3 q3Norm q3Recip s3
    q3_params.hqLo q3_params.hqHi q3_params.hqNorm q3_params.hr1 q3_params.hr2 hs3Lt
  have hsz : (garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 n 0 0 h2 h3 (by rw [u32p_0]; omega)).out.size = 2 ^ k := by
    rw [garnerScaleLoopQCarryU32_size, convolvePrimeQ_size]; exact hnPow
  obtain ⟨_, hcyB, hwin⟩ := garnerScaleLoopQCarryU32_spec (cycConv a b n) gs b2 b3 k
    hs1Lt hs1q hs1Eq hs2Lt hs2q hs2Eq hs3Lt hs3q hs3Eq
    n b1 0 0 0 h1 h2 h3 (by rw [u32p_0]; omega)
    (fun j _ _ => cycConv_lt_bound a b n j ha' (by omega))
    (fun j _ hj => (hb1Spec j (by rw [u32p_0] at hj; omega)).2.trans (by dsimp only [n]; rw [hnPow]; rfl))
    (fun j _ hj => (hb2Spec j (by rw [u32p_0] at hj; omega)).2.trans (by dsimp only [n]; rw [hnPow]; rfl))
    (fun j _ hj => (hb3Spec j (by rw [u32p_0] at hj; omega)).2.trans (by dsimp only [n]; rw [hnPow]; rfl))
    (by show 0 + 0 * 2 ^ 64 < 2 ^ 94; decide)
  generalize garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3 0 n 0 0 h2 h3 (by rw [u32p_0]; omega) = res at hsz hcyB hwin ⊢
  refine ⟨hsz, hcyB, ?_⟩
  simp only [u32p_0, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hwin
  have hprodMod := cycConv_weighted_sum_mod a b n ha' hb'
  have hnat : natOfLimbs res.out.toList = natOfWindow res.out 0 n := by
    rw [natOfLimbs_toList, hsz, ← hnPow]
  have hresMod : (natOfLimbs res.out.toList + res.cy0.toNat + res.cy1.toNat * 2 ^ 64) % ((2 ^ 64) ^ n - 1) =
      sumRange (fun j => cycConv a b n j * (2 ^ 64) ^ j) n % ((2 ^ 64) ^ n - 1) := by
    have hBnPos : 1 ≤ (2 ^ 64) ^ n := Nat.one_le_pow _ _ (by decide)
    have hBnEq : (2 ^ 64) ^ n = ((2 ^ 64) ^ n - 1) + 1 := (Nat.sub_add_cancel hBnPos).symm
    rw [hnat, ← hwin, Nat.add_assoc (natOfWindow res.out 0 n)]
    generalize ((2 ^ 64) ^ n - 1) = M at hBnEq ⊢
    generalize natOfWindow res.out 0 n = W
    generalize res.cy0.toNat + res.cy1.toNat * 2 ^ 64 = C
    rw [hBnEq, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.add_right_comm W (C * M) C,
      Nat.add_mul_mod_self_right]
  have hcomb := hresMod.trans hprodMod.symm
  dsimp only [n] at hcomb
  rwa [hnPow] at hcomb

/-! ## Axiom Fences -/

/-- info: 'IxMP.Mpn.NttFast.nttMulFwdHiConsumeWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttMulFwdHiConsumeWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.nttCyclicModBnm1ConsumeWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttCyclicModBnm1ConsumeWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.nttMulFwdConsumeWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttMulFwdConsumeWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.nttMulFwdWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttMulFwdWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.q1_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.q1_prime

/-- info: 'IxMP.Mpn.NttFast.q2_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.q2_prime

/-- info: 'IxMP.Mpn.NttFast.q3_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.q3_prime

/-- info: 'IxMP.Mpn.NttFast.garner3Q_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.garner3Q_exact

/-- info: 'IxMP.Mpn.NttFast.nttFastMulLimbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttFastMulLimbs_spec

/-- info: 'IxMP.Mpn.NttFast.nttFastSqrLimbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttFastSqrLimbs_spec

end IxMP.Mpn.NttFast
