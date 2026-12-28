import IxCCAiurZkml.Common

/-! # Track D Deliverable 2: `OCP MXFP4` & Blackwell `NVFP4` (`2×E2M1` LUT + Per-Block Rescale)

Formal Aiur circuits and Mathlib-free machine-checked Lean 4 soundness proofs for both
4-bit microscaling floating-point formats over Goldilocks `F = ZMod (2^64 - 2^32 + 1)`:

1. **`256`-row static `2×E2M1` LUT (`unpack_e2m1_pair`)**:
   - Unpacks 2 finite 4-bit `E2M1` nibbles per byte (`{±0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6}`
     scaled by `2` to exact signed integers `{0, ±1, ±2, ±3, ±4, ±6, ±8, ±12}`).
   - **Zero NaN / zero Inf** across all 16 nibble codes, matching `IxCC/IxFP/Spec/MLFormats.lean`
     (`E2M1.magDouble`, `E2M1.toIntHalfScaled`) verbatim.
2. **Blackwell `NVFP4` (Block Size 16, `FP8 E4M3FN` Block Scale)**:
   - Reuses `Fp8QuireLut`'s exact `254`-row `E4M3FN` LUT (`0x7F`/`0xFF` NaN rejected fail-closed!).
   - Exact single-limb Goldilocks & signed `Int64` quire soundness (`nvfp4_blocks_no_overflow`,
     quantum `2^-20`) for up to `76,086` blocks (`K = 1,217,376` MACs — zero wraparound!).
3. **`OCP MXFP4` (Block Size 32, `E8M0` Block Scale — Cross-Checked Against `IxCC/IxNN/Quant.lean`)**:
   - `255`-row `E8M0` static LUT (`0..254 ↦ 2^(e - 127)`, **`0xFF = 255` rejected fail-closed**,
     matching `IxNN.mxE8M0ToF32?_rejects_0xFF` & `IxFP.Spec.E8M0.decode` verbatim!).
   - Exact per-block exponent shift (`pow2_shift48`, `49` rows) + **overflow-free 2-limb
     base-`2^48` block-flush accumulation** (`mxfp4_block_flush_exact`, `mxfp4_air_sound`),
     proving exact `ℤ` equality `new_lo + 2^48 * new_hi = (acc_lo + 2^48 * acc_hi) + D_32 * 2^delta`
     with zero Goldilocks wraparound up to `2^49` blocks (`K = 2^54` MACs!).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; Mathlib-free; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Quant.MxFp4NvFp4

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open IxCCAiurZkml

/-! ## Section 1: Pure Mathlib-Free `E2M1`, `E8M0`, `NVFP4`, and `MXFP4` Specification -/

/-- Exact signed 64-bit integer range `[-2^63, 2^63 - 1]`. -/
def isInt64 (z : Int) : Prop :=
  -(9223372036854775808 : Int) ≤ z ∧ z ≤ 9223372036854775807

/-- Radix `B = 2^48` for exact 2-limb signed block-flush accumulation. -/
abbrev limbRadixNat : Nat := 281474976710656
abbrev limbRadix : Int := 281474976710656

/-- Maximum Blackwell `NVFP4` blocks fitting in a single Goldilocks limb (`K = 1,217,376` MACs). -/
abbrev maxNvfp4Blocks : Nat := 76086

/-- Maximum `OCP MXFP4` blocks for overflow-free `acc_hi` in 2-limb base-`2^48` accumulation (`2^49`). -/
abbrev maxMxfp4Blocks : Nat := 562949953421312

/-- Mathlib-free bilinear magnitude bound: `|a| ≤ M ∧ |b| ≤ N → |a * b| ≤ M * N`. -/
theorem int_mul_abs_le {a b M N : Int} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha1 : -M ≤ a) (ha2 : a ≤ M) (hb1 : -N ≤ b) (hb2 : b ≤ N) :
    -(M * N) ≤ a * b ∧ a * b ≤ M * N := by
  have hab : a.natAbs ≤ M.toNat := by omega
  have hbb : b.natAbs ≤ N.toNat := by omega
  have hprod : (a * b).natAbs ≤ M.toNat * N.toNat := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hab hbb
  have hMN : ((M.toNat * N.toNat : Nat) : Int) = M * N := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hM, Int.toNat_of_nonneg hN]
  have hle : ((a * b).natAbs : Int) ≤ M * N := by
    rw [← hMN]; exact Int.ofNat_le.mpr hprod
  rcases Int.natAbs_eq (a * b) with hpos | hneg
  · constructor <;> omega
  · constructor <;> omega

/-- Canonical Goldilocks `Nat` representative of `z ∈ [-(p-1)/2, (p-1)/2]`. -/
def goldilocksNat (z : Int) : Nat :=
  if z < 0 then modulus - (-z).toNat else z.toNat

theorem goldilocksNat_cast {z : Int} (hlo : -(halfModulus : Int) ≤ z)
    (hhi : z ≤ (halfModulus : Int)) :
    ((goldilocksNat z : Nat) : F) = (z : F) := by
  unfold goldilocksNat
  have hm : modulus = 18446744069414584321 := rfl
  have hhm : halfModulus = 9223372034707292160 := rfl
  by_cases hneg : z < 0
  · simp only [hneg, ↓reduceIte]
    set k : Nat := (-z).toNat
    have hk : z = -(k : Int) := by omega
    have hk_le : k ≤ modulus := by omega
    rw [hk, Int.cast_neg, Int.cast_natCast]
    have hsum : ((modulus - k : Nat) : F) + (k : F) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hk_le, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hsum
  · simp only [hneg, ↓reduceIte]
    have hk : z = (z.toNat : Int) := by omega
    conv_rhs => rw [hk]
    rw [Int.cast_natCast]

/-- Exact `E2M1` magnitude scaled by `2` (`{0, 0.5, 1, 1.5, 2, 3, 4, 6} × 2`),
matching `IxCC/IxFP/Spec/MLFormats.lean` (`E2M1.magDouble`) verbatim. -/
def e2m1MagDouble (m : Nat) : Nat :=
  match m % 8 with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 8
  | _ => 12

/-- Exact signed `E2M1` integer value scaled by `2` (quantum `0.5`, all 16 codes finite, zero NaN/Inf!),
matching `IxCC/IxFP/Spec/MLFormats.lean` (`E2M1.toIntHalfScaled`) verbatim. -/
def e2m1HalfScaled (n : Nat) : Int :=
  let s := (n / 8) % 2
  let d : Int := (e2m1MagDouble (n % 8) : Int)
  if s = 1 then -d else d

/-- Low `E2M1` nibble (bits `0..3`) packed in byte `b`, scaled by `2`. -/
def unpackE2M1Lo (b : Nat) : Int := e2m1HalfScaled (b % 16)

/-- High `E2M1` nibble (bits `4..7`) packed in byte `b`, scaled by `2`. -/
def unpackE2M1Hi (b : Nat) : Int := e2m1HalfScaled ((b / 16) % 16)

/-- Pack two 4-bit `E2M1` nibbles `lo, hi ∈ [0, 15]` into one byte. -/
def packE2M1Pair (lo hi : Nat) : UInt8 :=
  UInt8.ofNat ((lo % 16) + 16 * (hi % 16))

/-- Valid OCP `MX_E8M0` scale byte predicate: `0..254` valid (`2^(e - 127)`), **`0xFF = 255` NaN rejected!**
Matches `IxCC/IxNN/Quant.lean` (`mxE8M0ToF32?_rejects_0xFF`) and `IxCC/IxFP/Spec/MLFormats.lean` (`E8M0`). -/
def isValidE8M0 (e : UInt8) : Prop := e ≠ 0xFF

/-- Valid OCP `FP8 E4M3FN` scale byte predicate (`0x7F`/`0xFF` NaN rejected, matching `Fp8QuireLut`). -/
def isFiniteE4M3 (b : UInt8) : Prop := b ≠ 0x7F ∧ b ≠ 0xFF

/-- Exact OCP `FP8 E4M3FN` integer value scaled by `2^9 ∈ [-229376, 229376]`. -/
def decodeE4M3FNScaled (b : Nat) : Int :=
  let s := (b / 128) % 2
  let e := (b / 8) % 16
  let m := b % 8
  let mag : Nat := if e = 0 then m else (8 + m) * 2 ^ (e - 1)
  if s = 1 then -(mag : Int) else (mag : Int)

def finiteE4M3Codes : List Nat :=
  (List.range 256).filter fun b => b != 127 && b != 255

private theorem e2m1HalfScaled_bounds_fin :
    ∀ n : Fin 16, -(12 : Int) ≤ e2m1HalfScaled n.val ∧ e2m1HalfScaled n.val ≤ 12 := by
  decide +kernel

theorem e2m1HalfScaled_bounds (n : Nat) :
    -(12 : Int) ≤ e2m1HalfScaled n ∧ e2m1HalfScaled n ≤ 12 := by
  have hmod : e2m1HalfScaled n = e2m1HalfScaled (n % 16) := by
    unfold e2m1HalfScaled
    have h1 : (n % 16) % 8 = n % 8 := by omega
    have h2 : ((n % 16) / 8) % 2 = (n / 8) % 2 := by omega
    rw [h1, h2]
  rw [hmod]
  exact e2m1HalfScaled_bounds_fin ⟨n % 16, Nat.mod_lt n (by decide)⟩

theorem unpackE2M1Lo_bounds (b : Nat) : -(12 : Int) ≤ unpackE2M1Lo b ∧ unpackE2M1Lo b ≤ 12 :=
  e2m1HalfScaled_bounds (b % 16)

theorem unpackE2M1Hi_bounds (b : Nat) : -(12 : Int) ≤ unpackE2M1Hi b ∧ unpackE2M1Hi b ≤ 12 :=
  e2m1HalfScaled_bounds ((b / 16) % 16)

theorem e2m1_prod_bounds (a b : Nat) :
    -(144 : Int) ≤ e2m1HalfScaled a * e2m1HalfScaled b ∧
      e2m1HalfScaled a * e2m1HalfScaled b ≤ 144 := by
  obtain ⟨ha1, ha2⟩ := e2m1HalfScaled_bounds a
  obtain ⟨hb1, hb2⟩ := e2m1HalfScaled_bounds b
  exact int_mul_abs_le (M := 12) (N := 12) (by omega) (by omega) ha1 ha2 hb1 hb2

private theorem decodeE4M3FNScaled_bounds_fin :
    ∀ i : Fin 256, i.val ≠ 127 → i.val ≠ 255 →
      -(229376 : Int) ≤ decodeE4M3FNScaled i.val ∧ decodeE4M3FNScaled i.val ≤ 229376 := by
  decide +kernel

theorem decodeE4M3FNScaled_bounds {b : UInt8} (hf : isFiniteE4M3 b) :
    -(229376 : Int) ≤ decodeE4M3FNScaled b.toNat ∧ decodeE4M3FNScaled b.toNat ≤ 229376 := by
  have h127 : b.toNat ≠ 127 := fun h => hf.1 (UInt8.toNat_inj.mp h)
  have h255 : b.toNat ≠ 255 := fun h => hf.2 (UInt8.toNat_inj.mp h)
  exact decodeE4M3FNScaled_bounds_fin ⟨b.toNat, b.toNat_lt⟩ h127 h255

/-- Exact unscaled `E2M1 × E2M1` integer dot product (quantum `2^-2 = 0.25`) over packed bytes. -/
def e2m1DotZ : List UInt8 → List UInt8 → Int
  | wb :: ws, ab :: as =>
      unpackE2M1Lo wb.toNat * unpackE2M1Lo ab.toNat +
      unpackE2M1Hi wb.toNat * unpackE2M1Hi ab.toNat +
      e2m1DotZ ws as
  | _, _ => 0

theorem e2m1DotZ_append {w1 w2 a1 a2 : List UInt8} (h : w1.length = a1.length) :
    e2m1DotZ (w1 ++ w2) (a1 ++ a2) = e2m1DotZ w1 a1 + e2m1DotZ w2 a2 := by
  induction w1 generalizing a1 with
  | nil =>
    cases a1 with
    | nil => simp [e2m1DotZ]
    | cons _ _ => simp at h
  | cons wb ws ih =>
    cases a1 with
    | nil => simp at h
    | cons ab as =>
      simp only [List.cons_append, e2m1DotZ]
      rw [ih (by simpa using h)]
      omega

theorem e2m1DotZ_bounds {ws as : List UInt8} (hlen : ws.length = as.length) :
    -((ws.length : Int) * 288) ≤ e2m1DotZ ws as ∧ e2m1DotZ ws as ≤ (ws.length : Int) * 288 := by
  induction ws generalizing as with
  | nil =>
    cases as with
    | nil => simp [e2m1DotZ]
    | cons _ _ => simp at hlen
  | cons wb ws ih =>
    cases as with
    | nil => simp at hlen
    | cons ab as =>
      have h0 := e2m1_prod_bounds (wb.toNat % 16) (ab.toNat % 16)
      have h1 := e2m1_prod_bounds ((wb.toNat / 16) % 16) ((ab.toNat / 16) % 16)
      have hr := ih (by simpa using hlen)
      simp only [e2m1DotZ, unpackE2M1Lo, unpackE2M1Hi, List.length_cons]
      omega

/-- Exact Blackwell `NVFP4` single-block contribution (blk 16 = 8 packed bytes, quantum `2^-20`). -/
def nvfp4BlockZ (ws as : List UInt8) (sw sa : UInt8) : Int :=
  e2m1DotZ ws as * (decodeE4M3FNScaled sw.toNat * decodeE4M3FNScaled sa.toNat)

theorem nvfp4BlockZ_bounds {ws as : List UInt8} {sw sa : UInt8}
    (hw : ws.length = 8) (ha : as.length = 8)
    (hsw : isFiniteE4M3 sw) (hsa : isFiniteE4M3 sa) :
    -(121221156962304 : Int) ≤ nvfp4BlockZ ws as sw sa ∧
      nvfp4BlockZ ws as sw sa ≤ 121221156962304 := by
  have hd := e2m1DotZ_bounds (ws := ws) (as := as) (by omega)
  rw [hw] at hd
  obtain ⟨hsw1, hsw2⟩ := decodeE4M3FNScaled_bounds hsw
  obtain ⟨hsa1, hsa2⟩ := decodeE4M3FNScaled_bounds hsa
  have hs := int_mul_abs_le (M := 229376) (N := 229376) (by omega) (by omega) hsw1 hsw2 hsa1 hsa2
  unfold nvfp4BlockZ
  exact int_mul_abs_le (M := 2304) (N := 52613349376) (by omega) (by omega)
    (by omega) (by omega) hs.1 hs.2

/-- Exact Blackwell `NVFP4` multi-block sum (quantum `2^-20`). -/
structure Nvfp4Block where
  ws : List UInt8
  as : List UInt8
  sw : UInt8
  sa : UInt8

def nvfp4BlocksSumZ : List Nvfp4Block → Int
  | [] => 0
  | b :: rest => nvfp4BlockZ b.ws b.as b.sw b.sa + nvfp4BlocksSumZ rest

/-- **Blackwell `NVFP4` Single-Limb Goldilocks & `Int64` Non-Overflow Theorem**:
Up to `76,086` NVFP4 blocks (`K = 1,217,376` MACs) accumulate with ZERO Goldilocks wraparound! -/
theorem nvfp4_blocks_no_overflow (bs : List Nvfp4Block) (hlen : bs.length ≤ maxNvfp4Blocks)
    (hwf : ∀ b ∈ bs, b.ws.length = 8 ∧ b.as.length = 8 ∧ isFiniteE4M3 b.sw ∧ isFiniteE4M3 b.sa) :
    -(halfModulus : Int) ≤ nvfp4BlocksSumZ bs ∧ nvfp4BlocksSumZ bs ≤ (halfModulus : Int) ∧
      isInt64 (nvfp4BlocksSumZ bs) ∧
      decodeSigned (nvfp4BlocksSumZ bs : F) = nvfp4BlocksSumZ bs := by
  have hsum : -((bs.length : Int) * 121221156962304) ≤ nvfp4BlocksSumZ bs ∧
      nvfp4BlocksSumZ bs ≤ (bs.length : Int) * 121221156962304 := by
    induction bs with
    | nil => simp [nvfp4BlocksSumZ]
    | cons b rest ih =>
      obtain ⟨hw, ha, hsw, hsa⟩ := hwf b (by simp)
      have hb := nvfp4BlockZ_bounds hw ha hsw hsa
      have hr := ih (by simp at hlen; omega) (fun x hx => hwf x (by simp [hx]))
      simp only [nvfp4BlocksSumZ, List.length_cons]
      omega
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  have hlo : -(halfModulus : Int) ≤ nvfp4BlocksSumZ bs := by unfold maxNvfp4Blocks at hlen; omega
  have hhi : nvfp4BlocksSumZ bs ≤ (halfModulus : Int) := by unfold maxNvfp4Blocks at hlen; omega
  refine ⟨hlo, hhi, ⟨by unfold maxNvfp4Blocks at hlen; omega, by unfold maxNvfp4Blocks at hlen; omega⟩,
    decodeSigned_intCast hlo hhi⟩

/-- Exact 2-limb signed value `lo + 2^48 * hi` for `OCP MXFP4` block-flush accumulation. -/
def eval2Limb (lo hi : Int) : Int := lo + limbRadix * hi

/-- Exact `OCP MXFP4` shifted 32-element block contribution `D_32 * 2^delta` (`delta ≤ 48`). -/
def mxfp4BlockShiftedZ (ws as : List UInt8) (delta : Nat) : Int :=
  e2m1DotZ ws as * ((2 ^ delta : Nat) : Int)

theorem pow2_le_limbRadix {d : Nat} (hd : d ≤ 48) : (2 ^ d : Nat) ≤ limbRadixNat := by
  have h : 2 ^ d ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) hd
  exact h

theorem mxfp4BlockShiftedZ_bounds {ws as : List UInt8} {delta : Nat}
    (hw : ws.length = 16) (ha : as.length = 16) (hd : delta ≤ 48) :
    -(4608 * limbRadix) ≤ mxfp4BlockShiftedZ ws as delta ∧
      mxfp4BlockShiftedZ ws as delta ≤ 4608 * limbRadix := by
  have hdot := e2m1DotZ_bounds (ws := ws) (as := as) (by omega)
  rw [hw] at hdot
  have hpZ : ((2 ^ delta : Nat) : Int) ≤ limbRadix := Int.ofNat_le.mpr (pow2_le_limbRadix hd)
  have hp0 : (0 : Int) ≤ ((2 ^ delta : Nat) : Int) := Int.natCast_nonneg _
  unfold mxfp4BlockShiftedZ limbRadix at *
  exact int_mul_abs_le (M := 4608) (N := 281474976710656) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- **Exact 2-Limb `MXFP4` Block-Flush Theorem (`mxfp4_block_flush_exact`)**:
Whenever `0 ≤ accLo < 2^48`, `0 ≤ newLo < 2^48`, `-4609 ≤ carry ≤ 7934`, `ws.length = as.length = 16`,
`delta ≤ 48`, and the Goldilocks congruence holds:
`(accLo : F) + (mxfp4BlockShiftedZ ws as delta : F) = (newLo : F) + (limbRadix : F) * (carry : F)`,
then BOTH sides lie strictly in `[-(p-1)/2, (p-1)/2]`, so exact `ℤ` equality holds:
`eval2Limb newLo (accHi + carry) = eval2Limb accLo accHi + mxfp4BlockShiftedZ ws as delta`! -/
theorem mxfp4_block_flush_exact {accLo accHi newLo carry : Int}
    {ws as : List UInt8} {delta : Nat}
    (hAccLo : 0 ≤ accLo ∧ accLo < limbRadix)
    (hNewLo : 0 ≤ newLo ∧ newLo < limbRadix)
    (hCarry : -(4609 : Int) ≤ carry ∧ carry ≤ 7934)
    (hw : ws.length = 16) (ha : as.length = 16) (hd : delta ≤ 48)
    (hEqF : ((accLo + mxfp4BlockShiftedZ ws as delta : Int) : F) =
      ((newLo + limbRadix * carry : Int) : F)) :
    accLo + mxfp4BlockShiftedZ ws as delta = newLo + limbRadix * carry ∧
      eval2Limb newLo (accHi + carry) =
        eval2Limb accLo accHi + mxfp4BlockShiftedZ ws as delta := by
  have hb := mxfp4BlockShiftedZ_bounds hw ha hd
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  have hLlo : -(halfModulus : Int) ≤ accLo + mxfp4BlockShiftedZ ws as delta := by
    unfold limbRadix at *; omega
  have hLhi : accLo + mxfp4BlockShiftedZ ws as delta ≤ (halfModulus : Int) := by
    unfold limbRadix at *; omega
  have hRlo : -(halfModulus : Int) ≤ newLo + limbRadix * carry := by
    unfold limbRadix at *; omega
  have hRhi : newLo + limbRadix * carry ≤ (halfModulus : Int) := by
    unfold limbRadix at *; omega
  have hZ : accLo + mxfp4BlockShiftedZ ws as delta = newLo + limbRadix * carry :=
    intCast_inj hLlo hLhi hRlo hRhi hEqF
  refine ⟨hZ, ?_⟩
  unfold eval2Limb
  rw [Int.mul_add]
  omega

/-! ## Section 2: Formal Aiur `MxFp4NvFp4` Circuit -/

def declarations : Modules.Program Nat := aiur_library% ⟦
module MxFp4NvFp4 {
  table byte_inputs: (Field,) {}
  table e2m1_pairs: (Field, Field) {}
  table byte_id_out: Field {}
  table e8m0_inputs: (Field,) {}
  table e8m0_id_out: Field {}
  table e4m3_inputs: (Field,) {}
  table e4m3_scaled: Field {}
  table shift_inputs: (Field,) {}
  table pow2_vals: Field {}

  map unpack_e2m1_pair(b: Field) -> (Field, Field) = byte_inputs => e2m1_pairs;
  map check_u8(b: Field) -> Field = byte_inputs => byte_id_out;
  map check_e8m0(e: Field) -> Field = e8m0_inputs => e8m0_id_out;
  map decode_e4m3(b: Field) -> Field = e4m3_inputs => e4m3_scaled;
  map pow2_shift48(d: Field) -> Field = shift_inputs => pow2_vals;

  -- Unscaled 16-MAC `E2M1 × E2M1` block dot product (`8` packed bytes each -> `16` lookups = 1/MAC!).
  fn e2m1_dot_block16(w: [Field; 8], a: [Field; 8]) -> Field {
    let (wu0, wv0) = unpack_e2m1_pair(w[0]); let (au0, av0) = unpack_e2m1_pair(a[0]);
    let (wu1, wv1) = unpack_e2m1_pair(w[1]); let (au1, av1) = unpack_e2m1_pair(a[1]);
    let (wu2, wv2) = unpack_e2m1_pair(w[2]); let (au2, av2) = unpack_e2m1_pair(a[2]);
    let (wu3, wv3) = unpack_e2m1_pair(w[3]); let (au3, av3) = unpack_e2m1_pair(a[3]);
    let (wu4, wv4) = unpack_e2m1_pair(w[4]); let (au4, av4) = unpack_e2m1_pair(a[4]);
    let (wu5, wv5) = unpack_e2m1_pair(w[5]); let (au5, av5) = unpack_e2m1_pair(a[5]);
    let (wu6, wv6) = unpack_e2m1_pair(w[6]); let (au6, av6) = unpack_e2m1_pair(a[6]);
    let (wu7, wv7) = unpack_e2m1_pair(w[7]); let (au7, av7) = unpack_e2m1_pair(a[7]);
    wu0 * au0 + wv0 * av0 + wu1 * au1 + wv1 * av1
      + wu2 * au2 + wv2 * av2 + wu3 * au3 + wv3 * av3
      + wu4 * au4 + wv4 * av4 + wu5 * au5 + wv5 * av5
      + wu6 * au6 + wv6 * av6 + wu7 * au7 + wv7 * av7
  }

  -- Blackwell `NVFP4` block (size 16, `FP8 E4M3FN` block scales `sw`, `sa`, NaN rejected!).
  fn nvfp4_block16(acc: Field, w: [Field; 8], a: [Field; 8], sw: Field, sa: Field) -> Field {
    let d16 = e2m1_dot_block16(w, a);
    let scale = decode_e4m3(sw) * decode_e4m3(sa);
    acc + d16 * scale
  }

  -- Verified single-block Blackwell `NVFP4` entrypoint.
  fn verify_nvfp4_block16(
    w: [Field; 8], a: [Field; 8], sw: Field, sa: Field, expected: Field
  ) -> Field {
    let sum = nvfp4_block16(0, w, a, sw, sa);
    constrain_eq!(sum, expected, "nvfp4 block16 mismatch");
    1
  }

  -- Unscaled 32-MAC `E2M1 × E2M1` block dot product (`16` packed bytes each, OCP MXFP4 block size).
  fn e2m1_dot_block32(w: [Field; 16], a: [Field; 16]) -> Field {
    let d0 = e2m1_dot_block16(
      [w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]],
      [a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]]
    );
    let d1 = e2m1_dot_block16(
      [w[8], w[9], w[10], w[11], w[12], w[13], w[14], w[15]],
      [a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15]]
    );
    d0 + d1
  }

  -- `OCP MXFP4` block (size 32, `E8M0` scales rejecting `0xFF`, shift `delta ∈ [0, 48]`)
  -- with exact 2-limb base-`2^48` carry-flush via hint `"mxfp4.flush"`.
  fn mxfp4_block32_flush(
    acc_lo: Field, acc_hi: Field,
    w: [Field; 16], a: [Field; 16],
    ew: Field, ea: Field, e_base: Field
  ) -> (Field, Field) {
    let ew_ok = check_e8m0(ew);
    let ea_ok = check_e8m0(ea);
    let shift = pow2_shift48(ew_ok + ea_ok - e_base);
    let d32 = e2m1_dot_block32(w, a);
    let raw = acc_lo + d32 * shift;
    let parts = hint::<[Field; 8]>("mxfp4.flush", raw);
    let b0 = check_u8(parts[0]);
    let b1 = check_u8(parts[1]);
    let b2 = check_u8(parts[2]);
    let b3 = check_u8(parts[3]);
    let b4 = check_u8(parts[4]);
    let b5 = check_u8(parts[5]);
    let c_lo = check_u8(parts[6]);
    let _c_hi_ok = pow2_shift48(parts[7]);
    let new_lo = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
      + 4294967296 * b4 + 1099511627776 * b5;
    let carry = c_lo + 256 * parts[7] - 4609;
    constrain_eq!(raw, new_lo + 281474976710656 * carry, "mxfp4 2-limb flush mismatch");
    (new_lo, acc_hi + carry)
  }

  -- Verified single-block `OCP MXFP4` 2-limb entrypoint.
  fn verify_mxfp4_block32(
    w: [Field; 16], a: [Field; 16],
    ew: Field, ea: Field, e_base: Field,
    exp_lo: Field, exp_hi: Field
  ) -> Field {
    let (lo, hi) = mxfp4_block32_flush(0, 0, w, a, ew, ea, e_base);
    constrain_eq!(lo, exp_lo, "mxfp4 block32 lo mismatch");
    constrain_eq!(hi, exp_hi, "mxfp4 block32 hi mismatch");
    1
  }
}
⟧

def lutTables : List (Generic.Table Nat) := [
  ⟨"byte_inputs", .tuple [.field], (List.range 256).map fun b => .tuple [.literal b]⟩,
  ⟨"e2m1_pairs", .tuple [.field, .field], (List.range 256).map fun b =>
    .tuple [.literal (goldilocksNat (unpackE2M1Lo b)), .literal (goldilocksNat (unpackE2M1Hi b))]⟩,
  ⟨"byte_id_out", .field, (List.range 256).map fun b => .literal b⟩,
  ⟨"e8m0_inputs", .tuple [.field], (List.range 255).map fun e => .tuple [.literal e]⟩,
  ⟨"e8m0_id_out", .field, (List.range 255).map fun e => .literal e⟩,
  ⟨"e4m3_inputs", .tuple [.field], finiteE4M3Codes.map fun b => .tuple [.literal b]⟩,
  ⟨"e4m3_scaled", .field, finiteE4M3Codes.map fun b =>
    .literal (goldilocksNat (decodeE4M3FNScaled b))⟩,
  ⟨"shift_inputs", .tuple [.field], (List.range 49).map fun d => .tuple [.literal d]⟩,
  ⟨"pow2_vals", .field, (List.range 49).map fun d => .literal (2 ^ d)⟩
]

/-- Full `Modules.Program F` over Goldilocks for `MxFp4NvFp4`. -/
def program : Modules.Program F :=
  let populated : Modules.Program Nat :=
    { declarations with modules := declarations.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := lutTables }
        | body => body } }
  populated.toField F

def publicEntries : List String := [
  "MxFp4NvFp4::e2m1_dot_block16",
  "MxFp4NvFp4::nvfp4_block16",
  "MxFp4NvFp4::verify_nvfp4_block16",
  "MxFp4NvFp4::e2m1_dot_block32",
  "MxFp4NvFp4::mxfp4_block32_flush",
  "MxFp4NvFp4::verify_mxfp4_block32"
]

/-- Honest host hint provider for `"mxfp4.flush"` (floor-divides signed `raw` by `2^48`). -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "mxfp4.flush", .field rawF =>
      let rawZ := decodeSigned rawF
      let q := rawZ.fdiv limbRadix
      let rem := (rawZ - limbRadix * q).toNat
      let cOff := q + 4609
      if 0 ≤ cOff ∧ cOff ≤ 12543 then
        let cNat := cOff.toNat
        .ok (.tuple [
          .field ((rem % 256 : Nat) : F),
          .field (((rem / 256) % 256 : Nat) : F),
          .field (((rem / 65536) % 256 : Nat) : F),
          .field (((rem / 16777216) % 256 : Nat) : F),
          .field (((rem / 4294967296) % 256 : Nat) : F),
          .field (((rem / 1099511627776) % 256 : Nat) : F),
          .field ((cNat % 256 : Nat) : F),
          .field ((cNat / 256 : Nat) : F)
        ])
      else
        .error (.message s!"mxfp4.flush: carry {q} outside [-4609, 7934]")
    | "mxfp4.flush", _ => .error (.message "mxfp4.flush: expected field key")
    | _, _ => fallback channel key

/-! ## Section 3: Emitted Prepared Source & Kernel-Checked Static Tables -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Quant.MxFp4NvFp4.Emitted program publicEntries false
end Emit

private def byteInputsTable : Aiur.Table F :=
  { name := "MxFp4NvFp4::byte_inputs", rowType := .tuple [.field],
    rows := (List.range 256).map fun (b : Nat) => .tuple [.field (b : F)] }

private def e2m1PairsTable : Aiur.Table F :=
  { name := "MxFp4NvFp4::e2m1_pairs", rowType := .tuple [.field, .field],
    rows := (List.range 256).map fun (b : Nat) =>
      .tuple [.field ((goldilocksNat (unpackE2M1Lo b) : Nat) : F),
              .field ((goldilocksNat (unpackE2M1Hi b) : Nat) : F)] }

private def byteIdTable : Aiur.Table F :=
  { name := "MxFp4NvFp4::byte_id_out", rowType := .field,
    rows := (List.range 256).map fun (b : Nat) => .field (b : F) }

private def e8m0InputsTable : Aiur.Table F :=
  { name := "MxFp4NvFp4::e8m0_inputs", rowType := .tuple [.field],
    rows := (List.range 255).map fun (e : Nat) => .tuple [.field (e : F)] }

private def e8m0IdTable : Aiur.Table F :=
  { name := "MxFp4NvFp4::e8m0_id_out", rowType := .field,
    rows := (List.range 255).map fun (e : Nat) => .field (e : F) }

private def e4m3InputsTable : Aiur.Table F :=
  { name := "MxFp4NvFp4::e4m3_inputs", rowType := .tuple [.field],
    rows := finiteE4M3Codes.map fun (b : Nat) => .tuple [.field (b : F)] }

private def e4m3ScaledTable : Aiur.Table F :=
  { name := "MxFp4NvFp4::e4m3_scaled", rowType := .field,
    rows := finiteE4M3Codes.map fun (b : Nat) => .field ((goldilocksNat (decodeE4M3FNScaled b) : Nat) : F) }

private def shiftInputsTable : Aiur.Table F :=
  { name := "MxFp4NvFp4::shift_inputs", rowType := .tuple [.field],
    rows := (List.range 49).map fun (d : Nat) => .tuple [.field (d : F)] }

private def pow2ValsTable : Aiur.Table F :=
  { name := "MxFp4NvFp4::pow2_vals", rowType := .field,
    rows := (List.range 49).map fun (d : Nat) => .field ((2 ^ d : Nat) : F) }

private def unpackE2M1Map : Aiur.MapDecl :=
  { name := "MxFp4NvFp4::unpack_e2m1_pair", params := [("b", .field)],
    result := .tuple [.field, .field],
    input := "MxFp4NvFp4::byte_inputs", output := "MxFp4NvFp4::e2m1_pairs" }

private def checkU8Map : Aiur.MapDecl :=
  { name := "MxFp4NvFp4::check_u8", params := [("b", .field)],
    result := .field, input := "MxFp4NvFp4::byte_inputs", output := "MxFp4NvFp4::byte_id_out" }

private def checkE8M0Map : Aiur.MapDecl :=
  { name := "MxFp4NvFp4::check_e8m0", params := [("e", .field)],
    result := .field, input := "MxFp4NvFp4::e8m0_inputs", output := "MxFp4NvFp4::e8m0_id_out" }

private def decodeE4M3Map : Aiur.MapDecl :=
  { name := "MxFp4NvFp4::decode_e4m3", params := [("b", .field)],
    result := .field, input := "MxFp4NvFp4::e4m3_inputs", output := "MxFp4NvFp4::e4m3_scaled" }

private def pow2ShiftMap : Aiur.MapDecl :=
  { name := "MxFp4NvFp4::pow2_shift48", params := [("d", .field)],
    result := .field, input := "MxFp4NvFp4::shift_inputs", output := "MxFp4NvFp4::pow2_vals" }

def coreTables : Aiur.Program F := {
  functions := [],
  enums := [],
  tables := [byteInputsTable, e2m1PairsTable, byteIdTable,
             e8m0InputsTable, e8m0IdTable,
             e4m3InputsTable, e4m3ScaledTable,
             shiftInputsTable, pow2ValsTable],
  maps := [unpackE2M1Map, checkU8Map, checkE8M0Map, decodeE4M3Map, pow2ShiftMap]
}

private theorem range_input_nodup (n : Nat) (hn : n ≤ 256) :
    ((List.range n).map fun (b : Nat) => (Aiur.Value.tuple [.field (b : F)] : Aiur.Constant F)).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy h
  rw [List.mem_range] at hx hy
  simp only [Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
  have hm : modulus = 18446744069414584321 := rfl
  exact IxCCAiurZkml.natCast_inj (by omega) (by omega) h

private theorem e4m3Inputs_nodup : e4m3InputsTable.rows.Nodup := by
  unfold e4m3InputsTable finiteE4M3Codes
  apply List.Nodup.map_on _ (List.Nodup.filter _ List.nodup_range)
  intro x hx y hy h
  rw [List.mem_filter, List.mem_range] at hx hy
  simp only [Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
  have hm : modulus = 18446744069414584321 := rfl
  exact IxCCAiurZkml.natCast_inj (by omega) (by omega) h

private theorem find_byteInputs : coreTables.findTable? "MxFp4NvFp4::byte_inputs" = some byteInputsTable := rfl
private theorem find_e2m1Pairs : coreTables.findTable? "MxFp4NvFp4::e2m1_pairs" = some e2m1PairsTable := rfl
private theorem find_byteId : coreTables.findTable? "MxFp4NvFp4::byte_id_out" = some byteIdTable := rfl
private theorem find_e8m0Inputs : coreTables.findTable? "MxFp4NvFp4::e8m0_inputs" = some e8m0InputsTable := rfl
private theorem find_e8m0Id : coreTables.findTable? "MxFp4NvFp4::e8m0_id_out" = some e8m0IdTable := rfl
private theorem find_e4m3Inputs : coreTables.findTable? "MxFp4NvFp4::e4m3_inputs" = some e4m3InputsTable := rfl
private theorem find_e4m3Scaled : coreTables.findTable? "MxFp4NvFp4::e4m3_scaled" = some e4m3ScaledTable := rfl
private theorem find_shiftInputs : coreTables.findTable? "MxFp4NvFp4::shift_inputs" = some shiftInputsTable := rfl
private theorem find_pow2Vals : coreTables.findTable? "MxFp4NvFp4::pow2_vals" = some pow2ValsTable := rfl

private theorem tables_ok : ∀ t ∈ coreTables.tables, Aiur.checkTable coreTables t = .ok () := by
  intro t ht
  simp only [coreTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply Aiur.checkTable_ok_of (checkNames_fieldsOnly _ _ (by simp [FieldsOnly, byteInputsTable,
      e2m1PairsTable, byteIdTable, e8m0InputsTable, e8m0IdTable, e4m3InputsTable,
      e4m3ScaledTable, shiftInputsTable, pow2ValsTable])) (by decide +kernel)
    intro row hrow
    simp only [byteInputsTable, e2m1PairsTable, byteIdTable, e8m0InputsTable, e8m0IdTable,
      e4m3InputsTable, e4m3ScaledTable, shiftInputsTable, pow2ValsTable, List.mem_map] at hrow
    obtain ⟨_, _, rfl⟩ := hrow
    simp [Aiur.Value.type, Aiur.Value.wellFormed, byteInputsTable, e2m1PairsTable, byteIdTable,
      e8m0InputsTable, e8m0IdTable, e4m3InputsTable, e4m3ScaledTable, shiftInputsTable, pow2ValsTable]

private theorem maps_ok : ∀ m ∈ coreTables.maps, Aiur.checkMap coreTables m = .ok () := by
  intro m hm
  simp only [coreTables, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_byteInputs find_e2m1Pairs
      (by decide +kernel) (by decide +kernel)
      (by simp [byteInputsTable, e2m1PairsTable]) (range_input_nodup 256 (by decide))
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_byteInputs find_byteId
      (by decide +kernel) (by decide +kernel)
      (by simp [byteInputsTable, byteIdTable]) (range_input_nodup 256 (by decide))
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_e8m0Inputs find_e8m0Id
      (by decide +kernel) (by decide +kernel)
      (by simp [e8m0InputsTable, e8m0IdTable]) (range_input_nodup 255 (by decide))
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_e4m3Inputs find_e4m3Scaled
      (by decide +kernel) (by decide +kernel)
      (by simp [e4m3InputsTable, e4m3ScaledTable]) e4m3Inputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_shiftInputs find_pow2Vals
      (by decide +kernel) (by decide +kernel)
      (by simp [shiftInputsTable, pow2ValsTable]) (range_input_nodup 49 (by decide))

theorem coreTables_checked : Aiur.typecheck coreTables = .ok () :=
  Aiur.typecheck_ok_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tables_ok maps_ok

def source : Generic.Source F := ⟨Emitted.program, coreTables, coreTables_checked⟩
abbrev W : SourceSemantics.World F := source.world

def Matches (prepared : Modules.Prepared program) : Prop :=
  prepared.environment.source.program = Emitted.program ∧
    prepared.environment.source.tables = coreTables

theorem Matches.source_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c => rw [hs] at hp ht; simp only at hp ht; subst hp ht; rfl

theorem Matches.world_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source.world = W := by
  rw [m.source_eq]

/-! ## Section 4: Static LUT Inversion Lemmas & Direct `EvalFn` Soundness Proofs -/

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem unpack_not_fn : Emitted.program.sourceFunction? "MxFp4NvFp4::unpack_e2m1_pair" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem checkU8_not_fn : Emitted.program.sourceFunction? "MxFp4NvFp4::check_u8" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem checkE8M0_not_fn : Emitted.program.sourceFunction? "MxFp4NvFp4::check_e8m0" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem decodeE4M3_not_fn : Emitted.program.sourceFunction? "MxFp4NvFp4::decode_e4m3" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem pow2Shift_not_fn : Emitted.program.sourceFunction? "MxFp4NvFp4::pow2_shift48" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_e2m1_dot_block16 :
    Emitted.program.sourceFunction? "MxFp4NvFp4::e2m1_dot_block16" =
      some { types := [],
             params := Emitted.MxFp4NvFp4.e2m1_dot_block16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MxFp4NvFp4.e2m1_dot_block16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MxFp4NvFp4.e2m1_dot_block16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_nvfp4_block16 :
    Emitted.program.sourceFunction? "MxFp4NvFp4::nvfp4_block16" =
      some { types := [],
             params := Emitted.MxFp4NvFp4.nvfp4_block16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MxFp4NvFp4.nvfp4_block16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MxFp4NvFp4.nvfp4_block16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_e2m1_dot_block32 :
    Emitted.program.sourceFunction? "MxFp4NvFp4::e2m1_dot_block32" =
      some { types := [],
             params := Emitted.MxFp4NvFp4.e2m1_dot_block32.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MxFp4NvFp4.e2m1_dot_block32.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MxFp4NvFp4.e2m1_dot_block32) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_mxfp4_block32_flush :
    Emitted.program.sourceFunction? "MxFp4NvFp4::mxfp4_block32_flush" =
      some { types := [],
             params := Emitted.MxFp4NvFp4.mxfp4_block32_flush.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MxFp4NvFp4.mxfp4_block32_flush.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MxFp4NvFp4.mxfp4_block32_flush) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

theorem lookup_unpackE2M1_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "MxFp4NvFp4::unpack_e2m1_pair" [v] = .ok row) :
    ∃ b : UInt8, v = .field (b.toNat : F) ∧
      (row.toValue : SourceValue F) =
        .tuple [.field (unpackE2M1Lo b.toNat : F), .field (unpackE2M1Hi b.toNat : F)] := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "MxFp4NvFp4::unpack_e2m1_pair" = some unpackE2M1Map := by
    decide +kernel
  change coreTables.findMap? "MxFp4NvFp4::unpack_e2m1_pair" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows unpackE2M1Map = byteInputsTable.rows.zip e2m1PairsTable.rows := by
    simp [Aiur.Program.mapRows, show unpackE2M1Map.input = "MxFp4NvFp4::byte_inputs" from rfl,
      show unpackE2M1Map.output = "MxFp4NvFp4::e2m1_pairs" from rfl, find_byteInputs, find_e2m1Pairs]
  change (key, row) ∈ coreTables.mapRows unpackE2M1Map at mem
  rw [hrows] at mem
  simp only [byteInputsTable, e2m1PairsTable] at mem
  obtain ⟨b, hb, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hb
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  set bu : UInt8 := UInt8.ofNat b
  have hbu : bu.toNat = b := by simp [bu, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]
  have hlo := unpackE2M1Lo_bounds b
  have hhi := unpackE2M1Hi_bounds b
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  refine ⟨bu, by rw [hbu]; exact hv.symm, ?_⟩
  rw [hbu]
  simp only [Constant.toValue, Value.mapAddress, List.map]
  rw [goldilocksNat_cast (by omega) (by omega), goldilocksNat_cast (by omega) (by omega)]

theorem lookup_checkU8_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "MxFp4NvFp4::check_u8" [v] = .ok row) :
    ∃ n : Nat, n < 256 ∧ v = .field (n : F) ∧ (row.toValue : SourceValue F) = .field (n : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "MxFp4NvFp4::check_u8" = some checkU8Map := by decide +kernel
  change coreTables.findMap? "MxFp4NvFp4::check_u8" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows checkU8Map = byteInputsTable.rows.zip byteIdTable.rows := by
    simp [Aiur.Program.mapRows, show checkU8Map.input = "MxFp4NvFp4::byte_inputs" from rfl,
      show checkU8Map.output = "MxFp4NvFp4::byte_id_out" from rfl, find_byteInputs, find_byteId]
  change (key, row) ∈ coreTables.mapRows checkU8Map at mem
  rw [hrows] at mem
  simp only [byteInputsTable, byteIdTable] at mem
  obtain ⟨n, hn, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hn
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨n, hn, hv.symm, by simp [Constant.toValue, Value.mapAddress]⟩

theorem lookup_checkE8M0_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "MxFp4NvFp4::check_e8m0" [v] = .ok row) :
    ∃ e : UInt8, isValidE8M0 e ∧ v = .field (e.toNat : F) ∧
      (row.toValue : SourceValue F) = .field (e.toNat : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "MxFp4NvFp4::check_e8m0" = some checkE8M0Map := by decide +kernel
  change coreTables.findMap? "MxFp4NvFp4::check_e8m0" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows checkE8M0Map = e8m0InputsTable.rows.zip e8m0IdTable.rows := by
    simp [Aiur.Program.mapRows, show checkE8M0Map.input = "MxFp4NvFp4::e8m0_inputs" from rfl,
      show checkE8M0Map.output = "MxFp4NvFp4::e8m0_id_out" from rfl, find_e8m0Inputs, find_e8m0Id]
  change (key, row) ∈ coreTables.mapRows checkE8M0Map at mem
  rw [hrows] at mem
  simp only [e8m0InputsTable, e8m0IdTable] at mem
  obtain ⟨n, hn, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hn
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  set eu : UInt8 := UInt8.ofNat n
  have heu : eu.toNat = n := by simp [eu, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 256)]
  have hval : isValidE8M0 eu := by
    intro hff
    have htn := congrArg UInt8.toNat hff
    have h255 : (0xFF : UInt8).toNat = 255 := rfl
    rw [heu, h255] at htn; omega
  exact ⟨eu, hval, by rw [heu]; exact hv.symm, by rw [heu]; simp [Constant.toValue, Value.mapAddress]⟩

theorem lookup_decodeE4M3_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "MxFp4NvFp4::decode_e4m3" [v] = .ok row) :
    ∃ b : UInt8, isFiniteE4M3 b ∧ v = .field (b.toNat : F) ∧
      (row.toValue : SourceValue F) = .field (decodeE4M3FNScaled b.toNat : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "MxFp4NvFp4::decode_e4m3" = some decodeE4M3Map := by decide +kernel
  change coreTables.findMap? "MxFp4NvFp4::decode_e4m3" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows decodeE4M3Map = e4m3InputsTable.rows.zip e4m3ScaledTable.rows := by
    simp [Aiur.Program.mapRows, show decodeE4M3Map.input = "MxFp4NvFp4::e4m3_inputs" from rfl,
      show decodeE4M3Map.output = "MxFp4NvFp4::e4m3_scaled" from rfl, find_e4m3Inputs, find_e4m3Scaled]
  change (key, row) ∈ coreTables.mapRows decodeE4M3Map at mem
  rw [hrows] at mem
  simp only [e4m3InputsTable, e4m3ScaledTable] at mem
  obtain ⟨n, hn, hkr⟩ := mem_zip_map_iff.mp mem
  simp only [finiteE4M3Codes, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hn
  obtain ⟨hn256, h127, h255⟩ := hn
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  set bu : UInt8 := UInt8.ofNat n
  have hbu : bu.toNat = n := by simp [bu, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn256]
  have hfin : isFiniteE4M3 bu := by
    constructor <;> intro heq <;> have htn := congrArg UInt8.toNat heq <;> rw [hbu] at htn
    · exact h127 htn
    · exact h255 htn
  have hbd := decodeE4M3FNScaled_bounds hfin
  rw [hbu] at hbd
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  refine ⟨bu, hfin, by rw [hbu]; exact hv.symm, ?_⟩
  rw [hbu]; simp only [Constant.toValue, Value.mapAddress]
  rw [goldilocksNat_cast (by omega) (by omega)]

theorem lookup_pow2Shift48_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "MxFp4NvFp4::pow2_shift48" [v] = .ok row) :
    ∃ d : Nat, d ≤ 48 ∧ v = .field (d : F) ∧
      (row.toValue : SourceValue F) = .field ((2 ^ d : Nat) : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "MxFp4NvFp4::pow2_shift48" = some pow2ShiftMap := by decide +kernel
  change coreTables.findMap? "MxFp4NvFp4::pow2_shift48" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows pow2ShiftMap = shiftInputsTable.rows.zip pow2ValsTable.rows := by
    simp [Aiur.Program.mapRows, show pow2ShiftMap.input = "MxFp4NvFp4::shift_inputs" from rfl,
      show pow2ShiftMap.output = "MxFp4NvFp4::pow2_vals" from rfl, find_shiftInputs, find_pow2Vals]
  change (key, row) ∈ coreTables.mapRows pow2ShiftMap at mem
  rw [hrows] at mem
  simp only [shiftInputsTable, pow2ValsTable] at mem
  obtain ⟨d, hd, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hd
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨d, by omega, hv.symm, by simp [Constant.toValue, Value.mapAddress]⟩

/-- **Negative Control Theorem**: `check_e8m0` rejects `0xFF` (`255`) fail-closed,
matching `IxCC/IxNN/Quant.lean`'s `mxE8M0ToF32?_rejects_0xFF`! -/
theorem check_e8m0_rejects_0xFF {r : SourceValue F} {h h' : Heap F} :
    ¬ EvalFn W "MxFp4NvFp4::check_e8m0" [.field (255 : F)] h r h' := by
  intro ev
  obtain ⟨row, hLook, _, _⟩ := evalFn_map_lookup_inv checkE8M0_not_fn ev
  obtain ⟨e, hval, hEq, _⟩ := lookup_checkE8M0_inv hLook
  have hnat := IxCCAiurZkml.natCast_inj (a := 255) (b := e.toNat) (by decide)
    (Nat.lt_trans e.toNat_lt (by decide)) (Value.field.inj hEq)
  exact hval (UInt8.toNat_inj.mp hnat.symm)

/-- **Negative Control Theorem**: `decode_e4m3` rejects `0x7F` and `0xFF` NaNs fail-closed! -/
theorem decode_e4m3_rejects_nan (x : F) (hnan : x = (127 : F) ∨ x = (255 : F))
    {r : SourceValue F} {h h' : Heap F} :
    ¬ EvalFn W "MxFp4NvFp4::decode_e4m3" [.field x] h r h' := by
  intro ev
  obtain ⟨row, hLook, _, _⟩ := evalFn_map_lookup_inv decodeE4M3_not_fn ev
  obtain ⟨b, hfin, hEq, _⟩ := lookup_decodeE4M3_inv hLook
  rcases hnan with rfl | rfl
  · have hnat := IxCCAiurZkml.natCast_inj (a := 127) (b := b.toNat) (by decide)
      (Nat.lt_trans b.toNat_lt (by decide)) (Value.field.inj hEq)
    exact hfin.1 (UInt8.toNat_inj.mp hnat.symm)
  · have hnat := IxCCAiurZkml.natCast_inj (a := 255) (b := b.toNat) (by decide)
      (Nat.lt_trans b.toNat_lt (by decide)) (Value.field.inj hEq)
    exact hfin.2 (UInt8.toNat_inj.mp hnat.symm)

/-! ### Direct `EvalFn` Proofs for `e2m1_dot_block16`, `nvfp4_block16`, `e2m1_dot_block32`, `mxfp4_block32_flush` -/

private theorem apply_computes {locs : Environment F Nat} {e : Generic.Expr F} {u : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr W [] locs e h r h') (hc : ComputesAt W h locs e u) :
    r = .field u ∧ h' = h := hc r h' ev

private theorem matchPattern_pair_bind (u v : String) (x y : SourceValue F) (h : Heap F) :
    W.matchPattern [] h (.tuple [.bind u, .bind v]) (.tuple [x, y]) =
      .ok (some [(u, x), (v, y)]) := by
  simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]

private theorem step_let_unpack_e2m1 {locs : Environment F Nat} {arrNm uNm vNm : String}
    {xs : List F} {i : Nat} {xv : F} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (harr : locs.find? (·.1 == arrNm) = some (arrNm, .tuple (xs.map Value.field)))
    (hi : xs[i]? = some xv)
    (ev : EvalExpr W [] locs
      (.letValue (.tuple [.bind uNm, .bind vNm])
        (.call "MxFp4NvFp4::unpack_e2m1_pair" (some []) [.index (.var arrNm) i]) rest) h r h') :
    ∃ bu : UInt8, xv = (bu.toNat : F) ∧
      EvalExpr W []
        ((uNm, .field (unpackE2M1Lo bu.toNat : F)) ::
         (vNm, .field (unpackE2M1Hi bu.toNat : F)) :: locs) rest h r h' := by
  obtain ⟨_, m1, _, hC, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m1', hA, hFn⟩ := hC.call_inv
  obtain ⟨v0, _, m0', rfl, hIdx, hNil⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) harr hi v0 m0' hIdx; subst m0'
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, rfl, hm1⟩ := evalFn_map_lookup_inv unpack_not_fn hFn; subst m1
  obtain ⟨bu, hxv, hRow⟩ := lookup_unpackE2M1_inv hLook
  rw [hRow, matchPattern_pair_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  exact ⟨bu, Value.field.inj hxv, body⟩

/-- Exact `EvalFn` soundness of `MxFp4NvFp4::e2m1_dot_block16`. -/
theorem e2m1_dot_block16_eval_sound {xws xas : List F}
    (hwLen : xws.length = 8) (haLen : xas.length = 8)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "MxFp4NvFp4::e2m1_dot_block16"
      [.tuple (xws.map Value.field), .tuple (xas.map Value.field)] h r h') :
    ∃ ws as : List UInt8, ws.length = 8 ∧ as.length = 8 ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧ xas = as.map (fun u => (u.toNat : F)) ∧
      r = .field (e2m1DotZ ws as : F) ∧ h' = h := by
  rcases xws with _ | ⟨xw0, _ | ⟨xw1, _ | ⟨xw2, _ | ⟨xw3, _ | ⟨xw4, _ | ⟨xw5, _ | ⟨xw6, _ | ⟨xw7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hwLen
  rcases xas with _ | ⟨xa0, _ | ⟨xa1, _ | ⟨xa2, _ | ⟨xa3, _ | ⟨xa4, _ | ⟨xa5, _ | ⟨xa6, _ | ⟨xa7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at haLen
  have body := EvalFn.function_inv find_e2m1_dot_block16 (by decide +kernel) ev
  dsimp only [Emitted.MxFp4NvFp4.e2m1_dot_block16] at body
  set wsL : List F := [xw0, xw1, xw2, xw3, xw4, xw5, xw6, xw7]
  set asL : List F := [xa0, xa1, xa2, xa3, xa4, xa5, xa6, xa7]
  change EvalExpr W [] [("w", .tuple (wsL.map Value.field)),
    ("a", .tuple (asL.map Value.field))] _ h r h' at body
  obtain ⟨w0, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "w") (i := 0) rfl rfl body
  obtain ⟨a0, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "a") (i := 0) rfl rfl body
  obtain ⟨w1, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "w") (i := 1) rfl rfl body
  obtain ⟨a1, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "a") (i := 1) rfl rfl body
  obtain ⟨w2, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "w") (i := 2) rfl rfl body
  obtain ⟨a2, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "a") (i := 2) rfl rfl body
  obtain ⟨w3, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "w") (i := 3) rfl rfl body
  obtain ⟨a3, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "a") (i := 3) rfl rfl body
  obtain ⟨w4, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "w") (i := 4) rfl rfl body
  obtain ⟨a4, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "a") (i := 4) rfl rfl body
  obtain ⟨w5, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "w") (i := 5) rfl rfl body
  obtain ⟨a5, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "a") (i := 5) rfl rfl body
  obtain ⟨w6, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "w") (i := 6) rfl rfl body
  obtain ⟨a6, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "a") (i := 6) rfl rfl body
  obtain ⟨w7, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "w") (i := 7) rfl rfl body
  obtain ⟨a7, rfl, body⟩ := step_let_unpack_e2m1 (arrNm := "a") (i := 7) rfl rfl body
  obtain ⟨rfl, rfl⟩ := apply_computes body
    (computes_add
      (computes_add
        (computes_add
          (computes_add
            (computes_add
              (computes_add
                (computes_add
                  (computes_add
                    (computes_add
                      (computes_add
                        (computes_add
                          (computes_add
                            (computes_add
                              (computes_add
                                (computes_add
                                  (computes_mul (computes_var (n := "wu0") rfl) (computes_var (n := "au0") rfl))
                                  (computes_mul (computes_var (n := "wv0") rfl) (computes_var (n := "av0") rfl)))
                                (computes_mul (computes_var (n := "wu1") rfl) (computes_var (n := "au1") rfl)))
                              (computes_mul (computes_var (n := "wv1") rfl) (computes_var (n := "av1") rfl)))
                            (computes_mul (computes_var (n := "wu2") rfl) (computes_var (n := "au2") rfl)))
                          (computes_mul (computes_var (n := "wv2") rfl) (computes_var (n := "av2") rfl)))
                        (computes_mul (computes_var (n := "wu3") rfl) (computes_var (n := "au3") rfl)))
                      (computes_mul (computes_var (n := "wv3") rfl) (computes_var (n := "av3") rfl)))
                    (computes_mul (computes_var (n := "wu4") rfl) (computes_var (n := "au4") rfl)))
                  (computes_mul (computes_var (n := "wv4") rfl) (computes_var (n := "av4") rfl)))
                (computes_mul (computes_var (n := "wu5") rfl) (computes_var (n := "au5") rfl)))
              (computes_mul (computes_var (n := "wv5") rfl) (computes_var (n := "av5") rfl)))
            (computes_mul (computes_var (n := "wu6") rfl) (computes_var (n := "au6") rfl)))
          (computes_mul (computes_var (n := "wv6") rfl) (computes_var (n := "av6") rfl)))
        (computes_mul (computes_var (n := "wu7") rfl) (computes_var (n := "au7") rfl)))
      (computes_mul (computes_var (n := "wv7") rfl) (computes_var (n := "av7") rfl)))
  refine ⟨[w0, w1, w2, w3, w4, w5, w6, w7], [a0, a1, a2, a3, a4, a5, a6, a7],
    rfl, rfl, rfl, rfl, ?_, rfl⟩
  congr 1
  simp only [e2m1DotZ, Int.cast_add, Int.cast_mul, add_zero, add_assoc]

/-- Exact `EvalFn` soundness of Blackwell `MxFp4NvFp4::nvfp4_block16`. -/
theorem nvfp4_block16_eval_sound {acc xsw xsa : F} {xws xas : List F}
    (hwLen : xws.length = 8) (haLen : xas.length = 8)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "MxFp4NvFp4::nvfp4_block16"
      [.field acc, .tuple (xws.map Value.field), .tuple (xas.map Value.field),
       .field xsw, .field xsa] h r h') :
    ∃ (ws as : List UInt8) (sw sa : UInt8),
      ws.length = 8 ∧ as.length = 8 ∧ isFiniteE4M3 sw ∧ isFiniteE4M3 sa ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧ xas = as.map (fun u => (u.toNat : F)) ∧
      xsw = (sw.toNat : F) ∧ xsa = (sa.toNat : F) ∧
      r = .field (acc + (nvfp4BlockZ ws as sw sa : F)) ∧ h' = h := by
  have body := EvalFn.function_inv find_nvfp4_block16 (by decide +kernel) ev
  dsimp only [Emitted.MxFp4NvFp4.nvfp4_block16] at body
  -- let d16 = e2m1_dot_block16(w, a)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v0, vs1', m0', rfl, hVar0, hA1'⟩ := hA1.cons_inv
  obtain ⟨hl0, hm0'⟩ := hVar0.var_inv; subst m0'
  change some ("w", .tuple (xws.map Value.field)) = some ("w", v0) at hl0; cases hl0
  obtain ⟨v1, _, m1'', rfl, hVar1, hNil1⟩ := hA1'.cons_inv
  obtain ⟨hl1, hm1''⟩ := hVar1.var_inv; subst m1''
  change some ("a", .tuple (xas.map Value.field)) = some ("a", v1) at hl1; cases hl1
  obtain ⟨rfl, hm1'⟩ := hNil1.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hF1
  obtain ⟨ws, as, hw8, ha8, hmw, hma, rfl, hm1⟩ := e2m1_dot_block16_eval_sound hwLen haLen hF1
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  -- let scale = decode_e4m3(sw) * decode_e4m3(sa)
  obtain ⟨_, m2, _, hMul, hM2, body⟩ := body.letValue_inv
  obtain ⟨sx, sy, m2', hSw, hSa, hop⟩ := hMul.binary_inv
  obtain ⟨vsW, mW', hAW, hFW⟩ := hSw.call_inv
  obtain ⟨vW, _, mW'', rfl, hVW, hNW⟩ := hAW.cons_inv
  obtain ⟨rfl, hmW''⟩ := computes_var (world := W) (h := h) (n := "sw") rfl vW mW'' hVW; subst mW''
  obtain ⟨rfl, hmW'⟩ := hNW.nil_inv; subst mW'
  simp only [instanceName_plain_some] at hFW
  obtain ⟨rowW, hLW, rfl, hm2'⟩ := evalFn_map_lookup_inv decodeE4M3_not_fn hFW; subst m2'
  obtain ⟨sw, hfW, hxsw, hRW⟩ := lookup_decodeE4M3_inv hLW
  obtain ⟨vsA, mA', hAA, hFA⟩ := hSa.call_inv
  obtain ⟨vA, _, mA'', rfl, hVA, hNA⟩ := hAA.cons_inv
  obtain ⟨rfl, hmA''⟩ := computes_var (world := W) (h := h) (n := "sa") rfl vA mA'' hVA; subst mA''
  obtain ⟨rfl, hmA'⟩ := hNA.nil_inv; subst mA'
  simp only [instanceName_plain_some] at hFA
  obtain ⟨rowA, hLA, rfl, hm2⟩ := evalFn_map_lookup_inv decodeE4M3_not_fn hFA; subst m2
  obtain ⟨sa, hfA, hxsa, hRA⟩ := lookup_decodeE4M3_inv hLA
  rw [hRW, hRA] at hop
  simp only [evalBinOp, Except.ok.injEq] at hop
  rw [← hop, matchPattern_bind] at hM2; cases hM2
  simp only [List.cons_append, List.nil_append] at body
  -- acc + d16 * scale
  obtain ⟨rfl, rfl⟩ := apply_computes body
    (computes_add (computes_var (n := "acc") rfl)
      (computes_mul (computes_var (n := "d16") rfl) (computes_var (n := "scale") rfl)))
  refine ⟨ws, as, sw, sa, hw8, ha8, hfW, hfA, hmw, hma,
    Value.field.inj hxsw, Value.field.inj hxsa, ?_, rfl⟩
  congr 1; unfold nvfp4BlockZ; simp only [Int.cast_mul]

/-- Helper: evaluate an 8-element slice `[arr[i0], ..., arr[i7]]`. -/
private theorem eval_array8_idx {locs : Environment F Nat} {nm : String} {xs : List F}
    {i0 i1 i2 i3 i4 i5 i6 i7 : Nat} {v0 v1 v2 v3 v4 v5 v6 v7 : F}
    {h h' : Heap F} {r : SourceValue F}
    (hnm : locs.find? (·.1 == nm) = some (nm, .tuple (xs.map Value.field)))
    (h0 : xs[i0]? = some v0) (h1 : xs[i1]? = some v1)
    (h2 : xs[i2]? = some v2) (h3 : xs[i3]? = some v3)
    (h4 : xs[i4]? = some v4) (h5 : xs[i5]? = some v5)
    (h6 : xs[i6]? = some v6) (h7 : xs[i7]? = some v7)
    (ev : EvalExpr W [] locs (.array [
      .index (.var nm) i0, .index (.var nm) i1, .index (.var nm) i2, .index (.var nm) i3,
      .index (.var nm) i4, .index (.var nm) i5, .index (.var nm) i6, .index (.var nm) i7]) h r h') :
    r = .tuple [.field v0, .field v1, .field v2, .field v3,
                .field v4, .field v5, .field v6, .field v7] ∧ h' = h := by
  obtain ⟨vs, hArgs, rfl⟩ := ev.array_inv
  obtain ⟨a0, _, m0, rfl, e0, hArgs⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0⟩ := computes_idx_field (world := W) (h := h) hnm h0 a0 m0 e0; subst m0
  obtain ⟨a1, _, m1, rfl, e1, hArgs⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm1⟩ := computes_idx_field (world := W) (h := h) hnm h1 a1 m1 e1; subst m1
  obtain ⟨a2, _, m2, rfl, e2, hArgs⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm2⟩ := computes_idx_field (world := W) (h := h) hnm h2 a2 m2 e2; subst m2
  obtain ⟨a3, _, m3, rfl, e3, hArgs⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm3⟩ := computes_idx_field (world := W) (h := h) hnm h3 a3 m3 e3; subst m3
  obtain ⟨a4, _, m4, rfl, e4, hArgs⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm4⟩ := computes_idx_field (world := W) (h := h) hnm h4 a4 m4 e4; subst m4
  obtain ⟨a5, _, m5, rfl, e5, hArgs⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm5⟩ := computes_idx_field (world := W) (h := h) hnm h5 a5 m5 e5; subst m5
  obtain ⟨a6, _, m6, rfl, e6, hArgs⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm6⟩ := computes_idx_field (world := W) (h := h) hnm h6 a6 m6 e6; subst m6
  obtain ⟨a7, _, m7, rfl, e7, hNil⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm7⟩ := computes_idx_field (world := W) (h := h) hnm h7 a7 m7 e7; subst m7
  obtain ⟨rfl, rfl⟩ := hNil.nil_inv
  exact ⟨rfl, rfl⟩

/-- Exact `EvalFn` soundness of `MxFp4NvFp4::e2m1_dot_block32`. -/
theorem e2m1_dot_block32_eval_sound {xws xas : List F}
    (hwLen : xws.length = 16) (haLen : xas.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "MxFp4NvFp4::e2m1_dot_block32"
      [.tuple (xws.map Value.field), .tuple (xas.map Value.field)] h r h') :
    ∃ ws as : List UInt8, ws.length = 16 ∧ as.length = 16 ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧ xas = as.map (fun u => (u.toNat : F)) ∧
      r = .field (e2m1DotZ ws as : F) ∧ h' = h := by
  rcases xws with _ | ⟨xw0, _ | ⟨xw1, _ | ⟨xw2, _ | ⟨xw3, _ | ⟨xw4, _ | ⟨xw5, _ | ⟨xw6, _ | ⟨xw7,
    _ | ⟨xw8, _ | ⟨xw9, _ | ⟨xw10, _ | ⟨xw11, _ | ⟨xw12, _ | ⟨xw13, _ | ⟨xw14, _ | ⟨xw15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hwLen
  rcases xas with _ | ⟨xa0, _ | ⟨xa1, _ | ⟨xa2, _ | ⟨xa3, _ | ⟨xa4, _ | ⟨xa5, _ | ⟨xa6, _ | ⟨xa7,
    _ | ⟨xa8, _ | ⟨xa9, _ | ⟨xa10, _ | ⟨xa11, _ | ⟨xa12, _ | ⟨xa13, _ | ⟨xa14, _ | ⟨xa15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at haLen
  have body := EvalFn.function_inv find_e2m1_dot_block32 (by decide +kernel) ev
  dsimp only [Emitted.MxFp4NvFp4.e2m1_dot_block32] at body
  set wsL : List F := [xw0, xw1, xw2, xw3, xw4, xw5, xw6, xw7, xw8, xw9, xw10, xw11, xw12, xw13, xw14, xw15]
  set asL : List F := [xa0, xa1, xa2, xa3, xa4, xa5, xa6, xa7, xa8, xa9, xa10, xa11, xa12, xa13, xa14, xa15]
  change EvalExpr W [] [("w", .tuple (wsL.map Value.field)),
    ("a", .tuple (asL.map Value.field))] _ h r h' at body
  -- d0 = e2m1_dot_block16(w[0..7], a[0..7])
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v0, _, m0', rfl, hArr0, hA1'⟩ := hA1.cons_inv
  obtain ⟨rfl, hm0'⟩ := eval_array8_idx (nm := "w") rfl rfl rfl rfl rfl rfl rfl rfl rfl hArr0; subst m0'
  obtain ⟨v1, _, m1'', rfl, hArr1, hNil1⟩ := hA1'.cons_inv
  obtain ⟨rfl, hm1''⟩ := eval_array8_idx (nm := "a") rfl rfl rfl rfl rfl rfl rfl rfl rfl hArr1; subst m1''
  obtain ⟨rfl, hm1'⟩ := hNil1.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hF1
  obtain ⟨ws0, as0, hws0, has0, hmw0, hma0, rfl, hm1⟩ :=
    e2m1_dot_block16_eval_sound (xws := [xw0, xw1, xw2, xw3, xw4, xw5, xw6, xw7])
      (xas := [xa0, xa1, xa2, xa3, xa4, xa5, xa6, xa7]) rfl rfl hF1
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  -- d1 = e2m1_dot_block16(w[8..15], a[8..15])
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hArr2, hA2'⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2''⟩ := eval_array8_idx (nm := "w") rfl rfl rfl rfl rfl rfl rfl rfl rfl hArr2; subst m2''
  obtain ⟨v3, _, m3'', rfl, hArr3, hNil2⟩ := hA2'.cons_inv
  obtain ⟨rfl, hm3''⟩ := eval_array8_idx (nm := "a") rfl rfl rfl rfl rfl rfl rfl rfl rfl hArr3; subst m3''
  obtain ⟨rfl, hm2'⟩ := hNil2.nil_inv; subst m2'
  simp only [instanceName_plain_some] at hF2
  obtain ⟨ws1, as1, hws1, has1, hmw1, hma1, rfl, hm2⟩ :=
    e2m1_dot_block16_eval_sound (xws := [xw8, xw9, xw10, xw11, xw12, xw13, xw14, xw15])
      (xas := [xa8, xa9, xa10, xa11, xa12, xa13, xa14, xa15]) rfl rfl hF2
  subst m2
  rw [matchPattern_bind] at hM2; cases hM2
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := apply_computes body
    (computes_add (computes_var (n := "d0") rfl) (computes_var (n := "d1") rfl))
  refine ⟨ws0 ++ ws1, as0 ++ as1, by simp [hws0, hws1], by simp [has0, has1], ?_, ?_, ?_, rfl⟩
  · change [xw0, xw1, xw2, xw3, xw4, xw5, xw6, xw7] ++ [xw8, xw9, xw10, xw11, xw12, xw13, xw14, xw15] = _
    rw [List.map_append, hmw0, hmw1]
  · change [xa0, xa1, xa2, xa3, xa4, xa5, xa6, xa7] ++ [xa8, xa9, xa10, xa11, xa12, xa13, xa14, xa15] = _
    rw [List.map_append, hma0, hma1]
  · congr 1; rw [e2m1DotZ_append (by omega), Int.cast_add]

private theorem step_let_check_u8_part {locs : Environment F Nat} {xs : List F} {i : Nat} {xi : F}
    {nm : String} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hp : locs.find? (·.1 == "parts") = some ("parts", .tuple (xs.map Value.field)))
    (hi : xs[i]? = some xi)
    (ev : EvalExpr W [] locs
      (.letValue (.bind nm)
        (.call "MxFp4NvFp4::check_u8" (some []) [.index (.var "parts") i]) rest) h r h') :
    ∃ n : Nat, n < 256 ∧ xi = (n : F) ∧
      EvalExpr W [] ((nm, .field (n : F)) :: locs) rest h r h' := by
  obtain ⟨_, m1, _, hC, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m1', hA, hFn⟩ := hC.call_inv
  obtain ⟨v0, _, m0', rfl, hIdx, hNil⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) hp hi v0 m0' hIdx; subst m0'
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, rfl, hm1⟩ := evalFn_map_lookup_inv checkU8_not_fn hFn; subst m1
  obtain ⟨n, hn, hxi, hRow⟩ := lookup_checkU8_inv hLook
  rw [hRow, matchPattern_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  exact ⟨n, hn, Value.field.inj hxi, body⟩

/-- Exact `EvalFn` soundness of `MxFp4NvFp4::mxfp4_block32_flush`:
Enforces `ew, ea ≠ 0xFF`, `delta = ew + ea - e_base ∈ [0, 48]`, `newLo ∈ [0, 2^48 - 1]`,
`carry ∈ [-4609, 7934]`, and exact 2-limb integer accumulation when `accLo ∈ [0, 2^48 - 1]`. -/
theorem mxfp4_block32_flush_eval_sound {accLoZ accHiZ : Int} {accLoF accHiF xew xea xeBase : F}
    {xws xas : List F} (hwLen : xws.length = 16) (haLen : xas.length = 16)
    (hAccLoEq : accLoF = (accLoZ : F)) (hAccHiEq : accHiF = (accHiZ : F))
    (hAccLoRng : 0 ≤ accLoZ ∧ accLoZ < limbRadix)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "MxFp4NvFp4::mxfp4_block32_flush"
      [.field accLoF, .field accHiF, .tuple (xws.map Value.field), .tuple (xas.map Value.field),
       .field xew, .field xea, .field xeBase] h r h') :
    ∃ (ws as : List UInt8) (ew ea : UInt8) (delta : Nat) (newLoZ carryZ : Int),
      ws.length = 16 ∧ as.length = 16 ∧
      isValidE8M0 ew ∧ isValidE8M0 ea ∧ delta ≤ 48 ∧
      ((ew.toNat : F) + (ea.toNat : F) - xeBase = (delta : F)) ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧ xas = as.map (fun u => (u.toNat : F)) ∧
      xew = (ew.toNat : F) ∧ xea = (ea.toNat : F) ∧
      0 ≤ newLoZ ∧ newLoZ < limbRadix ∧
      -(4609 : Int) ≤ carryZ ∧ carryZ ≤ 7934 ∧
      eval2Limb newLoZ (accHiZ + carryZ) =
        eval2Limb accLoZ accHiZ + mxfp4BlockShiftedZ ws as delta ∧
      r = .tuple [.field (newLoZ : F), .field ((accHiZ + carryZ : Int) : F)] ∧ h' = h := by
  subst hAccLoEq hAccHiEq
  have body := EvalFn.function_inv find_mxfp4_block32_flush (by decide +kernel) ev
  dsimp only [Emitted.MxFp4NvFp4.mxfp4_block32_flush] at body
  -- ew_ok = check_e8m0(ew)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1'', rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1''⟩ := computes_var (world := W) (h := h) (n := "ew") rfl v1 m1'' hV1; subst m1''
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hF1
  obtain ⟨row1, hL1, rfl, hm1⟩ := evalFn_map_lookup_inv checkE8M0_not_fn hF1; subst m1
  obtain ⟨ew, hewVal, hxew, hR1⟩ := lookup_checkE8M0_inv hL1
  rw [hR1, matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  -- ea_ok = check_e8m0(ea)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) (n := "ea") rfl v2 m2'' hV2; subst m2''
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  simp only [instanceName_plain_some] at hF2
  obtain ⟨row2, hL2, rfl, hm2⟩ := evalFn_map_lookup_inv checkE8M0_not_fn hF2; subst m2
  obtain ⟨ea, heaVal, hxea, hR2⟩ := lookup_checkE8M0_inv hL2
  rw [hR2, matchPattern_bind] at hM2; cases hM2
  simp only [List.cons_append, List.nil_append] at body
  -- shift = pow2_shift48(ew_ok + ea_ok - e_base)
  obtain ⟨_, m3, _, hC3, hM3, body⟩ := body.letValue_inv
  obtain ⟨vs3, m3', hA3, hF3⟩ := hC3.call_inv
  obtain ⟨v3, _, m3'', rfl, hV3, hN3⟩ := hA3.cons_inv
  obtain ⟨rfl, hm3''⟩ := apply_computes hV3
    (computes_sub (computes_add (computes_var (n := "ew_ok") rfl) (computes_var (n := "ea_ok") rfl))
      (computes_var (n := "e_base") rfl))
  subst m3''
  obtain ⟨rfl, hm3'⟩ := hN3.nil_inv; subst m3'
  simp only [instanceName_plain_some] at hF3
  obtain ⟨row3, hL3, rfl, hm3⟩ := evalFn_map_lookup_inv pow2Shift_not_fn hF3; subst m3
  obtain ⟨delta, hdelta, hDeltaEq, hR3⟩ := lookup_pow2Shift48_inv hL3
  rw [hR3, matchPattern_bind] at hM3; cases hM3
  simp only [List.cons_append, List.nil_append] at body
  -- d32 = e2m1_dot_block32(w, a)
  obtain ⟨_, m4, _, hC4, hM4, body⟩ := body.letValue_inv
  obtain ⟨vs4, m4', hA4, hF4⟩ := hC4.call_inv
  obtain ⟨vW, _, mW', rfl, hVW, hA4'⟩ := hA4.cons_inv
  obtain ⟨hlW, hmW'⟩ := hVW.var_inv; subst mW'
  change some ("w", .tuple (xws.map Value.field)) = some ("w", vW) at hlW; cases hlW
  obtain ⟨vA, _, mA', rfl, hVA, hN4⟩ := hA4'.cons_inv
  obtain ⟨hlA, hmA'⟩ := hVA.var_inv; subst mA'
  change some ("a", .tuple (xas.map Value.field)) = some ("a", vA) at hlA; cases hlA
  obtain ⟨rfl, hm4'⟩ := hN4.nil_inv; subst m4'
  simp only [instanceName_plain_some] at hF4
  obtain ⟨ws, as, hw16, ha16, hmw, hma, rfl, hm4⟩ := e2m1_dot_block32_eval_sound hwLen haLen hF4
  subst m4
  rw [matchPattern_bind] at hM4; cases hM4
  simp only [List.cons_append, List.nil_append] at body
  -- raw = acc_lo + d32 * shift
  obtain ⟨rawV, m5, _, hRaw, hM5, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm5⟩ := apply_computes hRaw
    (computes_add (computes_var (n := "acc_lo") rfl)
      (computes_mul (computes_var (n := "d32") rfl) (computes_var (n := "shift") rfl)))
  subst m5
  rw [matchPattern_bind] at hM5; cases hM5
  simp only [List.cons_append, List.nil_append] at body
  -- parts = hint::<[Field; 8]>("mxfp4.flush", raw)
  obtain ⟨partsV, m6, _, hHint, hM6, body⟩ := body.letValue_inv
  rw [Generic.SourceSemantics.evalExpr_hint_iff] at hHint
  obtain ⟨_, cParts, hKey, hTyped, rfl⟩ := hHint
  obtain ⟨_, hm6⟩ := hKey.var_inv; subst m6
  simp only [source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst,
    Generic.Ty.toCore, List.replicate] at hTyped
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hcParts⟩ := constant_typed_field_tuple8 hTyped
  rw [hcParts, matchPattern_bind] at hM6; cases hM6
  simp only [List.cons_append, List.nil_append] at body
  set pList : List F := [p0, p1, p2, p3, p4, p5, p6, p7]
  -- b0..b5, c_lo via check_u8
  obtain ⟨n0, hn0, _, body⟩ := step_let_check_u8_part (xs := pList) (i := 0) (nm := "b0") rfl rfl body
  obtain ⟨n1, hn1, _, body⟩ := step_let_check_u8_part (xs := pList) (i := 1) (nm := "b1") rfl rfl body
  obtain ⟨n2, hn2, _, body⟩ := step_let_check_u8_part (xs := pList) (i := 2) (nm := "b2") rfl rfl body
  obtain ⟨n3, hn3, _, body⟩ := step_let_check_u8_part (xs := pList) (i := 3) (nm := "b3") rfl rfl body
  obtain ⟨n4, hn4, _, body⟩ := step_let_check_u8_part (xs := pList) (i := 4) (nm := "b4") rfl rfl body
  obtain ⟨n5, hn5, _, body⟩ := step_let_check_u8_part (xs := pList) (i := 5) (nm := "b5") rfl rfl body
  obtain ⟨n6, hn6, _, body⟩ := step_let_check_u8_part (xs := pList) (i := 6) (nm := "c_lo") rfl rfl body
  -- _c_hi_ok = pow2_shift48(parts[7])
  obtain ⟨_, m7, _, hC7, hM7, body⟩ := body.letValue_inv
  obtain ⟨vs7, m7', hA7, hF7⟩ := hC7.call_inv
  obtain ⟨v7, _, m7'', rfl, hIdx7, hN7⟩ := hA7.cons_inv
  obtain ⟨rfl, hm7''⟩ := computes_idx_field (world := W) (h := h) (xs := pList) (i := 7) rfl rfl v7 m7'' hIdx7
  subst m7''
  obtain ⟨rfl, hm7'⟩ := hN7.nil_inv; subst m7'
  simp only [instanceName_plain_some] at hF7
  obtain ⟨row7, hL7, rfl, hm7⟩ := evalFn_map_lookup_inv pow2Shift_not_fn hF7; subst m7
  obtain ⟨n7, hn7, hp7Eq, hR7⟩ := lookup_pow2Shift48_inv hL7
  have hp7 : p7 = (n7 : F) := Value.field.inj hp7Eq
  rw [hR7, matchPattern_bind] at hM7; cases hM7
  simp only [List.cons_append, List.nil_append] at body
  -- new_lo = b0 + 256*b1 + 65536*b2 + 16777216*b3 + 4294967296*b4 + 1099511627776*b5
  obtain ⟨newLoV, m8, _, hNLo, hM8, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm8⟩ := apply_computes hNLo
    (computes_add
      (computes_add
        (computes_add
          (computes_add
            (computes_add (computes_var (n := "b0") rfl)
              (computes_mul (computes_lit 256) (computes_var (n := "b1") rfl)))
            (computes_mul (computes_lit 65536) (computes_var (n := "b2") rfl)))
          (computes_mul (computes_lit 16777216) (computes_var (n := "b3") rfl)))
        (computes_mul (computes_lit 4294967296) (computes_var (n := "b4") rfl)))
      (computes_mul (computes_lit 1099511627776) (computes_var (n := "b5") rfl)))
  subst m8
  rw [matchPattern_bind] at hM8; cases hM8
  simp only [List.cons_append, List.nil_append] at body
  -- carry = c_lo + 256 * parts[7] - 4609
  obtain ⟨carryV, m9, _, hCar, hM9, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm9⟩ := apply_computes hCar
    (computes_sub
      (computes_add (computes_var (n := "c_lo") rfl)
        (computes_mul (computes_lit 256) (computes_idx_field (xs := pList) (i := 7) rfl rfl)))
      (computes_lit 4609))
  subst m9
  rw [matchPattern_bind] at hM9; cases hM9
  simp only [List.cons_append, List.nil_append] at body
  -- constrain_eq!(raw, new_lo + 281474976710656 * carry)
  obtain ⟨_, m10, _, hEq, hM10, body⟩ := body.letValue_inv
  obtain ⟨lx, mL, ry, hLx, hRy, hxy, _⟩ := evalExpr_assertEq_inv hEq
  obtain ⟨rfl, hmL⟩ := apply_computes hLx (computes_var (n := "raw") rfl); subst mL
  obtain ⟨rfl, hm10⟩ := apply_computes hRy
    (computes_add (computes_var (n := "new_lo") rfl)
      (computes_mul (computes_lit 281474976710656) (computes_var (n := "carry") rfl)))
  subst m10
  have hFieldEq := Value.field.inj hxy
  rw [matchPattern_wildcard] at hM10; cases hM10
  simp only [List.nil_append] at body
  -- return (new_lo, acc_hi + carry)
  obtain ⟨vals, hTup, rfl⟩ := body.tuple_inv
  obtain ⟨out0, _, mOut0, rfl, hO0, hTup1⟩ := hTup.cons_inv
  obtain ⟨rfl, hmOut0⟩ := apply_computes hO0 (computes_var (n := "new_lo") rfl); subst mOut0
  obtain ⟨out1, _, mOut1, rfl, hO1, hNilO⟩ := hTup1.cons_inv
  obtain ⟨rfl, hmOut1⟩ := apply_computes hO1
    (computes_add (computes_var (n := "acc_hi") rfl) (computes_var (n := "carry") rfl))
  subst mOut1
  obtain ⟨rfl, rfl⟩ := hNilO.nil_inv
  -- Lift to exact integer equality!
  set newLoZ : Int :=
    (n0 : Int) + 256 * (n1 : Int) + 65536 * (n2 : Int) + 16777216 * (n3 : Int) +
    4294967296 * (n4 : Int) + 1099511627776 * (n5 : Int)
  set carryZ : Int := (n6 : Int) + 256 * (n7 : Int) - 4609
  have hNewLoCast : ((n0 : F) + 256 * (n1 : F) + 65536 * (n2 : F) + 16777216 * (n3 : F) +
      4294967296 * (n4 : F) + 1099511627776 * (n5 : F)) = (newLoZ : F) := by
    simp only [newLoZ, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  have hCarryCast : ((n6 : F) + 256 * p7 - 4609) = (carryZ : F) := by
    rw [hp7]; simp only [carryZ, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  have hNewLoRng : 0 ≤ newLoZ ∧ newLoZ < limbRadix := by unfold newLoZ limbRadix; omega
  have hCarryRng : -(4609 : Int) ≤ carryZ ∧ carryZ ≤ 7934 := by unfold carryZ; omega
  have hEqInt : ((accLoZ + mxfp4BlockShiftedZ ws as delta : Int) : F) =
      ((newLoZ + limbRadix * carryZ : Int) : F) := by
    rw [hNewLoCast, hCarryCast] at hFieldEq
    simpa only [mxfp4BlockShiftedZ, limbRadix, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat] using hFieldEq
  obtain ⟨_, hFlush⟩ := mxfp4_block_flush_exact hAccLoRng hNewLoRng hCarryRng hw16 ha16 hdelta hEqInt
  refine ⟨ws, as, ew, ea, delta, newLoZ, carryZ, hw16, ha16, hewVal, heaVal, hdelta,
    Value.field.inj hDeltaEq, hmw, hma, Value.field.inj hxew, Value.field.inj hxea,
    hNewLoRng.1, hNewLoRng.2, hCarryRng.1, hCarryRng.2, hFlush, ?_, rfl⟩
  have hHiCast : (accHiZ : F) + (carryZ : F) = ((accHiZ + carryZ : Int) : F) :=
    (Int.cast_add accHiZ carryZ).symm
  rw [hNewLoCast, hCarryCast, hHiCast]

/-! ## Section 5: Headline AIR Soundness Theorems (`nvfp4_air_sound`, `mxfp4_air_sound`) -/

/-- Chained multi-block AIR trace predicate for Blackwell `NVFP4` (`K = 16 * B ≤ 1,217,376`). -/
def ChainedNvfp4Trace {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    F → List (List F × List F × F × F) → F → Prop
  | accIn, [], accOut => accIn = accOut
  | accIn, (wB, aB, sw, sa) :: rest, accOut =>
    ∃ (accMid : F) (rom : WireROM F) (wires : List (WireValue F))
      (output : WireValue F) (rows : List (Circuit.Row F)),
      wB.length = 8 ∧ aB.length = 8 ∧
      compiled.artifact.check rom ⟨"MxFp4NvFp4::nvfp4_block16", wires, output⟩ rows = .ok () ∧
      DecodesValues specialized.program.enums wires
        (entryValues [.field accIn, .tuple (wB.map Value.field), .tuple (aB.map Value.field),
          .field sw, .field sa]) ∧
      output.decode specialized.program.enums = some (.field accMid) ∧
      ChainedNvfp4Trace compiled accMid rest accOut

private theorem chainedNvfp4_aux {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    (accZ : Int) (rawBlocks : List (List F × List F × F × F)) (outF : F)
    (htrace : ChainedNvfp4Trace compiled (accZ : F) rawBlocks outF) :
    ∃ bs : List Nvfp4Block,
      bs.length = rawBlocks.length ∧
      (∀ b ∈ bs, b.ws.length = 8 ∧ b.as.length = 8 ∧ isFiniteE4M3 b.sw ∧ isFiniteE4M3 b.sa) ∧
      outF = ((accZ + nvfp4BlocksSumZ bs : Int) : F) := by
  induction rawBlocks generalizing accZ with
  | nil =>
    simp only [ChainedNvfp4Trace] at htrace
    exact ⟨[], rfl, by simp, by simp [nvfp4BlocksSumZ, htrace]⟩
  | cons hd rest ih =>
    rcases hd with ⟨wB, aB, swF, saF⟩
    obtain ⟨accMid, rom, wires, output, rows, hw8, ha8, hchk, hargs, hdec, hrest⟩ := htrace
    obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hchk hargs hdec
    obtain ⟨ws, as, sw, sa, hws8, has8, hfW, hfA, _, _, _, _, hMid, _⟩ :=
      nvfp4_block16_eval_sound hw8 ha8 hev
    cases hMid
    have hcast : (accZ : F) + (nvfp4BlockZ ws as sw sa : F) =
        ((accZ + nvfp4BlockZ ws as sw sa : Int) : F) := by rw [Int.cast_add]
    rw [hcast] at hrest
    obtain ⟨bsR, hlenR, hwfR, hout⟩ := ih (accZ + nvfp4BlockZ ws as sw sa) hrest
    refine ⟨⟨ws, as, sw, sa⟩ :: bsR, by simp [hlenR], ?_, ?_⟩
    · intro b hb; simp only [List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact ⟨hws8, has8, hfW, hfA⟩
      · exact hwfR b hmem
    · simp only [nvfp4BlocksSumZ]; rw [hout]; congr 1; omega

/-- **Headline Blackwell `NVFP4` AIR Soundness Theorem (`nvfp4_air_sound`)**:
Any accepting chained `MxFp4NvFp4::nvfp4_block16` AIR trace over `B ≤ 76,086` blocks proves:
1. Every `E4M3FN` scale is finite (`≠ 0x7F`, `≠ 0xFF`).
2. Exact single-limb Goldilocks & signed `Int64` quire (quantum `2^-20`, zero wraparound). -/
theorem nvfp4_air_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rawBlocks : List (List F × List F × F × F)} {outF : F}
    (htrace : ChainedNvfp4Trace compiled 0 rawBlocks outF)
    (hlen : rawBlocks.length ≤ maxNvfp4Blocks) :
    ∃ bs : List Nvfp4Block,
      bs.length = rawBlocks.length ∧
      (∀ b ∈ bs, b.ws.length = 8 ∧ b.as.length = 8 ∧ isFiniteE4M3 b.sw ∧ isFiniteE4M3 b.sa) ∧
      decodeSigned outF = nvfp4BlocksSumZ bs ∧
      isInt64 (decodeSigned outF) := by
  obtain ⟨bs, hblen, hwf, hout⟩ := chainedNvfp4_aux compiled 0 rawBlocks outF (by simpa using htrace)
  simp only [Int.zero_add] at hout
  have hno := nvfp4_blocks_no_overflow bs (by omega) hwf
  have hdec : decodeSigned outF = nvfp4BlocksSumZ bs := by rw [hout]; exact hno.2.2.2
  exact ⟨bs, hblen, hwf, hdec, hdec ▸ hno.2.2.1⟩

/-- Single-block `OCP MXFP4` 2-limb AIR soundness theorem (`mxfp4_air_sound`) over `Optimized.GenericArtifact`. -/
theorem mxfp4_air_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {accLoZ accHiZ : Int} {xew xea xeBase outLoF outHiF : F}
    {xws xas : List F} {wires : List (WireValue F)} {output : WireValue F}
    {rows : List (Circuit.Row F)}
    (hw16 : xws.length = 16) (ha16 : xas.length = 16)
    (hAccLoRng : 0 ≤ accLoZ ∧ accLoZ < limbRadix)
    (checked : compiled.artifact.check rom ⟨"MxFp4NvFp4::mxfp4_block32_flush", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues [.field (accLoZ : F), .field (accHiZ : F),
        .tuple (xws.map Value.field), .tuple (xas.map Value.field),
        .field xew, .field xea, .field xeBase]))
    (decoded : output.decode specialized.program.enums = some (.tuple [.field outLoF, .field outHiF])) :
    ∃ (ws as : List UInt8) (ew ea : UInt8) (delta : Nat) (newLoZ carryZ : Int),
      ws.length = 16 ∧ as.length = 16 ∧
      isValidE8M0 ew ∧ isValidE8M0 ea ∧ delta ≤ 48 ∧
      0 ≤ newLoZ ∧ newLoZ < limbRadix ∧
      -(4609 : Int) ≤ carryZ ∧ carryZ ≤ 7934 ∧
      outLoF = (newLoZ : F) ∧ outHiF = ((accHiZ + carryZ : Int) : F) ∧
      eval2Limb newLoZ (accHiZ + carryZ) =
        eval2Limb accLoZ accHiZ + mxfp4BlockShiftedZ ws as delta := by
  obtain ⟨value, _, ⟨_, _, hev⟩, hrep⟩ := compiled.check_sound checked arguments decoded
  have hval : value = .tuple [.field outLoF, .field outHiF] :=
    represents_tuple_fields_inv (xs := [outLoF, outHiF]) hrep
  subst hval
  obtain ⟨ws, as, ew, ea, delta, newLoZ, carryZ, hws16, has16, hew, hea, hdelta, _, _, _, _, _,
    hlo0, hlo1, hc0, hc1, hflush, hres, _⟩ :=
    mxfp4_block32_flush_eval_sound hw16 ha16 rfl rfl hAccLoRng hev
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hres
  exact ⟨ws, as, ew, ea, delta, newLoZ, carryZ, hws16, has16, hew, hea, hdelta,
    hlo0, hlo1, hc0, hc1, hres.1, hres.2, hflush⟩

/-! ## Section 6: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Quant.MxFp4NvFp4.nvfp4_blocks_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nvfp4_blocks_no_overflow

/-- info: 'IxCCAiurZkml.Quant.MxFp4NvFp4.mxfp4_block_flush_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mxfp4_block_flush_exact

/-- info: 'IxCCAiurZkml.Quant.MxFp4NvFp4.nvfp4_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nvfp4_air_sound

/-- info: 'IxCCAiurZkml.Quant.MxFp4NvFp4.mxfp4_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mxfp4_air_sound

/-- info: 'IxCCAiurZkml.Quant.MxFp4NvFp4.check_e8m0_rejects_0xFF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_e8m0_rejects_0xFF

/-- info: 'IxCCAiurZkml.Quant.MxFp4NvFp4.decode_e4m3_rejects_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_e4m3_rejects_nan

end IxCCAiurZkml.Quant.MxFp4NvFp4
