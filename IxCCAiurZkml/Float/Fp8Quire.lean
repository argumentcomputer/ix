import IxCCAiurZkml.Common
import Aiur.Library.U8
import Aiur.Library.U8.StaticTables
import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Primary ZK-ML Target #2: `FP8 E4M3FN → Int64` Exact Superaccumulator AIR (`IxCCAiurZkml.Float.Fp8Quire`)

Formal Aiur circuits and machine-checked soundness proofs for exact OCP `FP8 E4M3FN`
(`1s 4e 3m`, bias 7, `0x7F`/`0xFF` NaN, no `±Inf`) decode + exact fixed-point
shift-accumulate into a signed `Int64` quire over Goldilocks `F = ZMod (2^64 - 2^32 + 1)`:
- **Zero NaN-ingress acceptance:** both `0x7F` (`+NaN`) and `0xFF` (`-NaN`) fail closed
  in-circuit (`decode_e4m3fn_rejects_nan`).
- **Two verified circuit realizations:**
  1. `Fp8Quire` (reuses `Aiur.Library.U8`'s existing 256-row `byte_bits` table — zero new
     lookup tables, algebraic `2^e = (1+b3)(1+3b4)(1+15b5)(1+255b6)` shift and degree-2
     NaN guard `b0*b1*b2*b3*b4*b5*b6 == 0`).
  2. `Fp8QuireLut` (ultra-compact dedicated 254-row lookup table omitting `0x7F`/`0xFF`:
     ~5 cols/MAC, 2 map lookups, degree 2).
- **Exact `Int64` superaccumulator (`K ≤ 2^27`):** every finite product scaled by `2^18`
  has magnitude `≤ 229376^2 = 52,613,349,376`, so for `K ≤ 2^27 = 134,217,728` terms:
  `|∑| ≤ 7,061,644,215,716,937,728 < (p - 1)/2 = 9,223,372,034,707,292,160 < 2^63 - 1`,
  fitting strictly inside BOTH Goldilocks (zero wraparound) AND signed `Int64`!
- **`fp8E4M3FnQuireAir_sound`** proves that any accepting Formal Aiur AIR trace matches
  the exact rational sum `∑_i (decodeE4M3FN a_i * decodeE4M3FN b_i)` scaled by `2^18`,
  with exact Split-K / `K_TILE` / permutation invariance (zero rounding drift!).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Float.Fp8Quire

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open IxCCAiurZkml

/-! ## Section 1: Pure Mathematical OCP `FP8 E4M3FN` Specification -/

/-- A byte `b : UInt8` is finite in OCP `FP8 E4M3FN` iff it is neither `0x7F` nor `0xFF`. -/
def isFinite (b : UInt8) : Prop := b ≠ 0x7F ∧ b ≠ 0xFF

/-- Exact signed 64-bit integer range `[-2^63, 2^63 - 1]`. -/
def isInt64 (z : Int) : Prop :=
  -(9223372036854775808 : Int) ≤ z ∧ z ≤ 9223372036854775807

/-- Maximum supported quire length `K ≤ 2^27 = 134,217,728` (`|acc| ≤ 7.06 × 10^18 < p/2 < 2^63 - 1`). -/
abbrev maxK : Nat := 134217728

/-- Exact scaled integer value `decodeE4M3FN(b) * 2^9 ∈ [-229376, 229376]` for a byte `b`. -/
def decodeE4M3FNScaled (b : Nat) : Int :=
  let s := (b / 128) % 2
  let e := (b / 8) % 16
  let m := b % 8
  let mag : Nat := if e = 0 then m else (8 + m) * 2 ^ (e - 1)
  if s = 1 then -(mag : Int) else (mag : Int)

/-- Direct OCP `FP8 E4M3FN` (`1s 4e 3m`, bias 7) rational value:
- Subnormal / zero (`e = 0`): `(-1)^s * (m / 8) * 2^(-6)`
- Normal (`1 ≤ e ≤ 15`, `(e, m) ≠ (15, 7)`): `(-1)^s * (1 + m / 8) * 2^(e - 7)` -/
def decodeE4M3FN (b : UInt8) : ℚ :=
  let s := b.toNat / 128
  let e := (b.toNat / 8) % 16
  let m := b.toNat % 8
  let sign : ℚ := if s = 1 then -1 else 1
  if e = 0 then
    sign * ((m : ℚ) / 8) * ((1 : ℚ) / 64)
  else
    sign * (1 + (m : ℚ) / 8) * (2 : ℚ) ^ ((e : Int) - 7)

/-- Every finite OCP `FP8 E4M3FN` rational value scaled by `2^9 = 512` equals `decodeE4M3FNScaled`. -/
theorem decodeE4M3FN_mul_512 (b : UInt8) :
    decodeE4M3FN b * 512 = (decodeE4M3FNScaled b.toNat : ℚ) := by
  have hb : b.toNat < 256 := b.toNat_lt
  unfold decodeE4M3FN decodeE4M3FNScaled
  set s := b.toNat / 128
  set e := (b.toNat / 8) % 16
  set m := b.toNat % 8
  have hs_mod : s % 2 = s := Nat.mod_eq_of_lt (by omega)
  have he_lt : e < 16 := Nat.mod_lt _ (by omega)
  rw [hs_mod]
  by_cases hs : s = 1
  · simp only [hs, ↓reduceIte]
    interval_cases e <;> simp <;> ring
  · simp only [hs, ↓reduceIte]
    interval_cases e <;> simp <;> ring

/-- Exact magnitude bound on any finite `FP8 E4M3FN` scaled integer (`|val * 2^9| ≤ 448 * 512 = 229376`). -/
theorem decodeE4M3FNScaled_bounds {b : UInt8} (hf : isFinite b) :
    -(229376 : Int) ≤ decodeE4M3FNScaled b.toNat ∧ decodeE4M3FNScaled b.toNat ≤ 229376 := by
  have hb : b.toNat < 256 := b.toNat_lt
  have h127 : b.toNat ≠ 127 := fun h => hf.1 (by exact UInt8.toNat_inj.mp h)
  have h255 : b.toNat ≠ 255 := fun h => hf.2 (by exact UInt8.toNat_inj.mp h)
  unfold decodeE4M3FNScaled
  set s := (b.toNat / 128) % 2
  set e := (b.toNat / 8) % 16
  set m := b.toNat % 8
  have hm : m < 8 := Nat.mod_lt _ (by omega)
  have he : e < 16 := Nat.mod_lt _ (by omega)
  have hnotnan : ¬ (e = 15 ∧ m = 7) := by
    rintro ⟨he15, hm7⟩
    omega
  have hmag : (if e = 0 then m else (8 + m) * 2 ^ (e - 1)) ≤ 229376 := by
    interval_cases e
    all_goals (norm_num; omega)
  dsimp only
  by_cases hs : s = 1
  · simp only [hs, ↓reduceIte]; constructor <;> omega
  · simp only [hs, ↓reduceIte]; constructor <;> omega

/-- Exact product bound for two finite `FP8 E4M3FN` values scaled by `2^18`. -/
theorem fp8_prod_scaled_bounds {a b : UInt8} (ha : isFinite a) (hb : isFinite b) :
    -(52613349376 : Int) ≤ decodeE4M3FNScaled a.toNat * decodeE4M3FNScaled b.toNat ∧
      decodeE4M3FNScaled a.toNat * decodeE4M3FNScaled b.toNat ≤ 52613349376 := by
  obtain ⟨ha1, ha2⟩ := decodeE4M3FNScaled_bounds ha
  obtain ⟨hb1, hb2⟩ := decodeE4M3FNScaled_bounds hb
  constructor <;> nlinarith

/-- Exact `ℤ` superaccumulator sum (scaled by `2^18`). -/
def fp8DotScaledZ : List UInt8 → List UInt8 → Int
  | a :: as, b :: bs => decodeE4M3FNScaled a.toNat * decodeE4M3FNScaled b.toNat + fp8DotScaledZ as bs
  | _, _ => 0

/-- Exact `ℤ` superaccumulator sum over a list of `(a_i, b_i)` pairs. -/
def fp8DotPairsZ : List (UInt8 × UInt8) → Int
  | [] => 0
  | (a, b) :: rest => decodeE4M3FNScaled a.toNat * decodeE4M3FNScaled b.toNat + fp8DotPairsZ rest

/-- Exact mathematical rational dot product `∑_i (decodeE4M3FN a_i * decodeE4M3FN b_i)`. -/
def fp8DotQ : List UInt8 → List UInt8 → ℚ
  | a :: as, b :: bs => decodeE4M3FN a * decodeE4M3FN b + fp8DotQ as bs
  | _, _ => 0

/-- Exact rational dot product over a list of `(a_i, b_i)` pairs. -/
def fp8DotPairsQ : List (UInt8 × UInt8) → ℚ
  | [] => 0
  | (a, b) :: rest => decodeE4M3FN a * decodeE4M3FN b + fp8DotPairsQ rest

theorem fp8DotScaledZ_eq_pairs (as bs : List UInt8) :
    fp8DotScaledZ as bs = fp8DotPairsZ (as.zip bs) := by
  induction as generalizing bs with
  | nil => simp [fp8DotScaledZ, fp8DotPairsZ]
  | cons a as ih =>
    cases bs with
    | nil => simp [fp8DotScaledZ, fp8DotPairsZ]
    | cons b bs => simp [fp8DotScaledZ, fp8DotPairsZ, ih]

theorem fp8DotQ_eq_pairs (as bs : List UInt8) :
    fp8DotQ as bs = fp8DotPairsQ (as.zip bs) := by
  induction as generalizing bs with
  | nil => simp [fp8DotQ, fp8DotPairsQ]
  | cons a as ih =>
    cases bs with
    | nil => simp [fp8DotQ, fp8DotPairsQ]
    | cons b bs => simp [fp8DotQ, fp8DotPairsQ, ih]

/-- **Exact rational-to-quire scaling theorem**: `(fp8DotQ as bs) * 2^18 = (fp8DotScaledZ as bs : ℚ)`. -/
theorem fp8DotQ_mul_pow18 (as bs : List UInt8) :
    fp8DotQ as bs * (262144 : ℚ) = (fp8DotScaledZ as bs : ℚ) := by
  induction as generalizing bs with
  | nil => simp [fp8DotQ, fp8DotScaledZ]
  | cons a as ih =>
    cases bs with
    | nil => simp [fp8DotQ, fp8DotScaledZ]
    | cons b bs =>
      simp only [fp8DotQ, fp8DotScaledZ, Int.cast_add, Int.cast_mul, add_mul, ih]
      have hterm : decodeE4M3FN a * decodeE4M3FN b * 262144 =
          (decodeE4M3FN a * 512) * (decodeE4M3FN b * 512) := by ring
      rw [hterm, decodeE4M3FN_mul_512 a, decodeE4M3FN_mul_512 b]

theorem fp8DotScaledZ_append {as₁ as₂ bs₁ bs₂ : List UInt8} (h : as₁.length = bs₁.length) :
    fp8DotScaledZ (as₁ ++ as₂) (bs₁ ++ bs₂) = fp8DotScaledZ as₁ bs₁ + fp8DotScaledZ as₂ bs₂ := by
  induction as₁ generalizing bs₁ with
  | nil =>
    cases bs₁ with
    | nil => simp [fp8DotScaledZ]
    | cons _ _ => simp at h
  | cons a as₁ ih =>
    cases bs₁ with
    | nil => simp at h
    | cons b bs₁ =>
      simp only [List.cons_append, fp8DotScaledZ, ih (by simpa using h)]
      ring

theorem fp8DotPairsZ_perm {ps qs : List (UInt8 × UInt8)} (hp : ps.Perm qs) :
    fp8DotPairsZ ps = fp8DotPairsZ qs := by
  induction hp with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨a, b⟩; simp only [fp8DotPairsZ, ih]
  | swap p₁ p₂ _ =>
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    simp only [fp8DotPairsZ]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem fp8DotPairsQ_perm {ps qs : List (UInt8 × UInt8)} (hp : ps.Perm qs) :
    fp8DotPairsQ ps = fp8DotPairsQ qs := by
  induction hp with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨a, b⟩; simp only [fp8DotPairsQ, ih]
  | swap p₁ p₂ _ =>
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    simp only [fp8DotPairsQ]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Tiled `ℤ` superaccumulator reduction for any tile width `tileSize > 0`. -/
def fp8DotScaledZTiled (tileSize : Nat) (ht : 0 < tileSize) : List UInt8 → List UInt8 → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as', b :: bs' =>
    fp8DotScaledZ ((a :: as').take tileSize) ((b :: bs').take tileSize) +
      fp8DotScaledZTiled tileSize ht ((a :: as').drop tileSize) ((b :: bs').drop tileSize)
termination_by as _ => as.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Exact `K_TILE`-independence of the `FP8 E4M3FN` quire for EVERY `tileSize > 0`. -/
theorem fp8DotScaledZ_tiled_eq (tileSize : Nat) (ht : 0 < tileSize) (as bs : List UInt8)
    (hlen : as.length = bs.length) :
    fp8DotScaledZTiled tileSize ht as bs = fp8DotScaledZ as bs := by
  suffices ∀ n as bs, as.length = n → as.length = bs.length →
      fp8DotScaledZTiled tileSize ht as bs = fp8DotScaledZ as bs from
    this as.length as bs rfl hlen
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro as bs han hab
    cases as with
    | nil =>
      cases bs with
      | nil => simp [fp8DotScaledZTiled, fp8DotScaledZ]
      | cons _ _ => simp at hab
    | cons a as' =>
      cases bs with
      | nil => simp at hab
      | cons b bs' =>
        rw [fp8DotScaledZTiled.eq_def]
        dsimp only
        have hlen_take : ((a :: as').take tileSize).length =
            ((b :: bs').take tileSize).length := by simp [List.length_take, hab]
        have hlen_drop : ((a :: as').drop tileSize).length < n := by
          simp only [List.length_drop, List.length_cons] at han ⊢; omega
        have hab_drop : ((a :: as').drop tileSize).length =
            ((b :: bs').drop tileSize).length := by simp [List.length_drop, hab]
        rw [ih _ hlen_drop _ _ rfl hab_drop]
        rw [← fp8DotScaledZ_append hlen_take, List.take_append_drop, List.take_append_drop]

/-- Exact magnitude bound on an `FP8 E4M3FN` quire of length `K`. -/
theorem fp8DotScaledZ_bounds {as bs : List UInt8} (hlen : as.length = bs.length)
    (ha : ∀ a ∈ as, isFinite a) (hb : ∀ b ∈ bs, isFinite b) :
    -((as.length : Int) * 52613349376) ≤ fp8DotScaledZ as bs ∧
      fp8DotScaledZ as bs ≤ (as.length : Int) * 52613349376 := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [fp8DotScaledZ]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hp := fp8_prod_scaled_bounds (ha a (by simp)) (hb b (by simp))
      have hr := ih (by simpa using hlen)
        (fun x hx => ha x (by simp [hx])) (fun y hy => hb y (by simp [hy]))
      simp only [fp8DotScaledZ, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith

/-- For `K ≤ 2^27 = 134,217,728` finite `FP8 E4M3FN` pairs, the scaled `2^18` integer sum
fits strictly inside BOTH Goldilocks `[-(p-1)/2, (p-1)/2]` (zero wraparound!) AND signed `Int64`. -/
theorem fp8DotScaledZ_goldilocks_and_int64 {as bs : List UInt8}
    (hlen : as.length = bs.length) (hk : as.length ≤ maxK)
    (ha : ∀ a ∈ as, isFinite a) (hb : ∀ b ∈ bs, isFinite b) :
    -(halfModulus : Int) ≤ fp8DotScaledZ as bs ∧ fp8DotScaledZ as bs ≤ (halfModulus : Int) ∧
      isInt64 (fp8DotScaledZ as bs) := by
  have hbnd := fp8DotScaledZ_bounds hlen ha hb
  have hkZ : (as.length : Int) ≤ 134217728 := by exact_mod_cast hk
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  refine ⟨by linarith, by linarith, by constructor <;> linarith⟩

/-! ## Section 2: Formal Aiur Circuit #1 (`Fp8Quire` using `U8.lean` Bit Decomposition) -/

/-- Formal Aiur `Fp8Quire` module reusing `UInt8::raw_bit_decomposition` (zero new lookup tables!). -/
def declarations : Modules.Program Nat := aiur_library% Aiur.Library.U8.templates ⟦
module Fp8Quire {
  -- Exact OCP `FP8 E4M3FN` decode scaled by `2^9` using `U8.lean` byte bit decomposition.
  -- Rejects `0x7F` (127) and `0xFF` (255) NaN bytes fail-closed via `b0*b1*b2*b3*b4*b5*b6 == 0`.
  fn decode_e4m3fn(b: Field) -> Field {
    let bits = UInt8::raw_bit_decomposition(b);
    let b0 = bits[0];
    let b1 = bits[1];
    let b2 = bits[2];
    let b3 = bits[3];
    let b4 = bits[4];
    let b5 = bits[5];
    let b6 = bits[6];
    let s  = bits[7];
    let m01 = b0 * b1;
    let m_all = m01 * b2;
    let e34 = b3 * b4;
    let e56 = b5 * b6;
    let e_all = e34 * e56;
    constrain_eq!(m_all * e_all, 0, "fp8 e4m3fn NaN (0x7F/0xFF) rejected");
    let z34 = (1 - b3) * (1 - b4);
    let z56 = (1 - b5) * (1 - b6);
    let is_sub = z34 * z56;
    let p01 = (1 + b3) * (1 + 3 * b4);
    let p23 = (1 + 15 * b5) * (1 + 255 * b6);
    let pow2_e = p01 * p23;
    let m = b0 + 2 * b1 + 4 * b2;
    let norm_scaled = (8 + m) * (pow2_e / 2);
    let mag = is_sub * m + (1 - is_sub) * norm_scaled;
    (1 - 2 * s) * mag
  }

  -- Single `FP8 E4M3FN -> Int64` quire MAC (scaled by `2^18`).
  fn mac(acc: Field, a: Field, b: Field) -> Field {
    let da = decode_e4m3fn(a);
    let db = decode_e4m3fn(b);
    acc + da * db
  }

  -- 4-lane `FP8 E4M3FN -> Int64` quire tile.
  fn dot_tile4(acc: Field, a: [Field; 4], b: [Field; 4]) -> Field {
    let acc0 = mac(acc, a[0], b[0]);
    let acc1 = mac(acc0, a[1], b[1]);
    let acc2 = mac(acc1, a[2], b[2]);
    mac(acc2, a[3], b[3])
  }

  -- 16-lane `FP8 E4M3FN -> Int64` quire tile (matching `K_TILE = 16`).
  fn dot_tile16(acc: Field, a: [Field; 16], b: [Field; 16]) -> Field {
    let acc0 = dot_tile4(acc, [a[0], a[1], a[2], a[3]], [b[0], b[1], b[2], b[3]]);
    let acc1 = dot_tile4(acc0, [a[4], a[5], a[6], a[7]], [b[4], b[5], b[6], b[7]]);
    let acc2 = dot_tile4(acc1, [a[8], a[9], a[10], a[11]], [b[8], b[9], b[10], b[11]]);
    dot_tile4(acc2, [a[12], a[13], a[14], a[15]], [b[12], b[13], b[14], b[15]])
  }

  -- Verification entrypoint for a 16-lane `FP8 E4M3FN` quire dot product.
  fn verify_dot_tile16(a: [Field; 16], b: [Field; 16], expected: Field) -> Field {
    let sum = dot_tile16(0, a, b);
    constrain_eq!(sum, expected, "fp8 tile16 quire mismatch");
    1
  }
}
⟧

/-- Full `Modules.Program F` over Goldilocks for `Fp8Quire` (reuses `U8.source`). -/
def program : Modules.Program F :=
  (Aiur.Library.U8.source.append declarations).toField F

/-- Pointer-free public entrypoints of `Fp8Quire`. -/
def publicEntries : List String := [
  "Fp8Quire::decode_e4m3fn",
  "Fp8Quire::mac",
  "Fp8Quire::dot_tile4",
  "Fp8Quire::dot_tile16",
  "Fp8Quire::verify_dot_tile16"
]

/-! ## Section 3: Formal Aiur Circuit #2 (`Fp8QuireLut` — Compact 254-Row LUT Omitting NaNs) -/

/-- All 254 finite `FP8 E4M3FN` byte codes (`0..126` and `128..254`; `127 = 0x7F` and `255 = 0xFF` omitted!). -/
def finiteByteCodes : List Nat :=
  (List.range 256).filter fun b => b != 127 && b != 255

/-- Goldilocks canonical `Nat` representative of `decodeE4M3FNScaled b` (`0..modulus-1`). -/
def decodeE4M3FNGoldilocksNat (b : Nat) : Nat :=
  let z := decodeE4M3FNScaled b
  if z < 0 then modulus - (-z).toNat else z.toNat

theorem decodeE4M3FNGoldilocksNat_cast (b : Nat) :
    ((decodeE4M3FNGoldilocksNat b : Nat) : F) = (decodeE4M3FNScaled b : F) := by
  unfold decodeE4M3FNGoldilocksNat
  have hz_bound : -500000 ≤ decodeE4M3FNScaled b ∧ decodeE4M3FNScaled b ≤ 500000 := by
    unfold decodeE4M3FNScaled
    dsimp only
    set e := (b / 8) % 16
    have he : e < 16 := Nat.mod_lt _ (by omega)
    have hm : b % 8 < 8 := Nat.mod_lt _ (by omega)
    by_cases hs : (b / 128) % 2 = 1
    · simp only [hs, ↓reduceIte]
      interval_cases e <;> norm_num <;> omega
    · simp only [hs, ↓reduceIte]
      interval_cases e <;> norm_num <;> omega
  generalize decodeE4M3FNScaled b = z at hz_bound ⊢
  by_cases hneg : z < 0
  · simp only [hneg, ↓reduceIte]
    set k : Nat := (-z).toNat
    have hmag_le : k ≤ modulus := by
      have hm : modulus = 18446744069414584321 := rfl
      omega
    have hk : z = -(k : Int) := by omega
    rw [hk, Int.cast_neg, Int.cast_natCast]
    have hsum : ((modulus - k : Nat) : F) + (k : F) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hmag_le, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hsum
  · simp only [hneg, ↓reduceIte]
    set k : Nat := z.toNat
    have hk : z = (k : Int) := by omega
    rw [hk, Int.cast_natCast]

def lutDeclarations : Modules.Program Nat := aiur_library% ⟦
module Fp8QuireLut {
  table e4m3fn_inputs: (Field,) {}
  table e4m3fn_scaled: Field {}
  map decode_lut(b: Field) -> Field = e4m3fn_inputs => e4m3fn_scaled;

  -- Single `FP8 E4M3FN -> Int64` quire MAC via 254-row lookup table (~5 cols, deg 2, 2 lookups).
  fn mac_lut(acc: Field, a: Field, b: Field) -> Field {
    acc + decode_lut(a) * decode_lut(b)
  }

  -- 16-lane `FP8 E4M3FN -> Int64` quire tile via 254-row lookup table.
  fn dot_tile16_lut(acc: Field, a: [Field; 16], b: [Field; 16]) -> Field {
    acc
      + decode_lut(a[0])  * decode_lut(b[0])  + decode_lut(a[1])  * decode_lut(b[1])
      + decode_lut(a[2])  * decode_lut(b[2])  + decode_lut(a[3])  * decode_lut(b[3])
      + decode_lut(a[4])  * decode_lut(b[4])  + decode_lut(a[5])  * decode_lut(b[5])
      + decode_lut(a[6])  * decode_lut(b[6])  + decode_lut(a[7])  * decode_lut(b[7])
      + decode_lut(a[8])  * decode_lut(b[8])  + decode_lut(a[9])  * decode_lut(b[9])
      + decode_lut(a[10]) * decode_lut(b[10]) + decode_lut(a[11]) * decode_lut(b[11])
      + decode_lut(a[12]) * decode_lut(b[12]) + decode_lut(a[13]) * decode_lut(b[13])
      + decode_lut(a[14]) * decode_lut(b[14]) + decode_lut(a[15]) * decode_lut(b[15])
  }
}
⟧

def lutTables : List (Generic.Table Nat) := [
  ⟨"e4m3fn_inputs", .tuple [.field], finiteByteCodes.map fun b => .tuple [.literal b]⟩,
  ⟨"e4m3fn_scaled", .field, finiteByteCodes.map fun b => .literal (decodeE4M3FNGoldilocksNat b)⟩
]

/-- Full `Modules.Program F` for the compact 254-row LUT `Fp8QuireLut` circuit. -/
def lutProgram : Modules.Program F :=
  let populated : Modules.Program Nat :=
    { lutDeclarations with modules := lutDeclarations.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := lutTables }
        | body => body } }
  populated.toField F

def lutEntries : List String := [
  "Fp8QuireLut::mac_lut",
  "Fp8QuireLut::dot_tile16_lut"
]

/-! ## Section 4: Emitted Prepared Source & Kernel-Checked Static Tables -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Float.Fp8Quire.Emitted program publicEntries true
end Emit

/-- Kernel-checked `Generic.Source F` for `Fp8Quire` sharing `Aiur.Library.U8.StaticTables.coreTables`. -/
def source : Generic.Source F := ⟨Emitted.program, coreTables, tablesChecked⟩

/-- Source semantics world of `Fp8Quire`. -/
abbrev W : SourceSemantics.World F := source.world

/-- Deployed preparation matching `source`. -/
def Matches (prepared : Modules.Prepared program) : Prop :=
  prepared.environment.source.program = Emitted.program ∧
    prepared.environment.source.tables = coreTables

theorem Matches.source_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c =>
    rw [hs] at hp ht; simp only at hp ht; subst hp ht; rfl

theorem Matches.world_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source.world = W := by
  rw [m.source_eq]

/-! ## Section 5: Direct Formal Aiur `EvalFn` Soundness Proofs (`Fp8Quire`) -/

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem find_decode_e4m3fn :
    Emitted.program.sourceFunction? "Fp8Quire::decode_e4m3fn" =
      some { types := [],
             params := Emitted.Fp8Quire.decode_e4m3fn.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp8Quire.decode_e4m3fn.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp8Quire.decode_e4m3fn) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_mac :
    Emitted.program.sourceFunction? "Fp8Quire::mac" =
      some { types := [],
             params := Emitted.Fp8Quire.mac.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp8Quire.mac.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp8Quire.mac) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot_tile4 :
    Emitted.program.sourceFunction? "Fp8Quire::dot_tile4" =
      some { types := [],
             params := Emitted.Fp8Quire.dot_tile4.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp8Quire.dot_tile4.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp8Quire.dot_tile4) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot_tile16 :
    Emitted.program.sourceFunction? "Fp8Quire::dot_tile16" =
      some { types := [],
             params := Emitted.Fp8Quire.dot_tile16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp8Quire.dot_tile16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp8Quire.dot_tile16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_dot_tile16 :
    Emitted.program.sourceFunction? "Fp8Quire::verify_dot_tile16" =
      some { types := [],
             params := Emitted.Fp8Quire.verify_dot_tile16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp8Quire.verify_dot_tile16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp8Quire.verify_dot_tile16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem rawBitDecomp_not_fn :
    Emitted.program.sourceFunction? "UInt8::raw_bit_decomposition" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

/-- Algebraic correctness of the bit-level `FP8 E4M3FN` formula over Goldilocks `F` for any `a : Nat`. -/
theorem fp8_bits_algebraic_eq (a : Nat) :
    let b0 : F := ((a / 2 ^ 0 % 2 : Nat) : F)
    let b1 : F := ((a / 2 ^ 1 % 2 : Nat) : F)
    let b2 : F := ((a / 2 ^ 2 % 2 : Nat) : F)
    let b3 : F := ((a / 2 ^ 3 % 2 : Nat) : F)
    let b4 : F := ((a / 2 ^ 4 % 2 : Nat) : F)
    let b5 : F := ((a / 2 ^ 5 % 2 : Nat) : F)
    let b6 : F := ((a / 2 ^ 6 % 2 : Nat) : F)
    let s  : F := ((a / 2 ^ 7 % 2 : Nat) : F)
    let is_sub : F := (1 - b3) * (1 - b4) * ((1 - b5) * (1 - b6))
    let pow2_e : F := (1 + b3) * (1 + 3 * b4) * ((1 + 15 * b5) * (1 + 255 * b6))
    let m : F := b0 + 2 * b1 + 4 * b2
    let mag : F := is_sub * m + (1 - is_sub) * ((8 + m) * (pow2_e / 2))
    (1 - 2 * s) * mag = (decodeE4M3FNScaled a : F) := by
  dsimp only
  set sN := (a / 128) % 2
  set eN := (a / 8) % 16
  set mN := a % 8
  have hm_eq : ((a / 2 ^ 0 % 2 : Nat) : F) + 2 * ((a / 2 ^ 1 % 2 : Nat) : F) +
      4 * ((a / 2 ^ 2 % 2 : Nat) : F) = (mN : F) := by
    have hnat : a / 2 ^ 0 % 2 + 2 * (a / 2 ^ 1 % 2) + 4 * (a / 2 ^ 2 % 2) = mN := by omega
    rw [← hnat]; push_cast; rfl
  have he3 : a / 2 ^ 3 % 2 = eN % 2 := by omega
  have he4 : a / 2 ^ 4 % 2 = eN / 2 % 2 := by omega
  have he5 : a / 2 ^ 5 % 2 = eN / 4 % 2 := by omega
  have he6 : a / 2 ^ 6 % 2 = eN / 8 % 2 := by omega
  have hs7 : a / 2 ^ 7 % 2 = sN := by omega
  have he_lt : eN < 16 := Nat.mod_lt _ (by omega)
  have hs_lt : sN < 2 := Nat.mod_lt _ (by omega)
  have hsub_eq : (1 - ((eN % 2 : Nat) : F)) * (1 - ((eN / 2 % 2 : Nat) : F)) *
      ((1 - ((eN / 4 % 2 : Nat) : F)) * (1 - ((eN / 8 % 2 : Nat) : F))) =
      if eN = 0 then (1 : F) else 0 := by
    interval_cases eN <;> norm_num
  have hpow_eq : (1 + ((eN % 2 : Nat) : F)) * (1 + 3 * ((eN / 2 % 2 : Nat) : F)) *
      ((1 + 15 * ((eN / 4 % 2 : Nat) : F)) * (1 + 255 * ((eN / 8 % 2 : Nat) : F))) =
      ((2 ^ eN : Nat) : F) := by
    interval_cases eN <;> norm_num
  rw [hm_eq, he3, he4, he5, he6, hs7, hsub_eq, hpow_eq]
  have hdef : decodeE4M3FNScaled a =
      if sN = 1 then -((if eN = 0 then mN else (8 + mN) * 2 ^ (eN - 1) : Nat) : Int)
      else ((if eN = 0 then mN else (8 + mN) * 2 ^ (eN - 1) : Nat) : Int) := rfl
  rw [hdef]
  have hmag_eq :
      (if eN = 0 then (1 : F) else 0) * (mN : F) +
        (1 - if eN = 0 then (1 : F) else 0) * ((8 + (mN : F)) * (((2 ^ eN : Nat) : F) / 2)) =
      ((if eN = 0 then mN else (8 + mN) * 2 ^ (eN - 1) : Nat) : F) := by
    by_cases he0 : eN = 0
    · simp [he0]
    · simp only [he0, ↓reduceIte, sub_zero, zero_mul, zero_add, one_mul]
      have hpow2 : (2 ^ eN : Nat) = 2 * 2 ^ (eN - 1) := by
        cases he : eN with
        | zero => exact absurd he he0
        | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      rw [hpow2, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
      push_cast; rfl
  rw [hmag_eq]
  rcases (by omega : sN = 0 ∨ sN = 1) with hs0 | hs1
  · simp [hs0]
  · simp only [hs1, ↓reduceIte, Nat.cast_one, Int.cast_neg, Int.cast_natCast]
    ring

/-- Helper: invert `let nm = bits[i]; rest` for `decode_e4m3fn`. -/
private theorem step_let_bits_idx {locs : Environment F Nat} {xs : List F} {i : Nat} {v : F}
    {nm : String} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hbits : locs.find? (·.1 == "bits") = some ("bits", .tuple (xs.map Value.field)))
    (hi : xs[i]? = some v)
    (ev : EvalExpr W [] locs (.letValue (.bind nm) (.index (.var "bits") i) rest) h r h') :
    EvalExpr W [] ((nm, .field v) :: locs) rest h r h' := by
  obtain ⟨inp, m, bs, hIdx, hM, body⟩ := ev.letValue_inv
  obtain ⟨rfl, hm⟩ := computes_idx_field hbits hi inp m hIdx
  subst m
  rw [matchPattern_bind] at hM; cases hM
  exact body

/-- Helper: invert `let nm = expr; rest` when `ComputesAt W h locs expr v`. -/
private theorem step_let_computes {locs : Environment F Nat} {e rest : Generic.Expr F}
    {nm : String} {v : F} {h h' : Heap F} {r : SourceValue F}
    (hc : ComputesAt W h locs e v)
    (ev : EvalExpr W [] locs (.letValue (.bind nm) e rest) h r h') :
    EvalExpr W [] ((nm, .field v) :: locs) rest h r h' := by
  obtain ⟨inp, m, bs, hE, hM, body⟩ := ev.letValue_inv
  obtain ⟨rfl, hm⟩ := hc inp m hE
  subst m
  rw [matchPattern_bind] at hM; cases hM
  exact body

/-- **Exact `EvalFn` soundness of `Fp8Quire::decode_e4m3fn`**:
Any accepted input field element `x` MUST be a finite `FP8 E4M3FN` byte `b : UInt8`
(`b ≠ 0x7F ∧ b ≠ 0xFF`), and the output equals `(decodeE4M3FNScaled b.toNat : F)`. -/
theorem decode_e4m3fn_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp8Quire::decode_e4m3fn" [.field x] h r h') :
    ∃ b : UInt8, isFinite b ∧ x = (b.toNat : F) ∧
      r = .field (decodeE4M3FNScaled b.toNat : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_decode_e4m3fn (by decide +kernel) ev
  dsimp only [Emitted.Fp8Quire.decode_e4m3fn] at body
  -- Step 1: let bits = UInt8::raw_bit_decomposition(b)
  obtain ⟨bitsV, m0, bs0, hCall, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hArgs0, hFn0⟩ := hCall.call_inv
  obtain ⟨v0, vs0', m0'', rfl, hVar0, hNil0⟩ := hArgs0.cons_inv
  obtain ⟨rfl, hm0'⟩ := hNil0.nil_inv
  subst m0'
  obtain ⟨rfl, hm0''⟩ := computes_var (world := W) (h := h) (locals := [("b", .field x)])
    (n := "b") (u := x) rfl v0 m0'' hVar0
  subst m0''
  simp only [instanceName_plain_some] at hFn0
  obtain ⟨row, hLook, hRowVal, hm0⟩ := evalFn_map_lookup_inv rawBitDecomp_not_fn hFn0
  subst m0
  obtain ⟨a, ha256, hxEq, hBitsVal⟩ := lookup_rawBitDecomp_inv hLook
  have hx : x = (a : F) := Value.field.inj hxEq
  subst hx
  rw [hRowVal, hBitsVal] at hM0
  rw [matchPattern_bind] at hM0; cases hM0
  simp only [List.cons_append, List.nil_append] at body
  set bitF : Nat → F := fun i => (((a / 2 ^ i) % 2 : Nat) : F)
  set bitList : List F := [bitF 0, bitF 1, bitF 2, bitF 3, bitF 4, bitF 5, bitF 6, bitF 7]
  have hRange8 : (List.range 8).map (fun i => (Value.field (((a / 2 ^ i) % 2 : Nat) : F) : SourceValue F)) =
      bitList.map Value.field := rfl
  rw [hRange8] at body
  -- Step 2: unpack b0..b6, s
  have body := step_let_bits_idx (i := 0) (v := bitF 0) rfl rfl body
  have body := step_let_bits_idx (i := 1) (v := bitF 1) rfl rfl body
  have body := step_let_bits_idx (i := 2) (v := bitF 2) rfl rfl body
  have body := step_let_bits_idx (i := 3) (v := bitF 3) rfl rfl body
  have body := step_let_bits_idx (i := 4) (v := bitF 4) rfl rfl body
  have body := step_let_bits_idx (i := 5) (v := bitF 5) rfl rfl body
  have body := step_let_bits_idx (i := 6) (v := bitF 6) rfl rfl body
  have body := step_let_bits_idx (i := 7) (v := bitF 7) rfl rfl body
  -- Step 3: NaN guard intermediates m01, m_all, e34, e56, e_all
  have body := step_let_computes
    (computes_mul (computes_var (n := "b0") rfl) (computes_var (n := "b1") rfl)) body
  have body := step_let_computes
    (computes_mul (computes_var (n := "m01") rfl) (computes_var (n := "b2") rfl)) body
  have body := step_let_computes
    (computes_mul (computes_var (n := "b3") rfl) (computes_var (n := "b4") rfl)) body
  have body := step_let_computes
    (computes_mul (computes_var (n := "b5") rfl) (computes_var (n := "b6") rfl)) body
  have body := step_let_computes
    (computes_mul (computes_var (n := "e34") rfl) (computes_var (n := "e56") rfl)) body
  -- Step 4: constrain_eq!(m_all * e_all, 0)
  obtain ⟨_, mN, bsN, hNanChk, hMN, body⟩ := body.letValue_inv
  obtain ⟨lxN, mLN, ryN, hLN, hRN, hEqN, _⟩ := evalExpr_assertEq_inv hNanChk
  obtain ⟨rfl, hmLN⟩ := computes_mul (world := W) (h := h)
    (computes_var (n := "m_all") rfl) (computes_var (n := "e_all") rfl) lxN mLN hLN
  subst mLN
  obtain ⟨rfl, hmN⟩ := hRN.literal_inv
  subst mN
  have hNanZero : (bitF 0 * bitF 1 * bitF 2) * (bitF 3 * bitF 4 * (bitF 5 * bitF 6)) = 0 :=
    Value.field.inj hEqN
  have h127 : a ≠ 127 := by
    intro h127; subst h127
    simp [bitF] at hNanZero
  have h255 : a ≠ 255 := by
    intro h255; subst h255
    simp [bitF] at hNanZero
  rw [matchPattern_wildcard] at hMN; cases hMN
  simp only [List.nil_append] at body
  -- Step 5: z34, z56, is_sub, p01, p23, pow2_e, m, norm_scaled, mag, return
  have body := step_let_computes
    (computes_mul (computes_sub (computes_lit 1) (computes_var (n := "b3") rfl))
                  (computes_sub (computes_lit 1) (computes_var (n := "b4") rfl))) body
  have body := step_let_computes
    (computes_mul (computes_sub (computes_lit 1) (computes_var (n := "b5") rfl))
                  (computes_sub (computes_lit 1) (computes_var (n := "b6") rfl))) body
  have body := step_let_computes
    (computes_mul (computes_var (n := "z34") rfl) (computes_var (n := "z56") rfl)) body
  have body := step_let_computes
    (computes_mul (computes_add (computes_lit 1) (computes_var (n := "b3") rfl))
                  (computes_add (computes_lit 1) (computes_mul (computes_lit 3) (computes_var (n := "b4") rfl)))) body
  have body := step_let_computes
    (computes_mul (computes_add (computes_lit 1) (computes_mul (computes_lit 15) (computes_var (n := "b5") rfl)))
                  (computes_add (computes_lit 1) (computes_mul (computes_lit 255) (computes_var (n := "b6") rfl)))) body
  have body := step_let_computes
    (computes_mul (computes_var (n := "p01") rfl) (computes_var (n := "p23") rfl)) body
  have body := step_let_computes
    (computes_add
      (computes_add (computes_var (n := "b0") rfl)
        (computes_mul (computes_lit 2) (computes_var (n := "b1") rfl)))
      (computes_mul (computes_lit 4) (computes_var (n := "b2") rfl))) body
  have body := step_let_computes
    (computes_mul (computes_add (computes_lit 8) (computes_var (n := "m") rfl))
                  (computes_div two_ne_zero (computes_var (n := "pow2_e") rfl) (computes_lit 2))) body
  have body := step_let_computes
    (computes_add
      (computes_mul (computes_var (n := "is_sub") rfl) (computes_var (n := "m") rfl))
      (computes_mul (computes_sub (computes_lit 1) (computes_var (n := "is_sub") rfl))
                    (computes_var (n := "norm_scaled") rfl))) body
  obtain ⟨rfl, rfl⟩ := computes_mul (world := W) (h := h)
    (computes_sub (computes_lit 1) (computes_mul (computes_lit 2) (computes_var (n := "s") rfl)))
    (computes_var (n := "mag") rfl) r h' body
  set bU8 : UInt8 := UInt8.ofNat a
  have hbToNat : bU8.toNat = a := by
    simp [bU8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha256]
  have hbFin : isFinite bU8 := by
    constructor <;> intro heq <;> have htn := congrArg UInt8.toNat heq <;> rw [hbToNat] at htn
    · exact h127 htn
    · exact h255 htn
  refine ⟨bU8, hbFin, by rw [hbToNat], ?_, rfl⟩
  rw [hbToNat]
  exact congrArg Value.field (fp8_bits_algebraic_eq a)

/-- **Negative Control Theorem**: `Fp8Quire::decode_e4m3fn` fails closed on both NaN bytes
`0x7F` (127) and `0xFF` (255) — no accepting derivation exists! -/
theorem decode_e4m3fn_rejects_nan (x : F) (hnan : x = (127 : F) ∨ x = (255 : F))
    {r : SourceValue F} {h h' : Heap F} :
    ¬ EvalFn W "Fp8Quire::decode_e4m3fn" [.field x] h r h' := by
  intro ev
  obtain ⟨b, hbFin, hxEq, _, _⟩ := decode_e4m3fn_eval_sound ev
  rcases hnan with rfl | rfl
  · have := natCast_inj (a := 127) (b := b.toNat) (by decide)
      (lt_trans b.toNat_lt (by decide)) hxEq
    exact hbFin.1 (UInt8.toNat_inj.mp this.symm)
  · have := natCast_inj (a := 255) (b := b.toNat) (by decide)
      (lt_trans b.toNat_lt (by decide)) hxEq
    exact hbFin.2 (UInt8.toNat_inj.mp this.symm)

/-- Exact `EvalFn` soundness of `Fp8Quire::mac`. -/
theorem mac_eval_sound {acc xa xb : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp8Quire::mac" [.field acc, .field xa, .field xb] h r h') :
    ∃ a b : UInt8, isFinite a ∧ isFinite b ∧ xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧
      r = .field (acc + (decodeE4M3FNScaled a.toNat * decodeE4M3FNScaled b.toNat : Int)) ∧ h' = h := by
  have body := EvalFn.function_inv find_mac (by decide +kernel) ev
  dsimp only [Emitted.Fp8Quire.mac] at body
  obtain ⟨daV, m1, bs1, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, vs1', m1'', rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  obtain ⟨rfl, hm1''⟩ := computes_var (world := W) (h := h)
    (locals := [("acc", .field acc), ("a", .field xa), ("b", .field xb)]) (n := "a") rfl v1 m1'' hV1
  subst m1''
  simp only [instanceName_plain_some] at hF1
  obtain ⟨a, haFin, rfl, rfl, hm1⟩ := decode_e4m3fn_eval_sound hF1
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨dbV, m2, bs2, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, vs2', m2'', rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h)
    (locals := [("da", .field (decodeE4M3FNScaled a.toNat : F)), ("acc", .field acc),
      ("a", .field (a.toNat : F)), ("b", .field xb)]) (n := "b") rfl v2 m2'' hV2
  subst m2''
  simp only [instanceName_plain_some] at hF2
  obtain ⟨b, hbFin, rfl, rfl, hm2⟩ := decode_e4m3fn_eval_sound hF2
  subst m2
  rw [matchPattern_bind] at hM2; cases hM2
  simp only [List.cons_append, List.nil_append] at body
  set locs : Environment F Nat :=
    [("db", .field (decodeE4M3FNScaled b.toNat : F)),
     ("da", .field (decodeE4M3FNScaled a.toNat : F)),
     ("acc", .field acc), ("a", .field (a.toNat : F)), ("b", .field (b.toNat : F))]
  have hcomp := computes_add (world := W) (h := h) (locals := locs)
    (computes_var (n := "acc") rfl)
    (computes_mul (computes_var (n := "da") rfl) (computes_var (n := "db") rfl))
  obtain ⟨rfl, rfl⟩ := hcomp r h' body
  refine ⟨a, b, haFin, hbFin, rfl, rfl, ?_, rfl⟩
  congr 1; push_cast; rfl

/-- Helper: invert one `let acc_next = mac(acc_var, a[i], b[i]); rest` step. -/
private theorem step_let_mac {locs : Environment F Nat} {accName nextName : String}
    {accV : F} {as bs : List F} {i : Nat} {xa xb : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (hacc : locs.find? (·.1 == accName) = some (accName, .field accV))
    (ha : locs.find? (·.1 == "a") = some ("a", .tuple (as.map Value.field)))
    (hb : locs.find? (·.1 == "b") = some ("b", .tuple (bs.map Value.field)))
    (hai : as[i]? = some xa) (hbi : bs[i]? = some xb)
    (ev : EvalExpr W [] locs
      (.letValue (.bind nextName)
        (.call "Fp8Quire::mac" (some []) [.var accName, .index (.var "a") i, .index (.var "b") i])
        rest) h r h') :
    ∃ a b : UInt8, isFinite a ∧ isFinite b ∧ xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧
      EvalExpr W [] ((nextName, .field (accV + (decodeE4M3FNScaled a.toNat * decodeE4M3FNScaled b.toNat : Int))) :: locs)
        rest h r h' := by
  obtain ⟨macV, m1, bs1, hC, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m1', hArgs, hFn⟩ := hC.call_inv
  obtain ⟨v0, vs1, m0', rfl, hA0, hArgs1⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_var (world := W) (h := h) hacc v0 m0' hA0; subst m0'
  obtain ⟨v1, vs2, m1'', rfl, hA1, hArgs2⟩ := hArgs1.cons_inv
  obtain ⟨rfl, hm1''⟩ := computes_idx_field (world := W) (h := h) ha hai v1 m1'' hA1; subst m1''
  obtain ⟨v2, vs3, m2'', rfl, hA2, hNil⟩ := hArgs2.cons_inv
  obtain ⟨rfl, hm2''⟩ := computes_idx_field (world := W) (h := h) hb hbi v2 m2'' hA2; subst m2''
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨a, b, haFin, hbFin, hxa, hxb, rfl, hm1⟩ := mac_eval_sound hFn
  subst m1
  rw [matchPattern_bind] at hM; cases hM
  exact ⟨a, b, haFin, hbFin, hxa, hxb, body⟩

/-- Exact `EvalFn` soundness of `Fp8Quire::dot_tile4`. -/
theorem dot_tile4_eval_sound {acc : F} {xa0 xa1 xa2 xa3 xb0 xb1 xb2 xb3 : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp8Quire::dot_tile4"
      [.field acc, .tuple [.field xa0, .field xa1, .field xa2, .field xa3],
       .tuple [.field xb0, .field xb1, .field xb2, .field xb3]] h r h') :
    ∃ a0 a1 a2 a3 b0 b1 b2 b3 : UInt8,
      (∀ x ∈ [a0, a1, a2, a3], isFinite x) ∧ (∀ y ∈ [b0, b1, b2, b3], isFinite y) ∧
      [xa0, xa1, xa2, xa3] = ([a0, a1, a2, a3].map fun u => (u.toNat : F)) ∧
      [xb0, xb1, xb2, xb3] = ([b0, b1, b2, b3].map fun u => (u.toNat : F)) ∧
      r = .field (acc + (fp8DotScaledZ [a0, a1, a2, a3] [b0, b1, b2, b3] : F)) ∧ h' = h := by
  have body := EvalFn.function_inv find_dot_tile4 (by decide +kernel) ev
  dsimp only [Emitted.Fp8Quire.dot_tile4] at body
  set as : List F := [xa0, xa1, xa2, xa3]
  set bs : List F := [xb0, xb1, xb2, xb3]
  change EvalExpr W [] [("acc", .field acc), ("a", .tuple (as.map Value.field)),
    ("b", .tuple (bs.map Value.field))] _ h r h' at body
  obtain ⟨a0, b0, ha0, hb0, rfl, rfl, body⟩ := step_let_mac (i := 0) rfl rfl rfl rfl rfl body
  obtain ⟨a1, b1, ha1, hb1, rfl, rfl, body⟩ := step_let_mac (i := 1) rfl rfl rfl rfl rfl body
  obtain ⟨a2, b2, ha2, hb2, rfl, rfl, body⟩ := step_let_mac (i := 2) rfl rfl rfl rfl rfl body
  obtain ⟨vs, m1', hArgs, hFn⟩ := body.call_inv
  obtain ⟨v0, vs1, m0', rfl, hA0, hArgs1⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_var (world := W) (h := h) (n := "acc2") rfl v0 m0' hA0; subst m0'
  obtain ⟨v1, vs2, m1'', rfl, hA1, hArgs2⟩ := hArgs1.cons_inv
  obtain ⟨rfl, hm1''⟩ := computes_idx_field (world := W) (h := h) (n := "a") (i := 3) rfl rfl v1 m1'' hA1; subst m1''
  obtain ⟨v2, vs3, m2'', rfl, hA2, hNil⟩ := hArgs2.cons_inv
  obtain ⟨rfl, hm2''⟩ := computes_idx_field (world := W) (h := h) (n := "b") (i := 3) rfl rfl v2 m2'' hA2; subst m2''
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨a3, b3, ha3, hb3, rfl, rfl, rfl, rfl⟩ := mac_eval_sound hFn
  refine ⟨a0, a1, a2, a3, b0, b1, b2, b3, ?_, ?_, rfl, rfl, ?_, rfl⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  · congr 1; simp only [fp8DotScaledZ, Int.cast_add, Int.cast_mul, add_zero]; ring

/-- Helper: evaluate `[var[i0], var[i1], var[i2], var[i3]]`. -/
private theorem eval_array4_idx {locs : Environment F Nat} {nm : String} {xs : List F}
    {i0 i1 i2 i3 : Nat} {v0 v1 v2 v3 : F} {h h' : Heap F} {r : SourceValue F}
    (hnm : locs.find? (·.1 == nm) = some (nm, .tuple (xs.map Value.field)))
    (h0 : xs[i0]? = some v0) (h1 : xs[i1]? = some v1)
    (h2 : xs[i2]? = some v2) (h3 : xs[i3]? = some v3)
    (ev : EvalExpr W [] locs
      (.array [.index (.var nm) i0, .index (.var nm) i1, .index (.var nm) i2, .index (.var nm) i3])
      h r h') :
    r = .tuple [.field v0, .field v1, .field v2, .field v3] ∧ h' = h := by
  obtain ⟨vs, hArgs, rfl⟩ := ev.array_inv
  obtain ⟨x0, vs1, m0, rfl, e0, hArgs1⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0⟩ := computes_idx_field (world := W) (h := h) hnm h0 x0 m0 e0; subst m0
  obtain ⟨x1, vs2, m1, rfl, e1, hArgs2⟩ := hArgs1.cons_inv
  obtain ⟨rfl, hm1⟩ := computes_idx_field (world := W) (h := h) hnm h1 x1 m1 e1; subst m1
  obtain ⟨x2, vs3, m2, rfl, e2, hArgs3⟩ := hArgs2.cons_inv
  obtain ⟨rfl, hm2⟩ := computes_idx_field (world := W) (h := h) hnm h2 x2 m2 e2; subst m2
  obtain ⟨x3, vs4, m3, rfl, e3, hNil⟩ := hArgs3.cons_inv
  obtain ⟨rfl, hm3⟩ := computes_idx_field (world := W) (h := h) hnm h3 x3 m3 e3; subst m3
  obtain ⟨rfl, rfl⟩ := hNil.nil_inv
  exact ⟨rfl, rfl⟩

/-- Helper: invert one `let next = dot_tile4(acc, [a[i0..i3]], [b[i0..i3]]); rest` step. -/
private theorem step_let_tile4 {locs : Environment F Nat} {accName nextName : String}
    {accV : F} {as bs : List F} {i0 i1 i2 i3 : Nat}
    {xa0 xa1 xa2 xa3 xb0 xb1 xb2 xb3 : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (hacc : locs.find? (·.1 == accName) = some (accName, .field accV))
    (ha : locs.find? (·.1 == "a") = some ("a", .tuple (as.map Value.field)))
    (hb : locs.find? (·.1 == "b") = some ("b", .tuple (bs.map Value.field)))
    (ha0 : as[i0]? = some xa0) (ha1 : as[i1]? = some xa1)
    (ha2 : as[i2]? = some xa2) (ha3 : as[i3]? = some xa3)
    (hb0 : bs[i0]? = some xb0) (hb1 : bs[i1]? = some xb1)
    (hb2 : bs[i2]? = some xb2) (hb3 : bs[i3]? = some xb3)
    (ev : EvalExpr W [] locs
      (.letValue (.bind nextName)
        (.call "Fp8Quire::dot_tile4" (some [])
          [.var accName,
           .array [.index (.var "a") i0, .index (.var "a") i1, .index (.var "a") i2, .index (.var "a") i3],
           .array [.index (.var "b") i0, .index (.var "b") i1, .index (.var "b") i2, .index (.var "b") i3]])
        rest) h r h') :
    ∃ a0 a1 a2 a3 b0 b1 b2 b3 : UInt8,
      (∀ x ∈ [a0, a1, a2, a3], isFinite x) ∧ (∀ y ∈ [b0, b1, b2, b3], isFinite y) ∧
      [xa0, xa1, xa2, xa3] = ([a0, a1, a2, a3].map fun u => (u.toNat : F)) ∧
      [xb0, xb1, xb2, xb3] = ([b0, b1, b2, b3].map fun u => (u.toNat : F)) ∧
      EvalExpr W [] ((nextName, .field (accV + (fp8DotScaledZ [a0, a1, a2, a3] [b0, b1, b2, b3] : F))) :: locs)
        rest h r h' := by
  obtain ⟨tileV, m1, bs1, hC, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m1', hArgs, hFn⟩ := hC.call_inv
  obtain ⟨v0, vs1, m0', rfl, hA0, hArgs1⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_var (world := W) (h := h) hacc v0 m0' hA0; subst m0'
  obtain ⟨v1, vs2, m1'', rfl, hA1, hArgs2⟩ := hArgs1.cons_inv
  obtain ⟨rfl, hm1''⟩ := eval_array4_idx ha ha0 ha1 ha2 ha3 hA1; subst m1''
  obtain ⟨v2, vs3, m2'', rfl, hA2, hNil⟩ := hArgs2.cons_inv
  obtain ⟨rfl, hm2''⟩ := eval_array4_idx hb hb0 hb1 hb2 hb3 hA2; subst m2''
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, hfa, hfb, hxa, hxb, rfl, hm1⟩ := dot_tile4_eval_sound hFn
  subst m1
  rw [matchPattern_bind] at hM; cases hM
  exact ⟨a0, a1, a2, a3, b0, b1, b2, b3, hfa, hfb, hxa, hxb, body⟩

/-- Exact `EvalFn` soundness of `Fp8Quire::dot_tile16` (`K_TILE = 16`): enforces ALL 32 input
bytes are finite OCP `FP8 E4M3FN` values (`≠ 0x7F`, `≠ 0xFF`) and computes the exact scaled sum. -/
theorem dot_tile16_eval_sound {acc : F} {xas xbs : List F}
    (haLen : xas.length = 16) (hbLen : xbs.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp8Quire::dot_tile16"
      [.field acc, .tuple (xas.map Value.field), .tuple (xbs.map Value.field)] h r h') :
    ∃ as bs : List UInt8, as.length = 16 ∧ bs.length = 16 ∧
      (∀ a ∈ as, isFinite a) ∧ (∀ b ∈ bs, isFinite b) ∧
      xas = as.map (fun u => (u.toNat : F)) ∧ xbs = bs.map (fun u => (u.toNat : F)) ∧
      r = .field (acc + (fp8DotScaledZ as bs : F)) ∧ h' = h := by
  rcases xas with _ | ⟨xa0, _ | ⟨xa1, _ | ⟨xa2, _ | ⟨xa3, _ | ⟨xa4, _ | ⟨xa5, _ | ⟨xa6, _ | ⟨xa7,
    _ | ⟨xa8, _ | ⟨xa9, _ | ⟨xa10, _ | ⟨xa11, _ | ⟨xa12, _ | ⟨xa13, _ | ⟨xa14, _ | ⟨xa15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at haLen
  rcases xbs with _ | ⟨xb0, _ | ⟨xb1, _ | ⟨xb2, _ | ⟨xb3, _ | ⟨xb4, _ | ⟨xb5, _ | ⟨xb6, _ | ⟨xb7,
    _ | ⟨xb8, _ | ⟨xb9, _ | ⟨xb10, _ | ⟨xb11, _ | ⟨xb12, _ | ⟨xb13, _ | ⟨xb14, _ | ⟨xb15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hbLen
  have body := EvalFn.function_inv find_dot_tile16 (by decide +kernel) ev
  dsimp only [Emitted.Fp8Quire.dot_tile16] at body
  set asL : List F := [xa0, xa1, xa2, xa3, xa4, xa5, xa6, xa7, xa8, xa9, xa10, xa11, xa12, xa13, xa14, xa15]
  set bsL : List F := [xb0, xb1, xb2, xb3, xb4, xb5, xb6, xb7, xb8, xb9, xb10, xb11, xb12, xb13, xb14, xb15]
  change EvalExpr W [] [("acc", .field acc), ("a", .tuple (asL.map Value.field)),
    ("b", .tuple (bsL.map Value.field))] _ h r h' at body
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, hfa0, hfb0, hxa0, hxb0, body⟩ :=
    step_let_tile4 (i0 := 0) (i1 := 1) (i2 := 2) (i3 := 3) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨a4, a5, a6, a7, b4, b5, b6, b7, hfa1, hfb1, hxa1, hxb1, body⟩ :=
    step_let_tile4 (i0 := 4) (i1 := 5) (i2 := 6) (i3 := 7) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨a8, a9, a10, a11, b8, b9, b10, b11, hfa2, hfb2, hxa2, hxb2, body⟩ :=
    step_let_tile4 (i0 := 8) (i1 := 9) (i2 := 10) (i3 := 11) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨vs, m1', hArgs, hFn⟩ := body.call_inv
  obtain ⟨v0, vs1, m0', rfl, hA0, hArgs1⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_var (world := W) (h := h) (n := "acc2") rfl v0 m0' hA0; subst m0'
  obtain ⟨v1, vs2, m1'', rfl, hA1, hArgs2⟩ := hArgs1.cons_inv
  obtain ⟨rfl, hm1''⟩ := eval_array4_idx (nm := "a") (i0 := 12) (i1 := 13) (i2 := 14) (i3 := 15)
    rfl rfl rfl rfl rfl hA1; subst m1''
  obtain ⟨v2, vs3, m2'', rfl, hA2, hNil⟩ := hArgs2.cons_inv
  obtain ⟨rfl, hm2''⟩ := eval_array4_idx (nm := "b") (i0 := 12) (i1 := 13) (i2 := 14) (i3 := 15)
    rfl rfl rfl rfl rfl hA2; subst m2''
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨a12, a13, a14, a15, b12, b13, b14, b15, hfa3, hfb3, hxa3, hxb3, rfl, rfl⟩ :=
    dot_tile4_eval_sound hFn
  set g0 := [a0, a1, a2, a3]; set g1 := [a4, a5, a6, a7]
  set g2 := [a8, a9, a10, a11]; set g3 := [a12, a13, a14, a15]
  set d0 := [b0, b1, b2, b3]; set d1 := [b4, b5, b6, b7]
  set d2 := [b8, b9, b10, b11]; set d3 := [b12, b13, b14, b15]
  refine ⟨g0 ++ g1 ++ g2 ++ g3, d0 ++ d1 ++ d2 ++ d3, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((h | h) | h) | h
    · exact hfa0 x h
    · exact hfa1 x h
    · exact hfa2 x h
    · exact hfa3 x h
  · intro y hy
    simp only [List.mem_append] at hy
    rcases hy with ((h | h) | h) | h
    · exact hfb0 y h
    · exact hfb1 y h
    · exact hfb2 y h
    · exact hfb3 y h
  · change [xa0, xa1, xa2, xa3] ++ [xa4, xa5, xa6, xa7] ++
        [xa8, xa9, xa10, xa11] ++ [xa12, xa13, xa14, xa15] = _
    rw [hxa0, hxa1, hxa2, hxa3]
    rfl
  · change [xb0, xb1, xb2, xb3] ++ [xb4, xb5, xb6, xb7] ++
        [xb8, xb9, xb10, xb11] ++ [xb12, xb13, xb14, xb15] = _
    rw [hxb0, hxb1, hxb2, hxb3]
    rfl
  · congr 1
    have h0 : g0.length = d0.length := rfl
    have h12 : (g0 ++ g1).length = (d0 ++ d1).length := rfl
    have h123 : (g0 ++ g1 ++ g2).length = (d0 ++ d1 ++ d2).length := rfl
    rw [fp8DotScaledZ_append h123, fp8DotScaledZ_append h12, fp8DotScaledZ_append h0]
    push_cast; ring

/-! ## Section 6: Headline AIR Soundness Theorem (`fp8E4M3FnQuireAir_sound`) -/

/-- Chained multi-tile AIR trace predicate for `Fp8Quire::dot_tile16` over `T` tiles (`K = 16 * T ≤ 2^27`). -/
def ChainedFp8Tile16Trace {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    F → List (List F) → List (List F) → F → Prop
  | accIn, [], [], accOut => accIn = accOut
  | accIn, aT :: aRest, bT :: bRest, accOut =>
    ∃ (accMid : F) (rom : WireROM F) (wires : List (WireValue F))
      (output : WireValue F) (rows : List (Circuit.Row F)),
      aT.length = 16 ∧ bT.length = 16 ∧
      compiled.artifact.check rom ⟨"Fp8Quire::dot_tile16", wires, output⟩ rows = .ok () ∧
      DecodesValues specialized.program.enums wires
        (entryValues [.field accIn, .tuple (aT.map Value.field), .tuple (bT.map Value.field)]) ∧
      output.decode specialized.program.enums = some (.field accMid) ∧
      ChainedFp8Tile16Trace compiled accMid aRest bRest accOut
  | _, _, _, _ => False

private theorem chainedFp8Tile16_sound_aux {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    (accZ : Int) (aTiles bTiles : List (List F)) (outF : F)
    (htrace : ChainedFp8Tile16Trace compiled (accZ : F) aTiles bTiles outF) :
    ∃ as bs : List UInt8,
      as.length = aTiles.flatten.length ∧ bs.length = bTiles.flatten.length ∧
      as.length = bs.length ∧
      (∀ a ∈ as, isFinite a) ∧ (∀ b ∈ bs, isFinite b) ∧
      aTiles.flatten = as.map (fun u => (u.toNat : F)) ∧
      bTiles.flatten = bs.map (fun u => (u.toNat : F)) ∧
      outF = ((accZ + fp8DotScaledZ as bs : Int) : F) := by
  induction aTiles generalizing bTiles accZ with
  | nil =>
    cases bTiles with
    | nil =>
      simp only [ChainedFp8Tile16Trace] at htrace
      refine ⟨[], [], rfl, rfl, rfl, by simp, by simp, rfl, rfl, ?_⟩
      simp [fp8DotScaledZ, htrace]
    | cons _ _ => exact False.elim htrace
  | cons aT aRest ih =>
    cases bTiles with
    | nil => exact False.elim htrace
    | cons bT bRest =>
      obtain ⟨accMid, rom, wires, output, rows, ha16, hb16, hchk, hargs, hdec, hrest⟩ := htrace
      obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hchk hargs hdec
      obtain ⟨aBytes, bBytes, haB16, hbB16, hfa, hfb, hmapA, hmapB, hMid, _⟩ :=
        dot_tile16_eval_sound ha16 hb16 hev
      cases hMid
      have hcast : (accZ : F) + (fp8DotScaledZ aBytes bBytes : F) =
          ((accZ + fp8DotScaledZ aBytes bBytes : Int) : F) := by push_cast; rfl
      rw [hcast] at hrest
      obtain ⟨asR, bsR, hlenA, hlenB, hlenAB, hfaR, hfbR, hflatA, hflatB, hout⟩ :=
        ih (accZ + fp8DotScaledZ aBytes bBytes) bRest hrest
      refine ⟨aBytes ++ asR, bBytes ++ bsR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.flatten_cons, ha16, haB16, hlenA]
      · simp [List.flatten_cons, hb16, hbB16, hlenB]
      · simp [haB16, hbB16, hlenAB]
      · intro x hx; rcases List.mem_append.mp hx with h | h
        · exact hfa x h
        · exact hfaR x h
      · intro y hy; rcases List.mem_append.mp hy with h | h
        · exact hfb y h
        · exact hfbR y h
      · simp [List.flatten_cons, List.map_append, hmapA, hflatA]
      · simp [List.flatten_cons, List.map_append, hmapB, hflatB]
      · rw [fp8DotScaledZ_append (by omega), hout]; congr 1; ring

/-- **Headline Theorem (`fp8E4M3FnQuireAir_sound`)**: Any accepting chained Formal Aiur
`Fp8Quire` AIR trace over `K ≤ 2^27` inputs enforces:
1. **Zero NaN-ingress acceptance:** every input is a finite OCP `FP8 E4M3FN` byte
   (`b ≠ 0x7F ∧ b ≠ 0xFF`).
2. **Exact `Int64` quire decoding (zero Goldilocks wraparound):**
   `decodeSigned outF = fp8DotScaledZ as bs` and `isInt64 (decodeSigned outF)`.
3. **Exact rational refinement (scaled by `2^18`):**
   `((decodeSigned outF : Int) : ℚ) = fp8DotQ as bs * (2 ^ 18 : ℚ)`.
4. **Exact Split-K / `K_TILE` / permutation invariance:** zero rounding drift across
   any tiling `tileSize > 0` or any permutation of the `(a_i, b_i)` pairs! -/
theorem fp8E4M3FnQuireAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {aTiles bTiles : List (List F)} {outF : F}
    (htrace : ChainedFp8Tile16Trace compiled 0 aTiles bTiles outF)
    (hk : aTiles.flatten.length ≤ maxK) :
    ∃ as bs : List UInt8,
      as.length = bs.length ∧
      (∀ a ∈ as, isFinite a) ∧ (∀ b ∈ bs, isFinite b) ∧
      aTiles.flatten = as.map (fun u => (u.toNat : F)) ∧
      bTiles.flatten = bs.map (fun u => (u.toNat : F)) ∧
      decodeSigned outF = fp8DotScaledZ as bs ∧
      isInt64 (decodeSigned outF) ∧
      ((decodeSigned outF : Int) : ℚ) = fp8DotQ as bs * (2 ^ 18 : ℚ) ∧
      (∀ (tileSize : Nat) (ht : 0 < tileSize),
        decodeSigned outF = fp8DotScaledZTiled tileSize ht as bs) ∧
      (∀ ps : List (UInt8 × UInt8), (as.zip bs).Perm ps →
        ((decodeSigned outF : Int) : ℚ) = fp8DotPairsQ ps * (2 ^ 18 : ℚ)) := by
  obtain ⟨as, bs, hlenA, _, hlenAB, hfa, hfb, hflatA, hflatB, hout⟩ :=
    chainedFp8Tile16_sound_aux compiled 0 aTiles bTiles outF (by simpa using htrace)
  simp only [Int.zero_add] at hout
  have hbounds := fp8DotScaledZ_goldilocks_and_int64 hlenAB (by omega) hfa hfb
  have hdec : decodeSigned outF = fp8DotScaledZ as bs := by
    rw [hout]
    exact decodeSigned_intCast hbounds.1 hbounds.2.1
  refine ⟨as, bs, hlenAB, hfa, hfb, hflatA, hflatB, hdec, hdec ▸ hbounds.2.2, ?_, ?_, ?_⟩
  · rw [hdec]
    have hq := fp8DotQ_mul_pow18 as bs
    simpa [show (2 : ℚ) ^ 18 = 262144 by norm_num] using hq.symm
  · intro tileSize ht
    rw [hdec, fp8DotScaledZ_tiled_eq tileSize ht as bs hlenAB]
  · intro ps hperm
    rw [hdec]
    have hq := fp8DotQ_mul_pow18 as bs
    rw [fp8DotQ_eq_pairs, fp8DotPairsQ_perm hperm] at hq
    simpa [show (2 : ℚ) ^ 18 = 262144 by norm_num] using hq.symm

/-! ## Section 7: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Float.Fp8Quire.fp8E4M3FnQuireAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fp8E4M3FnQuireAir_sound

/-- info: 'IxCCAiurZkml.Float.Fp8Quire.decode_e4m3fn_rejects_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_e4m3fn_rejects_nan

end IxCCAiurZkml.Float.Fp8Quire
