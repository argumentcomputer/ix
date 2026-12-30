import IxCCAiurZkml.Common
import Aiur.Library.Blake2b512
import Aiur.Library.U64.Hints
import Ix.Crypto.Blake2b512
import Ix.Address.B2M16
import Ix.TensorBlobV1

/-! # RFC 7693 `BLAKE2b-512` & `B2M16` Formal Aiur Core Circuit (`IxCCAiurZkml.Blake2bCore`)

Wires `Aiur.Library.Blake2b512.declarations` (zero edits to `Aiur/**`, reusing 100% of
`UInt8`'s static lookup tables) into `module B2M16`, provides the honest Lean `"u64.add2"` /
`"u64.add3"` / `"bytes_le"` hint dispatcher, emits the prepared `Generic.Program F`, and
proves modular `Generic.SourceSemantics.EvalFn` soundness for every `UInt8`, `UInt64`, and
`Blake2b512` primitive up through `Blake2b512::compress` and `Blake2b512::compress_pair`
against pure Lean `Ix.Crypto.Blake2b512`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Blake2bCore

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open Ix.Crypto.Blake2b512

/-! ## Section 1: Pure `UInt64` / `Digest64` / `Block` / `State` Encoding & Bit Lemmas -/

/-- Encode a single byte as an Aiur `SourceValue F`. -/
def u8Val (b : UInt8) : SourceValue F := .field (b.toNat : F)

/-- Exact 8 little-endian bytes of a `UInt64`. -/
def u64Bytes (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

/-- Pack 8 byte naturals (`< 256`) into a little-endian `UInt64`. -/
def packU64 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : UInt64 :=
  UInt64.ofNat (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
    4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 + 72057594037927936 * b7)

/-- Encode a `UInt64` as an Aiur `U64` (`[U8; 8]`) `SourceValue F`. -/
def u64Val (w : UInt64) : SourceValue F :=
  .tuple ((u64Bytes w).map u8Val)

/-- Encode a `Digest64` as an Aiur `Digest64` (`[U64; 8]`) `SourceValue F`. -/
def digestVal (d : Digest64) : SourceValue F :=
  .tuple ([d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7].map u64Val)

/-- Encode a `Block` as an Aiur `Block128` (`[U64; 16]`) `SourceValue F`. -/
def blockVal (m : Block) : SourceValue F :=
  .tuple ([m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
           m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15].map u64Val)

/-- Encode a `State` as an Aiur `[U64; 16]` `SourceValue F`. -/
def stateVal (s : State) : SourceValue F :=
  .tuple ([s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
           s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15].map u64Val)

/-- Encode a `Parts7` pair for byte `b`: `(b / 128, (b % 128) * 2)`. -/
def parts7Val (b : UInt8) : SourceValue F :=
  .tuple [.field ((b.toNat / 128 : Nat) : F), .field (((b.toNat % 128) * 2 : Nat) : F)]

/-- Low 32-bit unsigned value of `w`. -/
def lo32Nat (w : UInt64) : Nat := w.toNat % 4294967296

/-- High 32-bit unsigned value of `w`. -/
def hi32Nat (w : UInt64) : Nat := w.toNat / 4294967296

theorem u64Byte_toNat (w : UInt64) (k : Nat) (hk : k < 8) :
    ((w >>> (8 * k).toUInt64).toUInt8).toNat = (w.toNat / 2 ^ (8 * k)) % 256 := by
  have hsh : (8 * k).toUInt64.toNat % 64 = 8 * k := by
    have hlt : 8 * k < 18446744073709551616 := by omega
    have : (8 * k).toUInt64.toNat = 8 * k := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
    omega
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hsh, Nat.shiftRight_eq_div_pow]

theorem packU64_toNat {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    (packU64 b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      4294967296 * b4 + 1099511627776 * b5 +
      281474976710656 * b6 + 72057594037927936 * b7 := by
  unfold packU64
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem packU64_u64Val {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    u64Val (packU64 b0 b1 b2 b3 b4 b5 b6 b7) =
      .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
              .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)] := by
  have hw := packU64_toNat h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64Val, u64Bytes, u8Val, List.map_cons, List.map_nil]
  have hb0 : (packU64 b0 b1 b2 b3 b4 b5 b6 b7).toUInt8.toNat = b0 := by
    rw [UInt64.toNat_toUInt8, hw]; omega
  have hb1 : (packU64 b0 b1 b2 b3 b4 b5 b6 b7 >>> 8).toUInt8.toNat = b1 := by
    have := u64Byte_toNat (packU64 b0 b1 b2 b3 b4 b5 b6 b7) 1 (by omega)
    rw [hw] at this; simpa using this.trans (by omega)
  have hb2 : (packU64 b0 b1 b2 b3 b4 b5 b6 b7 >>> 16).toUInt8.toNat = b2 := by
    have := u64Byte_toNat (packU64 b0 b1 b2 b3 b4 b5 b6 b7) 2 (by omega)
    rw [hw] at this; simpa using this.trans (by omega)
  have hb3 : (packU64 b0 b1 b2 b3 b4 b5 b6 b7 >>> 24).toUInt8.toNat = b3 := by
    have := u64Byte_toNat (packU64 b0 b1 b2 b3 b4 b5 b6 b7) 3 (by omega)
    rw [hw] at this; simpa using this.trans (by omega)
  have hb4 : (packU64 b0 b1 b2 b3 b4 b5 b6 b7 >>> 32).toUInt8.toNat = b4 := by
    have := u64Byte_toNat (packU64 b0 b1 b2 b3 b4 b5 b6 b7) 4 (by omega)
    rw [hw] at this; simpa using this.trans (by omega)
  have hb5 : (packU64 b0 b1 b2 b3 b4 b5 b6 b7 >>> 40).toUInt8.toNat = b5 := by
    have := u64Byte_toNat (packU64 b0 b1 b2 b3 b4 b5 b6 b7) 5 (by omega)
    rw [hw] at this; simpa using this.trans (by omega)
  have hb6 : (packU64 b0 b1 b2 b3 b4 b5 b6 b7 >>> 48).toUInt8.toNat = b6 := by
    have := u64Byte_toNat (packU64 b0 b1 b2 b3 b4 b5 b6 b7) 6 (by omega)
    rw [hw] at this; simpa using this.trans (by omega)
  have hb7 : (packU64 b0 b1 b2 b3 b4 b5 b6 b7 >>> 56).toUInt8.toNat = b7 := by
    have := u64Byte_toNat (packU64 b0 b1 b2 b3 b4 b5 b6 b7) 7 (by omega)
    rw [hw] at this; simpa using this.trans (by omega)
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

theorem u64_lo32_eq (w : UInt64) :
    (w.toUInt8.toNat : F) + 256 * ((w >>> 8).toUInt8.toNat : F) +
      65536 * ((w >>> 16).toUInt8.toNat : F) + 16777216 * ((w >>> 24).toUInt8.toNat : F) =
      (lo32Nat w : F) := by
  have hb0 : w.toUInt8.toNat = w.toNat % 256 := UInt64.toNat_toUInt8 w
  have hb1 := u64Byte_toNat w 1 (by omega)
  have hb2 := u64Byte_toNat w 2 (by omega)
  have hb3 := u64Byte_toNat w 3 (by omega)
  have hnat : w.toUInt8.toNat + 256 * (w >>> 8).toUInt8.toNat +
      65536 * (w >>> 16).toUInt8.toNat + 16777216 * (w >>> 24).toUInt8.toNat = lo32Nat w := by
    simp only [lo32Nat, hb0]; simp only [show (8 * 1 : Nat).toUInt64 = 8 from rfl,
      show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl] at hb1 hb2 hb3
    rw [hb1, hb2, hb3]; omega
  rw [← hnat]; push_cast; rfl

theorem u64_hi32_eq (w : UInt64) :
    ((w >>> 32).toUInt8.toNat : F) + 256 * ((w >>> 40).toUInt8.toNat : F) +
      65536 * ((w >>> 48).toUInt8.toNat : F) + 16777216 * ((w >>> 56).toUInt8.toNat : F) =
      (hi32Nat w : F) := by
  have hlt : w.toNat < 2 ^ 64 := w.toNat_lt
  have hb4 := u64Byte_toNat w 4 (by omega)
  have hb5 := u64Byte_toNat w 5 (by omega)
  have hb6 := u64Byte_toNat w 6 (by omega)
  have hb7 := u64Byte_toNat w 7 (by omega)
  have hnat : (w >>> 32).toUInt8.toNat + 256 * (w >>> 40).toUInt8.toNat +
      65536 * (w >>> 48).toUInt8.toNat + 16777216 * (w >>> 56).toUInt8.toNat = hi32Nat w := by
    simp only [hi32Nat]
    simp only [show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
      show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl] at hb4 hb5 hb6 hb7
    rw [hb4, hb5, hb6, hb7]; omega
  rw [← hnat]; push_cast; rfl

/-- Exact 64-bit modular 2-add from Goldilocks half-word carry constraints. -/
theorem add2_u64_of_carries {c d res : UInt64}
    (hcl : let cl : F := ((lo32Nat c : F) + (lo32Nat d : F) - (lo32Nat res : F)) / 4294967296
           cl * (cl - 1) = 0)
    (hch : let cl : F := ((lo32Nat c : F) + (lo32Nat d : F) - (lo32Nat res : F)) / 4294967296
           let ch : F := ((hi32Nat c : F) + (hi32Nat d : F) + cl - (hi32Nat res : F)) / 4294967296
           ch * (ch - 1) = 0) :
    res = c + d := by
  dsimp only at hcl hch
  set clF : F := ((lo32Nat c : F) + (lo32Nat d : F) - (lo32Nat res : F)) / 4294967296
  set chF : F := ((hi32Nat c : F) + (hi32Nat d : F) + clF - (hi32Nat res : F)) / 4294967296
  have hcl_mul : (lo32Nat c : F) + (lo32Nat d : F) - (lo32Nat res : F) = clF * 4294967296 :=
    (div_eq_iff pow2_32_ne_zero).mp rfl
  have hch_mul : (hi32Nat c : F) + (hi32Nat d : F) + clF - (hi32Nat res : F) = chF * 4294967296 :=
    (div_eq_iff pow2_32_ne_zero).mp rfl
  obtain ⟨cl, hcl_le, hcl_eq⟩ : ∃ cl : Nat, cl ≤ 1 ∧ clF = (cl : F) := by
    rcases bool_of_mul_sub_one hcl with h0 | h1
    · exact ⟨0, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by simpa using h1⟩
  obtain ⟨ch, hch_le, hch_eq⟩ : ∃ ch : Nat, ch ≤ 1 ∧ chF = (ch : F) := by
    rcases bool_of_mul_sub_one hch with h0 | h1
    · exact ⟨0, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by simpa using h1⟩
  have hlo_f : ((lo32Nat c + lo32Nat d : Nat) : F) = ((lo32Nat res + cl * 4294967296 : Nat) : F) := by
    push_cast; rw [← hcl_eq]; linear_combination hcl_mul
  have hhi_f : ((hi32Nat c + hi32Nat d + cl : Nat) : F) = ((hi32Nat res + ch * 4294967296 : Nat) : F) := by
    push_cast; rw [← hcl_eq, ← hch_eq]; linear_combination hch_mul
  have hc_lt := c.toNat_lt; have hd_lt := d.toNat_lt; have hr_lt := res.toNat_lt
  have hmod := modulus_eq
  have hlo_n : lo32Nat c + lo32Nat d = lo32Nat res + cl * 4294967296 :=
    natCast_inj (by unfold lo32Nat; omega) (by unfold lo32Nat; omega) hlo_f
  have hhi_n : hi32Nat c + hi32Nat d + cl = hi32Nat res + ch * 4294967296 :=
    natCast_inj (by unfold hi32Nat; omega) (by unfold hi32Nat; omega) hhi_f
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add]
  unfold lo32Nat at hlo_n
  unfold hi32Nat at hhi_n
  omega

/-- Exact 64-bit modular 3-add from Goldilocks half-word carry constraints. -/
theorem add3_u64_of_carries {a b x res : UInt64}
    (hcl : let cl : F := ((lo32Nat a : F) + (lo32Nat b : F) + (lo32Nat x : F) - (lo32Nat res : F)) / 4294967296
           cl * (cl - 1) * (cl - 2) = 0)
    (hch : let cl : F := ((lo32Nat a : F) + (lo32Nat b : F) + (lo32Nat x : F) - (lo32Nat res : F)) / 4294967296
           let ch : F := ((hi32Nat a : F) + (hi32Nat b : F) + (hi32Nat x : F) + cl - (hi32Nat res : F)) / 4294967296
           ch * (ch - 1) * (ch - 2) = 0) :
    res = a + b + x := by
  dsimp only at hcl hch
  set clF : F := ((lo32Nat a : F) + (lo32Nat b : F) + (lo32Nat x : F) - (lo32Nat res : F)) / 4294967296
  set chF : F := ((hi32Nat a : F) + (hi32Nat b : F) + (hi32Nat x : F) + clF - (hi32Nat res : F)) / 4294967296
  have hcl_mul : (lo32Nat a : F) + (lo32Nat b : F) + (lo32Nat x : F) - (lo32Nat res : F) = clF * 4294967296 :=
    (div_eq_iff pow2_32_ne_zero).mp rfl
  have hch_mul : (hi32Nat a : F) + (hi32Nat b : F) + (hi32Nat x : F) + clF - (hi32Nat res : F) = chF * 4294967296 :=
    (div_eq_iff pow2_32_ne_zero).mp rfl
  obtain ⟨cl, hcl_le, hcl_eq⟩ : ∃ cl : Nat, cl ≤ 2 ∧ clF = (cl : F) := by
    rcases carry2_of_cubic hcl with h0 | h1 | h2
    · exact ⟨0, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by simpa using h1⟩
    · exact ⟨2, by omega, by simpa using h2⟩
  obtain ⟨ch, hch_le, hch_eq⟩ : ∃ ch : Nat, ch ≤ 2 ∧ chF = (ch : F) := by
    rcases carry2_of_cubic hch with h0 | h1 | h2
    · exact ⟨0, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by simpa using h1⟩
    · exact ⟨2, by omega, by simpa using h2⟩
  have hlo_f : ((lo32Nat a + lo32Nat b + lo32Nat x : Nat) : F) = ((lo32Nat res + cl * 4294967296 : Nat) : F) := by
    push_cast; rw [← hcl_eq]; linear_combination hcl_mul
  have hhi_f : ((hi32Nat a + hi32Nat b + hi32Nat x + cl : Nat) : F) = ((hi32Nat res + ch * 4294967296 : Nat) : F) := by
    push_cast; rw [← hcl_eq, ← hch_eq]; linear_combination hch_mul
  have ha_lt := a.toNat_lt; have hb_lt := b.toNat_lt; have hx_lt := x.toNat_lt; have hr_lt := res.toNat_lt
  have hmod := modulus_eq
  have hlo_n : lo32Nat a + lo32Nat b + lo32Nat x = lo32Nat res + cl * 4294967296 :=
    natCast_inj (by unfold lo32Nat; omega) (by unfold lo32Nat; omega) hlo_f
  have hhi_n : hi32Nat a + hi32Nat b + hi32Nat x + cl = hi32Nat res + ch * 4294967296 :=
    natCast_inj (by unfold hi32Nat; omega) (by unfold hi32Nat; omega) hhi_f
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_add]
  unfold lo32Nat at hlo_n
  unfold hi32Nat at hhi_n
  omega

private theorem byte_xor_nat (a b k : Nat) :
    ((a ^^^ b) / 2 ^ (8 * k)) % 256 =
      ((a / 2 ^ (8 * k)) % 256) ^^^ ((b / 2 ^ (8 * k)) % 256) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl]
  by_cases hi : i < 8
  · simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
      Nat.testBit_div_two_pow]
  · simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]
    rfl

private theorem u64Byte_xor (a b : UInt64) (k : Nat) (hk : k < 8) :
    ((a ^^^ b) >>> (8 * k).toUInt64).toUInt8 =
      (a >>> (8 * k).toUInt64).toUInt8 ^^^ (b >>> (8 * k).toUInt64).toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_xor, u64Byte_toNat (a ^^^ b) k hk, u64Byte_toNat a k hk, u64Byte_toNat b k hk,
    UInt64.toNat_xor]
  exact byte_xor_nat a.toNat b.toNat k

theorem u64_xor_bytes (a b : UInt64) :
    (u64Bytes (a ^^^ b)) = List.zipWith (· ^^^ ·) (u64Bytes a) (u64Bytes b) := by
  have h0 := u64Byte_xor a b 0 (by omega)
  have h1 := u64Byte_xor a b 1 (by omega)
  have h2 := u64Byte_xor a b 2 (by omega)
  have h3 := u64Byte_xor a b 3 (by omega)
  have h4 := u64Byte_xor a b 4 (by omega)
  have h5 := u64Byte_xor a b 5 (by omega)
  have h6 := u64Byte_xor a b 6 (by omega)
  have h7 := u64Byte_xor a b 7 (by omega)
  simp only [show (8 * 0 : Nat).toUInt64 = 0 from rfl, show (8 * 1 : Nat).toUInt64 = 8 from rfl,
    show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl,
    show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    UInt64.shiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64Bytes, List.zipWith_cons_cons, List.zipWith_nil_left, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem rotR64_toNat_eq (z : UInt64) (r : Nat) (hr1 : 0 < r) (hr2 : r < 64) :
    (rotR64 z r.toUInt64).toNat =
      z.toNat / 2 ^ r + (z.toNat % 2 ^ r) * 2 ^ (64 - r) := by
  have hz : z.toNat < 2 ^ 64 := z.toNat_lt
  have hr_toNat : r.toUInt64.toNat = r := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have hr_u : r.toUInt64.toNat % 64 = r := by rw [hr_toNat]; omega
  have h64r_u : (64 - r.toUInt64).toNat % 64 = 64 - r := by
    have hsub : (64 - r.toUInt64).toNat = 64 - r := by
      rw [UInt64.toNat_sub_of_le]
      · simp [hr_toNat]
      · exact UInt64.le_iff_toNat_le.mpr (by simp [hr_toNat]; omega)
    omega
  unfold rotR64
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, hr_u, h64r_u]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmod : (z.toNat * 2 ^ (64 - r)) % 2 ^ 64 = (z.toNat % 2 ^ r) * 2 ^ (64 - r) := by
    have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_mod_mul_right]
  rw [hmod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hdiv_lt : z.toNat / 2 ^ r < 2 ^ (64 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)]
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact hz
  by_cases hi : i < 64 - r
  · have hhi0 : ((z.toNat % 2 ^ r) * 2 ^ (64 - r)).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(64 - r ≤ i) by omega]
    have hadd : (z.toNat / 2 ^ r + (z.toNat % 2 ^ r) * 2 ^ (64 - r)).testBit i =
        (z.toNat / 2 ^ r).testBit i := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hdiv_lt]
      simp [show ¬(64 - r ≤ i) by omega]
    rw [hhi0, Bool.or_false, hadd]
  · have hlo0 : (z.toNat / 2 ^ r).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hdiv_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hadd : (z.toNat / 2 ^ r + (z.toNat % 2 ^ r) * 2 ^ (64 - r)).testBit i =
        ((z.toNat % 2 ^ r) * 2 ^ (64 - r)).testBit i := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hdiv_lt,
        Nat.testBit_two_pow_mul]
      simp [show 64 - r ≤ i by omega]
    rw [hlo0, Bool.false_or, hadd]

private theorem rotR_byte_shift (z : UInt64) (s k : Nat) (hs1 : 0 < s) (hs2 : s < 8) (hk : k < 8) :
    (((rotR64 z (8 * s).toUInt64) >>> (8 * k).toUInt64).toUInt8) =
      (z >>> (8 * ((k + s) % 8)).toUInt64).toUInt8 := by
  have hz : z.toNat < 2 ^ 64 := z.toNat_lt
  apply UInt8.toNat_inj.mp
  rw [u64Byte_toNat _ k hk, u64Byte_toNat _ ((k + s) % 8) (Nat.mod_lt _ (by omega)),
    rotR64_toNat_eq z (8 * s) (by omega) (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  rw [h256]
  by_cases hi : i < 8
  · simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    have hdiv_lt : z.toNat / 2 ^ (8 * s) < 2 ^ (64 - 8 * s) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact hz
    rw [Nat.mul_comm (z.toNat % 2 ^ (8 * s)), Nat.add_comm, Nat.testBit_two_pow_mul_add _ hdiv_lt]
    by_cases hks : k + s < 8
    · have hlt : i + 8 * k < 64 - 8 * s := by omega
      have hmod : (k + s) % 8 = k + s := Nat.mod_eq_of_lt hks
      simp only [hlt, ↓reduceIte, hmod, Nat.testBit_div_two_pow]
      congr 1; omega
    · have hge : ¬ (i + 8 * k < 64 - 8 * s) := by omega
      have hmod : (k + s) % 8 = k + s - 8 := by omega
      have hlt2 : i + 8 * k - (64 - 8 * s) < 8 * s := by omega
      simp only [hge, ↓reduceIte, hmod, Nat.testBit_mod_two_pow, hlt2, decide_true, Bool.true_and]
      congr 1; omega
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp only [hi, decide_false, Bool.false_and]

theorem rotR32_u64Val (z : UInt64) :
    .tuple [u8Val (z >>> 32).toUInt8, u8Val (z >>> 40).toUInt8,
            u8Val (z >>> 48).toUInt8, u8Val (z >>> 56).toUInt8,
            u8Val z.toUInt8, u8Val (z >>> 8).toUInt8,
            u8Val (z >>> 16).toUInt8, u8Val (z >>> 24).toUInt8] = u64Val (rotR64 z 32) := by
  have h0 := rotR_byte_shift z 4 0 (by omega) (by omega) (by omega)
  have h1 := rotR_byte_shift z 4 1 (by omega) (by omega) (by omega)
  have h2 := rotR_byte_shift z 4 2 (by omega) (by omega) (by omega)
  have h3 := rotR_byte_shift z 4 3 (by omega) (by omega) (by omega)
  have h4 := rotR_byte_shift z 4 4 (by omega) (by omega) (by omega)
  have h5 := rotR_byte_shift z 4 5 (by omega) (by omega) (by omega)
  have h6 := rotR_byte_shift z 4 6 (by omega) (by omega) (by omega)
  have h7 := rotR_byte_shift z 4 7 (by omega) (by omega) (by omega)
  simp only [show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 0 : Nat).toUInt64 = 0 from rfl,
    show (8 * 1 : Nat).toUInt64 = 8 from rfl, show (8 * 2 : Nat).toUInt64 = 16 from rfl,
    show (8 * 3 : Nat).toUInt64 = 24 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    show (0 + 4) % 8 = 4 from rfl, show (1 + 4) % 8 = 5 from rfl,
    show (2 + 4) % 8 = 6 from rfl, show (3 + 4) % 8 = 7 from rfl,
    show (4 + 4) % 8 = 0 from rfl, show (5 + 4) % 8 = 1 from rfl,
    show (6 + 4) % 8 = 2 from rfl, show (7 + 4) % 8 = 3 from rfl,
    UInt64.shiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64Val, u64Bytes, List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7]

theorem rotR24_u64Val (z : UInt64) :
    .tuple [u8Val (z >>> 24).toUInt8, u8Val (z >>> 32).toUInt8,
            u8Val (z >>> 40).toUInt8, u8Val (z >>> 48).toUInt8,
            u8Val (z >>> 56).toUInt8, u8Val z.toUInt8,
            u8Val (z >>> 8).toUInt8, u8Val (z >>> 16).toUInt8] = u64Val (rotR64 z 24) := by
  have h0 := rotR_byte_shift z 3 0 (by omega) (by omega) (by omega)
  have h1 := rotR_byte_shift z 3 1 (by omega) (by omega) (by omega)
  have h2 := rotR_byte_shift z 3 2 (by omega) (by omega) (by omega)
  have h3 := rotR_byte_shift z 3 3 (by omega) (by omega) (by omega)
  have h4 := rotR_byte_shift z 3 4 (by omega) (by omega) (by omega)
  have h5 := rotR_byte_shift z 3 5 (by omega) (by omega) (by omega)
  have h6 := rotR_byte_shift z 3 6 (by omega) (by omega) (by omega)
  have h7 := rotR_byte_shift z 3 7 (by omega) (by omega) (by omega)
  simp only [show (8 * 3 : Nat).toUInt64 = 24 from rfl, show (8 * 0 : Nat).toUInt64 = 0 from rfl,
    show (8 * 1 : Nat).toUInt64 = 8 from rfl, show (8 * 2 : Nat).toUInt64 = 16 from rfl,
    show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    show (0 + 3) % 8 = 3 from rfl, show (1 + 3) % 8 = 4 from rfl,
    show (2 + 3) % 8 = 5 from rfl, show (3 + 3) % 8 = 6 from rfl,
    show (4 + 3) % 8 = 7 from rfl, show (5 + 3) % 8 = 0 from rfl,
    show (6 + 3) % 8 = 1 from rfl, show (7 + 3) % 8 = 2 from rfl,
    UInt64.shiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64Val, u64Bytes, List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7]

theorem rotR16_u64Val (z : UInt64) :
    .tuple [u8Val (z >>> 16).toUInt8, u8Val (z >>> 24).toUInt8,
            u8Val (z >>> 32).toUInt8, u8Val (z >>> 40).toUInt8,
            u8Val (z >>> 48).toUInt8, u8Val (z >>> 56).toUInt8,
            u8Val z.toUInt8, u8Val (z >>> 8).toUInt8] = u64Val (rotR64 z 16) := by
  have h0 := rotR_byte_shift z 2 0 (by omega) (by omega) (by omega)
  have h1 := rotR_byte_shift z 2 1 (by omega) (by omega) (by omega)
  have h2 := rotR_byte_shift z 2 2 (by omega) (by omega) (by omega)
  have h3 := rotR_byte_shift z 2 3 (by omega) (by omega) (by omega)
  have h4 := rotR_byte_shift z 2 4 (by omega) (by omega) (by omega)
  have h5 := rotR_byte_shift z 2 5 (by omega) (by omega) (by omega)
  have h6 := rotR_byte_shift z 2 6 (by omega) (by omega) (by omega)
  have h7 := rotR_byte_shift z 2 7 (by omega) (by omega) (by omega)
  simp only [show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 0 : Nat).toUInt64 = 0 from rfl,
    show (8 * 1 : Nat).toUInt64 = 8 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl,
    show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    show (0 + 2) % 8 = 2 from rfl, show (1 + 2) % 8 = 3 from rfl,
    show (2 + 2) % 8 = 4 from rfl, show (3 + 2) % 8 = 5 from rfl,
    show (4 + 2) % 8 = 6 from rfl, show (5 + 2) % 8 = 7 from rfl,
    show (6 + 2) % 8 = 0 from rfl, show (7 + 2) % 8 = 1 from rfl,
    UInt64.shiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64Val, u64Bytes, List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem rotR63_byte_join (z : UInt64) (k : Nat) (hk : k < 8) :
    (((z >>> (8 * ((k + 7) % 8)).toUInt64).toUInt8.toNat / 128 : Nat) : F) +
      ((((z >>> (8 * k).toUInt64).toUInt8.toNat % 128) * 2 : Nat) : F) =
      ((((rotR64 z 63) >>> (8 * k).toUInt64).toUInt8).toNat : F) := by
  have hz : z.toNat < 2 ^ 64 := z.toNat_lt
  rw [← Nat.cast_add]; congr 1
  rw [u64Byte_toNat _ ((k + 7) % 8) (Nat.mod_lt _ (by omega)), u64Byte_toNat _ k hk,
    u64Byte_toNat _ k hk, show (63 : UInt64) = (63 : Nat).toUInt64 from rfl,
    rotR64_toNat_eq z 63 (by omega) (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  have h128 : (128 : Nat) = 2 ^ 7 := rfl
  have hdiv_lt : z.toNat / 2 ^ 63 < 2 ^ 1 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 63)]; exact hz
  have htop_lt : (z.toNat / 2 ^ (8 * ((k + 7) % 8)) % 256) / 128 < 2 := by omega
  have hlhs_lt : (z.toNat / 2 ^ (8 * ((k + 7) % 8)) % 256) / 128 +
      (z.toNat / 2 ^ (8 * k) % 256 % 128) * 2 < 2 ^ 8 := by omega
  by_cases hi : i < 8
  · rw [h256, Nat.testBit_mod_two_pow, show decide (i < 8) = true by simp [hi], Bool.true_and,
      Nat.testBit_div_two_pow]
    have hmulL : z.toNat / 2 ^ (8 * ((k + 7) % 8)) % 2 ^ 8 / 128 +
        z.toNat / 2 ^ (8 * k) % 2 ^ 8 % 128 * 2 =
        2 ^ 1 * (z.toNat / 2 ^ (8 * k) % 2 ^ 8 % 128) +
        z.toNat / 2 ^ (8 * ((k + 7) % 8)) % 2 ^ 8 / 128 := by ring
    have hmulR : z.toNat / 2 ^ 63 + z.toNat % 2 ^ 63 * 2 ^ (64 - 63) =
        2 ^ 1 * (z.toNat % 2 ^ 63) + z.toNat / 2 ^ 63 := by
      rw [show (64 - 63 : Nat) = 1 from rfl]; ring
    rw [hmulL, hmulR, Nat.testBit_two_pow_mul_add _ htop_lt, Nat.testBit_two_pow_mul_add _ hdiv_lt]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [show (0 : Nat) < 1 by omega, ↓reduceIte, Nat.zero_add]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [show (0 + 7) % 8 = 7 from rfl, Nat.mul_zero, show (0 : Nat) < 1 by omega, ↓reduceIte]
        rw [h128, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
        simp only [show decide (0 + 7 < 8) = true from rfl, Bool.true_and, Nat.testBit_div_two_pow]
      · have hnotlt : ¬ (8 * k < 1) := by omega
        have hlt63 : 8 * k - 1 < 63 := by omega
        have hprev : (k + 7) % 8 = k - 1 := by omega
        simp only [hnotlt, ↓reduceIte, Nat.testBit_mod_two_pow, hlt63, decide_true, Bool.true_and, hprev]
        rw [h128, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
        simp only [show decide (0 + 7 < 8) = true from rfl, Bool.true_and, Nat.testBit_div_two_pow]
        congr 1; omega
    · have hnotlt1 : ¬ (i < 1) := by omega
      have hnotlt2 : ¬ (i + 8 * k < 1) := by omega
      have hlt63 : i + 8 * k - 1 < 63 := by omega
      simp only [hnotlt1, hnotlt2, ↓reduceIte, h128, Nat.testBit_mod_two_pow,
        show decide (i - 1 < 7) = true by simp; omega,
        show decide (i - 1 < 8) = true by simp; omega,
        show decide (i + 8 * k - 1 < 63) = true by simp; omega,
        Bool.true_and, Nat.testBit_div_two_pow]
      congr 1; omega
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlhs_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
    rw [h256, Nat.testBit_mod_two_pow]; simp [hi]

theorem rotR63_u64Val (z : UInt64) :
    let j (hi lo : UInt8) : SourceValue F :=
      .field (((hi.toNat / 128 : Nat) : F) + (((lo.toNat % 128) * 2 : Nat) : F))
    .tuple [j (z >>> 56).toUInt8 z.toUInt8,
            j z.toUInt8 (z >>> 8).toUInt8,
            j (z >>> 8).toUInt8 (z >>> 16).toUInt8,
            j (z >>> 16).toUInt8 (z >>> 24).toUInt8,
            j (z >>> 24).toUInt8 (z >>> 32).toUInt8,
            j (z >>> 32).toUInt8 (z >>> 40).toUInt8,
            j (z >>> 40).toUInt8 (z >>> 48).toUInt8,
            j (z >>> 48).toUInt8 (z >>> 56).toUInt8] = u64Val (rotR64 z 63) := by
  have h0 := rotR63_byte_join z 0 (by omega)
  have h1 := rotR63_byte_join z 1 (by omega)
  have h2 := rotR63_byte_join z 2 (by omega)
  have h3 := rotR63_byte_join z 3 (by omega)
  have h4 := rotR63_byte_join z 4 (by omega)
  have h5 := rotR63_byte_join z 5 (by omega)
  have h6 := rotR63_byte_join z 6 (by omega)
  have h7 := rotR63_byte_join z 7 (by omega)
  simp only [show (0 + 7) % 8 = 7 from rfl, show (1 + 7) % 8 = 0 from rfl,
    show (2 + 7) % 8 = 1 from rfl, show (3 + 7) % 8 = 2 from rfl,
    show (4 + 7) % 8 = 3 from rfl, show (5 + 7) % 8 = 4 from rfl,
    show (6 + 7) % 8 = 5 from rfl, show (7 + 7) % 8 = 6 from rfl,
    show (8 * 0 : Nat).toUInt64 = 0 from rfl, show (8 * 1 : Nat).toUInt64 = 8 from rfl,
    show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl,
    show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    UInt64.shiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64Val, u64Bytes, u8Val, List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## Section 2: Formal Aiur `module B2M16` Wiring `Aiur.Library.Blake2b512` -/

def b2m16Dependencies : Modules.Program Nat :=
  Aiur.Library.Blake2b512.dependencies.append Aiur.Library.Blake2b512.declarations

def b2m16Declarations : Modules.Program Nat := aiur_library% b2m16Dependencies ⟦
module B2M16 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = Blake2b512::Digest64;
  type Block128 = Blake2b512::Block128;
  type RawU64 = [Field; 8];
  type RawDigest64 = [[Field; 8]; 8];
  type RawBlock128 = [[Field; 8]; 16];

  inline fn u64_to_fields(w: U64) -> RawU64 {
    [UInt8::to_field(w[0]), UInt8::to_field(w[1]), UInt8::to_field(w[2]), UInt8::to_field(w[3]),
     UInt8::to_field(w[4]), UInt8::to_field(w[5]), UInt8::to_field(w[6]), UInt8::to_field(w[7])]
  }

  inline fn digest_from_fields(d: RawDigest64) -> Digest64 {
    [UInt64::from_fields(d[0]), UInt64::from_fields(d[1]),
     UInt64::from_fields(d[2]), UInt64::from_fields(d[3]),
     UInt64::from_fields(d[4]), UInt64::from_fields(d[5]),
     UInt64::from_fields(d[6]), UInt64::from_fields(d[7])]
  }

  inline fn digest_to_fields(d: Digest64) -> RawDigest64 {
    [u64_to_fields(d[0]), u64_to_fields(d[1]), u64_to_fields(d[2]), u64_to_fields(d[3]),
     u64_to_fields(d[4]), u64_to_fields(d[5]), u64_to_fields(d[6]), u64_to_fields(d[7])]
  }

  inline fn block_from_fields(b: RawBlock128) -> Block128 {
    [UInt64::from_fields(b[0]),  UInt64::from_fields(b[1]),
     UInt64::from_fields(b[2]),  UInt64::from_fields(b[3]),
     UInt64::from_fields(b[4]),  UInt64::from_fields(b[5]),
     UInt64::from_fields(b[6]),  UInt64::from_fields(b[7]),
     UInt64::from_fields(b[8]),  UInt64::from_fields(b[9]),
     UInt64::from_fields(b[10]), UInt64::from_fields(b[11]),
     UInt64::from_fields(b[12]), UInt64::from_fields(b[13]),
     UInt64::from_fields(b[14]), UInt64::from_fields(b[15])]
  }

  inline fn u64_eq_constrain(a: U64, b: U64) -> () {
    constrain_eq!(UInt8::to_field(a[0]), UInt8::to_field(b[0]), "b2m16 word byte 0");
    constrain_eq!(UInt8::to_field(a[1]), UInt8::to_field(b[1]), "b2m16 word byte 1");
    constrain_eq!(UInt8::to_field(a[2]), UInt8::to_field(b[2]), "b2m16 word byte 2");
    constrain_eq!(UInt8::to_field(a[3]), UInt8::to_field(b[3]), "b2m16 word byte 3");
    constrain_eq!(UInt8::to_field(a[4]), UInt8::to_field(b[4]), "b2m16 word byte 4");
    constrain_eq!(UInt8::to_field(a[5]), UInt8::to_field(b[5]), "b2m16 word byte 5");
    constrain_eq!(UInt8::to_field(a[6]), UInt8::to_field(b[6]), "b2m16 word byte 6");
    constrain_eq!(UInt8::to_field(a[7]), UInt8::to_field(b[7]), "b2m16 word byte 7");
  }

  inline fn digest_eq_constrain(a: Digest64, b: Digest64) -> () {
    u64_eq_constrain(a[0], b[0]);
    u64_eq_constrain(a[1], b[1]);
    u64_eq_constrain(a[2], b[2]);
    u64_eq_constrain(a[3], b[3]);
    u64_eq_constrain(a[4], b[4]);
    u64_eq_constrain(a[5], b[5]);
    u64_eq_constrain(a[6], b[6]);
    u64_eq_constrain(a[7], b[7]);
  }

  -- Exact RFC 7693 `IxB2mLeaf` initial chaining state:
  -- `personal = "ix/b2m/leaf/v1\0\0"`, `salt = idx_u64_le || len_u32_le || is_root_u32_le`.
  inline fn b2m_leaf_init(idx: U64, len_u32: [U8; 4], is_root: Field) -> Digest64 {
    constrain_eq!(is_root * (is_root - 1), 0, "b2m leaf is_root must be boolean");
    let is_root_u8: U8 = match is_root {
      0 => { UInt8::BYTE_0 },
      _ => { UInt8::BYTE_1 },
    };
    let iv_w = Blake2b512::iv();
    let p5: U64 = [len_u32[0], len_u32[1], len_u32[2], len_u32[3],
                   is_root_u8, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    let h4 = Blake2b512::u64_xor(iv_w[4], idx);
    let h5 = Blake2b512::u64_xor(iv_w[5], p5);
    [
      [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      iv_w[1],
      iv_w[2],
      iv_w[3],
      h4,
      h5,
      [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_153, UInt8::BYTE_153, UInt8::BYTE_180, UInt8::BYTE_172, UInt8::BYTE_115],
      [UInt8::BYTE_28, UInt8::BYTE_64, UInt8::BYTE_24, UInt8::BYTE_60, UInt8::BYTE_111, UInt8::BYTE_252, UInt8::BYTE_224, UInt8::BYTE_91]
    ]
  }

  -- Exact RFC 7693 `IxB2mNode` initial chaining state:
  -- `personal = "ix/b2m/node/v1\0\0"`, `salt = is_root_u32_le || 0u96`.
  inline fn b2m_node_init(is_root: Field) -> Digest64 {
    constrain_eq!(is_root * (is_root - 1), 0, "b2m node is_root must be boolean");
    let iv_w = Blake2b512::iv();
    let h4: U64 = match is_root {
      0 => { iv_w[4] },
      _ => { [UInt8::BYTE_208, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81] },
    };
    [
      [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      iv_w[1],
      iv_w[2],
      iv_w[3],
      h4,
      iv_w[5],
      [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_153, UInt8::BYTE_153, UInt8::BYTE_180, UInt8::BYTE_172, UInt8::BYTE_113],
      [UInt8::BYTE_22, UInt8::BYTE_69, UInt8::BYTE_27, UInt8::BYTE_60, UInt8::BYTE_111, UInt8::BYTE_252, UInt8::BYTE_224, UInt8::BYTE_91]
    ]
  }

  -- Compute `IxB2mLeaf` initial chaining value from checked public field bytes.
  fn leaf_init(idx: RawU64, len_u32: [Field; 4], is_root: Field) -> RawDigest64 {
    let idx_u = UInt64::from_fields(idx);
    let (l0, l1) = UInt8::from_fields(len_u32[0], len_u32[1]);
    let (l2, l3) = UInt8::from_fields(len_u32[2], len_u32[3]);
    digest_to_fields(b2m_leaf_init(idx_u, [l0, l1, l2, l3], is_root))
  }

  -- Monotone 8-byte word zero-padding check (`P1-3.A`):
  -- enforces `m[0..7] ∈ {0, 1}`, `m[i] >= m[i+1]`, `(1 - m[i]) * word[i] == 0`,
  -- `rem_out = rem_in - sum(m)`, and cross-word monotonicity `(1 - m[7]) * rem_out == 0`.
  fn check_word_zero_pad(word: RawU64, rem_in: Field) -> Field {
    let m = hint::<[Field; 8]>("b2m.pad_mask8", rem_in);
    let m0 = m[0];
    let m1 = m[1];
    let m2 = m[2];
    let m3 = m[3];
    let m4 = m[4];
    let m5 = m[5];
    let m6 = m[6];
    let m7 = m[7];
    constrain_eq!(m0 * (m0 - 1), 0, "b2m pad mask bit 0");
    constrain_eq!(m1 * (m1 - 1), 0, "b2m pad mask bit 1");
    constrain_eq!(m2 * (m2 - 1), 0, "b2m pad mask bit 2");
    constrain_eq!(m3 * (m3 - 1), 0, "b2m pad mask bit 3");
    constrain_eq!(m4 * (m4 - 1), 0, "b2m pad mask bit 4");
    constrain_eq!(m5 * (m5 - 1), 0, "b2m pad mask bit 5");
    constrain_eq!(m6 * (m6 - 1), 0, "b2m pad mask bit 6");
    constrain_eq!(m7 * (m7 - 1), 0, "b2m pad mask bit 7");
    constrain_eq!((1 - m0) * m1, 0, "b2m pad mask mono 0");
    constrain_eq!((1 - m1) * m2, 0, "b2m pad mask mono 1");
    constrain_eq!((1 - m2) * m3, 0, "b2m pad mask mono 2");
    constrain_eq!((1 - m3) * m4, 0, "b2m pad mask mono 3");
    constrain_eq!((1 - m4) * m5, 0, "b2m pad mask mono 4");
    constrain_eq!((1 - m5) * m6, 0, "b2m pad mask mono 5");
    constrain_eq!((1 - m6) * m7, 0, "b2m pad mask mono 6");
    constrain_eq!((1 - m0) * word[0], 0, "b2m pad zero byte 0");
    constrain_eq!((1 - m1) * word[1], 0, "b2m pad zero byte 1");
    constrain_eq!((1 - m2) * word[2], 0, "b2m pad zero byte 2");
    constrain_eq!((1 - m3) * word[3], 0, "b2m pad zero byte 3");
    constrain_eq!((1 - m4) * word[4], 0, "b2m pad zero byte 4");
    constrain_eq!((1 - m5) * word[5], 0, "b2m pad zero byte 5");
    constrain_eq!((1 - m6) * word[6], 0, "b2m pad zero byte 6");
    constrain_eq!((1 - m7) * word[7], 0, "b2m pad zero byte 7");
    let rem_out = rem_in - (m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7);
    constrain_eq!((1 - m7) * rem_out, 0, "b2m pad mask cross-word mono");
    rem_out
  }

  -- Enforce trailing zero-padding `block[active_len .. 127] == 0` for `0 <= active_len <= 128`
  -- across all 16 words (`r16 == 0` guarantees exact length consumption with zero wraparound).
  inline fn check_block_zero_pad(block: RawBlock128, active_len: Field) -> () {
    let r1  = check_word_zero_pad(block[0],  active_len);
    let r2  = check_word_zero_pad(block[1],  r1);
    let r3  = check_word_zero_pad(block[2],  r2);
    let r4  = check_word_zero_pad(block[3],  r3);
    let r5  = check_word_zero_pad(block[4],  r4);
    let r6  = check_word_zero_pad(block[5],  r5);
    let r7  = check_word_zero_pad(block[6],  r6);
    let r8  = check_word_zero_pad(block[7],  r7);
    let r9  = check_word_zero_pad(block[8],  r8);
    let r10 = check_word_zero_pad(block[9],  r9);
    let r11 = check_word_zero_pad(block[10], r10);
    let r12 = check_word_zero_pad(block[11], r11);
    let r13 = check_word_zero_pad(block[12], r12);
    let r14 = check_word_zero_pad(block[13], r13);
    let r15 = check_word_zero_pad(block[14], r14);
    let r16 = check_word_zero_pad(block[15], r15);
    constrain_eq!(r16, 0, "b2m block zero-pad length exhaustion");
  }

  -- Active byte count `∈ [0, 128]` for `leaf_block_step(t_lo, is_last)`:
  -- non-final (`is_last == 0`) => 128; final with `t_lo == 0` => 0;
  -- final with `t_lo > 0` and `t_lo % 128 == 0` => 128; else `t_lo % 128`.
  fn leaf_step_active_len(t_lo: RawU64, is_last: Field) -> Field {
    let t_sum = t_lo[0] + t_lo[1] + t_lo[2] + t_lo[3] +
                t_lo[4] + t_lo[5] + t_lo[6] + t_lo[7];
    let tb = UInt8::raw_bit_decomposition(t_lo[0]);
    let rem = tb[0] + 2 * tb[1] + 4 * tb[2] + 8 * tb[3] +
              16 * tb[4] + 32 * tb[5] + 64 * tb[6];
    let final_len = match t_sum {
      0 => { 0 },
      _ => {
        match rem {
          0 => { 128 },
          _ => { rem },
        }
      },
    };
    match is_last {
      0 => { 128 },
      _ => { final_len },
    }
  }

  -- Single 128-byte compression step for streaming `B2M16` leaf chunks (`0 <= L <= 16,384` bytes).
  -- Enforces trailing zero-padding `block[active_len .. 127] == 0` in-circuit on final blocks (`P1-3.A`).
  fn leaf_block_step(h_in: RawDigest64, block: RawBlock128, t_lo: RawU64, is_last: Field) -> RawDigest64 {
    constrain_eq!(is_last * (is_last - 1), 0, "b2m leaf_block_step is_last must be boolean");
    let h_u = digest_from_fields(h_in);
    let m_u = block_from_fields(block);
    let t_u = UInt64::from_fields(t_lo);
    let active_len = leaf_step_active_len(t_lo, is_last);
    check_block_zero_pad(block, active_len);
    digest_to_fields(Blake2b512::compress(h_u, m_u, t_u, UInt64::ZERO, is_last))
  }

  -- Single-block (`L <= 128` bytes) `IxB2mLeaf` opening verification against `expected_cv`.
  -- Enforces trailing zero-padding `block[len_byte .. 127] == 0` in-circuit (`P1-3.A`).
  fn verify_leaf_single_block(
    expected_cv: RawDigest64,
    block: RawBlock128,
    idx: RawU64,
    len_byte: Field,
    is_root: Field
  ) -> Field {
    let lb = UInt8::raw_bit_decomposition(len_byte);
    constrain_eq!(lb[7] * (lb[0] + lb[1] + lb[2] + lb[3] + lb[4] + lb[5] + lb[6]), 0,
      "b2m single-block len_byte must be <= 128");
    let len_u8 = UInt8::from_field(len_byte);
    let exp_u = digest_from_fields(expected_cv);
    let m_u = block_from_fields(block);
    check_block_zero_pad(block, len_byte);
    let idx_u = UInt64::from_fields(idx);
    let h0 = b2m_leaf_init(idx_u, [len_u8, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], is_root);
    let t_lo: U64 = [len_u8, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    let actual = Blake2b512::compress(h0, m_u, t_lo, UInt64::ZERO, 1);
    digest_eq_constrain(actual, exp_u);
    1
  }

  -- Single-block 2-to-1 `IxB2mNode` compression (`left || right`, 128 bytes).
  fn hash_node(left: RawDigest64, right: RawDigest64, is_root: Field) -> RawDigest64 {
    let l_u = digest_from_fields(left);
    let r_u = digest_from_fields(right);
    digest_to_fields(Blake2b512::compress_pair(b2m_node_init(is_root), l_u, r_u))
  }

  -- Single Merkle-path inclusion step: verifies `parent_cv == hashNode(left, right, is_root)`
  -- where `(left, right) = if is_right == 0 then (child_cv, sibling_cv) else (sibling_cv, child_cv)`.
  fn verify_merkle_step(
    parent_cv: RawDigest64,
    child_cv: RawDigest64,
    sibling_cv: RawDigest64,
    is_right: Field,
    is_root: Field
  ) -> Field {
    constrain_eq!(is_right * (is_right - 1), 0, "b2m merkle is_right must be boolean");
    let parent_u = digest_from_fields(parent_cv);
    let child_u = digest_from_fields(child_cv);
    let sibling_u = digest_from_fields(sibling_cv);
    let (l_u, r_u) = match is_right {
      0 => { (child_u, sibling_u) },
      _ => { (sibling_u, child_u) },
    };
    let computed = Blake2b512::compress_pair(b2m_node_init(is_root), l_u, r_u);
    digest_eq_constrain(computed, parent_u);
    1
  }

  -- Fail-closed `TensorBlobV1` (`0xE9 14`, `IxVersion = [0x00, 0x06]`) header verification on
  -- word 0 (bytes `0..7`): checks magic `[0xE9, 0x14, 0x00, 0x06]`, valid `DType` wire code
  -- (`{0x01..0x08, 0x10..0x12}`), mandatory `flags` bit 1 (`canonicalQNaNOnly == 1`) with
  -- reserved bits `3..7 == 0`, and `rank <= 8`.
  fn check_tensor_blob_v1_header(word0: RawU64) -> Field {
    constrain_eq!(word0[0], 233, "TensorBlobV1 magic byte 0 (0xE9)");
    constrain_eq!(word0[1], 20,  "TensorBlobV1 tag byte 1 (0x14)");
    constrain_eq!(word0[2], 0,   "TensorBlobV1 major version (0x00)");
    constrain_eq!(word0[3], 6,   "TensorBlobV1 minor version (0x06)");
    -- dtype in {1..8, 16..18} via pure degree-2 bit constraints on raw_bit_decomposition:
    let db = UInt8::raw_bit_decomposition(word0[4]);
    constrain_eq!(db[5], 0, "TensorBlobV1 dtype bit 5");
    constrain_eq!(db[6], 0, "TensorBlobV1 dtype bit 6");
    constrain_eq!(db[7], 0, "TensorBlobV1 dtype bit 7");
    constrain_eq!(db[3] * (db[0] + db[1] + db[2] + db[4]), 0, "TensorBlobV1 dtype 8-only");
    let db01 = db[0] * db[1];
    constrain_eq!(db[4] * (db[2] + db01), 0, "TensorBlobV1 dtype int codes");
    let dz01 = (1 - db[0]) * (1 - db[1]);
    let dz23 = (1 - db[2]) * (1 - db[3]);
    let dz03 = dz01 * dz23;
    constrain_eq!(dz03 * (1 - db[4]), 0, "TensorBlobV1 dtype nonzero");
    -- flags: bit 0 (`finiteOnly`) and bit 1 (`canonicalQNaNOnly`) MUST be 1, reserved bits 3..7 MUST be 0 (`P1-3.B`):
    let fb = UInt8::raw_bit_decomposition(word0[5]);
    constrain_eq!(fb[0], 1, "TensorBlobV1 finiteOnly flag");
    constrain_eq!(fb[1], 1, "TensorBlobV1 canonicalQNaNOnly flag");
    constrain_eq!(fb[3], 0, "TensorBlobV1 flags reserved bit 3");
    constrain_eq!(fb[4], 0, "TensorBlobV1 flags reserved bit 4");
    constrain_eq!(fb[5], 0, "TensorBlobV1 flags reserved bit 5");
    constrain_eq!(fb[6], 0, "TensorBlobV1 flags reserved bit 6");
    constrain_eq!(fb[7], 0, "TensorBlobV1 flags reserved bit 7");
    -- rank <= 8:
    let rb = UInt8::raw_bit_decomposition(word0[6]);
    constrain_eq!(rb[4], 0, "TensorBlobV1 rank bit 4");
    constrain_eq!(rb[5], 0, "TensorBlobV1 rank bit 5");
    constrain_eq!(rb[6], 0, "TensorBlobV1 rank bit 6");
    constrain_eq!(rb[7], 0, "TensorBlobV1 rank bit 7");
    constrain_eq!(rb[3] * (rb[0] + rb[1] + rb[2]), 0, "TensorBlobV1 rank <= 8");
    let _ = UInt8::from_field(word0[7]);
    1
  }

  -- Single-block (`L <= 128` bytes) `TensorBlobV1` (`0xE9 14`) header + `B2M16` opening.
  fn verify_tensor_blob_v1_single_block(
    root64: RawDigest64,
    block0: RawBlock128,
    len_byte: Field
  ) -> Field {
    let _ = check_tensor_blob_v1_header(block0[0]);
    verify_leaf_single_block(root64, block0, [0, 0, 0, 0, 0, 0, 0, 0], len_byte, 1)
  }
}
⟧

/-- Complete self-contained `B2M16` module program over Goldilocks `F` (sharing `UInt8` tables). -/
def program : Modules.Program F :=
  (Aiur.Library.U8.source
    |>.append Aiur.Library.U64.declarations
    |>.append Aiur.Library.List.declarations
    |>.append Aiur.Library.Field.declarations
    |>.append Aiur.Library.Bytes.declarations
    |>.append Aiur.Library.Blake2b512.declarations
    |>.append b2m16Declarations).toField F

/-- Pointer-free public entrypoints of `B2M16`. -/
def publicEntries : List String := [
  "B2M16::leaf_init",
  "B2M16::leaf_block_step",
  "B2M16::verify_leaf_single_block",
  "B2M16::hash_node",
  "B2M16::verify_merkle_step",
  "B2M16::check_tensor_blob_v1_header",
  "B2M16::verify_tensor_blob_v1_single_block"
]

/-! ## Section 3: Honest Lean Hint Dispatcher (`u64.add2`, `u64.add3`, `bytes_le`) -/

private def decodeU64Key : Constant F → Except HintError UInt64
  | .tuple [.field b0, .field b1, .field b2, .field b3,
            .field b4, .field b5, .field b6, .field b7] =>
    .ok (packU64 b0.val b1.val b2.val b3.val b4.val b5.val b6.val b7.val)
  | _ => .error (.message "expected [Field; 8] u64 word in hint key")

private def encodeU64Hint (w : UInt64) : Constant F :=
  .tuple ((u64Bytes w).map fun b => .field (b.toNat : F))

/-- Honest hint dispatcher for `Blake2b512` / `B2M16`: supplies `"u64.add2"`, `"u64.add3"`,
`"b2m.pad_mask8"`, and delegates `"bytes_le"` to `Aiur.Library.U64.hints`. -/
def hints (fallback : HintDispatcher F := Aiur.Library.U64.hints ZMod.val) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "u64.add2", .tuple [ka, kb] => do
      let a ← decodeU64Key ka
      let b ← decodeU64Key kb
      return encodeU64Hint (a + b)
    | "u64.add3", .tuple [ka, kb, kc] => do
      let a ← decodeU64Key ka
      let b ← decodeU64Key kb
      let c ← decodeU64Key kc
      return encodeU64Hint (a + b + c)
    | "b2m.pad_mask8", .field remF =>
      let r := remF.val
      .ok (.tuple ((List.range 8).map fun i => .field (if i < r then 1 else 0)))
    | "b2m.pad_mask8", _ =>
      .error (.message "b2m.pad_mask8: expected field rem_in")
    | _, _ => fallback channel key

/-! ## Section 4: Emit Prepared `Generic.Program F` & Generic `EvalTo` Helpers -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Blake2bCore.Emitted program publicEntries true
end Emit

/-- Prepared `Generic.Source F` for `B2M16` sharing `UInt8.StaticTables.coreTables`. -/
def source : Generic.Source F := ⟨Emitted.program, coreTables, tablesChecked⟩

/-- World for `B2M16` source-semantics proofs. -/
abbrev W : World F := source.world

/-- `e`, evaluated at `h` under `locals` in `W`, always returns `val` without mutating `h`. -/
def EvalTo (h : Heap F) (locals : Environment F Nat)
    (e : Generic.Expr F) (val : SourceValue F) : Prop :=
  ∀ r h', EvalExpr W [] locals e h r h' → r = val ∧ h' = h

/-- `es`, evaluated at `h` under `locals` in `W`, always returns `vals` without mutating `h`. -/
def EvalArgsTo (h : Heap F) (locals : Environment F Nat)
    (es : List (Generic.Expr F)) (vals : List (SourceValue F)) : Prop :=
  ∀ rs h', EvalArgs W [] locals es h rs h' → rs = vals ∧ h' = h

section EvalToLemmas
variable {h : Heap F} {locals : Environment F Nat}

theorem evalTo_lit (c : F) : EvalTo h locals (.literal c) (.field c) := by
  intro r h' ev; exact ev.literal_inv

theorem evalTo_var {n : String} {v : SourceValue F}
    (hn : locals.find? (·.1 == n) = some (n, v)) :
    EvalTo h locals (.var n) v := by
  intro r h' ev
  obtain ⟨hl, rfl⟩ := ev.var_inv
  rw [hn] at hl; cases hl; exact ⟨rfl, rfl⟩

theorem evalTo_index {e : Generic.Expr F} {xs : List (SourceValue F)} {i : Nat} {v : SourceValue F}
    (he : EvalTo h locals e (.tuple xs)) (hi : xs[i]? = some v) :
    EvalTo h locals (.index e i) v := by
  intro r h' ev
  obtain ⟨inp, hv, hp⟩ := evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := he inp h' hv
  simp only [projectValue, hi, pure, Except.pure, Except.ok.injEq] at hp
  exact ⟨hp.symm, rfl⟩

theorem evalTo_project {e : Generic.Expr F} {xs : List (SourceValue F)} {i : Nat} {v : SourceValue F}
    (he : EvalTo h locals e (.tuple xs)) (hi : xs[i]? = some v) :
    EvalTo h locals (.project e i) v := by
  intro r h' ev
  obtain ⟨inp, hv, hp⟩ := evalExpr_project_inv ev
  obtain ⟨rfl, rfl⟩ := he inp h' hv
  simp only [projectValue, hi, pure, Except.pure, Except.ok.injEq] at hp
  exact ⟨hp.symm, rfl⟩

theorem evalArgsTo_nil : EvalArgsTo h locals [] [] := by
  intro rs h' ev; exact ev.nil_inv

theorem evalArgsTo_cons {e : Generic.Expr F} {es : List (Generic.Expr F)}
    {v : SourceValue F} {vs : List (SourceValue F)}
    (he : EvalTo h locals e v) (hes : EvalArgsTo h locals es vs) :
    EvalArgsTo h locals (e :: es) (v :: vs) := by
  intro rs h' ev
  obtain ⟨x, xs, m, rfl, hx, hxs⟩ := ev.cons_inv
  obtain ⟨rfl, hm⟩ := he x m hx; subst m
  obtain ⟨rfl, rfl⟩ := hes xs h' hxs
  exact ⟨rfl, rfl⟩

theorem evalTo_tuple {es : List (Generic.Expr F)} {vs : List (SourceValue F)}
    (hes : EvalArgsTo h locals es vs) :
    EvalTo h locals (.tuple es) (.tuple vs) := by
  intro r h' ev
  obtain ⟨rs, hArgs, rfl⟩ := ev.tuple_inv
  obtain ⟨rfl, rfl⟩ := hes rs h' hArgs
  exact ⟨rfl, rfl⟩

theorem evalTo_array {es : List (Generic.Expr F)} {vs : List (SourceValue F)}
    (hes : EvalArgsTo h locals es vs) :
    EvalTo h locals (.array es) (.tuple vs) := by
  intro r h' ev
  obtain ⟨rs, hArgs, rfl⟩ := ev.array_inv
  obtain ⟨rfl, rfl⟩ := hes rs h' hArgs
  exact ⟨rfl, rfl⟩

theorem evalTo_ascribe {t : Generic.Ty} {e : Generic.Expr F} {v : SourceValue F}
    (he : EvalTo h locals e v) :
    EvalTo h locals (.builtin (.ascribe t) [e]) v := by
  intro r h' ev
  cases ev with
  | builtin items applied =>
    obtain ⟨x, xs, m, rfl, hx, hxs⟩ := items.cons_inv
    obtain ⟨rfl, hm⟩ := he x m hx; subst m
    obtain ⟨rfl, rfl⟩ := hxs.nil_inv
    simp only [Builtin.apply, Except.ok.injEq] at applied
    exact ⟨applied.symm, rfl⟩

theorem evalTo_call {name : String} {es : List (Generic.Expr F)}
    {vs : List (SourceValue F)} {out : SourceValue F}
    (hes : EvalArgsTo h locals es vs)
    (hfn : ∀ r h', EvalFn W name vs h r h' → r = out ∧ h' = h) :
    EvalTo h locals (.call name (some []) es) out := by
  intro r h' ev
  obtain ⟨rs, m, hArgs, hCall⟩ := ev.call_inv
  obtain ⟨rfl, hm⟩ := hes rs m hArgs; subst m
  simp only [instanceName_plain_some] at hCall
  exact hfn r h' hCall

theorem evalTo_global {name : String} {ty : Generic.Ty} {pat : Generic.Pattern F}
    {body : Generic.Expr F} {val : SourceValue F}
    (hlook : W.constant name (ty.subst []) = .ok pat)
    (hbody : Generic.Consts.toExpr pat = .ok body)
    (heval : EvalTo h [] body val) :
    EvalTo h locals (.global name (some ty)) val := by
  intro r h' ev
  cases ev with
  | global lk interp v =>
    rw [hlook] at lk; cases lk
    rw [hbody] at interp; cases interp
    exact heval r h' v

theorem evalTo_repeat {e : Generic.Expr F} {n : Nat} {v : SourceValue F}
    (he : EvalTo h locals e v) :
    EvalTo h locals (.repeat e n) (.tuple (List.replicate n v)) := by
  intro r h' ev
  cases ev with
  | «repeat» hv =>
    obtain ⟨rfl, rfl⟩ := he _ h' hv
    exact ⟨rfl, rfl⟩

theorem evalTo_add {e1 e2 : Generic.Expr F} {a b : F}
    (ha : EvalTo h locals e1 (.field a)) (hb : EvalTo h locals e2 (.field b)) :
    EvalTo h locals (.binary .add e1 e2) (.field (a + b)) :=
  computes_add ha hb

theorem evalTo_sub {e1 e2 : Generic.Expr F} {a b : F}
    (ha : EvalTo h locals e1 (.field a)) (hb : EvalTo h locals e2 (.field b)) :
    EvalTo h locals (.binary .sub e1 e2) (.field (a - b)) :=
  computes_sub ha hb

theorem evalTo_mul {e1 e2 : Generic.Expr F} {a b : F}
    (ha : EvalTo h locals e1 (.field a)) (hb : EvalTo h locals e2 (.field b)) :
    EvalTo h locals (.binary .mul e1 e2) (.field (a * b)) :=
  computes_mul ha hb

theorem evalTo_div {e1 e2 : Generic.Expr F} {a b : F} (hb0 : b ≠ 0)
    (ha : EvalTo h locals e1 (.field a)) (hb : EvalTo h locals e2 (.field b)) :
    EvalTo h locals (.binary .div e1 e2) (.field (a / b)) :=
  computes_div hb0 ha hb

theorem step_let_bind {nm : String} {e rest : Generic.Expr F} {v : SourceValue F}
    {r : SourceValue F} {h' : Heap F}
    (he : EvalTo h locals e v)
    (ev : EvalExpr W [] locals (.letValue (.bind nm) e rest) h r h') :
    EvalExpr W [] ((nm, v) :: locals) rest h r h' := by
  obtain ⟨inp, m, bs, hE, hM, body⟩ := ev.letValue_inv
  obtain ⟨rfl, hm⟩ := he inp m hE; subst m
  rw [matchPattern_bind] at hM; cases hM
  exact body

theorem step_let_tuple2 {n0 n1 : String} {e rest : Generic.Expr F} {v0 v1 : SourceValue F}
    {r : SourceValue F} {h' : Heap F}
    (he : EvalTo h locals e (.tuple [v0, v1]))
    (ev : EvalExpr W [] locals (.letValue (.tuple [.bind n0, .bind n1]) e rest) h r h') :
    EvalExpr W [] ((n0, v0) :: (n1, v1) :: locals) rest h r h' := by
  obtain ⟨inp, m, bs, hE, hM, body⟩ := ev.letValue_inv
  obtain ⟨rfl, hm⟩ := he inp m hE; subst m
  have hpat : W.matchPattern [] h (.tuple [.bind n0, .bind n1]) (.tuple [v0, v1]) =
      .ok (some [(n0, v0), (n1, v1)]) := by
    simp [World.matchPattern, matchPatternWith, matchListWith]
  rw [hpat] at hM; cases hM
  exact body

theorem step_let_array4 {n0 n1 n2 n3 : String} {e rest : Generic.Expr F}
    {v0 v1 v2 v3 : SourceValue F} {r : SourceValue F} {h' : Heap F}
    (he : EvalTo h locals e (.tuple [v0, v1, v2, v3]))
    (ev : EvalExpr W [] locals (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3]) e rest) h r h') :
    EvalExpr W [] ((n0, v0) :: (n1, v1) :: (n2, v2) :: (n3, v3) :: locals) rest h r h' := by
  obtain ⟨inp, m, bs, hE, hM, body⟩ := ev.letValue_inv
  obtain ⟨rfl, hm⟩ := he inp m hE; subst m
  have hpat : W.matchPattern [] h (.array [.bind n0, .bind n1, .bind n2, .bind n3])
      (.tuple [v0, v1, v2, v3]) = .ok (some [(n0, v0), (n1, v1), (n2, v2), (n3, v3)]) := by
    simp [World.matchPattern, matchPatternWith, matchListWith]
  rw [hpat] at hM; cases hM
  exact body

theorem step_assertEq {a : Assertion} {lhs rhs rest : Generic.Expr F} {x y : F}
    {r : SourceValue F} {h' : Heap F}
    (hl : EvalTo h locals lhs (.field x)) (hr : EvalTo h locals rhs (.field y))
    (ev : EvalExpr W [] locals (.letValue .wildcard (.builtin (.assertEq a) [lhs, rhs]) rest) h r h') :
    x = y ∧ EvalExpr W [] locals rest h r h' := by
  obtain ⟨_, m, bs, hChk, hM, body⟩ := ev.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hChk
  obtain ⟨rfl, hmL⟩ := hl vx mL hL; subst mL
  obtain ⟨rfl, hm⟩ := hr vy m hR; subst m
  rw [matchPattern_wildcard] at hM; cases hM
  exact ⟨Value.field.inj hEq, body⟩

end EvalToLemmas

/-! ## Section 5: Function Lookup & Map Non-Membership Lemmas -/

theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

theorem rawXor_not_fn : Emitted.program.sourceFunction? "UInt8::raw_xor" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

theorem rawXorSplit7_not_fn : Emitted.program.sourceFunction? "UInt8::raw_xor_split7" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

theorem rangePair_not_fn : Emitted.program.sourceFunction? "UInt8::range_pair" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

theorem fromFieldMap_not_fn : Emitted.program.sourceFunction? "UInt8::from_field" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

theorem rawBitDecomp_not_fn : Emitted.program.sourceFunction? "UInt8::raw_bit_decomposition" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_u8_to_field :
    Emitted.program.sourceFunction? "UInt8::to_field" =
      some { types := [],
             params := Emitted.UInt8.to_field.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.to_field.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.to_field) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u8_from_fields :
    Emitted.program.sourceFunction? "UInt8::from_fields" =
      some { types := [],
             params := Emitted.UInt8.from_fields.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.from_fields.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.from_fields) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u8_xor :
    Emitted.program.sourceFunction? "UInt8::xor" =
      some { types := [],
             params := Emitted.UInt8.xor.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.xor.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.xor) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u8_xor_check_right :
    Emitted.program.sourceFunction? "UInt8::xor_check_right" =
      some { types := [],
             params := Emitted.UInt8.xor_check_right.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.xor_check_right.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.xor_check_right) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u8_xor_split7_check_right :
    Emitted.program.sourceFunction? "UInt8::xor_split7_check_right" =
      some { types := [],
             params := Emitted.UInt8.xor_split7_check_right.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.xor_split7_check_right.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.xor_split7_check_right) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u8_join7 :
    Emitted.program.sourceFunction? "UInt8::join7" =
      some { types := [],
             params := Emitted.UInt8.join7.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.join7.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.join7) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u64_from_fields :
    Emitted.program.sourceFunction? "UInt64::from_fields" =
      some { types := [],
             params := Emitted.UInt64.from_fields.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt64.from_fields.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt64.from_fields) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_lo32 :
    Emitted.program.sourceFunction? "Blake2b512::lo32" =
      some { types := [],
             params := Emitted.Blake2b512.lo32.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.lo32.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.lo32) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_hi32 :
    Emitted.program.sourceFunction? "Blake2b512::hi32" =
      some { types := [],
             params := Emitted.Blake2b512.hi32.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.hi32.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.hi32) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u64_xor :
    Emitted.program.sourceFunction? "Blake2b512::u64_xor" =
      some { types := [],
             params := Emitted.Blake2b512.u64_xor.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.u64_xor.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.u64_xor) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_iv :
    Emitted.program.sourceFunction? "Blake2b512::iv" =
      some { types := [],
             params := Emitted.Blake2b512.iv.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.iv.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.iv) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_add3_xor_rotr32 :
    Emitted.program.sourceFunction? "Blake2b512::add3_xor_rotr32" =
      some { types := [],
             params := Emitted.Blake2b512.add3_xor_rotr32.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.add3_xor_rotr32.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.add3_xor_rotr32) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_add2_xor_rotr24 :
    Emitted.program.sourceFunction? "Blake2b512::add2_xor_rotr24" =
      some { types := [],
             params := Emitted.Blake2b512.add2_xor_rotr24.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.add2_xor_rotr24.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.add2_xor_rotr24) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_add3_xor_rotr16 :
    Emitted.program.sourceFunction? "Blake2b512::add3_xor_rotr16" =
      some { types := [],
             params := Emitted.Blake2b512.add3_xor_rotr16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.add3_xor_rotr16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.add3_xor_rotr16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_add2_xor_rotr63 :
    Emitted.program.sourceFunction? "Blake2b512::add2_xor_rotr63" =
      some { types := [],
             params := Emitted.Blake2b512.add2_xor_rotr63.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.add2_xor_rotr63.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.add2_xor_rotr63) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_g_fn :
    Emitted.program.sourceFunction? "Blake2b512::g_fn" =
      some { types := [],
             params := Emitted.Blake2b512.g_fn.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.g_fn.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.g_fn) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_blake2b_round :
    Emitted.program.sourceFunction? "Blake2b512::blake2b_round" =
      some { types := [],
             params := Emitted.Blake2b512.blake2b_round.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.blake2b_round.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.blake2b_round) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_compress :
    Emitted.program.sourceFunction? "Blake2b512::compress" =
      some { types := [],
             params := Emitted.Blake2b512.compress.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.compress.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.compress) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_compress_pair :
    Emitted.program.sourceFunction? "Blake2b512::compress_pair" =
      some { types := [],
             params := Emitted.Blake2b512.compress_pair.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Blake2b512.compress_pair.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Blake2b512.compress_pair) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

/-! ## Section 6: Modular `EvalFn` Soundness of `UInt8`, `UInt64`, and `Blake2b512` -/

theorem u8_to_field_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::to_field" [.field x] h r h') :
    r = .field x ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_to_field (by decide +kernel) ev
  dsimp only [Emitted.UInt8.to_field] at body
  exact evalTo_var (n := "byte") rfl r h' body

theorem u8_from_field_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::from_field" [.field x] h r h') :
    ∃ b : UInt8, x = (b.toNat : F) ∧ r = u8Val b ∧ h' = h := by
  obtain ⟨row, hLook, hVal, rfl⟩ := evalFn_map_lookup_inv fromFieldMap_not_fn ev
  obtain ⟨a, ha, hx, hRow⟩ := lookup_fromField_inv hLook
  have hxF : x = (a : F) := Value.field.inj hx
  set b : UInt8 := UInt8.ofNat a
  have hb : b.toNat = a := by simp [b, UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha]
  exact ⟨b, by rw [hb, hxF], by rw [hVal, hRow, u8Val, hb], rfl⟩

theorem u8_from_fields_eval_sound {xa xb : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::from_fields" [.field xa, .field xb] h r h') :
    ∃ a b : UInt8, xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧
      r = .tuple [u8Val a, u8Val b] ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_from_fields (by decide +kernel) ev
  dsimp only [Emitted.UInt8.from_fields] at body
  obtain ⟨_, m, bs, hCall, hM, body⟩ := body.letValue_inv
  obtain ⟨vs, m', hArgs, hFn⟩ := hCall.call_inv
  obtain ⟨rfl, hm'⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "a") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil)) vs m' hArgs
  subst m'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, _, hm⟩ := evalFn_map_lookup_inv rangePair_not_fn hFn
  subst m
  obtain ⟨an, bn, ha256, hb256, hxa, hxb, _⟩ := lookup_rangePair_inv hLook
  have hxaF := Value.field.inj hxa; have hxbF := Value.field.inj hxb
  rw [matchPattern_wildcard] at hM; cases hM
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_tuple (evalArgsTo_cons (evalTo_var (n := "a") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil))) r h' body
  set a : UInt8 := UInt8.ofNat an; set b : UInt8 := UInt8.ofNat bn
  have ha : a.toNat = an := by simp [a, UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha256]
  have hb : b.toNat = bn := by simp [b, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb256]
  exact ⟨a, b, by rw [ha, hxaF], by rw [hb, hxbF], by simp [u8Val, ha, hb, hxaF, hxbF], rfl⟩

theorem u8_xor_eval_sound {a b : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::xor" [u8Val a, u8Val b] h r h') :
    r = u8Val (a ^^^ b) ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_xor (by decide +kernel) ev
  dsimp only [Emitted.UInt8.xor] at body
  obtain ⟨vs, m, hArgs, hFn⟩ := body.call_inv
  obtain ⟨rfl, hm⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "a") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil)) vs m hArgs
  subst m
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, hVal, rfl⟩ := evalFn_map_lookup_inv rawXor_not_fn hFn
  obtain ⟨an, bn, ha256, hb256, hxa, hxb, hRow⟩ := lookup_rawXor_inv hLook
  have haEq := natCast_inj (lt_trans a.toNat_lt (by decide)) (lt_trans ha256 (by decide)) (Value.field.inj hxa)
  have hbEq := natCast_inj (lt_trans b.toNat_lt (by decide)) (lt_trans hb256 (by decide)) (Value.field.inj hxb)
  rw [hVal, hRow, u8Val, UInt8.toNat_xor, haEq, hbEq]
  exact ⟨rfl, rfl⟩

theorem u8_xor_check_right_eval_sound {a : UInt8} {raw : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::xor_check_right" [u8Val a, .field raw] h r h') :
    ∃ b : UInt8, raw = (b.toNat : F) ∧ r = .tuple [u8Val (a ^^^ b), u8Val b] ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_xor_check_right (by decide +kernel) ev
  dsimp only [Emitted.UInt8.xor_check_right] at body
  obtain ⟨vs, hArgs, rfl⟩ := body.tuple_inv
  obtain ⟨v0, vs1, m0, rfl, hE0, hArgs1⟩ := hArgs.cons_inv
  obtain ⟨vsC, mC, hArgsC, hFnC⟩ := hE0.call_inv
  obtain ⟨rfl, hmC⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "a") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil)) vsC mC hArgsC
  subst mC
  simp only [instanceName_plain_some] at hFnC
  obtain ⟨row, hLook, hVal, hm0⟩ := evalFn_map_lookup_inv rawXor_not_fn hFnC
  subst m0
  obtain ⟨an, bn, ha256, hb256, hxa, hxb, hRow⟩ := lookup_rawXor_inv hLook
  have haEq := natCast_inj (lt_trans a.toNat_lt (by decide)) (lt_trans ha256 (by decide)) (Value.field.inj hxa)
  have hraw := Value.field.inj hxb
  obtain ⟨v1, vs2, m1, rfl, hE1, hNil⟩ := hArgs1.cons_inv
  obtain ⟨rfl, hm1⟩ := evalTo_var (n := "b") rfl v1 m1 hE1; subst m1
  obtain ⟨rfl, rfl⟩ := hNil.nil_inv
  set b : UInt8 := UInt8.ofNat bn
  have hb : b.toNat = bn := by simp [b, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb256]
  refine ⟨b, by rw [hb, hraw], ?_, rfl⟩
  rw [hVal, hRow, u8Val, u8Val, UInt8.toNat_xor, haEq, hb, hraw]
  rfl

theorem u8_xor_split7_check_right_eval_sound {a : UInt8} {raw : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::xor_split7_check_right" [u8Val a, .field raw] h r h') :
    ∃ b : UInt8, raw = (b.toNat : F) ∧ r = .tuple [parts7Val (a ^^^ b), u8Val b] ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_xor_split7_check_right (by decide +kernel) ev
  dsimp only [Emitted.UInt8.xor_split7_check_right] at body
  obtain ⟨vs, hArgs, rfl⟩ := body.tuple_inv
  obtain ⟨v0, vs1, m0, rfl, hE0, hArgs1⟩ := hArgs.cons_inv
  obtain ⟨vsC, mC, hArgsC, hFnC⟩ := hE0.call_inv
  obtain ⟨rfl, hmC⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "a") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil)) vsC mC hArgsC
  subst mC
  simp only [instanceName_plain_some] at hFnC
  obtain ⟨row, hLook, hVal, hm0⟩ := evalFn_map_lookup_inv rawXorSplit7_not_fn hFnC
  subst m0
  obtain ⟨an, bn, ha256, hb256, hxa, hxb, hRow⟩ := lookup_rawXorSplit7_inv hLook
  have haEq := natCast_inj (lt_trans a.toNat_lt (by decide)) (lt_trans ha256 (by decide)) (Value.field.inj hxa)
  have hraw := Value.field.inj hxb
  obtain ⟨v1, vs2, m1, rfl, hE1, hNil⟩ := hArgs1.cons_inv
  obtain ⟨rfl, hm1⟩ := evalTo_var (n := "b") rfl v1 m1 hE1; subst m1
  obtain ⟨rfl, rfl⟩ := hNil.nil_inv
  set b : UInt8 := UInt8.ofNat bn
  have hb : b.toNat = bn := by simp [b, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb256]
  refine ⟨b, by rw [hb, hraw], ?_, rfl⟩
  rw [hVal, hRow, parts7Val, u8Val, UInt8.toNat_xor, haEq, hb, hraw]
  rfl

theorem u8_join7_eval_sound {hi lo : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::join7" [parts7Val hi, parts7Val lo] h r h') :
    r = .field (((hi.toNat / 128 : Nat) : F) + (((lo.toNat % 128) * 2 : Nat) : F)) ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_join7 (by decide +kernel) ev
  dsimp only [Emitted.UInt8.join7] at body
  exact evalTo_add
    (evalTo_project (evalTo_var (n := "high") rfl) rfl)
    (evalTo_project (evalTo_var (n := "low") rfl) rfl) r h' body

theorem u64_from_fields_eval_sound {xs : List F} (hlen : xs.length = 8)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt64::from_fields" [.tuple (xs.map Value.field)] h r h') :
    ∃ w : UInt64, xs = (u64Bytes w).map (fun b => (b.toNat : F)) ∧ r = u64Val w ∧ h' = h := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hlen
  have body := EvalFn.function_inv find_u64_from_fields (by decide +kernel) ev
  dsimp only [Emitted.UInt64.from_fields] at body
  have stepPair : ∀ {locs : Environment F Nat} {n0 n1 : String} {i0 i1 : Nat} {v0 v1 : F}
      {rest : Generic.Expr F} {res : SourceValue F} {hr : Heap F},
      locs.find? (·.1 == "raw") = some ("raw", .tuple [.field x0, .field x1, .field x2, .field x3,
        .field x4, .field x5, .field x6, .field x7]) →
      ([Value.field x0, .field x1, .field x2, .field x3,
        .field x4, .field x5, .field x6, .field x7] : List (SourceValue F))[i0]? = some (.field v0) →
      ([Value.field x0, .field x1, .field x2, .field x3,
        .field x4, .field x5, .field x6, .field x7] : List (SourceValue F))[i1]? = some (.field v1) →
      EvalExpr W [] locs
        (.letValue (.tuple [.bind n0, .bind n1])
          (.call "UInt8::from_fields" (some []) [.index (.var "raw") i0, .index (.var "raw") i1])
          rest) h res hr →
      ∃ a b : UInt8, v0 = (a.toNat : F) ∧ v1 = (b.toNat : F) ∧
        EvalExpr W [] ((n0, u8Val a) :: (n1, u8Val b) :: locs) rest h res hr := by
    intro locs n0 n1 i0 i1 v0 v1 rest res hr hraw hi0 hi1 ev'
    obtain ⟨inp, m, bs, hC, hM, bdy⟩ := ev'.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨rfl, hm'⟩ :=
      (evalArgsTo_cons (evalTo_index (evalTo_var hraw) hi0)
        (evalArgsTo_cons (evalTo_index (evalTo_var hraw) hi1) evalArgsTo_nil)) vs m' hA
    subst m'
    simp only [instanceName_plain_some] at hF
    obtain ⟨a, b, hv0, hv1, rfl, hm⟩ := u8_from_fields_eval_sound hF
    subst m
    have hpat : W.matchPattern [] h (.tuple [.bind n0, .bind n1]) (.tuple [u8Val a, u8Val b]) =
        .ok (some [(n0, u8Val a), (n1, u8Val b)]) := by
      simp [World.matchPattern, matchPatternWith, matchListWith]
    rw [hpat] at hM; cases hM
    exact ⟨a, b, hv0, hv1, bdy⟩
  obtain ⟨b0, b1, rfl, rfl, body⟩ := stepPair rfl rfl rfl body
  obtain ⟨b2, b3, rfl, rfl, body⟩ := stepPair rfl rfl rfl body
  obtain ⟨b4, b5, rfl, rfl, body⟩ := stepPair rfl rfl rfl body
  obtain ⟨b6, b7, rfl, rfl, body⟩ := stepPair rfl rfl rfl body
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_array
      (evalArgsTo_cons (evalTo_var (n := "b0") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b1") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b2") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b3") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b4") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b5") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b6") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b7") rfl) evalArgsTo_nil))))))))) r h' body
  set w : UInt64 := packU64 b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat
  have hwVal : u64Val w = .tuple [u8Val b0, u8Val b1, u8Val b2, u8Val b3,
      u8Val b4, u8Val b5, u8Val b6, u8Val b7] :=
    packU64_u64Val b0.toNat_lt b1.toNat_lt b2.toNat_lt b3.toNat_lt
      b4.toNat_lt b5.toNat_lt b6.toNat_lt b7.toNat_lt
  refine ⟨w, ?_, hwVal.symm, rfl⟩
  unfold u64Val u8Val at hwVal
  have hinj := Value.tuple.inj hwVal
  simp only [List.map_cons, List.map_nil, u64Bytes, List.cons.injEq, Value.field.injEq, and_true] at hinj
  rcases hinj with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp only [u64Bytes, List.map_cons, List.map_nil, h0.symm, h1.symm, h2.symm, h3.symm,
    h4.symm, h5.symm, h6.symm, h7.symm]

theorem lo32_eval_sound {w : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::lo32" [u64Val w] h r h') :
    r = .field (lo32Nat w : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_lo32 (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.lo32] at body
  have hto : ∀ i (v : UInt8), (u64Bytes w)[i]? = some v →
      EvalTo h [("w", u64Val w)]
        (.call "UInt8::to_field" (some []) [.index (.var "w") i]) (.field (v.toNat : F)) := by
    intro i v hi
    exact evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "w") rfl)
        (by simp [List.getElem?_map, hi, u8Val])) evalArgsTo_nil)
      (fun _ _ e => u8_to_field_eval_sound e)
  have hcomp :=
    evalTo_add
      (evalTo_add
        (evalTo_add
          (hto 0 _ rfl)
          (evalTo_mul (evalTo_lit 256) (hto 1 _ rfl)))
        (evalTo_mul (evalTo_lit 65536) (hto 2 _ rfl)))
      (evalTo_mul (evalTo_lit 16777216) (hto 3 _ rfl))
  obtain ⟨rfl, rfl⟩ := hcomp r h' body
  exact ⟨congrArg Value.field (u64_lo32_eq w), rfl⟩

theorem hi32_eval_sound {w : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::hi32" [u64Val w] h r h') :
    r = .field (hi32Nat w : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_hi32 (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.hi32] at body
  have hto : ∀ i (v : UInt8), (u64Bytes w)[i]? = some v →
      EvalTo h [("w", u64Val w)]
        (.call "UInt8::to_field" (some []) [.index (.var "w") i]) (.field (v.toNat : F)) := by
    intro i v hi
    exact evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "w") rfl)
        (by simp [List.getElem?_map, hi, u8Val])) evalArgsTo_nil)
      (fun _ _ e => u8_to_field_eval_sound e)
  have hcomp :=
    evalTo_add
      (evalTo_add
        (evalTo_add
          (hto 4 _ rfl)
          (evalTo_mul (evalTo_lit 256) (hto 5 _ rfl)))
        (evalTo_mul (evalTo_lit 65536) (hto 6 _ rfl)))
      (evalTo_mul (evalTo_lit 16777216) (hto 7 _ rfl))
  obtain ⟨rfl, rfl⟩ := hcomp r h' body
  exact ⟨congrArg Value.field (u64_hi32_eq w), rfl⟩

theorem u64_xor_eval_sound {a b : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::u64_xor" [u64Val a, u64Val b] h r h') :
    r = u64Val (a ^^^ b) ∧ h' = h := by
  have body := EvalFn.function_inv find_u64_xor (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.u64_xor] at body
  have hxor : ∀ i (va vb : UInt8), (u64Bytes a)[i]? = some va → (u64Bytes b)[i]? = some vb →
      EvalTo h [("a", u64Val a), ("b", u64Val b)]
        (.call "UInt8::xor" (some []) [.index (.var "a") i, .index (.var "b") i])
        (u8Val (va ^^^ vb)) := by
    intro i va vb ha hb
    exact evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "a") rfl)
        (by simp [List.getElem?_map, ha]))
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl)
        (by simp [List.getElem?_map, hb])) evalArgsTo_nil))
      (fun _ _ e => u8_xor_eval_sound e)
  have harr := evalTo_array
    (evalArgsTo_cons (hxor 0 _ _ rfl rfl)
    (evalArgsTo_cons (hxor 1 _ _ rfl rfl)
    (evalArgsTo_cons (hxor 2 _ _ rfl rfl)
    (evalArgsTo_cons (hxor 3 _ _ rfl rfl)
    (evalArgsTo_cons (hxor 4 _ _ rfl rfl)
    (evalArgsTo_cons (hxor 5 _ _ rfl rfl)
    (evalArgsTo_cons (hxor 6 _ _ rfl rfl)
    (evalArgsTo_cons (hxor 7 _ _ rfl rfl) evalArgsTo_nil))))))))
  obtain ⟨rfl, rfl⟩ := harr r h' body
  refine ⟨?_, rfl⟩
  unfold u64Val
  rw [u64_xor_bytes]
  rfl

/-- Helper: evaluate `[UInt8::to_field(v[0]), ..., UInt8::to_field(v[7])]` for a bound `U64`. -/
private theorem evalTo_u64_fields_array {locs : Environment F Nat} {nm : String} {w : UInt64}
    {h : Heap F} (hnm : locs.find? (·.1 == nm) = some (nm, u64Val w)) :
    EvalTo h locs
      (.array
        [.call "UInt8::to_field" (some []) [.index (.var nm) 0],
         .call "UInt8::to_field" (some []) [.index (.var nm) 1],
         .call "UInt8::to_field" (some []) [.index (.var nm) 2],
         .call "UInt8::to_field" (some []) [.index (.var nm) 3],
         .call "UInt8::to_field" (some []) [.index (.var nm) 4],
         .call "UInt8::to_field" (some []) [.index (.var nm) 5],
         .call "UInt8::to_field" (some []) [.index (.var nm) 6],
         .call "UInt8::to_field" (some []) [.index (.var nm) 7]])
      (u64Val w) := by
  have hto : ∀ i (v : UInt8), (u64Bytes w)[i]? = some v →
      EvalTo h locs (.call "UInt8::to_field" (some []) [.index (.var nm) i]) (u8Val v) := by
    intro i v hi
    exact evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var hnm)
        (by simp [List.getElem?_map, hi, u8Val])) evalArgsTo_nil)
      (fun _ _ e => u8_to_field_eval_sound e)
  exact evalTo_array
    (evalArgsTo_cons (hto 0 _ rfl) (evalArgsTo_cons (hto 1 _ rfl)
    (evalArgsTo_cons (hto 2 _ rfl) (evalArgsTo_cons (hto 3 _ rfl)
    (evalArgsTo_cons (hto 4 _ rfl) (evalArgsTo_cons (hto 5 _ rfl)
    (evalArgsTo_cons (hto 6 _ rfl) (evalArgsTo_cons (hto 7 _ rfl) evalArgsTo_nil))))))))

/-- Helper: invert one `let (xi, ri) = UInt8::xor_check_right(d[i], raw[i]); rest` step. -/
private theorem step_xor_check_right {locs : Environment F Nat} {dName xName rName : String}
    {d : UInt64} {raws : List F} {i : Nat} {di : UInt8} {ri : F}
    {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hd : locs.find? (·.1 == dName) = some (dName, u64Val d))
    (hraw : locs.find? (·.1 == "raw") = some ("raw", .tuple (raws.map Value.field)))
    (hdi : (u64Bytes d)[i]? = some di) (hri : raws[i]? = some ri)
    (ev : EvalExpr W [] locs
      (.letValue (.tuple [.bind xName, .bind rName])
        (.call "UInt8::xor_check_right" (some []) [.index (.var dName) i, .index (.var "raw") i])
        rest) h r h') :
    ∃ bi : UInt8, ri = (bi.toNat : F) ∧
      EvalExpr W [] ((xName, u8Val (di ^^^ bi)) :: (rName, u8Val bi) :: locs) rest h r h' := by
  obtain ⟨inp, m, bs, hC, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  have hd_idx : EvalTo h locs (.index (.var dName) i) (u8Val di) :=
    evalTo_index (xs := (u64Bytes d).map u8Val) (evalTo_var hd) (by simp [List.getElem?_map, hdi])
  have hraw_idx : EvalTo h locs (.index (.var "raw") i) (.field ri) :=
    evalTo_index (xs := raws.map Value.field) (evalTo_var hraw) (by simp [List.getElem?_map, hri])
  obtain ⟨hvs, hm'⟩ := (evalArgsTo_cons hd_idx (evalArgsTo_cons hraw_idx evalArgsTo_nil)) vs m' hA
  rw [hvs] at hF; subst m'
  simp only [instanceName_plain_some] at hF
  obtain ⟨bi, hbi, rfl, hm⟩ := u8_xor_check_right_eval_sound hF
  subst m
  have hpat : W.matchPattern [] h (.tuple [.bind xName, .bind rName])
      (.tuple [u8Val (di ^^^ bi), u8Val bi]) =
      .ok (some [(xName, u8Val (di ^^^ bi)), (rName, u8Val bi)]) := by
    simp [World.matchPattern, matchPatternWith, matchListWith]
  rw [hpat] at hM; cases hM
  exact ⟨bi, hbi, body⟩

/-- Helper: invert one `let (pi, ri) = UInt8::xor_split7_check_right(b[i], raw[i]); rest` step. -/
private theorem step_xor_split7_check_right {locs : Environment F Nat} {bName pName rName : String}
    {b : UInt64} {raws : List F} {i : Nat} {bi : UInt8} {ri : F}
    {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hb : locs.find? (·.1 == bName) = some (bName, u64Val b))
    (hraw : locs.find? (·.1 == "raw") = some ("raw", .tuple (raws.map Value.field)))
    (hbi : (u64Bytes b)[i]? = some bi) (hri : raws[i]? = some ri)
    (ev : EvalExpr W [] locs
      (.letValue (.tuple [.bind pName, .bind rName])
        (.call "UInt8::xor_split7_check_right" (some []) [.index (.var bName) i, .index (.var "raw") i])
        rest) h r h') :
    ∃ qi : UInt8, ri = (qi.toNat : F) ∧
      EvalExpr W [] ((pName, parts7Val (bi ^^^ qi)) :: (rName, u8Val qi) :: locs) rest h r h' := by
  obtain ⟨inp, m, bs, hC, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  have hb_idx : EvalTo h locs (.index (.var bName) i) (u8Val bi) :=
    evalTo_index (xs := (u64Bytes b).map u8Val) (evalTo_var hb) (by simp [List.getElem?_map, hbi])
  have hraw_idx : EvalTo h locs (.index (.var "raw") i) (.field ri) :=
    evalTo_index (xs := raws.map Value.field) (evalTo_var hraw) (by simp [List.getElem?_map, hri])
  obtain ⟨hvs, hm'⟩ := (evalArgsTo_cons hb_idx (evalArgsTo_cons hraw_idx evalArgsTo_nil)) vs m' hA
  rw [hvs] at hF; subst m'
  simp only [instanceName_plain_some] at hF
  obtain ⟨qi, hqi, rfl, hm⟩ := u8_xor_split7_check_right_eval_sound hF
  subst m
  have hpat : W.matchPattern [] h (.tuple [.bind pName, .bind rName])
      (.tuple [parts7Val (bi ^^^ qi), u8Val qi]) =
      .ok (some [(pName, parts7Val (bi ^^^ qi)), (rName, u8Val qi)]) := by
    simp [World.matchPattern, matchPatternWith, matchListWith]
  rw [hpat] at hM; cases hM
  exact ⟨qi, hqi, body⟩

theorem add3_xor_rotr32_eval_sound {a b x d : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::add3_xor_rotr32" [u64Val a, u64Val b, u64Val x, u64Val d] h r h') :
    r = .tuple [u64Val (a + b + x), u64Val (rotR64 (d ^^^ (a + b + x)) 32)] ∧ h' = h := by
  have body := EvalFn.function_inv find_add3_xor_rotr32 (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.add3_xor_rotr32] at body
  obtain ⟨rawV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨keyV, rawC, hKey, hTyped, rfl⟩ := (Generic.SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "a") rfl)
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "b") rfl)
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "x") rfl) evalArgsTo_nil)))) keyV m0 hKey
  subst m0
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hRawVal⟩ :=
    constant_typed_field_tuple8 (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
  rw [hRawVal, matchPattern_bind] at hM0; cases hM0
  set rawL : List F := [r0, r1, r2, r3, r4, r5, r6, r7]
  change EvalExpr W [] (("raw", .tuple (rawL.map Value.field)) :: _) _ h r h' at body
  obtain ⟨q0, _, body⟩ := step_xor_check_right (dName := "d") (i := 0) rfl rfl rfl rfl body
  obtain ⟨q1, _, body⟩ := step_xor_check_right (dName := "d") (i := 1) rfl rfl rfl rfl body
  obtain ⟨q2, _, body⟩ := step_xor_check_right (dName := "d") (i := 2) rfl rfl rfl rfl body
  obtain ⟨q3, _, body⟩ := step_xor_check_right (dName := "d") (i := 3) rfl rfl rfl rfl body
  obtain ⟨q4, _, body⟩ := step_xor_check_right (dName := "d") (i := 4) rfl rfl rfl rfl body
  obtain ⟨q5, _, body⟩ := step_xor_check_right (dName := "d") (i := 5) rfl rfl rfl rfl body
  obtain ⟨q6, _, body⟩ := step_xor_check_right (dName := "d") (i := 6) rfl rfl rfl rfl body
  obtain ⟨q7, _, body⟩ := step_xor_check_right (dName := "d") (i := 7) rfl rfl rfl rfl body
  set res : UInt64 := packU64 q0.toNat q1.toNat q2.toNat q3.toNat q4.toNat q5.toNat q6.toNat q7.toNat
  have hresVal : .tuple [u8Val q0, u8Val q1, u8Val q2, u8Val q3,
      u8Val q4, u8Val q5, u8Val q6, u8Val q7] = u64Val res :=
    (packU64_u64Val q0.toNat_lt q1.toNat_lt q2.toNat_lt q3.toNat_lt
      q4.toNat_lt q5.toNat_lt q6.toNat_lt q7.toNat_lt).symm
  have body := step_let_bind (nm := "res") (v := u64Val res)
    (by
      rw [← hresVal]
      exact evalTo_array
        (evalArgsTo_cons (evalTo_var (n := "r0") rfl) (evalArgsTo_cons (evalTo_var (n := "r1") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r2") rfl) (evalArgsTo_cons (evalTo_var (n := "r3") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r4") rfl) (evalArgsTo_cons (evalTo_var (n := "r5") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r6") rfl) (evalArgsTo_cons (evalTo_var (n := "r7") rfl)
          evalArgsTo_nil))))))))) body
  set clF : F := ((lo32Nat a : F) + (lo32Nat b : F) + (lo32Nat x : F) - (lo32Nat res : F)) / 4294967296
  have body := step_let_bind (nm := "c_lo") (v := .field clF)
    (evalTo_div pow2_32_ne_zero
      (evalTo_sub
        (evalTo_add
          (evalTo_add
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "a") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e))
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
          (evalTo_call (evalArgsTo_cons (evalTo_var (n := "x") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
        (evalTo_call (evalArgsTo_cons (evalTo_var (n := "res") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
      (evalTo_lit 4294967296)) body
  obtain ⟨hcl, body⟩ := step_assertEq
    (evalTo_mul (evalTo_mul (evalTo_var (n := "c_lo") rfl)
      (evalTo_sub (evalTo_var (n := "c_lo") rfl) (evalTo_lit 1)))
      (evalTo_sub (evalTo_var (n := "c_lo") rfl) (evalTo_lit 2)))
    (evalTo_lit 0) body
  set chF : F := ((hi32Nat a : F) + (hi32Nat b : F) + (hi32Nat x : F) + clF - (hi32Nat res : F)) / 4294967296
  have body := step_let_bind (nm := "c_hi") (v := .field chF)
    (evalTo_div pow2_32_ne_zero
      (evalTo_sub
        (evalTo_add
          (evalTo_add
            (evalTo_add
              (evalTo_call (evalArgsTo_cons (evalTo_var (n := "a") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e))
              (evalTo_call (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "x") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
          (evalTo_var (n := "c_lo") rfl))
        (evalTo_call (evalArgsTo_cons (evalTo_var (n := "res") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
      (evalTo_lit 4294967296)) body
  obtain ⟨hch, body⟩ := step_assertEq
    (evalTo_mul (evalTo_mul (evalTo_var (n := "c_hi") rfl)
      (evalTo_sub (evalTo_var (n := "c_hi") rfl) (evalTo_lit 1)))
      (evalTo_sub (evalTo_var (n := "c_hi") rfl) (evalTo_lit 2)))
    (evalTo_lit 0) body
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_tuple
      (evalArgsTo_cons (evalTo_var (n := "res") rfl)
      (evalArgsTo_cons
        (evalTo_array
          (evalArgsTo_cons (evalTo_var (n := "x4") rfl) (evalArgsTo_cons (evalTo_var (n := "x5") rfl)
          (evalArgsTo_cons (evalTo_var (n := "x6") rfl) (evalArgsTo_cons (evalTo_var (n := "x7") rfl)
          (evalArgsTo_cons (evalTo_var (n := "x0") rfl) (evalArgsTo_cons (evalTo_var (n := "x1") rfl)
          (evalArgsTo_cons (evalTo_var (n := "x2") rfl) (evalArgsTo_cons (evalTo_var (n := "x3") rfl)
            evalArgsTo_nil))))))))) evalArgsTo_nil))) r h' body
  have hresEq : res = a + b + x := add3_u64_of_carries hcl hch
  have hqb : res.toUInt8 = q0 ∧ (res >>> 8).toUInt8 = q1 ∧ (res >>> 16).toUInt8 = q2 ∧
      (res >>> 24).toUInt8 = q3 ∧ (res >>> 32).toUInt8 = q4 ∧ (res >>> 40).toUInt8 = q5 ∧
      (res >>> 48).toUInt8 = q6 ∧ (res >>> 56).toUInt8 = q7 := by
    have hinj := Value.tuple.inj hresVal.symm
    simp only [u64Bytes, u8Val, List.map_cons, List.map_nil, List.cons.injEq,
      Value.field.injEq, and_true] at hinj
    rcases hinj with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    have fix : ∀ u v : UInt8, (u.toNat : F) = (v.toNat : F) → u = v := fun u v he =>
      UInt8.toNat_inj.mp (natCast_inj (lt_trans u.toNat_lt (by decide)) (lt_trans v.toNat_lt (by decide)) he)
    exact ⟨fix _ _ e0, fix _ _ e1, fix _ _ e2, fix _ _ e3, fix _ _ e4, fix _ _ e5, fix _ _ e6, fix _ _ e7⟩
  have hx0 := u64Byte_xor d res 0 (by omega); have hx1 := u64Byte_xor d res 1 (by omega)
  have hx2 := u64Byte_xor d res 2 (by omega); have hx3 := u64Byte_xor d res 3 (by omega)
  have hx4 := u64Byte_xor d res 4 (by omega); have hx5 := u64Byte_xor d res 5 (by omega)
  have hx6 := u64Byte_xor d res 6 (by omega); have hx7 := u64Byte_xor d res 7 (by omega)
  simp only [show (8 * 0 : Nat).toUInt64 = 0 from rfl, show (8 * 1 : Nat).toUInt64 = 8 from rfl,
    show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl,
    show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    UInt64.shiftRight_zero, hqb] at hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7
  have hrot := rotR32_u64Val (d ^^^ res)
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7] at hrot
  rw [hresEq] at hrot ⊢
  exact ⟨congrArg (fun t => Value.tuple [u64Val (a + b + x), t]) hrot, rfl⟩

theorem add2_xor_rotr24_eval_sound {c d b : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::add2_xor_rotr24" [u64Val c, u64Val d, u64Val b] h r h') :
    r = .tuple [u64Val (c + d), u64Val (rotR64 (b ^^^ (c + d)) 24)] ∧ h' = h := by
  have body := EvalFn.function_inv find_add2_xor_rotr24 (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.add2_xor_rotr24] at body
  obtain ⟨rawV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨keyV, rawC, hKey, hTyped, rfl⟩ := (Generic.SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "c") rfl)
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "d") rfl) evalArgsTo_nil))) keyV m0 hKey
  subst m0
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hRawVal⟩ :=
    constant_typed_field_tuple8 (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
  rw [hRawVal, matchPattern_bind] at hM0; cases hM0
  set rawL : List F := [r0, r1, r2, r3, r4, r5, r6, r7]
  change EvalExpr W [] (("raw", .tuple (rawL.map Value.field)) :: _) _ h r h' at body
  obtain ⟨q0, _, body⟩ := step_xor_check_right (dName := "b") (i := 0) rfl rfl rfl rfl body
  obtain ⟨q1, _, body⟩ := step_xor_check_right (dName := "b") (i := 1) rfl rfl rfl rfl body
  obtain ⟨q2, _, body⟩ := step_xor_check_right (dName := "b") (i := 2) rfl rfl rfl rfl body
  obtain ⟨q3, _, body⟩ := step_xor_check_right (dName := "b") (i := 3) rfl rfl rfl rfl body
  obtain ⟨q4, _, body⟩ := step_xor_check_right (dName := "b") (i := 4) rfl rfl rfl rfl body
  obtain ⟨q5, _, body⟩ := step_xor_check_right (dName := "b") (i := 5) rfl rfl rfl rfl body
  obtain ⟨q6, _, body⟩ := step_xor_check_right (dName := "b") (i := 6) rfl rfl rfl rfl body
  obtain ⟨q7, _, body⟩ := step_xor_check_right (dName := "b") (i := 7) rfl rfl rfl rfl body
  set res : UInt64 := packU64 q0.toNat q1.toNat q2.toNat q3.toNat q4.toNat q5.toNat q6.toNat q7.toNat
  have hresVal : .tuple [u8Val q0, u8Val q1, u8Val q2, u8Val q3,
      u8Val q4, u8Val q5, u8Val q6, u8Val q7] = u64Val res :=
    (packU64_u64Val q0.toNat_lt q1.toNat_lt q2.toNat_lt q3.toNat_lt
      q4.toNat_lt q5.toNat_lt q6.toNat_lt q7.toNat_lt).symm
  have body := step_let_bind (nm := "res") (v := u64Val res)
    (by
      rw [← hresVal]
      exact evalTo_array
        (evalArgsTo_cons (evalTo_var (n := "r0") rfl) (evalArgsTo_cons (evalTo_var (n := "r1") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r2") rfl) (evalArgsTo_cons (evalTo_var (n := "r3") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r4") rfl) (evalArgsTo_cons (evalTo_var (n := "r5") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r6") rfl) (evalArgsTo_cons (evalTo_var (n := "r7") rfl)
          evalArgsTo_nil))))))))) body
  set clF : F := ((lo32Nat c : F) + (lo32Nat d : F) - (lo32Nat res : F)) / 4294967296
  have body := step_let_bind (nm := "c_lo") (v := .field clF)
    (evalTo_div pow2_32_ne_zero
      (evalTo_sub
        (evalTo_add
          (evalTo_call (evalArgsTo_cons (evalTo_var (n := "c") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e))
          (evalTo_call (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
        (evalTo_call (evalArgsTo_cons (evalTo_var (n := "res") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
      (evalTo_lit 4294967296)) body
  obtain ⟨hcl, body⟩ := step_assertEq
    (evalTo_mul (evalTo_var (n := "c_lo") rfl) (evalTo_sub (evalTo_var (n := "c_lo") rfl) (evalTo_lit 1)))
    (evalTo_lit 0) body
  set chF : F := ((hi32Nat c : F) + (hi32Nat d : F) + clF - (hi32Nat res : F)) / 4294967296
  have body := step_let_bind (nm := "c_hi") (v := .field chF)
    (evalTo_div pow2_32_ne_zero
      (evalTo_sub
        (evalTo_add
          (evalTo_add
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "c") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e))
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
          (evalTo_var (n := "c_lo") rfl))
        (evalTo_call (evalArgsTo_cons (evalTo_var (n := "res") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
      (evalTo_lit 4294967296)) body
  obtain ⟨hch, body⟩ := step_assertEq
    (evalTo_mul (evalTo_var (n := "c_hi") rfl) (evalTo_sub (evalTo_var (n := "c_hi") rfl) (evalTo_lit 1)))
    (evalTo_lit 0) body
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_tuple
      (evalArgsTo_cons (evalTo_var (n := "res") rfl)
      (evalArgsTo_cons
        (evalTo_array
          (evalArgsTo_cons (evalTo_var (n := "x3") rfl) (evalArgsTo_cons (evalTo_var (n := "x4") rfl)
          (evalArgsTo_cons (evalTo_var (n := "x5") rfl) (evalArgsTo_cons (evalTo_var (n := "x6") rfl)
          (evalArgsTo_cons (evalTo_var (n := "x7") rfl) (evalArgsTo_cons (evalTo_var (n := "x0") rfl)
          (evalArgsTo_cons (evalTo_var (n := "x1") rfl) (evalArgsTo_cons (evalTo_var (n := "x2") rfl)
            evalArgsTo_nil))))))))) evalArgsTo_nil))) r h' body
  have hresEq : res = c + d := add2_u64_of_carries hcl hch
  have hqb : res.toUInt8 = q0 ∧ (res >>> 8).toUInt8 = q1 ∧ (res >>> 16).toUInt8 = q2 ∧
      (res >>> 24).toUInt8 = q3 ∧ (res >>> 32).toUInt8 = q4 ∧ (res >>> 40).toUInt8 = q5 ∧
      (res >>> 48).toUInt8 = q6 ∧ (res >>> 56).toUInt8 = q7 := by
    have hinj := Value.tuple.inj hresVal.symm
    simp only [u64Bytes, u8Val, List.map_cons, List.map_nil, List.cons.injEq,
      Value.field.injEq, and_true] at hinj
    rcases hinj with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    have fix : ∀ u v : UInt8, (u.toNat : F) = (v.toNat : F) → u = v := fun u v he =>
      UInt8.toNat_inj.mp (natCast_inj (lt_trans u.toNat_lt (by decide)) (lt_trans v.toNat_lt (by decide)) he)
    exact ⟨fix _ _ e0, fix _ _ e1, fix _ _ e2, fix _ _ e3, fix _ _ e4, fix _ _ e5, fix _ _ e6, fix _ _ e7⟩
  have hx0 := u64Byte_xor b res 0 (by omega); have hx1 := u64Byte_xor b res 1 (by omega)
  have hx2 := u64Byte_xor b res 2 (by omega); have hx3 := u64Byte_xor b res 3 (by omega)
  have hx4 := u64Byte_xor b res 4 (by omega); have hx5 := u64Byte_xor b res 5 (by omega)
  have hx6 := u64Byte_xor b res 6 (by omega); have hx7 := u64Byte_xor b res 7 (by omega)
  simp only [show (8 * 0 : Nat).toUInt64 = 0 from rfl, show (8 * 1 : Nat).toUInt64 = 8 from rfl,
    show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl,
    show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    UInt64.shiftRight_zero, hqb] at hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7
  have hrot := rotR24_u64Val (b ^^^ res)
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7] at hrot
  rw [hresEq] at hrot ⊢
  exact ⟨congrArg (fun t => Value.tuple [u64Val (c + d), t]) hrot, rfl⟩

theorem add3_xor_rotr16_eval_sound {a b y d : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::add3_xor_rotr16" [u64Val a, u64Val b, u64Val y, u64Val d] h r h') :
    r = .tuple [u64Val (a + b + y), u64Val (rotR64 (d ^^^ (a + b + y)) 16)] ∧ h' = h := by
  have body := EvalFn.function_inv find_add3_xor_rotr16 (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.add3_xor_rotr16] at body
  obtain ⟨rawV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨keyV, rawC, hKey, hTyped, rfl⟩ := (Generic.SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "a") rfl)
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "b") rfl)
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "y") rfl) evalArgsTo_nil)))) keyV m0 hKey
  subst m0
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hRawVal⟩ :=
    constant_typed_field_tuple8 (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
  rw [hRawVal, matchPattern_bind] at hM0; cases hM0
  set rawL : List F := [r0, r1, r2, r3, r4, r5, r6, r7]
  change EvalExpr W [] (("raw", .tuple (rawL.map Value.field)) :: _) _ h r h' at body
  obtain ⟨q0, _, body⟩ := step_xor_check_right (dName := "d") (i := 0) rfl rfl rfl rfl body
  obtain ⟨q1, _, body⟩ := step_xor_check_right (dName := "d") (i := 1) rfl rfl rfl rfl body
  obtain ⟨q2, _, body⟩ := step_xor_check_right (dName := "d") (i := 2) rfl rfl rfl rfl body
  obtain ⟨q3, _, body⟩ := step_xor_check_right (dName := "d") (i := 3) rfl rfl rfl rfl body
  obtain ⟨q4, _, body⟩ := step_xor_check_right (dName := "d") (i := 4) rfl rfl rfl rfl body
  obtain ⟨q5, _, body⟩ := step_xor_check_right (dName := "d") (i := 5) rfl rfl rfl rfl body
  obtain ⟨q6, _, body⟩ := step_xor_check_right (dName := "d") (i := 6) rfl rfl rfl rfl body
  obtain ⟨q7, _, body⟩ := step_xor_check_right (dName := "d") (i := 7) rfl rfl rfl rfl body
  set res : UInt64 := packU64 q0.toNat q1.toNat q2.toNat q3.toNat q4.toNat q5.toNat q6.toNat q7.toNat
  have hresVal : .tuple [u8Val q0, u8Val q1, u8Val q2, u8Val q3,
      u8Val q4, u8Val q5, u8Val q6, u8Val q7] = u64Val res :=
    (packU64_u64Val q0.toNat_lt q1.toNat_lt q2.toNat_lt q3.toNat_lt
      q4.toNat_lt q5.toNat_lt q6.toNat_lt q7.toNat_lt).symm
  have body := step_let_bind (nm := "res") (v := u64Val res)
    (by
      rw [← hresVal]
      exact evalTo_array
        (evalArgsTo_cons (evalTo_var (n := "r0") rfl) (evalArgsTo_cons (evalTo_var (n := "r1") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r2") rfl) (evalArgsTo_cons (evalTo_var (n := "r3") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r4") rfl) (evalArgsTo_cons (evalTo_var (n := "r5") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r6") rfl) (evalArgsTo_cons (evalTo_var (n := "r7") rfl)
          evalArgsTo_nil))))))))) body
  set clF : F := ((lo32Nat a : F) + (lo32Nat b : F) + (lo32Nat y : F) - (lo32Nat res : F)) / 4294967296
  have body := step_let_bind (nm := "c_lo") (v := .field clF)
    (evalTo_div pow2_32_ne_zero
      (evalTo_sub
        (evalTo_add
          (evalTo_add
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "a") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e))
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
          (evalTo_call (evalArgsTo_cons (evalTo_var (n := "y") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
        (evalTo_call (evalArgsTo_cons (evalTo_var (n := "res") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
      (evalTo_lit 4294967296)) body
  obtain ⟨hcl, body⟩ := step_assertEq
    (evalTo_mul (evalTo_mul (evalTo_var (n := "c_lo") rfl)
      (evalTo_sub (evalTo_var (n := "c_lo") rfl) (evalTo_lit 1)))
      (evalTo_sub (evalTo_var (n := "c_lo") rfl) (evalTo_lit 2)))
    (evalTo_lit 0) body
  set chF : F := ((hi32Nat a : F) + (hi32Nat b : F) + (hi32Nat y : F) + clF - (hi32Nat res : F)) / 4294967296
  have body := step_let_bind (nm := "c_hi") (v := .field chF)
    (evalTo_div pow2_32_ne_zero
      (evalTo_sub
        (evalTo_add
          (evalTo_add
            (evalTo_add
              (evalTo_call (evalArgsTo_cons (evalTo_var (n := "a") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e))
              (evalTo_call (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "y") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
          (evalTo_var (n := "c_lo") rfl))
        (evalTo_call (evalArgsTo_cons (evalTo_var (n := "res") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
      (evalTo_lit 4294967296)) body
  obtain ⟨hch, body⟩ := step_assertEq
    (evalTo_mul (evalTo_mul (evalTo_var (n := "c_hi") rfl)
      (evalTo_sub (evalTo_var (n := "c_hi") rfl) (evalTo_lit 1)))
      (evalTo_sub (evalTo_var (n := "c_hi") rfl) (evalTo_lit 2)))
    (evalTo_lit 0) body
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_tuple
      (evalArgsTo_cons (evalTo_var (n := "res") rfl)
      (evalArgsTo_cons
        (evalTo_array
          (evalArgsTo_cons (evalTo_var (n := "x2") rfl) (evalArgsTo_cons (evalTo_var (n := "x3") rfl)
          (evalArgsTo_cons (evalTo_var (n := "x4") rfl) (evalArgsTo_cons (evalTo_var (n := "x5") rfl)
          (evalArgsTo_cons (evalTo_var (n := "x6") rfl) (evalArgsTo_cons (evalTo_var (n := "x7") rfl)
          (evalArgsTo_cons (evalTo_var (n := "x0") rfl) (evalArgsTo_cons (evalTo_var (n := "x1") rfl)
            evalArgsTo_nil))))))))) evalArgsTo_nil))) r h' body
  have hresEq : res = a + b + y := add3_u64_of_carries hcl hch
  have hqb : res.toUInt8 = q0 ∧ (res >>> 8).toUInt8 = q1 ∧ (res >>> 16).toUInt8 = q2 ∧
      (res >>> 24).toUInt8 = q3 ∧ (res >>> 32).toUInt8 = q4 ∧ (res >>> 40).toUInt8 = q5 ∧
      (res >>> 48).toUInt8 = q6 ∧ (res >>> 56).toUInt8 = q7 := by
    have hinj := Value.tuple.inj hresVal.symm
    simp only [u64Bytes, u8Val, List.map_cons, List.map_nil, List.cons.injEq,
      Value.field.injEq, and_true] at hinj
    rcases hinj with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    have fix : ∀ u v : UInt8, (u.toNat : F) = (v.toNat : F) → u = v := fun u v he =>
      UInt8.toNat_inj.mp (natCast_inj (lt_trans u.toNat_lt (by decide)) (lt_trans v.toNat_lt (by decide)) he)
    exact ⟨fix _ _ e0, fix _ _ e1, fix _ _ e2, fix _ _ e3, fix _ _ e4, fix _ _ e5, fix _ _ e6, fix _ _ e7⟩
  have hx0 := u64Byte_xor d res 0 (by omega); have hx1 := u64Byte_xor d res 1 (by omega)
  have hx2 := u64Byte_xor d res 2 (by omega); have hx3 := u64Byte_xor d res 3 (by omega)
  have hx4 := u64Byte_xor d res 4 (by omega); have hx5 := u64Byte_xor d res 5 (by omega)
  have hx6 := u64Byte_xor d res 6 (by omega); have hx7 := u64Byte_xor d res 7 (by omega)
  simp only [show (8 * 0 : Nat).toUInt64 = 0 from rfl, show (8 * 1 : Nat).toUInt64 = 8 from rfl,
    show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl,
    show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    UInt64.shiftRight_zero, hqb] at hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7
  have hrot := rotR16_u64Val (d ^^^ res)
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7] at hrot
  rw [hresEq] at hrot ⊢
  exact ⟨congrArg (fun t => Value.tuple [u64Val (a + b + y), t]) hrot, rfl⟩

theorem add2_xor_rotr63_eval_sound {c d b : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::add2_xor_rotr63" [u64Val c, u64Val d, u64Val b] h r h') :
    r = .tuple [u64Val (c + d), u64Val (rotR64 (b ^^^ (c + d)) 63)] ∧ h' = h := by
  have body := EvalFn.function_inv find_add2_xor_rotr63 (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.add2_xor_rotr63] at body
  obtain ⟨rawV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨keyV, rawC, hKey, hTyped, rfl⟩ := (Generic.SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "c") rfl)
    (evalArgsTo_cons (evalTo_u64_fields_array (nm := "d") rfl) evalArgsTo_nil))) keyV m0 hKey
  subst m0
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hRawVal⟩ :=
    constant_typed_field_tuple8 (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
  rw [hRawVal, matchPattern_bind] at hM0; cases hM0
  set rawL : List F := [r0, r1, r2, r3, r4, r5, r6, r7]
  change EvalExpr W [] (("raw", .tuple (rawL.map Value.field)) :: _) _ h r h' at body
  obtain ⟨q0, _, body⟩ := step_xor_split7_check_right (bName := "b") (i := 0) rfl rfl rfl rfl body
  obtain ⟨q1, _, body⟩ := step_xor_split7_check_right (bName := "b") (i := 1) rfl rfl rfl rfl body
  obtain ⟨q2, _, body⟩ := step_xor_split7_check_right (bName := "b") (i := 2) rfl rfl rfl rfl body
  obtain ⟨q3, _, body⟩ := step_xor_split7_check_right (bName := "b") (i := 3) rfl rfl rfl rfl body
  obtain ⟨q4, _, body⟩ := step_xor_split7_check_right (bName := "b") (i := 4) rfl rfl rfl rfl body
  obtain ⟨q5, _, body⟩ := step_xor_split7_check_right (bName := "b") (i := 5) rfl rfl rfl rfl body
  obtain ⟨q6, _, body⟩ := step_xor_split7_check_right (bName := "b") (i := 6) rfl rfl rfl rfl body
  obtain ⟨q7, _, body⟩ := step_xor_split7_check_right (bName := "b") (i := 7) rfl rfl rfl rfl body
  set res : UInt64 := packU64 q0.toNat q1.toNat q2.toNat q3.toNat q4.toNat q5.toNat q6.toNat q7.toNat
  have hresVal : .tuple [u8Val q0, u8Val q1, u8Val q2, u8Val q3,
      u8Val q4, u8Val q5, u8Val q6, u8Val q7] = u64Val res :=
    (packU64_u64Val q0.toNat_lt q1.toNat_lt q2.toNat_lt q3.toNat_lt
      q4.toNat_lt q5.toNat_lt q6.toNat_lt q7.toNat_lt).symm
  have body := step_let_bind (nm := "res") (v := u64Val res)
    (by
      rw [← hresVal]
      exact evalTo_array
        (evalArgsTo_cons (evalTo_var (n := "r0") rfl) (evalArgsTo_cons (evalTo_var (n := "r1") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r2") rfl) (evalArgsTo_cons (evalTo_var (n := "r3") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r4") rfl) (evalArgsTo_cons (evalTo_var (n := "r5") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r6") rfl) (evalArgsTo_cons (evalTo_var (n := "r7") rfl)
          evalArgsTo_nil))))))))) body
  set clF : F := ((lo32Nat c : F) + (lo32Nat d : F) - (lo32Nat res : F)) / 4294967296
  have body := step_let_bind (nm := "c_lo") (v := .field clF)
    (evalTo_div pow2_32_ne_zero
      (evalTo_sub
        (evalTo_add
          (evalTo_call (evalArgsTo_cons (evalTo_var (n := "c") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e))
          (evalTo_call (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
        (evalTo_call (evalArgsTo_cons (evalTo_var (n := "res") rfl) evalArgsTo_nil) (fun _ _ e => lo32_eval_sound e)))
      (evalTo_lit 4294967296)) body
  obtain ⟨hcl, body⟩ := step_assertEq
    (evalTo_mul (evalTo_var (n := "c_lo") rfl) (evalTo_sub (evalTo_var (n := "c_lo") rfl) (evalTo_lit 1)))
    (evalTo_lit 0) body
  set chF : F := ((hi32Nat c : F) + (hi32Nat d : F) + clF - (hi32Nat res : F)) / 4294967296
  have body := step_let_bind (nm := "c_hi") (v := .field chF)
    (evalTo_div pow2_32_ne_zero
      (evalTo_sub
        (evalTo_add
          (evalTo_add
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "c") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e))
            (evalTo_call (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
          (evalTo_var (n := "c_lo") rfl))
        (evalTo_call (evalArgsTo_cons (evalTo_var (n := "res") rfl) evalArgsTo_nil) (fun _ _ e => hi32_eval_sound e)))
      (evalTo_lit 4294967296)) body
  obtain ⟨hch, body⟩ := step_assertEq
    (evalTo_mul (evalTo_var (n := "c_hi") rfl) (evalTo_sub (evalTo_var (n := "c_hi") rfl) (evalTo_lit 1)))
    (evalTo_lit 0) body
  have hjoin := fun (pn1 pn2 : String) {u1 u2 : UInt8} {ls : Environment F Nat}
      (h1 : ls.find? (·.1 == pn1) = some (pn1, parts7Val u1))
      (h2 : ls.find? (·.1 == pn2) = some (pn2, parts7Val u2)) =>
    evalTo_call (h := h) (locals := ls)
      (evalArgsTo_cons (evalTo_var h1) (evalArgsTo_cons (evalTo_var h2) evalArgsTo_nil))
      (fun _ _ e => u8_join7_eval_sound e)
  have body := step_let_bind (nm := "rot")
    (evalTo_array
      (evalArgsTo_cons (hjoin "p7" "p0" rfl rfl) (evalArgsTo_cons (hjoin "p0" "p1" rfl rfl)
      (evalArgsTo_cons (hjoin "p1" "p2" rfl rfl) (evalArgsTo_cons (hjoin "p2" "p3" rfl rfl)
      (evalArgsTo_cons (hjoin "p3" "p4" rfl rfl) (evalArgsTo_cons (hjoin "p4" "p5" rfl rfl)
      (evalArgsTo_cons (hjoin "p5" "p6" rfl rfl) (evalArgsTo_cons (hjoin "p6" "p7" rfl rfl)
        evalArgsTo_nil))))))))) body
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_tuple (evalArgsTo_cons (evalTo_var (n := "res") rfl)
      (evalArgsTo_cons (evalTo_var (n := "rot") rfl) evalArgsTo_nil))) r h' body
  have hresEq : res = c + d := add2_u64_of_carries hcl hch
  have hqb : res.toUInt8 = q0 ∧ (res >>> 8).toUInt8 = q1 ∧ (res >>> 16).toUInt8 = q2 ∧
      (res >>> 24).toUInt8 = q3 ∧ (res >>> 32).toUInt8 = q4 ∧ (res >>> 40).toUInt8 = q5 ∧
      (res >>> 48).toUInt8 = q6 ∧ (res >>> 56).toUInt8 = q7 := by
    have hinj := Value.tuple.inj hresVal.symm
    simp only [u64Bytes, u8Val, List.map_cons, List.map_nil, List.cons.injEq,
      Value.field.injEq, and_true] at hinj
    rcases hinj with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    have fix : ∀ u v : UInt8, (u.toNat : F) = (v.toNat : F) → u = v := fun u v he =>
      UInt8.toNat_inj.mp (natCast_inj (lt_trans u.toNat_lt (by decide)) (lt_trans v.toNat_lt (by decide)) he)
    exact ⟨fix _ _ e0, fix _ _ e1, fix _ _ e2, fix _ _ e3, fix _ _ e4, fix _ _ e5, fix _ _ e6, fix _ _ e7⟩
  have hx0 := u64Byte_xor b res 0 (by omega); have hx1 := u64Byte_xor b res 1 (by omega)
  have hx2 := u64Byte_xor b res 2 (by omega); have hx3 := u64Byte_xor b res 3 (by omega)
  have hx4 := u64Byte_xor b res 4 (by omega); have hx5 := u64Byte_xor b res 5 (by omega)
  have hx6 := u64Byte_xor b res 6 (by omega); have hx7 := u64Byte_xor b res 7 (by omega)
  simp only [show (8 * 0 : Nat).toUInt64 = 0 from rfl, show (8 * 1 : Nat).toUInt64 = 8 from rfl,
    show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl,
    show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    UInt64.shiftRight_zero, hqb] at hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7
  have hrot := rotR63_u64Val (b ^^^ res)
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7] at hrot
  rw [hresEq] at hrot ⊢
  exact ⟨congrArg (fun t => Value.tuple [u64Val (c + d), t]) hrot, rfl⟩

theorem g_fn_eval_sound {a b c d x y : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::g_fn"
      [u64Val a, u64Val b, u64Val c, u64Val d, u64Val x, u64Val y] h r h') :
    let (a', b', c', d') := mix a b c d x y
    r = .tuple [u64Val a', u64Val b', u64Val c', u64Val d'] ∧ h' = h := by
  have body := EvalFn.function_inv find_g_fn (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.g_fn] at body
  have body := step_let_tuple2
    (evalTo_call
      (evalArgsTo_cons (evalTo_var (n := "a") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl)
      (evalArgsTo_cons (evalTo_var (n := "x") rfl)
      (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil))))
      (fun _ _ e => add3_xor_rotr32_eval_sound e)) body
  have body := step_let_tuple2
    (evalTo_call
      (evalArgsTo_cons (evalTo_var (n := "c") rfl)
      (evalArgsTo_cons (evalTo_var (n := "d") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil)))
      (fun _ _ e => add2_xor_rotr24_eval_sound e)) body
  have body := step_let_tuple2
    (evalTo_call
      (evalArgsTo_cons (evalTo_var (n := "a") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl)
      (evalArgsTo_cons (evalTo_var (n := "y") rfl)
      (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil))))
      (fun _ _ e => add3_xor_rotr16_eval_sound e)) body
  have body := step_let_tuple2
    (evalTo_call
      (evalArgsTo_cons (evalTo_var (n := "c") rfl)
      (evalArgsTo_cons (evalTo_var (n := "d") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil)))
      (fun _ _ e => add2_xor_rotr63_eval_sound e)) body
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_array
      (evalArgsTo_cons (evalTo_var (n := "a") rfl)
      (evalArgsTo_cons (evalTo_var (n := "b") rfl)
      (evalArgsTo_cons (evalTo_var (n := "c") rfl)
      (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil))))) r h' body
  exact ⟨rfl, rfl⟩

theorem blake2b_round_eval_sound {s : State} {pm : Block} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::blake2b_round" [stateVal s, blockVal pm] h r h') :
    r = stateVal (roundDiag (roundCol s pm) pm) ∧ h' = h := by
  have body := EvalFn.function_inv find_blake2b_round (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.blake2b_round] at body
  have callG := fun {locs : Environment F Nat} {ea eb ec ed ex ey : Generic.Expr F}
      {va vb vc vd vx vy : UInt64}
      (ha : EvalTo h locs ea (u64Val va)) (hb : EvalTo h locs eb (u64Val vb))
      (hc : EvalTo h locs ec (u64Val vc)) (hd : EvalTo h locs ed (u64Val vd))
      (hx : EvalTo h locs ex (u64Val vx)) (hy : EvalTo h locs ey (u64Val vy)) =>
    evalTo_call (h := h) (locals := locs)
      (evalArgsTo_cons ha (evalArgsTo_cons hb (evalArgsTo_cons hc
      (evalArgsTo_cons hd (evalArgsTo_cons hx (evalArgsTo_cons hy evalArgsTo_nil))))))
      (fun _ _ e => g_fn_eval_sound e)
  -- 4 column quarter-rounds
  have body := step_let_array4 (callG
    (evalTo_index (evalTo_var (n := "v") rfl) rfl) (evalTo_index (evalTo_var (n := "v") rfl) rfl)
    (evalTo_index (evalTo_var (n := "v") rfl) rfl) (evalTo_index (evalTo_var (n := "v") rfl) rfl)
    (evalTo_index (evalTo_var (n := "m") rfl) rfl) (evalTo_index (evalTo_var (n := "m") rfl) rfl)) body
  have body := step_let_array4 (callG
    (evalTo_index (evalTo_var (n := "v") rfl) rfl) (evalTo_index (evalTo_var (n := "v") rfl) rfl)
    (evalTo_index (evalTo_var (n := "v") rfl) rfl) (evalTo_index (evalTo_var (n := "v") rfl) rfl)
    (evalTo_index (evalTo_var (n := "m") rfl) rfl) (evalTo_index (evalTo_var (n := "m") rfl) rfl)) body
  have body := step_let_array4 (callG
    (evalTo_index (evalTo_var (n := "v") rfl) rfl) (evalTo_index (evalTo_var (n := "v") rfl) rfl)
    (evalTo_index (evalTo_var (n := "v") rfl) rfl) (evalTo_index (evalTo_var (n := "v") rfl) rfl)
    (evalTo_index (evalTo_var (n := "m") rfl) rfl) (evalTo_index (evalTo_var (n := "m") rfl) rfl)) body
  have body := step_let_array4 (callG
    (evalTo_index (evalTo_var (n := "v") rfl) rfl) (evalTo_index (evalTo_var (n := "v") rfl) rfl)
    (evalTo_index (evalTo_var (n := "v") rfl) rfl) (evalTo_index (evalTo_var (n := "v") rfl) rfl)
    (evalTo_index (evalTo_var (n := "m") rfl) rfl) (evalTo_index (evalTo_var (n := "m") rfl) rfl)) body
  -- 4 diagonal quarter-rounds
  have body := step_let_array4 (callG
    (evalTo_var (n := "v0") rfl) (evalTo_var (n := "v5") rfl)
    (evalTo_var (n := "v10") rfl) (evalTo_var (n := "v15") rfl)
    (evalTo_index (evalTo_var (n := "m") rfl) rfl) (evalTo_index (evalTo_var (n := "m") rfl) rfl)) body
  have body := step_let_array4 (callG
    (evalTo_var (n := "v1") rfl) (evalTo_var (n := "v6") rfl)
    (evalTo_var (n := "v11") rfl) (evalTo_var (n := "v12") rfl)
    (evalTo_index (evalTo_var (n := "m") rfl) rfl) (evalTo_index (evalTo_var (n := "m") rfl) rfl)) body
  have body := step_let_array4 (callG
    (evalTo_var (n := "v2") rfl) (evalTo_var (n := "v7") rfl)
    (evalTo_var (n := "v8") rfl) (evalTo_var (n := "v13") rfl)
    (evalTo_index (evalTo_var (n := "m") rfl) rfl) (evalTo_index (evalTo_var (n := "m") rfl) rfl)) body
  have body := step_let_array4 (callG
    (evalTo_var (n := "v3") rfl) (evalTo_var (n := "v4") rfl)
    (evalTo_var (n := "v9") rfl) (evalTo_var (n := "v14") rfl)
    (evalTo_index (evalTo_var (n := "m") rfl) rfl) (evalTo_index (evalTo_var (n := "m") rfl) rfl)) body
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_array
      (evalArgsTo_cons (evalTo_var (n := "v0") rfl)  (evalArgsTo_cons (evalTo_var (n := "v1") rfl)
      (evalArgsTo_cons (evalTo_var (n := "v2") rfl)  (evalArgsTo_cons (evalTo_var (n := "v3") rfl)
      (evalArgsTo_cons (evalTo_var (n := "v4") rfl)  (evalArgsTo_cons (evalTo_var (n := "v5") rfl)
      (evalArgsTo_cons (evalTo_var (n := "v6") rfl)  (evalArgsTo_cons (evalTo_var (n := "v7") rfl)
      (evalArgsTo_cons (evalTo_var (n := "v8") rfl)  (evalArgsTo_cons (evalTo_var (n := "v9") rfl)
      (evalArgsTo_cons (evalTo_var (n := "v10") rfl) (evalArgsTo_cons (evalTo_var (n := "v11") rfl)
      (evalArgsTo_cons (evalTo_var (n := "v12") rfl) (evalArgsTo_cons (evalTo_var (n := "v13") rfl)
      (evalArgsTo_cons (evalTo_var (n := "v14") rfl) (evalArgsTo_cons (evalTo_var (n := "v15") rfl)
        evalArgsTo_nil))))))))))))))))) r h' body
  exact ⟨rfl, rfl⟩

/-- Boolean recognizer for a literal global constant result (`decide +kernel`-friendly). -/
def isConstLiteral (res : Except EvalError (Generic.Pattern F)) (k : F) : Bool :=
  match res with | .ok (.literal x) => x == k | _ => false

theorem eq_of_isConstLiteral {res : Except EvalError (Generic.Pattern F)} {k : F}
    (h : isConstLiteral res k = true) : res = .ok (.literal k) := by
  cases res with
  | error _ => simp [isConstLiteral] at h
  | ok p =>
    cases p with
    | literal x => simp [isConstLiteral] at h; rw [h]
    | _ => simp [isConstLiteral] at h

/-- Boolean recognizer for a `[UInt8::BYTE_k; 8]` global constant (`UInt64::ZERO` / `UInt64::MAX`). -/
def isConstRepeatByte (res : Except EvalError (Generic.Pattern F)) (bname : String) : Bool :=
  match res with
  | .ok (.repeat (.global n (some .field)) 8) => n == bname
  | _ => false

theorem eq_of_isConstRepeatByte {res : Except EvalError (Generic.Pattern F)} {bname : String}
    (h : isConstRepeatByte res bname = true) :
    res = .ok (.repeat (.global bname (some .field)) 8) := by
  cases res with
  | error _ => simp [isConstRepeatByte] at h
  | ok p =>
    cases p with
    | «repeat» q len =>
      cases q with
      | global n ot =>
        cases ot with
        | none => simp [isConstRepeatByte] at h
        | some t =>
          cases t with
          | field =>
            by_cases hl : len = 8
            · subst hl; simp [isConstRepeatByte] at h; rw [h]
            · simp [isConstRepeatByte, hl] at h
          | _ => simp [isConstRepeatByte] at h
      | _ => simp [isConstRepeatByte] at h
    | _ => simp [isConstRepeatByte] at h

/-- Evaluate a `UInt8::BYTE_k` global constant inside `W`. -/
theorem evalTo_byte_global {h : Heap F} {locals : Environment F Nat} {name : String} {k : F}
    (hlook : isConstLiteral (W.constant name .field) k = true) :
    EvalTo h locals (.global name (some .field)) (.field k) :=
  evalTo_global (ty := .field)
    (by simpa [Ty.subst] using eq_of_isConstLiteral hlook)
    (by simp [Generic.Consts.toExpr]) (evalTo_lit k)

/-- Evaluate `UInt64::ZERO` global constant inside `W`. -/
theorem evalTo_u64_zero_global {h : Heap F} {locals : Environment F Nat} :
    EvalTo h locals (.global "UInt64::ZERO" (some (.array .field 8))) (u64Val 0) :=
  evalTo_global (ty := .array .field 8)
    (body := .repeat (.global "UInt8::BYTE_0" (some .field)) 8)
    (eq_of_isConstRepeatByte (bname := "UInt8::BYTE_0") (by decide +kernel))
    (by simp [Generic.Consts.toExpr])
    (evalTo_repeat (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (by decide +kernel)))

/-- Evaluate `UInt64::MAX` global constant inside `W`. -/
theorem evalTo_u64_max_global {h : Heap F} {locals : Environment F Nat} :
    EvalTo h locals (.global "UInt64::MAX" (some (.array .field 8))) (u64Val 0xffffffffffffffff) :=
  evalTo_global (ty := .array .field 8)
    (body := .repeat (.global "UInt8::BYTE_255" (some .field)) 8)
    (eq_of_isConstRepeatByte (bname := "UInt8::BYTE_255") (by decide +kernel))
    (by simp [Generic.Consts.toExpr])
    (evalTo_repeat (evalTo_byte_global (name := "UInt8::BYTE_255") (k := 255) (by decide +kernel)))

theorem iv_eval_sound {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::iv" [] h r h') :
    r = digestVal iv ∧ h' = h := by
  have body := EvalFn.function_inv find_iv (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.iv] at body
  have hb := fun (name : String) (k : F) (hlk : isConstLiteral (W.constant name .field) k = true) =>
    evalTo_byte_global (h := h) (locals := []) hlk
  have hw := fun (n0 n1 n2 n3 n4 n5 n6 n7 : String) (k0 k1 k2 k3 k4 k5 k6 k7 : F)
      (h0 : isConstLiteral (W.constant n0 .field) k0 = true)
      (h1 : isConstLiteral (W.constant n1 .field) k1 = true)
      (h2 : isConstLiteral (W.constant n2 .field) k2 = true)
      (h3 : isConstLiteral (W.constant n3 .field) k3 = true)
      (h4 : isConstLiteral (W.constant n4 .field) k4 = true)
      (h5 : isConstLiteral (W.constant n5 .field) k5 = true)
      (h6 : isConstLiteral (W.constant n6 .field) k6 = true)
      (h7 : isConstLiteral (W.constant n7 .field) k7 = true) =>
    evalTo_array
      (evalArgsTo_cons (hb n0 k0 h0) (evalArgsTo_cons (hb n1 k1 h1)
      (evalArgsTo_cons (hb n2 k2 h2) (evalArgsTo_cons (hb n3 k3 h3)
      (evalArgsTo_cons (hb n4 k4 h4) (evalArgsTo_cons (hb n5 k5 h5)
      (evalArgsTo_cons (hb n6 k6 h6) (evalArgsTo_cons (hb n7 k7 h7) evalArgsTo_nil))))))))
  have hcomp := evalTo_array
    (evalArgsTo_cons (hw "UInt8::BYTE_8" "UInt8::BYTE_201" "UInt8::BYTE_188" "UInt8::BYTE_243" "UInt8::BYTE_103" "UInt8::BYTE_230" "UInt8::BYTE_9" "UInt8::BYTE_106" 8 201 188 243 103 230 9 106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (evalArgsTo_cons (hw "UInt8::BYTE_59" "UInt8::BYTE_167" "UInt8::BYTE_202" "UInt8::BYTE_132" "UInt8::BYTE_133" "UInt8::BYTE_174" "UInt8::BYTE_103" "UInt8::BYTE_187" 59 167 202 132 133 174 103 187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (evalArgsTo_cons (hw "UInt8::BYTE_43" "UInt8::BYTE_248" "UInt8::BYTE_148" "UInt8::BYTE_254" "UInt8::BYTE_114" "UInt8::BYTE_243" "UInt8::BYTE_110" "UInt8::BYTE_60" 43 248 148 254 114 243 110 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (evalArgsTo_cons (hw "UInt8::BYTE_241" "UInt8::BYTE_54" "UInt8::BYTE_29" "UInt8::BYTE_95" "UInt8::BYTE_58" "UInt8::BYTE_245" "UInt8::BYTE_79" "UInt8::BYTE_165" 241 54 29 95 58 245 79 165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (evalArgsTo_cons (hw "UInt8::BYTE_209" "UInt8::BYTE_130" "UInt8::BYTE_230" "UInt8::BYTE_173" "UInt8::BYTE_127" "UInt8::BYTE_82" "UInt8::BYTE_14" "UInt8::BYTE_81" 209 130 230 173 127 82 14 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (evalArgsTo_cons (hw "UInt8::BYTE_31" "UInt8::BYTE_108" "UInt8::BYTE_62" "UInt8::BYTE_43" "UInt8::BYTE_140" "UInt8::BYTE_104" "UInt8::BYTE_5" "UInt8::BYTE_155" 31 108 62 43 140 104 5 155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (evalArgsTo_cons (hw "UInt8::BYTE_107" "UInt8::BYTE_189" "UInt8::BYTE_65" "UInt8::BYTE_251" "UInt8::BYTE_171" "UInt8::BYTE_217" "UInt8::BYTE_131" "UInt8::BYTE_31" 107 189 65 251 171 217 131 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (evalArgsTo_cons (hw "UInt8::BYTE_121" "UInt8::BYTE_33" "UInt8::BYTE_126" "UInt8::BYTE_19" "UInt8::BYTE_25" "UInt8::BYTE_205" "UInt8::BYTE_224" "UInt8::BYTE_91" 121 33 126 19 25 205 224 91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      evalArgsTo_nil))))))))
  obtain ⟨rfl, rfl⟩ := hcomp r h' body
  exact ⟨rfl, rfl⟩

/-- **Exact `EvalFn` soundness of `Blake2b512::compress`** against pure Lean
`Ix.Crypto.Blake2b512.compress`! -/
theorem compress_eval_sound {hv : Digest64} {m : Block} {tLo tHi : UInt64} {isLastF : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::compress"
      [digestVal hv, blockVal m, u64Val tLo, u64Val tHi, .field isLastF] h r h') :
    r = digestVal (Ix.Crypto.Blake2b512.compress hv m tLo tHi (decide (isLastF ≠ 0))) ∧ h' = h := by
  have body := EvalFn.function_inv find_compress (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.compress] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have body := step_let_bind (nm := "iv_w") (v := digestVal iv)
    (evalTo_call evalArgsTo_nil (fun _ _ e => iv_eval_sound e)) body
  have body := step_let_bind (nm := "v12") (v := u64Val (iv.w4 ^^^ tLo))
    (evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
        (evalArgsTo_cons (evalTo_var (n := "t_lo") rfl) evalArgsTo_nil))
      (fun _ _ e => u64_xor_eval_sound e)) body
  have body := step_let_bind (nm := "v13") (v := u64Val (iv.w5 ^^^ tHi))
    (evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
        (evalArgsTo_cons (evalTo_var (n := "t_hi") rfl) evalArgsTo_nil))
      (fun _ _ e => u64_xor_eval_sound e)) body
  set f0W : UInt64 := if decide (isLastF ≠ 0) then 0xffffffffffffffff else 0
  have hf0 : ∀ {locs : Environment F Nat},
      locs.find? (·.1 == "is_last") = some ("is_last", .field isLastF) →
      EvalTo h locs (.matchValue (.var "is_last")
      [(.literal 0, .global "UInt64::ZERO" (some (.array .field 8))),
       (.wildcard, .global "UInt64::MAX" (some (.array .field 8)))]) (u64Val f0W) := by
    intro locs hloc res hf em
    obtain ⟨inp, mM, bsM, brM, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp em
    obtain ⟨rfl, hmM⟩ := evalTo_var hloc inp mM hScrut; subst mM
    by_cases hz : isLastF = 0
    · subst hz
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      simpa [f0W] using evalTo_u64_zero_global res hf hBr
    · have hne : ¬ ((0 : F) = isLastF) := Ne.symm hz
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        hne, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      simpa [f0W, hz] using evalTo_u64_max_global res hf hBr
  have body := step_let_bind (nm := "f0") (v := u64Val f0W) (hf0 rfl) body
  have body := step_let_bind (nm := "v14") (v := u64Val (iv.w6 ^^^ f0W))
    (evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
        (evalArgsTo_cons (evalTo_var (n := "f0") rfl) evalArgsTo_nil))
      (fun _ _ e => u64_xor_eval_sound e)) body
  set s0 : State := initCompressState hv tLo tHi (decide (isLastF ≠ 0))
  have body := step_let_bind (nm := "v") (v := stateVal s0)
    (evalTo_ascribe (evalTo_array
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "h") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "h") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "h") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "h") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "h") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "h") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "h") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "h") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_var (n := "v12") rfl)
      (evalArgsTo_cons (evalTo_var (n := "v13") rfl)
      (evalArgsTo_cons (evalTo_var (n := "v14") rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
        evalArgsTo_nil)))))))))))))))))) body
  have stepRnd := fun (rnd : Nat) {locs : Environment F Nat} {st : State} {me : Generic.Expr F}
      (hvLoc : locs.find? (·.1 == "v") = some ("v", stateVal st))
      (hme : EvalTo h locs me (blockVal (sigmaBlock rnd m))) =>
    evalTo_call (h := h) (locals := locs)
      (evalArgsTo_cons (evalTo_var hvLoc) (evalArgsTo_cons hme evalArgsTo_nil))
      (fun _ _ e => blake2b_round_eval_sound e)
  have permM := fun {locs : Environment F Nat}
      (hmLoc : locs.find? (·.1 == "m") = some ("m", blockVal m))
      {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 : Nat}
      {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64}
      (e0 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i0]? = some w0)
      (e1 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i1]? = some w1)
      (e2 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i2]? = some w2)
      (e3 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i3]? = some w3)
      (e4 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i4]? = some w4)
      (e5 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i5]? = some w5)
      (e6 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i6]? = some w6)
      (e7 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i7]? = some w7)
      (e8 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i8]? = some w8)
      (e9 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i9]? = some w9)
      (e10 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i10]? = some w10)
      (e11 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i11]? = some w11)
      (e12 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i12]? = some w12)
      (e13 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i13]? = some w13)
      (e14 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i14]? = some w14)
      (e15 : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i15]? = some w15) =>
    let idx := fun k w (hk : [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][k]? = some w) =>
      evalTo_index (h := h) (locals := locs)
        (xs := [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15].map u64Val)
        (i := k) (v := u64Val w) (evalTo_var hmLoc)
        ((List.getElem?_map (f := u64Val) (l := [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]) (i := k)).trans (by rw [hk]; rfl))
    evalTo_array
      (evalArgsTo_cons (idx i0 w0 e0) (evalArgsTo_cons (idx i1 w1 e1)
      (evalArgsTo_cons (idx i2 w2 e2) (evalArgsTo_cons (idx i3 w3 e3)
      (evalArgsTo_cons (idx i4 w4 e4) (evalArgsTo_cons (idx i5 w5 e5)
      (evalArgsTo_cons (idx i6 w6 e6) (evalArgsTo_cons (idx i7 w7 e7)
      (evalArgsTo_cons (idx i8 w8 e8) (evalArgsTo_cons (idx i9 w9 e9)
      (evalArgsTo_cons (idx i10 w10 e10) (evalArgsTo_cons (idx i11 w11 e11)
      (evalArgsTo_cons (idx i12 w12 e12) (evalArgsTo_cons (idx i13 w13 e13)
      (evalArgsTo_cons (idx i14 w14 e14) (evalArgsTo_cons (idx i15 w15 e15)
        evalArgsTo_nil))))))))))))))))
  -- 12 RFC 7693 SIGMA rounds
  have body := step_let_bind (nm := "v") (stepRnd 0 rfl (evalTo_var (n := "m") rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 1 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 2 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 3 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 4 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 5 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 6 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 7 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 8 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 9 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 10 rfl (evalTo_var (n := "m") rfl)) body
  have body := step_let_bind (nm := "v") (stepRnd 11 rfl (permM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) body
  -- Final XOR fold: h[i] ^^^ (v[i] ^^^ v[i + 8])
  have finWord := fun {locs : Environment F Nat} {vf : State}
      (hhLoc : locs.find? (·.1 == "h") = some ("h", digestVal hv))
      (hvLoc : locs.find? (·.1 == "v") = some ("v", stateVal vf))
      (i : Nat) {hw vw0 vw8 : UInt64}
      (eh : [hv.w0, hv.w1, hv.w2, hv.w3, hv.w4, hv.w5, hv.w6, hv.w7][i]? = some hw)
      (ev0 : [vf.v0, vf.v1, vf.v2, vf.v3, vf.v4, vf.v5, vf.v6, vf.v7,
              vf.v8, vf.v9, vf.v10, vf.v11, vf.v12, vf.v13, vf.v14, vf.v15][i]? = some vw0)
      (ev8 : [vf.v0, vf.v1, vf.v2, vf.v3, vf.v4, vf.v5, vf.v6, vf.v7,
              vf.v8, vf.v9, vf.v10, vf.v11, vf.v12, vf.v13, vf.v14, vf.v15][i + 8]? = some vw8) =>
    evalTo_call (h := h) (locals := locs)
      (evalArgsTo_cons (evalTo_index (xs := [hv.w0, hv.w1, hv.w2, hv.w3, hv.w4, hv.w5, hv.w6, hv.w7].map u64Val) (i := i) (v := u64Val hw) (evalTo_var hhLoc) ((List.getElem?_map (f := u64Val) (l := [hv.w0, hv.w1, hv.w2, hv.w3, hv.w4, hv.w5, hv.w6, hv.w7]) (i := i)).trans (by rw [eh]; rfl)))
      (evalArgsTo_cons
        (evalTo_call
          (evalArgsTo_cons (evalTo_index (xs := [vf.v0, vf.v1, vf.v2, vf.v3, vf.v4, vf.v5, vf.v6, vf.v7, vf.v8, vf.v9, vf.v10, vf.v11, vf.v12, vf.v13, vf.v14, vf.v15].map u64Val) (i := i) (v := u64Val vw0) (evalTo_var hvLoc) ((List.getElem?_map (f := u64Val) (l := [vf.v0, vf.v1, vf.v2, vf.v3, vf.v4, vf.v5, vf.v6, vf.v7, vf.v8, vf.v9, vf.v10, vf.v11, vf.v12, vf.v13, vf.v14, vf.v15]) (i := i)).trans (by rw [ev0]; rfl)))
          (evalArgsTo_cons (evalTo_index (xs := [vf.v0, vf.v1, vf.v2, vf.v3, vf.v4, vf.v5, vf.v6, vf.v7, vf.v8, vf.v9, vf.v10, vf.v11, vf.v12, vf.v13, vf.v14, vf.v15].map u64Val) (i := i + 8) (v := u64Val vw8) (evalTo_var hvLoc) ((List.getElem?_map (f := u64Val) (l := [vf.v0, vf.v1, vf.v2, vf.v3, vf.v4, vf.v5, vf.v6, vf.v7, vf.v8, vf.v9, vf.v10, vf.v11, vf.v12, vf.v13, vf.v14, vf.v15]) (i := i + 8)).trans (by rw [ev8]; rfl)))
            evalArgsTo_nil))
          (fun _ _ e => u64_xor_eval_sound e))
        evalArgsTo_nil))
      (fun _ _ e => u64_xor_eval_sound e)
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_array
      (evalArgsTo_cons (finWord rfl rfl 0 rfl rfl rfl)
      (evalArgsTo_cons (finWord rfl rfl 1 rfl rfl rfl)
      (evalArgsTo_cons (finWord rfl rfl 2 rfl rfl rfl)
      (evalArgsTo_cons (finWord rfl rfl 3 rfl rfl rfl)
      (evalArgsTo_cons (finWord rfl rfl 4 rfl rfl rfl)
      (evalArgsTo_cons (finWord rfl rfl 5 rfl rfl rfl)
      (evalArgsTo_cons (finWord rfl rfl 6 rfl rfl rfl)
      (evalArgsTo_cons (finWord rfl rfl 7 rfl rfl rfl) evalArgsTo_nil))))))))) r h' body
  refine ⟨?_, rfl⟩
  have h12 : rounds12 s0 m =
      round 11 (round 10 (round 9 (round 8 (round 7 (round 6
      (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 s0 m)
        m) m) m) m) m) m) m) m) m) m) m := rfl
  change Value.tuple _ = digestVal (finalizeCompress hv (rounds12 s0 m))
  rw [h12]
  simp only [round, finalizeCompress, digestVal, List.map_cons, List.map_nil, UInt64.xor_assoc]

/-- **Exact `EvalFn` soundness of `Blake2b512::compress_pair`** against pure Lean
`Ix.Crypto.Blake2b512.hashPair64WithInit`! -/
theorem compress_pair_eval_sound {initH left right : Digest64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake2b512::compress_pair" [digestVal initH, digestVal left, digestVal right] h r h') :
    r = digestVal (hashPair64WithInit initH left right) ∧ h' = h := by
  have body := EvalFn.function_inv find_compress_pair (by decide +kernel) ev
  dsimp only [Emitted.Blake2b512.compress_pair] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have body := step_let_bind (nm := "block") (v := blockVal (pair64Block left right))
    (evalTo_ascribe (evalTo_array
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "left") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "left") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "left") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "left") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "left") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "left") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "left") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "left") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "right") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "right") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "right") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "right") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "right") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "right") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "right") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "right") rfl) rfl)
        evalArgsTo_nil)))))))))))))))))) body
  have body := step_let_bind (nm := "t128") (v := u64Val 128)
    (evalTo_ascribe (evalTo_array
      (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_128") (k := 128) (by decide +kernel))
      (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (by decide +kernel))
      (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (by decide +kernel))
      (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (by decide +kernel))
      (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (by decide +kernel))
      (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (by decide +kernel))
      (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (by decide +kernel))
      (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (by decide +kernel)) evalArgsTo_nil)))))))))) body
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_call
      (evalArgsTo_cons (evalTo_var (n := "init_h") rfl)
      (evalArgsTo_cons (evalTo_var (n := "block") rfl)
      (evalArgsTo_cons (evalTo_var (n := "t128") rfl)
      (evalArgsTo_cons evalTo_u64_zero_global
      (evalArgsTo_cons (evalTo_lit 1) evalArgsTo_nil)))))
      (fun _ _ e => compress_eval_sound e)) r h' body
  have h10 : decide ((1 : F) ≠ 0) = true := by decide
  rw [h10]
  exact ⟨rfl, rfl⟩

/-! ## Section 7: Axiom Audit -/

/-- info: 'IxCCAiurZkml.Blake2bCore.compress_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compress_eval_sound

/-- info: 'IxCCAiurZkml.Blake2bCore.compress_pair_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compress_pair_eval_sound

end IxCCAiurZkml.Blake2bCore
