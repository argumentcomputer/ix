import IxMP.Cipher.AesGcm

/-!
# Soundness and Invertibility Proofs for AES-128/256 and AES-GCM (`IxMP.Cipher.AesGcmProof`)

Formally proves:
- **Rijndael `GF(2^8)` & S-box invertibility**: `xtime_xor`, `invSboxByte_sboxByte`,
  `sboxByte_invSboxByte`.
- **FIPS 197 AES-128 & AES-256 block cipher invertibility**: `addRoundKey_involutive`,
  `invSubBytes_subBytes`, `invShiftRows_shiftRows`, `invMixColumns_mixColumns`, and
  `aesDecryptBlock_aesEncryptBlock` (plus `aes128Decrypt_aes128Encrypt` and
  `aes256Decrypt_aes256Encrypt`).
- **NIST SP 800-38D `GF(2^128)` & AES-GCM AEAD soundness**: `gf128Add_involutive`,
  `gf128Mul_zero_left`, `gf128Mul_zero_right`, `gctr_size`, `gctr_involutive`,
  `ctBytesEq_eq_true_iff`, `aesGcmEncrypt_sizes`, `aesGcmDecrypt_aesGcmEncrypt`, and
  `aesGcmDecrypt_rejects_bad_tag`.
-/

set_option autoImplicit false

namespace IxMP.Cipher.AesGcm

/-! ## Constructive `UInt8` and `UInt64` Bit-Algebra Helpers -/

private theorem ite_eq_left_aes {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split <;> first | rfl | contradiction

private theorem ite_eq_right_aes {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split <;> first | rfl | contradiction

private theorem dite_eq_left_aes {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬ p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  split <;> first | rfl | contradiction

private theorem u8_xor_cancel_right (a b : UInt8) : (a ^^^ b) ^^^ b = a := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem u8_xor_self (a : UInt8) : a ^^^ a = 0 := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_xor]
  exact BitVec.xor_self

private theorem u8_xor_eq_zero_iff (a b : UInt8) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have hb : a.toBitVec ^^^ b.toBitVec = 0#8 := by
      simpa [UInt8.toBitVec_xor] using congrArg UInt8.toBitVec h
    exact UInt8.toBitVec_inj.mp (BitVec.xor_eq_zero_iff.mp hb)
  · intro h; subst h; exact u8_xor_self a

private theorem u8_or_eq_zero_iff (a b : UInt8) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb : a.toBitVec ||| b.toBitVec = 0#8 := by
      simpa [UInt8.toBitVec_or] using congrArg UInt8.toBitVec h
    have hz : (0 : UInt8).toBitVec = 0#8 := rfl
    constructor
    · apply UInt8.toBitVec_inj.mp
      rw [hz]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hbi := congrArg (fun v => v.getLsbD i) hb
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbi
      rw [BitVec.getLsbD_zero]
      exact hbi.1
    · apply UInt8.toBitVec_inj.mp
      rw [hz]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hbi := congrArg (fun v => v.getLsbD i) hb
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbi
      rw [BitVec.getLsbD_zero]
      exact hbi.2
  · intro ⟨ha, hb⟩; subst ha; subst hb; rfl

private theorem bool_and_xor_right (p a b : Bool) : (p && (a ^^ b)) = ((p && a) ^^ (p && b)) := by
  cases p <;> cases a <;> cases b <;> rfl

private theorem u8_shiftLeft_xor (a b k : UInt8) : (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, UInt8.toBitVec_shiftLeft, BitVec.shiftLeft_eq']
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  exact bool_and_xor_right _ _ _

private theorem u8_shiftRight_xor (a b k : UInt8) :
    (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, UInt8.toBitVec_shiftRight, BitVec.ushiftRight_eq']
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem u8_and_xor_left (a b m : UInt8) :
    (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, UInt8.toBitVec_and]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases m.toBitVec.getLsbD i <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_xor]

private theorem u8_and_xor_right (m a b : UInt8) :
    m &&& (a ^^^ b) = (m &&& a) ^^^ (m &&& b) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, UInt8.toBitVec_and]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases m.toBitVec.getLsbD i <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_xor]

private theorem u8_bit_cases (x : UInt8) : (x &&& 1) = 0 ∨ (x &&& 1) = 1 := by
  have hlt : (x &&& 1).toNat < 2 := by
    rw [UInt8.toNat_and, show (1 : UInt8).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  cases h : (x &&& 1).toNat with
  | zero => exact Or.inl (UInt8.toNat_inj.mp h)
  | succ k =>
    cases k with
    | zero => exact Or.inr (UInt8.toNat_inj.mp h)
    | succ m =>
      have hge : 2 ≤ m + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
      exact False.elim (Nat.not_lt_of_ge hge (h ▸ hlt))

private theorem u8_neg_bit_xor {u v : UInt8} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    ((0 : UInt8) - (u ^^^ v)) = ((0 : UInt8) - u) ^^^ ((0 : UInt8) - v) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rfl

private theorem u64_xor_cancel_right (a b : UInt64) : (a ^^^ b) ^^^ b = a := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_xor]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem u64_and_zero (a : UInt64) : a &&& 0 = 0 := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and]
  exact BitVec.and_zero

private theorem u64_zero_and (a : UInt64) : 0 &&& a = 0 := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and]
  exact BitVec.zero_and

private theorem u64_zero_shiftRight (k : UInt64) : (0 : UInt64) >>> k = 0 := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
      show (0 : UInt64).toBitVec = 0#64 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]

/-! ## Rijndael `GF(2^8)` Linearity and S-Box Invertibility -/

/-- `xtime` is `GF(2)`-linear (`xtime (a ^^^ b) = xtime a ^^^ xtime b`). -/
theorem xtime_xor (a b : UInt8) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  unfold xtime; dsimp only
  rw [u8_shiftLeft_xor, u8_shiftRight_xor, u8_and_xor_left,
      u8_neg_bit_xor (u8_bit_cases (a >>> 7)) (u8_bit_cases (b >>> 7)), u8_and_xor_right]
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor]
  ac_rfl

private def checkRangeFrom (P : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => P (start + n) && checkRangeFrom P start n

private theorem checkRangeFrom_sound (P : Nat → Bool) (start : Nat) :
    ∀ n, checkRangeFrom P start n = true → ∀ k, k < n → P (start + k) = true
  | 0, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, h, k, hk => by
    unfold checkRangeFrom at h
    have ⟨hcur, hrest⟩ := Bool.and_eq_true_iff.mp h
    by_cases heq : k = n
    · subst heq; exact hcur
    · exact checkRangeFrom_sound P start n hrest k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) heq)

private theorem all_u8_of_grid (P : UInt8 → Bool)
    (h : checkRangeFrom
      (fun hi => checkRangeFrom (fun k => P (UInt8.ofNat k)) (hi * 16) 16) 0 16 = true)
    (b : UInt8) : P b = true := by
  have hhi : b.toNat / 16 < 16 := Nat.div_lt_of_lt_mul b.toBitVec.isLt
  have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hrow := checkRangeFrom_sound _ 0 16 h (b.toNat / 16) hhi
  rw [Nat.zero_add] at hrow
  have hval := checkRangeFrom_sound _ (b.toNat / 16 * 16) 16 hrow (b.toNat % 16) hlo
  have heq : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod b.toNat 16
  have hbe : UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by
    rw [heq]; exact UInt8.ofNat_toNat
  rwa [hbe] at hval

private theorem invSboxAffine_sboxAffine (b : UInt8) : invSboxAffine (sboxAffine b) = b :=
  beq_iff_eq.mp (all_u8_of_grid (fun x => invSboxAffine (sboxAffine x) == x) (by decide) b)

private theorem sboxAffine_invSboxAffine (b : UInt8) : sboxAffine (invSboxAffine b) = b :=
  beq_iff_eq.mp (all_u8_of_grid (fun x => sboxAffine (invSboxAffine x) == x) (by decide) b)

private def gf256InvRow0 : Nat → UInt8
  | 0 => 0x00 | 1 => 0x01 | 2 => 0x8d | 3 => 0xf6 | 4 => 0xcb | 5 => 0x52
  | 6 => 0x7b | 7 => 0xd1 | 8 => 0xe8 | 9 => 0x4f | 10 => 0x29 | 11 => 0xc0
  | 12 => 0xb0 | 13 => 0xe1 | 14 => 0xe5 | _ => 0xc7

private def gf256InvRow1 : Nat → UInt8
  | 0 => 0x74 | 1 => 0xb4 | 2 => 0xaa | 3 => 0x4b | 4 => 0x99 | 5 => 0x2b
  | 6 => 0x60 | 7 => 0x5f | 8 => 0x58 | 9 => 0x3f | 10 => 0xfd | 11 => 0xcc
  | 12 => 0xff | 13 => 0x40 | 14 => 0xee | _ => 0xb2

private def gf256InvRow2 : Nat → UInt8
  | 0 => 0x3a | 1 => 0x6e | 2 => 0x5a | 3 => 0xf1 | 4 => 0x55 | 5 => 0x4d
  | 6 => 0xa8 | 7 => 0xc9 | 8 => 0xc1 | 9 => 0x0a | 10 => 0x98 | 11 => 0x15
  | 12 => 0x30 | 13 => 0x44 | 14 => 0xa2 | _ => 0xc2

private def gf256InvRow3 : Nat → UInt8
  | 0 => 0x2c | 1 => 0x45 | 2 => 0x92 | 3 => 0x6c | 4 => 0xf3 | 5 => 0x39
  | 6 => 0x66 | 7 => 0x42 | 8 => 0xf2 | 9 => 0x35 | 10 => 0x20 | 11 => 0x6f
  | 12 => 0x77 | 13 => 0xbb | 14 => 0x59 | _ => 0x19

private def gf256InvRow4 : Nat → UInt8
  | 0 => 0x1d | 1 => 0xfe | 2 => 0x37 | 3 => 0x67 | 4 => 0x2d | 5 => 0x31
  | 6 => 0xf5 | 7 => 0x69 | 8 => 0xa7 | 9 => 0x64 | 10 => 0xab | 11 => 0x13
  | 12 => 0x54 | 13 => 0x25 | 14 => 0xe9 | _ => 0x09

private def gf256InvRow5 : Nat → UInt8
  | 0 => 0xed | 1 => 0x5c | 2 => 0x05 | 3 => 0xca | 4 => 0x4c | 5 => 0x24
  | 6 => 0x87 | 7 => 0xbf | 8 => 0x18 | 9 => 0x3e | 10 => 0x22 | 11 => 0xf0
  | 12 => 0x51 | 13 => 0xec | 14 => 0x61 | _ => 0x17

private def gf256InvRow6 : Nat → UInt8
  | 0 => 0x16 | 1 => 0x5e | 2 => 0xaf | 3 => 0xd3 | 4 => 0x49 | 5 => 0xa6
  | 6 => 0x36 | 7 => 0x43 | 8 => 0xf4 | 9 => 0x47 | 10 => 0x91 | 11 => 0xdf
  | 12 => 0x33 | 13 => 0x93 | 14 => 0x21 | _ => 0x3b

private def gf256InvRow7 : Nat → UInt8
  | 0 => 0x79 | 1 => 0xb7 | 2 => 0x97 | 3 => 0x85 | 4 => 0x10 | 5 => 0xb5
  | 6 => 0xba | 7 => 0x3c | 8 => 0xb6 | 9 => 0x70 | 10 => 0xd0 | 11 => 0x06
  | 12 => 0xa1 | 13 => 0xfa | 14 => 0x81 | _ => 0x82

private def gf256InvRow8 : Nat → UInt8
  | 0 => 0x83 | 1 => 0x7e | 2 => 0x7f | 3 => 0x80 | 4 => 0x96 | 5 => 0x73
  | 6 => 0xbe | 7 => 0x56 | 8 => 0x9b | 9 => 0x9e | 10 => 0x95 | 11 => 0xd9
  | 12 => 0xf7 | 13 => 0x02 | 14 => 0xb9 | _ => 0xa4

private def gf256InvRow9 : Nat → UInt8
  | 0 => 0xde | 1 => 0x6a | 2 => 0x32 | 3 => 0x6d | 4 => 0xd8 | 5 => 0x8a
  | 6 => 0x84 | 7 => 0x72 | 8 => 0x2a | 9 => 0x14 | 10 => 0x9f | 11 => 0x88
  | 12 => 0xf9 | 13 => 0xdc | 14 => 0x89 | _ => 0x9a

private def gf256InvRow10 : Nat → UInt8
  | 0 => 0xfb | 1 => 0x7c | 2 => 0x2e | 3 => 0xc3 | 4 => 0x8f | 5 => 0xb8
  | 6 => 0x65 | 7 => 0x48 | 8 => 0x26 | 9 => 0xc8 | 10 => 0x12 | 11 => 0x4a
  | 12 => 0xce | 13 => 0xe7 | 14 => 0xd2 | _ => 0x62

private def gf256InvRow11 : Nat → UInt8
  | 0 => 0x0c | 1 => 0xe0 | 2 => 0x1f | 3 => 0xef | 4 => 0x11 | 5 => 0x75
  | 6 => 0x78 | 7 => 0x71 | 8 => 0xa5 | 9 => 0x8e | 10 => 0x76 | 11 => 0x3d
  | 12 => 0xbd | 13 => 0xbc | 14 => 0x86 | _ => 0x57

private def gf256InvRow12 : Nat → UInt8
  | 0 => 0x0b | 1 => 0x28 | 2 => 0x2f | 3 => 0xa3 | 4 => 0xda | 5 => 0xd4
  | 6 => 0xe4 | 7 => 0x0f | 8 => 0xa9 | 9 => 0x27 | 10 => 0x53 | 11 => 0x04
  | 12 => 0x1b | 13 => 0xfc | 14 => 0xac | _ => 0xe6

private def gf256InvRow13 : Nat → UInt8
  | 0 => 0x7a | 1 => 0x07 | 2 => 0xae | 3 => 0x63 | 4 => 0xc5 | 5 => 0xdb
  | 6 => 0xe2 | 7 => 0xea | 8 => 0x94 | 9 => 0x8b | 10 => 0xc4 | 11 => 0xd5
  | 12 => 0x9d | 13 => 0xf8 | 14 => 0x90 | _ => 0x6b

private def gf256InvRow14 : Nat → UInt8
  | 0 => 0xb1 | 1 => 0x0d | 2 => 0xd6 | 3 => 0xeb | 4 => 0xc6 | 5 => 0x0e
  | 6 => 0xcf | 7 => 0xad | 8 => 0x08 | 9 => 0x4e | 10 => 0xd7 | 11 => 0xe3
  | 12 => 0x5d | 13 => 0x50 | 14 => 0x1e | _ => 0xb3

private def gf256InvRow15 : Nat → UInt8
  | 0 => 0x5b | 1 => 0x23 | 2 => 0x38 | 3 => 0x34 | 4 => 0x68 | 5 => 0x46
  | 6 => 0x03 | 7 => 0x8c | 8 => 0xdd | 9 => 0x9c | 10 => 0x7d | 11 => 0xa0
  | 12 => 0xcd | 13 => 0x1a | 14 => 0x41 | _ => 0x1c

private def gf256InvLookup (k : Nat) : UInt8 :=
  match k / 16 with
  | 0 => gf256InvRow0 (k % 16)
  | 1 => gf256InvRow1 (k % 16)
  | 2 => gf256InvRow2 (k % 16)
  | 3 => gf256InvRow3 (k % 16)
  | 4 => gf256InvRow4 (k % 16)
  | 5 => gf256InvRow5 (k % 16)
  | 6 => gf256InvRow6 (k % 16)
  | 7 => gf256InvRow7 (k % 16)
  | 8 => gf256InvRow8 (k % 16)
  | 9 => gf256InvRow9 (k % 16)
  | 10 => gf256InvRow10 (k % 16)
  | 11 => gf256InvRow11 (k % 16)
  | 12 => gf256InvRow12 (k % 16)
  | 13 => gf256InvRow13 (k % 16)
  | 14 => gf256InvRow14 (k % 16)
  | _ => gf256InvRow15 (k % 16)

private def gf256InvAt (b : UInt8) : UInt8 :=
  gf256InvLookup b.toNat

private def gf256InvTblCheck (k : Nat) : Bool :=
  gf256Inv (UInt8.ofNat k) == gf256InvAt (UInt8.ofNat k)

private theorem gf256Inv_chunk (start : Nat) (h : checkRangeFrom gf256InvTblCheck start 8 = true)
    (lo : Nat) (hlo : lo < 8) : gf256InvTblCheck (start + lo) = true :=
  checkRangeFrom_sound gf256InvTblCheck start 8 h lo hlo

private theorem gf256Inv_eq_table (b : UInt8) : gf256Inv b = gf256InvAt b := by
  have hhi : b.toNat / 8 < 32 := Nat.div_lt_of_lt_mul b.toBitVec.isLt
  have hlo : b.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have hchk : gf256InvTblCheck (b.toNat / 8 * 8 + b.toNat % 8) = true := by
    match b.toNat / 8, hhi with
    | 0, _ => exact gf256Inv_chunk 0 (by decide) _ hlo
    | 1, _ => exact gf256Inv_chunk 8 (by decide) _ hlo
    | 2, _ => exact gf256Inv_chunk 16 (by decide) _ hlo
    | 3, _ => exact gf256Inv_chunk 24 (by decide) _ hlo
    | 4, _ => exact gf256Inv_chunk 32 (by decide) _ hlo
    | 5, _ => exact gf256Inv_chunk 40 (by decide) _ hlo
    | 6, _ => exact gf256Inv_chunk 48 (by decide) _ hlo
    | 7, _ => exact gf256Inv_chunk 56 (by decide) _ hlo
    | 8, _ => exact gf256Inv_chunk 64 (by decide) _ hlo
    | 9, _ => exact gf256Inv_chunk 72 (by decide) _ hlo
    | 10, _ => exact gf256Inv_chunk 80 (by decide) _ hlo
    | 11, _ => exact gf256Inv_chunk 88 (by decide) _ hlo
    | 12, _ => exact gf256Inv_chunk 96 (by decide) _ hlo
    | 13, _ => exact gf256Inv_chunk 104 (by decide) _ hlo
    | 14, _ => exact gf256Inv_chunk 112 (by decide) _ hlo
    | 15, _ => exact gf256Inv_chunk 120 (by decide) _ hlo
    | 16, _ => exact gf256Inv_chunk 128 (by decide) _ hlo
    | 17, _ => exact gf256Inv_chunk 136 (by decide) _ hlo
    | 18, _ => exact gf256Inv_chunk 144 (by decide) _ hlo
    | 19, _ => exact gf256Inv_chunk 152 (by decide) _ hlo
    | 20, _ => exact gf256Inv_chunk 160 (by decide) _ hlo
    | 21, _ => exact gf256Inv_chunk 168 (by decide) _ hlo
    | 22, _ => exact gf256Inv_chunk 176 (by decide) _ hlo
    | 23, _ => exact gf256Inv_chunk 184 (by decide) _ hlo
    | 24, _ => exact gf256Inv_chunk 192 (by decide) _ hlo
    | 25, _ => exact gf256Inv_chunk 200 (by decide) _ hlo
    | 26, _ => exact gf256Inv_chunk 208 (by decide) _ hlo
    | 27, _ => exact gf256Inv_chunk 216 (by decide) _ hlo
    | 28, _ => exact gf256Inv_chunk 224 (by decide) _ hlo
    | 29, _ => exact gf256Inv_chunk 232 (by decide) _ hlo
    | 30, _ => exact gf256Inv_chunk 240 (by decide) _ hlo
    | 31, _ => exact gf256Inv_chunk 248 (by decide) _ hlo
    | n + 32, hlt => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 32 n) hlt)
  have heq : b.toNat / 8 * 8 + b.toNat % 8 = b.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod b.toNat 8
  have hbe : UInt8.ofNat (b.toNat / 8 * 8 + b.toNat % 8) = b := by
    rw [heq]; exact UInt8.ofNat_toNat
  unfold gf256InvTblCheck at hchk
  rw [hbe] at hchk
  exact beq_iff_eq.mp hchk

private theorem gf256InvAt_inv (b : UInt8) : gf256InvAt (gf256InvAt b) = b :=
  beq_iff_eq.mp (all_u8_of_grid (fun x => gf256InvAt (gf256InvAt x) == x) (by decide) b)

theorem gf256Inv_inv (b : UInt8) : gf256Inv (gf256Inv b) = b := by
  rw [gf256Inv_eq_table, gf256Inv_eq_table, gf256InvAt_inv]

/-- FIPS 197 AES S-box left-invertibility across all 256 bytes. -/
theorem invSboxByte_sboxByte (b : UInt8) : invSboxByte (sboxByte b) = b := by
  unfold invSboxByte sboxByte
  rw [invSboxAffine_sboxAffine, gf256Inv_inv]

/-- FIPS 197 AES S-box right-invertibility across all 256 bytes. -/
theorem sboxByte_invSboxByte (b : UInt8) : sboxByte (invSboxByte b) = b := by
  unfold sboxByte invSboxByte
  rw [gf256Inv_inv, sboxAffine_invSboxAffine]

/-! ## FIPS 197 `AddRoundKey`, `SubBytes`, `ShiftRows`, `MixColumns`, and Full AES Invertibility -/

private theorem xor5_diag (a b c d e : Bool) :
    ((e ^^ d ^^ c) ^^ (d ^^ b ^^ a) ^^ (d ^^ c ^^ a) ^^ ((e ^^ d) ^^ (b ^^ a))) = a := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem xor5_off1 (a b c d e : Bool) :
    ((((e ^^ d) ^^ (d ^^ c) ^^ (c ^^ b)) ^^ (e ^^ c ^^ b) ^^ (d ^^ c ^^ a) ^^ (d ^^ a))) =
      false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem xor5_off2 (a b c d e : Bool) :
    (((d ^^ c ^^ b) ^^ ((e ^^ d) ^^ (c ^^ b) ^^ (b ^^ a)) ^^ (e ^^ d ^^ b) ^^ (d ^^ a))) =
      false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem xor5_off3 (a b c d e : Bool) :
    (((d ^^ c ^^ b) ^^ (d ^^ b ^^ a) ^^ ((e ^^ d) ^^ (d ^^ c) ^^ (b ^^ a)) ^^ (e ^^ b))) =
      false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem mul9_xor (a b : UInt8) : mul9 (a ^^^ b) = mul9 a ^^^ mul9 b := by
  unfold mul9; simp only [xtime_xor]
  apply UInt8.toBitVec_inj.mp; simp only [UInt8.toBitVec_xor]; ac_rfl

private theorem mul11_xor (a b : UInt8) : mul11 (a ^^^ b) = mul11 a ^^^ mul11 b := by
  unfold mul11; simp only [xtime_xor]
  apply UInt8.toBitVec_inj.mp; simp only [UInt8.toBitVec_xor]; ac_rfl

private theorem mul13_xor (a b : UInt8) : mul13 (a ^^^ b) = mul13 a ^^^ mul13 b := by
  unfold mul13; simp only [xtime_xor]
  apply UInt8.toBitVec_inj.mp; simp only [UInt8.toBitVec_xor]; ac_rfl

private theorem mul14_xor (a b : UInt8) : mul14 (a ^^^ b) = mul14 a ^^^ mul14 b := by
  unfold mul14; simp only [xtime_xor]
  apply UInt8.toBitVec_inj.mp; simp only [UInt8.toBitVec_xor]; ac_rfl

private theorem invMix_diag (x : UInt8) :
    mul14 (mul2 x) ^^^ mul11 x ^^^ mul13 x ^^^ mul9 (mul3 x) = x := by
  unfold mul14 mul13 mul11 mul9 mul3 mul2
  simp only [xtime_xor]
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
  exact xor5_diag _ _ _ _ _

private theorem invMix_off1 (x : UInt8) :
    mul14 (mul3 x) ^^^ mul11 (mul2 x) ^^^ mul13 x ^^^ mul9 x = 0 := by
  unfold mul14 mul13 mul11 mul9 mul3 mul2
  simp only [xtime_xor]
  apply UInt8.toBitVec_inj.mp
  rw [show (0 : UInt8).toBitVec = 0#8 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  exact xor5_off1 _ _ _ _ _

private theorem invMix_off2 (x : UInt8) :
    mul14 x ^^^ mul11 (mul3 x) ^^^ mul13 (mul2 x) ^^^ mul9 x = 0 := by
  unfold mul14 mul13 mul11 mul9 mul3 mul2
  simp only [xtime_xor]
  apply UInt8.toBitVec_inj.mp
  rw [show (0 : UInt8).toBitVec = 0#8 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  exact xor5_off2 _ _ _ _ _

private theorem invMix_off3 (x : UInt8) :
    mul14 x ^^^ mul11 x ^^^ mul13 (mul3 x) ^^^ mul9 (mul2 x) = 0 := by
  unfold mul14 mul13 mul11 mul9 mul3 mul2
  simp only [xtime_xor]
  apply UInt8.toBitVec_inj.mp
  rw [show (0 : UInt8).toBitVec = 0#8 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  exact xor5_off3 _ _ _ _ _

private theorem u8_xor_group4
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : UInt8) :
    (a0 ^^^ a1 ^^^ a2 ^^^ a3) ^^^ (b0 ^^^ b1 ^^^ b2 ^^^ b3) ^^^
      (c0 ^^^ c1 ^^^ c2 ^^^ c3) ^^^ (d0 ^^^ d1 ^^^ d2 ^^^ d3) =
    (a0 ^^^ b0 ^^^ c0 ^^^ d0) ^^^ (a1 ^^^ b1 ^^^ c1 ^^^ d1) ^^^
      (a2 ^^^ b2 ^^^ c2 ^^^ d2) ^^^ (a3 ^^^ b3 ^^^ c3 ^^^ d3) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor]
  ac_rfl

private theorem u8_xor_zero4_0 (a : UInt8) : a ^^^ 0 ^^^ 0 ^^^ 0 = a := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, UInt8.toBitVec_zero, BitVec.xor_zero]

private theorem u8_xor_zero4_1 (a : UInt8) : 0 ^^^ a ^^^ 0 ^^^ 0 = a := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, UInt8.toBitVec_zero, BitVec.zero_xor, BitVec.xor_zero]

private theorem u8_xor_zero4_2 (a : UInt8) : 0 ^^^ 0 ^^^ a ^^^ 0 = a := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, UInt8.toBitVec_zero, BitVec.zero_xor, BitVec.xor_zero]

private theorem u8_xor_zero4_3 (a : UInt8) : 0 ^^^ 0 ^^^ 0 ^^^ a = a := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, UInt8.toBitVec_zero, BitVec.zero_xor]

private theorem u8_xor4_rot1 (a b c d : UInt8) :
    d ^^^ a ^^^ b ^^^ c = a ^^^ b ^^^ c ^^^ d := by
  apply UInt8.toBitVec_inj.mp; simp only [UInt8.toBitVec_xor]; ac_rfl

private theorem u8_xor4_rot2 (a b c d : UInt8) :
    c ^^^ d ^^^ a ^^^ b = a ^^^ b ^^^ c ^^^ d := by
  apply UInt8.toBitVec_inj.mp; simp only [UInt8.toBitVec_xor]; ac_rfl

private theorem u8_xor4_rot3 (a b c d : UInt8) :
    b ^^^ c ^^^ d ^^^ a = a ^^^ b ^^^ c ^^^ d := by
  apply UInt8.toBitVec_inj.mp; simp only [UInt8.toBitVec_xor]; ac_rfl

private theorem invMixCol_mixCol (c0 c1 c2 c3 : UInt8) :
    let (a0, a1, a2, a3) := mixCol c0 c1 c2 c3
    invMixCol a0 a1 a2 a3 = (c0, c1, c2, c3) := by
  unfold mixCol invMixCol; dsimp only
  simp only [mul14_xor, mul13_xor, mul11_xor, mul9_xor]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · dsimp only
    rw [u8_xor_group4, invMix_diag, invMix_off1, invMix_off2, invMix_off3, u8_xor_zero4_0]
  · dsimp only
    rw [u8_xor_group4,
        (u8_xor4_rot1 (mul14 c0) (mul11 c0) (mul13 (mul3 c0)) (mul9 (mul2 c0))).trans
          (invMix_off3 c0),
        (u8_xor4_rot1 (mul14 (mul2 c1)) (mul11 c1) (mul13 c1) (mul9 (mul3 c1))).trans
          (invMix_diag c1),
        (u8_xor4_rot1 (mul14 (mul3 c2)) (mul11 (mul2 c2)) (mul13 c2) (mul9 c2)).trans
          (invMix_off1 c2),
        (u8_xor4_rot1 (mul14 c3) (mul11 (mul3 c3)) (mul13 (mul2 c3)) (mul9 c3)).trans
          (invMix_off2 c3),
        u8_xor_zero4_1]
  · dsimp only
    rw [u8_xor_group4,
        (u8_xor4_rot2 (mul14 c0) (mul11 (mul3 c0)) (mul13 (mul2 c0)) (mul9 c0)).trans
          (invMix_off2 c0),
        (u8_xor4_rot2 (mul14 c1) (mul11 c1) (mul13 (mul3 c1)) (mul9 (mul2 c1))).trans
          (invMix_off3 c1),
        (u8_xor4_rot2 (mul14 (mul2 c2)) (mul11 c2) (mul13 c2) (mul9 (mul3 c2))).trans
          (invMix_diag c2),
        (u8_xor4_rot2 (mul14 (mul3 c3)) (mul11 (mul2 c3)) (mul13 c3) (mul9 c3)).trans
          (invMix_off1 c3),
        u8_xor_zero4_2]
  · dsimp only
    rw [u8_xor_group4,
        (u8_xor4_rot3 (mul14 (mul3 c0)) (mul11 (mul2 c0)) (mul13 c0) (mul9 c0)).trans
          (invMix_off1 c0),
        (u8_xor4_rot3 (mul14 c1) (mul11 (mul3 c1)) (mul13 (mul2 c1)) (mul9 c1)).trans
          (invMix_off2 c1),
        (u8_xor4_rot3 (mul14 c2) (mul11 c2) (mul13 (mul3 c2)) (mul9 (mul2 c2))).trans
          (invMix_off3 c2),
        (u8_xor4_rot3 (mul14 (mul2 c3)) (mul11 c3) (mul13 c3) (mul9 (mul3 c3))).trans
          (invMix_diag c3),
        u8_xor_zero4_3]

theorem addRoundKey_involutive (s k : AesBlock) : addRoundKey (addRoundKey s k) k = s := by
  cases s; cases k
  unfold addRoundKey; dsimp only
  simp only [u8_xor_cancel_right]

theorem invSubBytes_subBytes (s : AesBlock) : invSubBytes (subBytes s) = s := by
  cases s
  unfold invSubBytes subBytes; dsimp only
  simp only [invSboxByte_sboxByte]

theorem invShiftRows_shiftRows (s : AesBlock) : invShiftRows (shiftRows s) = s := by
  cases s; rfl

theorem invMixColumns_mixColumns (s : AesBlock) : invMixColumns (mixColumns s) = s := by
  cases s with | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
  unfold invMixColumns mixColumns; dsimp only
  have hc0 := invMixCol_mixCol b0 b1 b2 b3
  have hc1 := invMixCol_mixCol b4 b5 b6 b7
  have hc2 := invMixCol_mixCol b8 b9 b10 b11
  have hc3 := invMixCol_mixCol b12 b13 b14 b15
  dsimp only at hc0 hc1 hc2 hc3
  rw [hc0, hc1, hc2, hc3]

private def encStep (rk : Array AesBlock) (r : Nat) (s : AesBlock) : AesBlock :=
  addRoundKey (mixColumns (shiftRows (subBytes s))) (getRoundKeyD rk r)

private def decStep (rk : Array AesBlock) (r : Nat) (s : AesBlock) : AesBlock :=
  invSubBytes (invShiftRows (invMixColumns (addRoundKey s (getRoundKeyD rk r))))

private theorem decStep_encStep (rk : Array AesBlock) (r : Nat) (s : AesBlock) :
    decStep rk r (encStep rk r s) = s := by
  unfold decStep encStep
  rw [addRoundKey_involutive, invMixColumns_mixColumns, invShiftRows_shiftRows,
      invSubBytes_subBytes]

private theorem aesDecMidRounds_succ_end (rk : Array AesBlock) :
    ∀ (k r : Nat) (s : AesBlock),
      aesDecMidRounds rk s (r + k) (k + 1) = decStep rk r (aesDecMidRounds rk s (r + k) k)
  | 0, _, _ => rfl
  | k + 1, r, s => by
    unfold aesDecMidRounds
    have hsub : r + (k + 1) - 1 = r + k := Nat.add_sub_cancel (r + k) 1
    rw [hsub]
    exact aesDecMidRounds_succ_end rk k r (decStep rk (r + (k + 1)) s)

private theorem aesDecMidRounds_aesEncMidRounds (rk : Array AesBlock) :
    ∀ (k r : Nat) (s : AesBlock),
      aesDecMidRounds rk (aesEncMidRounds rk s r (k + 1)) (r + k) (k + 1) = s
  | 0, r, s => decStep_encStep rk r s
  | k + 1, r, s => by
    unfold aesEncMidRounds; dsimp only
    rw [aesDecMidRounds_succ_end rk (k + 1) r _]
    have hr : r + (k + 1) = (r + 1) + k := by
      rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
    have hih := aesDecMidRounds_aesEncMidRounds rk k (r + 1) (encStep rk r s)
    unfold encStep at hih
    rw [hr, hih]
    exact decStep_encStep rk r s

/-- Full FIPS 197 AES-128 & AES-256 block cipher invertibility for any round-key schedule. -/
theorem aesDecryptBlock_aesEncryptBlock (rk : Array AesBlock) (pt : AesBlock) :
    aesDecryptBlock rk (aesEncryptBlock rk pt) = pt := by
  unfold aesDecryptBlock aesEncryptBlock; dsimp only
  rw [addRoundKey_involutive, invShiftRows_shiftRows, invSubBytes_subBytes]
  cases hmid : rk.size - 1 - 1 with
  | zero =>
    unfold aesDecMidRounds aesEncMidRounds
    exact addRoundKey_involutive pt (getRoundKeyD rk 0)
  | succ k =>
    have hmidEq := aesDecMidRounds_aesEncMidRounds rk k 1 (addRoundKey pt (getRoundKeyD rk 0))
    rw [Nat.add_comm 1 k] at hmidEq
    rw [hmidEq]
    exact addRoundKey_involutive pt (getRoundKeyD rk 0)

theorem aes128Decrypt_aes128Encrypt (key : ByteArray) (pt : AesBlock) :
    aesDecryptBlock (aes128ExpandKey key) (aesEncryptBlock (aes128ExpandKey key) pt) = pt :=
  aesDecryptBlock_aesEncryptBlock (aes128ExpandKey key) pt

theorem aes256Decrypt_aes256Encrypt (key : ByteArray) (pt : AesBlock) :
    aesDecryptBlock (aes256ExpandKey key) (aesEncryptBlock (aes256ExpandKey key) pt) = pt :=
  aesDecryptBlock_aesEncryptBlock (aes256ExpandKey key) pt

/-! ## NIST SP 800-38D `GF(2^128)`, `GCTR`, and AES-GCM AEAD Soundness -/

theorem gf128Add_involutive (a b : GhashBlock) : gf128Add (gf128Add a b) b = a := by
  cases a; cases b
  unfold gf128Add; dsimp only
  rw [u64_xor_cancel_right, u64_xor_cancel_right]

private theorem ghashBit_zero (i : Nat) : ghashBit GhashBlock.zero i = 0 := by
  unfold ghashBit GhashBlock.zero; dsimp only
  split <;> rw [u64_zero_shiftRight, u64_zero_and]

private theorem gf128MulLoop_zero_left :
    ∀ (fuel i : Nat) (v : GhashBlock),
      gf128MulLoop GhashBlock.zero GhashBlock.zero v i fuel = GhashBlock.zero
  | 0, _, _ => rfl
  | fuel + 1, i, v => by
    unfold gf128MulLoop; dsimp only
    rw [ghashBit_zero i]
    unfold GhashBlock.zero; dsimp only
    have hsub : (0 : UInt64) - 0 = 0 := rfl
    have hhi : (0 : UInt64) ^^^ (v.hi &&& 0) = 0 := by rw [u64_and_zero]; rfl
    have hlo : (0 : UInt64) ^^^ (v.lo &&& 0) = 0 := by rw [u64_and_zero]; rfl
    rw [hsub, hhi, hlo]
    exact gf128MulLoop_zero_left fuel (i + 1) _

theorem gf128Mul_zero_left (y : GhashBlock) : gf128Mul GhashBlock.zero y = GhashBlock.zero :=
  gf128MulLoop_zero_left 128 0 y

private theorem gf128MulLoop_zero_right (x : GhashBlock) :
    ∀ (fuel i : Nat),
      gf128MulLoop x GhashBlock.zero GhashBlock.zero i fuel = GhashBlock.zero
  | 0, _ => rfl
  | fuel + 1, i => by
    unfold gf128MulLoop; dsimp only
    unfold GhashBlock.zero; dsimp only
    have hm1 : (0 : UInt64) &&& (0 - ghashBit x i) = 0 := u64_zero_and _
    have hx0 : (0 : UInt64) ^^^ 0 = 0 := rfl
    have hv0 : (0 : UInt64) >>> 1 ||| (0 : UInt64) <<< 63 = 0 := rfl
    have hrm : (0 : UInt64) - ((0 : UInt64) &&& 1) = 0 := rfl
    have hvh : (0 : UInt64) >>> 1 ^^^ (ghashPolyR &&& 0) = 0 := by rw [u64_and_zero]; rfl
    rw [hm1, hx0, hv0, hrm, hvh]
    exact gf128MulLoop_zero_right x fuel (i + 1)

theorem gf128Mul_zero_right (x : GhashBlock) : gf128Mul x GhashBlock.zero = GhashBlock.zero :=
  gf128MulLoop_zero_right x 128 0

theorem gctr_size (rk : Array AesBlock) (icb : AesBlock) (msg : ByteArray) :
    (gctr rk icb msg).size = msg.size := by
  unfold gctr
  simp only [ByteArray.size, Array.size_ofFn]

/-- `GCTR` is an exact involution: applying `gctr` twice with the same key and counter block
recovers the original plaintext of any byte length. -/
theorem gctr_involutive (rk : Array AesBlock) (icb : AesBlock) (msg : ByteArray) :
    gctr rk icb (gctr rk icb msg) = msg := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [gctr, Array.size_ofFn, ByteArray.size]
  · intro i _ _
    unfold gctr
    simp only [Array.getElem_ofFn, ByteArray.size, Array.size_ofFn]
    exact u8_xor_cancel_right _ _

private theorem ctBytesEqLoop_eq_zero_iff (a b : ByteArray) :
    ∀ (rem idx : Nat) (diff : UInt8),
      ctBytesEqLoop a b rem idx diff = 0 ↔
        diff = 0 ∧ ∀ j, idx ≤ j → j < idx + rem → getByteD a j = getByteD b j
  | 0, idx, diff => by
    unfold ctBytesEqLoop
    constructor
    · intro hd
      exact ⟨hd, fun j hle hlt => False.elim (Nat.not_lt_of_ge hle (Nat.add_zero idx ▸ hlt))⟩
    · intro ⟨hd, _⟩; exact hd
  | rem + 1, idx, diff => by
    unfold ctBytesEqLoop
    rw [ctBytesEqLoop_eq_zero_iff a b rem (idx + 1) _]
    rw [u8_or_eq_zero_iff, u8_xor_eq_zero_iff]
    constructor
    · intro ⟨⟨hd, hcur⟩, hrest⟩
      refine ⟨hd, fun j hle hlt => ?_⟩
      by_cases heq : j = idx
      · subst heq; exact hcur
      · have hle' : idx + 1 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm heq))
        have hlt' : j < idx + 1 + rem := Nat.add_right_comm idx 1 rem ▸ hlt
        exact hrest j hle' hlt'
    · intro ⟨hd, hall⟩
      refine ⟨⟨hd, hall idx (Nat.le_refl idx) (Nat.lt_add_of_pos_right (Nat.succ_pos rem))⟩,
        fun j hle hlt => hall j (Nat.le_trans (Nat.le_succ idx) hle)
          (Nat.add_right_comm idx 1 rem ▸ hlt)⟩

/-- Constant-time `ctBytesEq` returns `true` if and only if the two `ByteArray`s are equal. -/
theorem ctBytesEq_eq_true_iff (a b : ByteArray) : ctBytesEq a b = true ↔ a = b := by
  unfold ctBytesEq
  by_cases hsz : a.size = b.size
  · have hne : (a.size != b.size) = false := by
      unfold bne; rw [beq_iff_eq.mpr hsz]; rfl
    rw [hne, ite_eq_right_aes Bool.false_ne_true, beq_iff_eq, ctBytesEqLoop_eq_zero_iff]
    constructor
    · intro ⟨_, hall⟩
      apply ByteArray.ext
      apply Array.ext
      · exact hsz
      · intro i h1 h2
        have h1' : i < a.size := h1
        have h2' : i < b.size := h2
        have hget := hall i (Nat.zero_le i) (by rw [Nat.zero_add]; exact h1')
        unfold getByteD at hget
        rw [dite_eq_left_aes h1', dite_eq_left_aes h2'] at hget
        exact hget
    · intro heq; subst heq
      exact ⟨rfl, fun _ _ _ => rfl⟩
  · have hne : (a.size != b.size) = true := by
      cases hbeq : (a.size == b.size)
      · unfold bne; rw [hbeq]; rfl
      · exact absurd (beq_iff_eq.mp hbeq) hsz
    rw [hne, ite_eq_left_aes rfl]
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · intro heq; subst heq; exact absurd rfl hsz

private theorem aesBlockToBytes_size (s : AesBlock) : (aesBlockToBytes s).size = 16 := by
  unfold aesBlockToBytes pushAesBlock
  simp only [ByteArray.size, Array.size_push]
  rfl

/-- AES-GCM encryption preserves plaintext length and always outputs a 16-byte tag. -/
theorem aesGcmEncrypt_sizes (key nonce aad pt : ByteArray) :
    (aesGcmEncrypt key nonce aad pt).1.size = pt.size ∧
    (aesGcmEncrypt key nonce aad pt).2.size = 16 := by
  unfold aesGcmEncrypt; dsimp only
  exact ⟨gctr_size _ _ pt, aesBlockToBytes_size _⟩

/-- AES-GCM AEAD round-trip soundness: decrypting `(ct, tag)` produced by `aesGcmEncrypt`
under the same `(key, nonce, aad)` always succeeds and recovers `pt`. -/
theorem aesGcmDecrypt_aesGcmEncrypt (key nonce aad pt : ByteArray) :
    let (ct, tag) := aesGcmEncrypt key nonce aad pt
    aesGcmDecrypt key nonce aad ct tag = some pt := by
  unfold aesGcmEncrypt aesGcmDecrypt; dsimp only
  rw [(ctBytesEq_eq_true_iff _ _).mpr rfl, ite_eq_left_aes rfl, gctr_involutive]

/-- AES-GCM authentication soundness: any tag distinct from the expected 16-byte tag is
rejected (`none`). -/
theorem aesGcmDecrypt_rejects_bad_tag (key nonce aad pt badTag : ByteArray)
    (hne : badTag ≠ (aesGcmEncrypt key nonce aad pt).2) :
    aesGcmDecrypt key nonce aad (aesGcmEncrypt key nonce aad pt).1 badTag = none := by
  unfold aesGcmEncrypt at hne ⊢
  unfold aesGcmDecrypt
  dsimp only at hne ⊢
  have hfalse : ctBytesEq
      (aesBlockToBytes
        (addRoundKey
          (ghashBlockToAes
            (ghash (aesBlockToGhash (aesEncryptBlock (aesExpandKey key) AesBlock.zero)) aad
              (gctr (aesExpandKey key)
                (inc32 (aesGcmJ0
                  (aesBlockToGhash (aesEncryptBlock (aesExpandKey key) AesBlock.zero)) nonce))
                pt)))
          (aesEncryptBlock (aesExpandKey key)
            (aesGcmJ0
              (aesBlockToGhash (aesEncryptBlock (aesExpandKey key) AesBlock.zero)) nonce))))
      badTag = false := by
    cases h : ctBytesEq _ badTag
    · rfl
    · exact absurd ((ctBytesEq_eq_true_iff _ _).mp h).symm hne
  rw [hfalse, ite_eq_right_aes Bool.false_ne_true]

end IxMP.Cipher.AesGcm
