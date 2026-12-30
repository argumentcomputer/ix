import IxCCAiurZkml.Blake2bCore

/-! # In-Circuit `B2M16` & `TensorBlobV1` (`0xE9 14`) Commitment Opening (`IxCCAiurZkml.Blake2b512`)

Proves end-to-end Formal Aiur AIR soundness for `Ix.Address.B2M16` commitment openings
(single-chunk `N = 1, L ≤ 16 KiB` and arbitrary-depth Merkle paths using exact RFC 7693
`IxB2mLeaf` / `IxB2mNode` `salt[0..16]` and `personal[0..16]` tags) and `Ix.TensorBlobV1`
(`0xE9 14`, `IxVersion = [0x00, 0x06]`) header + commitment openings, wired directly to
`Aiur.Library.Blake2b512`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Blake2b512

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open Ix.Crypto.Blake2b512
open Ix.Address.B2M16
open IxCCAiurZkml.Blake2bCore

/-! ## Section 1: Pure `Ix.Address.B2M16` & `TensorBlobV1` Refinement Lemmas -/

private theorem byte_bit_decomp (n : Nat) (hn : n < 256) :
    n = n % 2 + 2 * (n / 2 % 2) + 4 * (n / 4 % 2) + 8 * (n / 8 % 2) +
        16 * (n / 16 % 2) + 32 * (n / 32 % 2) + 64 * (n / 64 % 2) + 128 * (n / 128 % 2) := by
  have d0 : n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
  have d1 : n / 2 = n / 2 % 2 + 2 * (n / 4) := by
    rw [show (4 : Nat) = 2 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 2).symm
  have d2 : n / 4 = n / 4 % 2 + 2 * (n / 8) := by
    rw [show (8 : Nat) = 4 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 2).symm
  have d3 : n / 8 = n / 8 % 2 + 2 * (n / 16) := by
    rw [show (16 : Nat) = 8 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 2).symm
  have d4 : n / 16 = n / 16 % 2 + 2 * (n / 32) := by
    rw [show (32 : Nat) = 16 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 2).symm
  have d5 : n / 32 = n / 32 % 2 + 2 * (n / 64) := by
    rw [show (64 : Nat) = 32 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 2).symm
  have d6 : n / 64 = n / 64 % 2 + 2 * (n / 128) := by
    rw [show (128 : Nat) = 64 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 2).symm
  have d7 : n / 128 = n / 128 % 2 := (Nat.mod_eq_of_lt (by omega)).symm
  linarith

private theorem u64_toNat_decomp (w : UInt64) :
    w.toNat =
      w.toUInt8.toNat + 256 * (w >>> 8).toUInt8.toNat + 65536 * (w >>> 16).toUInt8.toNat +
      16777216 * (w >>> 24).toUInt8.toNat + 4294967296 * (w >>> 32).toUInt8.toNat +
      1099511627776 * (w >>> 40).toUInt8.toNat + 281474976710656 * (w >>> 48).toUInt8.toNat +
      72057594037927936 * (w >>> 56).toUInt8.toNat := by
  have h0 := u64Byte_toNat w 0 (by omega); have h1 := u64Byte_toNat w 1 (by omega)
  have h2 := u64Byte_toNat w 2 (by omega); have h3 := u64Byte_toNat w 3 (by omega)
  have h4 := u64Byte_toNat w 4 (by omega); have h5 := u64Byte_toNat w 5 (by omega)
  have h6 := u64Byte_toNat w 6 (by omega); have h7 := u64Byte_toNat w 7 (by omega)
  simp only [show (8 * 0 : Nat).toUInt64 = 0 from rfl, show (8 * 1 : Nat).toUInt64 = 8 from rfl,
    show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl,
    show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
    show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
    UInt64.shiftRight_zero, show 2 ^ (8 * 0) = 1 from rfl, Nat.div_one,
    show 2 ^ 8 = 256 from rfl, show 2 ^ 16 = 65536 from rfl,
    show 2 ^ 24 = 16777216 from rfl, show 2 ^ 32 = 4294967296 from rfl,
    show 2 ^ 40 = 1099511627776 from rfl, show 2 ^ 48 = 281474976710656 from rfl,
    show 2 ^ 56 = 72057594037927936 from rfl] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  set n := w.toNat
  have hlt : n < 2 ^ 64 := w.toNat_lt
  have d0 : n = n % 256 + 256 * (n / 256) := (Nat.mod_add_div n 256).symm
  have d1 : n / 256 = n / 256 % 256 + 256 * (n / 65536) := by
    rw [show (65536 : Nat) = 256 * 256 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 256).symm
  have d2 : n / 65536 = n / 65536 % 256 + 256 * (n / 16777216) := by
    rw [show (16777216 : Nat) = 65536 * 256 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 256).symm
  have d3 : n / 16777216 = n / 16777216 % 256 + 256 * (n / 4294967296) := by
    rw [show (4294967296 : Nat) = 16777216 * 256 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 256).symm
  have d4 : n / 4294967296 = n / 4294967296 % 256 + 256 * (n / 1099511627776) := by
    rw [show (1099511627776 : Nat) = 4294967296 * 256 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 256).symm
  have d5 : n / 1099511627776 = n / 1099511627776 % 256 + 256 * (n / 281474976710656) := by
    rw [show (281474976710656 : Nat) = 1099511627776 * 256 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 256).symm
  have d6 : n / 281474976710656 = n / 281474976710656 % 256 + 256 * (n / 72057594037927936) := by
    rw [show (72057594037927936 : Nat) = 281474976710656 * 256 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ 256).symm
  have d7 : n / 72057594037927936 = n / 72057594037927936 % 256 := (Nat.mod_eq_of_lt (by omega)).symm
  linarith

private theorem word64_eq_packU64 (bytes : ByteArray) (off : Nat) :
    word64 bytes off =
      packU64 (byteOrZero bytes off).toNat (byteOrZero bytes (off + 1)).toNat
        (byteOrZero bytes (off + 2)).toNat (byteOrZero bytes (off + 3)).toNat
        (byteOrZero bytes (off + 4)).toNat (byteOrZero bytes (off + 5)).toNat
        (byteOrZero bytes (off + 6)).toNat (byteOrZero bytes (off + 7)).toNat := by
  have hb0 := (byteOrZero bytes off).toNat_lt
  have hb1 := (byteOrZero bytes (off + 1)).toNat_lt
  have hb2 := (byteOrZero bytes (off + 2)).toNat_lt
  have hb3 := (byteOrZero bytes (off + 3)).toNat_lt
  have hb4 := (byteOrZero bytes (off + 4)).toNat_lt
  have hb5 := (byteOrZero bytes (off + 5)).toNat_lt
  have hb6 := (byteOrZero bytes (off + 6)).toNat_lt
  have hb7 := (byteOrZero bytes (off + 7)).toNat_lt
  apply UInt64.toNat_inj.mp
  rw [packU64_toNat hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have hq : i / 8 < 8 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt _ (by omega)
    simp only [word64, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      Nat.testBit_or, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
      show (8 : UInt64).toNat % 64 = 8 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl,
      show (24 : UInt64).toNat % 64 = 24 from rfl, show (32 : UInt64).toNat % 64 = 32 from rfl,
      show (40 : UInt64).toNat % 64 = 40 from rfl, show (48 : UInt64).toNat % 64 = 48 from rfl,
      show (56 : UInt64).toNat % 64 = 56 from rfl]
    have hbit : ∀ (sh : Nat) (x : Nat), x < 256 →
        (x <<< (8 * sh)).testBit i = (decide (sh = i / 8) && x.testBit (i % 8)) := by
      intro sh x hx
      rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.testBit_two_pow_mul]
      by_cases hle : 8 * sh ≤ i
      · simp only [hle, decide_true, Bool.true_and]
        by_cases hlt8 : i - 8 * sh < 8
        · have hsheq : sh = i / 8 := by omega
          have hremeq : i - 8 * sh = i % 8 := by omega
          rw [hremeq, hsheq]; simp
        · have hshne : sh ≠ i / 8 := by intro heq; subst heq; omega
          have hx8 : x < 2 ^ 8 := hx
          have hlt2 : x < 2 ^ (i - 8 * sh) :=
            lt_of_lt_of_le hx8 (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ i - 8 * sh))
          simp [hshne, Nat.testBit_lt_two_pow hlt2]
      · have hshne : sh ≠ i / 8 := by omega
        simp [hle, hshne]
    have t0 := hbit 0 _ hb0
    have t0' : (byteOrZero bytes off).toNat.testBit i =
        (decide (0 = i / 8) && (byteOrZero bytes off).toNat.testBit (i % 8)) := by
      simpa [Nat.mul_zero, Nat.shiftLeft_zero] using t0
    have t1 := hbit 1 _ hb1; have t2 := hbit 2 _ hb2; have t3 := hbit 3 _ hb3
    have t4 := hbit 4 _ hb4; have t5 := hbit 5 _ hb5; have t6 := hbit 6 _ hb6; have t7 := hbit 7 _ hb7
    simp only [show (8 * 1 : Nat) = 8 from rfl, show (8 * 2 : Nat) = 16 from rfl,
      show (8 * 3 : Nat) = 24 from rfl, show (8 * 4 : Nat) = 32 from rfl,
      show (8 * 5 : Nat) = 40 from rfl, show (8 * 6 : Nat) = 48 from rfl,
      show (8 * 7 : Nat) = 56 from rfl] at t1 t2 t3 t4 t5 t6 t7
    rw [t0', t1, t2, t3, t4, t5, t6, t7]
    set S := (byteOrZero bytes off).toNat + 256 * (byteOrZero bytes (off + 1)).toNat +
      65536 * (byteOrZero bytes (off + 2)).toNat + 16777216 * (byteOrZero bytes (off + 3)).toNat +
      4294967296 * (byteOrZero bytes (off + 4)).toNat + 1099511627776 * (byteOrZero bytes (off + 5)).toNat +
      281474976710656 * (byteOrZero bytes (off + 6)).toNat + 72057594037927936 * (byteOrZero bytes (off + 7)).toNat
    have hrhs : ∀ q (b : Nat), q = i / 8 → (S / 2 ^ (8 * q)) % 256 = b →
        S.testBit i = b.testBit (i % 8) := by
      intro q b hqEq hdiv
      rw [← hdiv, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
        show decide (i % 8 < 8) = true by simp [hr], Bool.true_and, Nat.testBit_div_two_pow,
        show i % 8 + 8 * q = i by omega]
    interval_cases hq' : i / 8
    · rw [hrhs 0 (byteOrZero bytes off).toNat rfl (by dsimp only [S]; omega)]; simp
    · rw [hrhs 1 (byteOrZero bytes (off + 1)).toNat rfl (by dsimp only [S]; omega)]; simp
    · rw [hrhs 2 (byteOrZero bytes (off + 2)).toNat rfl (by dsimp only [S]; omega)]; simp
    · rw [hrhs 3 (byteOrZero bytes (off + 3)).toNat rfl (by dsimp only [S]; omega)]; simp
    · rw [hrhs 4 (byteOrZero bytes (off + 4)).toNat rfl (by dsimp only [S]; omega)]; simp
    · rw [hrhs 5 (byteOrZero bytes (off + 5)).toNat rfl (by dsimp only [S]; omega)]; simp
    · rw [hrhs 6 (byteOrZero bytes (off + 6)).toNat rfl (by dsimp only [S]; omega)]; simp
    · rw [hrhs 7 (byteOrZero bytes (off + 7)).toNat rfl (by dsimp only [S]; omega)]; simp
  · have hSlt : (byteOrZero bytes off).toNat + 256 * (byteOrZero bytes (off + 1)).toNat +
        65536 * (byteOrZero bytes (off + 2)).toNat + 16777216 * (byteOrZero bytes (off + 3)).toNat +
        4294967296 * (byteOrZero bytes (off + 4)).toNat + 1099511627776 * (byteOrZero bytes (off + 5)).toNat +
        281474976710656 * (byteOrZero bytes (off + 6)).toNat + 72057594037927936 * (byteOrZero bytes (off + 7)).toNat <
        2 ^ 64 := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hSlt (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Exact `B2M16` `IxB2mLeaf` initial chaining state matches our circuit's XOR constants. -/
theorem b2m_leaf_init_eq (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    initState512 (leafSalt idx len isRoot) DomainTag.ixB2mLeaf.personal =
      let p5 : UInt64 := packU64
        len.toUInt8.toNat (len >>> 8).toUInt8.toNat
        (len >>> 16).toUInt8.toNat (len >>> 24).toUInt8.toNat
        (if isRoot then 1 else 0) 0 0 0
      ⟨packU64 72 201 189 242 103 230 9 106,
       iv.w1, iv.w2, iv.w3,
       iv.w4 ^^^ idx, iv.w5 ^^^ p5,
       packU64 2 197 110 153 153 180 172 115,
       packU64 28 64 24 60 111 252 224 91⟩ := by
  have hleaf_eq : leafSalt idx len isRoot =
      ⟨#[idx.toUInt8, (idx >>> 8).toUInt8, (idx >>> 16).toUInt8, (idx >>> 24).toUInt8,
         (idx >>> 32).toUInt8, (idx >>> 40).toUInt8, (idx >>> 48).toUInt8, (idx >>> 56).toUInt8,
         len.toUInt8, (len >>> 8).toUInt8, (len >>> 16).toUInt8, (len >>> 24).toUInt8,
         (if isRoot then (1 : UInt32) else 0).toUInt8,
         ((if isRoot then (1 : UInt32) else 0) >>> 8).toUInt8,
         ((if isRoot then (1 : UInt32) else 0) >>> 16).toUInt8,
         ((if isRoot then (1 : UInt32) else 0) >>> 24).toUInt8]⟩ := by
    have he : ByteArray.emptyWithCapacity 16 = ⟨#[]⟩ := by decide
    simp only [leafSalt, pushWord64, pushWord32, he, ByteArray.push]
    rfl
  have hSaltIdx : word64 (leafSalt idx len isRoot) 0 = idx := by
    rw [hleaf_eq, word64_eq_packU64]
    apply UInt64.toNat_inj.mp
    rw [packU64_toNat (byteOrZero _ 0).toNat_lt (byteOrZero _ 1).toNat_lt
      (byteOrZero _ 2).toNat_lt (byteOrZero _ 3).toNat_lt
      (byteOrZero _ 4).toNat_lt (byteOrZero _ 5).toNat_lt
      (byteOrZero _ 6).toNat_lt (byteOrZero _ 7).toNat_lt]
    exact (u64_toNat_decomp idx).symm
  have hSaltP5 : word64 (leafSalt idx len isRoot) 8 =
      packU64 len.toUInt8.toNat (len >>> 8).toUInt8.toNat
        (len >>> 16).toUInt8.toNat (len >>> 24).toUInt8.toNat
        (if isRoot then 1 else 0) 0 0 0 := by
    rw [hleaf_eq, word64_eq_packU64]
    cases isRoot <;> rfl
  have hw0 : iv.w0 ^^^ ((0x01010000 : UInt64) ||| ((0 : UInt8).toUInt64 <<< 8) ||| (64 : UInt8).toUInt64) =
      packU64 72 201 189 242 103 230 9 106 := by decide
  have hw6 : iv.w6 ^^^ word64 DomainTag.ixB2mLeaf.personal 0 =
      packU64 2 197 110 153 153 180 172 115 := by decide
  have hw7 : iv.w7 ^^^ word64 DomainTag.ixB2mLeaf.personal 8 =
      packU64 28 64 24 60 111 252 224 91 := by decide
  simp only [initState512, initState, hSaltIdx, hSaltP5, hw0, hw6, hw7]

/-- Exact `B2M16` `IxB2mNode` initial chaining state matches our circuit's constants. -/
theorem b2m_node_init_eq (isRoot : Bool) :
    initState512 (nodeSalt isRoot) DomainTag.ixB2mNode.personal =
      ⟨packU64 72 201 189 242 103 230 9 106,
       iv.w1, iv.w2, iv.w3,
       if isRoot then packU64 208 130 230 173 127 82 14 81 else iv.w4,
       iv.w5,
       packU64 2 197 110 153 153 180 172 113,
       packU64 22 69 27 60 111 252 224 91⟩ := by
  cases isRoot <;> decide

/-- For any single-chunk buffer (`L ≤ 16,384` bytes), `Ix.Address.B2M16.root` equals
`Ix.Address.B2M16.hashLeaf bytes 0 true`. -/
theorem b2m16_root_single_chunk (bytes : ByteArray) (hlen : bytes.size ≤ chunkSize) :
    Ix.Address.B2M16.root bytes = Ix.Address.B2M16.hashLeaf bytes 0 true := by
  unfold chunkSize at hlen
  have hcc : chunkCount bytes.size = 1 := by
    unfold chunkCount chunkSize
    by_cases hz : bytes.size = 0
    · simp [hz]
    · simp [hz]; omega
  have hcl : chunkLen bytes.size 0 = bytes.size := by
    unfold chunkLen chunkSize
    by_cases hz : bytes.size = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      by_cases hfull : 16384 ≤ bytes.size
      · simp [hfull]; omega
      · have hpos : 0 < bytes.size := by omega
        simp [hfull, hpos]
  have hext : bytes.extract 0 bytes.size = bytes := by
    cases bytes with
    | mk data =>
      simp [ByteArray.extract, ByteArray.copySlice, ByteArray.size]
  unfold Ix.Address.B2M16.root Cryptix.B2M16.hashAndOutboard
  rw [hcc]
  simp only [hashSubtree, Nat.le_refl, ↓reduceIte, Nat.zero_mul, Nat.zero_add, hcl, hext]
  rfl

/-- Single-block (`L ≤ 128` bytes) simplification of `Ix.Address.B2M16.hashLeaf`. -/
theorem hashLeaf_single_block (chunk : ByteArray) (idx : UInt64) (isRoot : Bool)
    (hle : chunk.size ≤ 128) :
    Ix.Address.B2M16.hashLeaf chunk idx isRoot =
      Ix.Crypto.Blake2b512.compress
        (initState512 (leafSalt idx chunk.size.toUInt32 isRoot) DomainTag.ixB2mLeaf.personal)
        (bytesBlock chunk 0) chunk.size.toUInt64 0 true := by
  unfold Ix.Address.B2M16.hashLeaf hashWithSaltPersonal hashWithInit hashBlocksFrom
  by_cases hz : chunk.size = 0
  · simp only [hz, ↓reduceIte, Nat.toUInt64]
    have hzero : bytesBlock chunk 0 = Block.zero := by
      have hboz : ∀ i, byteOrZero chunk i = 0 := fun i => by
        simp [byteOrZero, hz]
      have hw0 : ∀ i, word64 chunk i = 0 := fun i => by
        simp [word64, hboz]
      simp [bytesBlock, Block.zero, hw0]
    rw [hzero]; rfl
  · have hnf : (chunk.size - 1) / 128 = 0 := by omega
    simp only [hz, ↓reduceIte, hnf, Nat.mul_zero, Nat.sub_zero, chainBlocks, addCounter,
      UInt64.zero_add]
    have hlt : ¬ (chunk.size.toUInt64 < 0) := by
      intro h
      have := UInt64.lt_iff_toNat_lt.mp h
      simp at this
    simp [hlt]

/-- Exact counter progression for `chainBlocks` when `startIdx * 128 + n * 128 < 2^64`. -/
theorem chainBlocks_step (h : Digest64) (blockAt : Nat → Block) (tLo : UInt64)
    (startIdx n : Nat) (hsmall : tLo.toNat + 128 < 2 ^ 64) :
    chainBlocks h blockAt tLo 0 startIdx (n + 1) =
      chainBlocks (Ix.Crypto.Blake2b512.compress h (blockAt startIdx) (tLo + 128) 0 false)
        blockAt (tLo + 128) 0 (startIdx + 1) n := by
  conv_lhs => unfold chainBlocks addCounter
  have hno : ¬ (tLo + 128 < tLo) := by
    intro hlt
    have := UInt64.lt_iff_toNat_lt.mp hlt
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa using hsmall)] at this
    omega
  simp only [hno, ↓reduceIte]

/-! ## Section 2: `B2M16` Function Lookup Lemmas -/

private theorem find_u64_to_fields :
    Emitted.program.sourceFunction? "B2M16::u64_to_fields" =
      some { types := [],
             params := Emitted.B2M16.u64_to_fields.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.u64_to_fields.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.u64_to_fields) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_digest_from_fields :
    Emitted.program.sourceFunction? "B2M16::digest_from_fields" =
      some { types := [],
             params := Emitted.B2M16.digest_from_fields.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.digest_from_fields.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.digest_from_fields) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_digest_to_fields :
    Emitted.program.sourceFunction? "B2M16::digest_to_fields" =
      some { types := [],
             params := Emitted.B2M16.digest_to_fields.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.digest_to_fields.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.digest_to_fields) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_block_from_fields :
    Emitted.program.sourceFunction? "B2M16::block_from_fields" =
      some { types := [],
             params := Emitted.B2M16.block_from_fields.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.block_from_fields.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.block_from_fields) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u64_eq_constrain :
    Emitted.program.sourceFunction? "B2M16::u64_eq_constrain" =
      some { types := [],
             params := Emitted.B2M16.u64_eq_constrain.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.u64_eq_constrain.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.u64_eq_constrain) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_digest_eq_constrain :
    Emitted.program.sourceFunction? "B2M16::digest_eq_constrain" =
      some { types := [],
             params := Emitted.B2M16.digest_eq_constrain.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.digest_eq_constrain.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.digest_eq_constrain) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_b2m_leaf_init :
    Emitted.program.sourceFunction? "B2M16::b2m_leaf_init" =
      some { types := [],
             params := Emitted.B2M16.b2m_leaf_init.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.b2m_leaf_init.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.b2m_leaf_init) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_b2m_node_init :
    Emitted.program.sourceFunction? "B2M16::b2m_node_init" =
      some { types := [],
             params := Emitted.B2M16.b2m_node_init.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.b2m_node_init.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.b2m_node_init) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_leaf_init :
    Emitted.program.sourceFunction? "B2M16::leaf_init" =
      some { types := [],
             params := Emitted.B2M16.leaf_init.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.leaf_init.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.leaf_init) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_word_zero_pad :
    Emitted.program.sourceFunction? "B2M16::check_word_zero_pad" =
      some { types := [],
             params := Emitted.B2M16.check_word_zero_pad.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.check_word_zero_pad.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.check_word_zero_pad) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_block_zero_pad :
    Emitted.program.sourceFunction? "B2M16::check_block_zero_pad" =
      some { types := [],
             params := Emitted.B2M16.check_block_zero_pad.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.check_block_zero_pad.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.check_block_zero_pad) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_leaf_step_active_len :
    Emitted.program.sourceFunction? "B2M16::leaf_step_active_len" =
      some { types := [],
             params := Emitted.B2M16.leaf_step_active_len.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.leaf_step_active_len.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.leaf_step_active_len) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_leaf_block_step :
    Emitted.program.sourceFunction? "B2M16::leaf_block_step" =
      some { types := [],
             params := Emitted.B2M16.leaf_block_step.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.leaf_block_step.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.leaf_block_step) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_leaf_single_block :
    Emitted.program.sourceFunction? "B2M16::verify_leaf_single_block" =
      some { types := [],
             params := Emitted.B2M16.verify_leaf_single_block.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.verify_leaf_single_block.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.verify_leaf_single_block) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_hash_node :
    Emitted.program.sourceFunction? "B2M16::hash_node" =
      some { types := [],
             params := Emitted.B2M16.hash_node.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.hash_node.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.hash_node) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_merkle_step :
    Emitted.program.sourceFunction? "B2M16::verify_merkle_step" =
      some { types := [],
             params := Emitted.B2M16.verify_merkle_step.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.verify_merkle_step.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.verify_merkle_step) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_tensor_blob_v1_header :
    Emitted.program.sourceFunction? "B2M16::check_tensor_blob_v1_header" =
      some { types := [],
             params := Emitted.B2M16.check_tensor_blob_v1_header.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.check_tensor_blob_v1_header.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.check_tensor_blob_v1_header) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_tensor_blob_v1_single_block :
    Emitted.program.sourceFunction? "B2M16::verify_tensor_blob_v1_single_block" =
      some { types := [],
             params := Emitted.B2M16.verify_tensor_blob_v1_single_block.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.B2M16.verify_tensor_blob_v1_single_block.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.B2M16.verify_tensor_blob_v1_single_block) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

/-! ## Section 3: `EvalFn` Soundness of `B2M16` Helpers & Entrypoints -/

theorem u64_to_fields_eval_sound {w : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::u64_to_fields" [u64Val w] h r h') :
    r = u64Val w ∧ h' = h := by
  have body := EvalFn.function_inv find_u64_to_fields (by decide +kernel) ev
  dsimp only [Emitted.B2M16.u64_to_fields] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have hto : ∀ i (v : UInt8), (u64Bytes w)[i]? = some v →
      EvalTo h [("w", u64Val w)]
        (.call "UInt8::to_field" (some []) [.index (.var "w") i]) (u8Val v) := by
    intro i v hi
    simpa [u8Val] using evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "w") rfl)
        (by simp [List.getElem?_map, hi, u8Val])) evalArgsTo_nil)
      (fun _ _ e => u8_to_field_eval_sound e)
  exact evalTo_array
    (evalArgsTo_cons (hto 0 _ rfl) (evalArgsTo_cons (hto 1 _ rfl)
    (evalArgsTo_cons (hto 2 _ rfl) (evalArgsTo_cons (hto 3 _ rfl)
    (evalArgsTo_cons (hto 4 _ rfl) (evalArgsTo_cons (hto 5 _ rfl)
    (evalArgsTo_cons (hto 6 _ rfl) (evalArgsTo_cons (hto 7 _ rfl) evalArgsTo_nil)))))))) r h' body

theorem u64_from_fields_on_u64Val {w : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt64::from_fields" [u64Val w] h r h') :
    r = u64Val w ∧ h' = h := by
  have hmap : u64Val w = .tuple (((u64Bytes w).map fun b => (b.toNat : F)).map Value.field) := by
    simp [u64Val, u8Val, List.map_map, Function.comp_def]
  rw [hmap] at ev
  obtain ⟨w', hxs, rfl, rfl⟩ := u64_from_fields_eval_sound (by simp [u64Bytes]) ev
  refine ⟨?_, rfl⟩
  rw [hmap, hxs]
  simp [u64Val, u8Val, List.map_map, Function.comp_def]

theorem digest_from_fields_eval_sound {d : Digest64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::digest_from_fields" [digestVal d] h r h') :
    r = digestVal d ∧ h' = h := by
  have body := EvalFn.function_inv find_digest_from_fields (by decide +kernel) ev
  dsimp only [Emitted.B2M16.digest_from_fields] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have hword : ∀ i w, [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7][i]? = some w →
      EvalTo h [("d", digestVal d)]
        (.call "UInt64::from_fields" (some []) [.index (.var "d") i]) (u64Val w) := by
    intro i w hi
    exact evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "d") rfl)
        (by
          change ([d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7].map u64Val)[i]? = some (u64Val w)
          rw [List.getElem?_map, hi]; rfl)) evalArgsTo_nil)
      (fun _ _ e => u64_from_fields_on_u64Val e)
  exact evalTo_array
    (evalArgsTo_cons (hword 0 _ rfl) (evalArgsTo_cons (hword 1 _ rfl)
    (evalArgsTo_cons (hword 2 _ rfl) (evalArgsTo_cons (hword 3 _ rfl)
    (evalArgsTo_cons (hword 4 _ rfl) (evalArgsTo_cons (hword 5 _ rfl)
    (evalArgsTo_cons (hword 6 _ rfl) (evalArgsTo_cons (hword 7 _ rfl) evalArgsTo_nil)))))))) r h' body

theorem digest_to_fields_eval_sound {d : Digest64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::digest_to_fields" [digestVal d] h r h') :
    r = digestVal d ∧ h' = h := by
  have body := EvalFn.function_inv find_digest_to_fields (by decide +kernel) ev
  dsimp only [Emitted.B2M16.digest_to_fields] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have hword : ∀ i w, [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7][i]? = some w →
      EvalTo h [("d", digestVal d)]
        (.call "B2M16::u64_to_fields" (some []) [.index (.var "d") i]) (u64Val w) := by
    intro i w hi
    exact evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "d") rfl)
        (by
          change ([d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7].map u64Val)[i]? = some (u64Val w)
          rw [List.getElem?_map, hi]; rfl)) evalArgsTo_nil)
      (fun _ _ e => u64_to_fields_eval_sound e)
  exact evalTo_array
    (evalArgsTo_cons (hword 0 _ rfl) (evalArgsTo_cons (hword 1 _ rfl)
    (evalArgsTo_cons (hword 2 _ rfl) (evalArgsTo_cons (hword 3 _ rfl)
    (evalArgsTo_cons (hword 4 _ rfl) (evalArgsTo_cons (hword 5 _ rfl)
    (evalArgsTo_cons (hword 6 _ rfl) (evalArgsTo_cons (hword 7 _ rfl) evalArgsTo_nil)))))))) r h' body

theorem block_from_fields_eval_sound {m : Block} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::block_from_fields" [blockVal m] h r h') :
    r = blockVal m ∧ h' = h := by
  have body := EvalFn.function_inv find_block_from_fields (by decide +kernel) ev
  dsimp only [Emitted.B2M16.block_from_fields] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have hword : ∀ i w, [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
      m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i]? = some w →
      EvalTo h [("b", blockVal m)]
        (.call "UInt64::from_fields" (some []) [.index (.var "b") i]) (u64Val w) := by
    intro i w hi
    exact evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl)
        (by
          change ([m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
            m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15].map u64Val)[i]? = some (u64Val w)
          rw [List.getElem?_map, hi]; rfl)) evalArgsTo_nil)
      (fun _ _ e => u64_from_fields_on_u64Val e)
  exact evalTo_array
    (evalArgsTo_cons (hword 0 _ rfl)  (evalArgsTo_cons (hword 1 _ rfl)
    (evalArgsTo_cons (hword 2 _ rfl)  (evalArgsTo_cons (hword 3 _ rfl)
    (evalArgsTo_cons (hword 4 _ rfl)  (evalArgsTo_cons (hword 5 _ rfl)
    (evalArgsTo_cons (hword 6 _ rfl)  (evalArgsTo_cons (hword 7 _ rfl)
    (evalArgsTo_cons (hword 8 _ rfl)  (evalArgsTo_cons (hword 9 _ rfl)
    (evalArgsTo_cons (hword 10 _ rfl) (evalArgsTo_cons (hword 11 _ rfl)
    (evalArgsTo_cons (hword 12 _ rfl) (evalArgsTo_cons (hword 13 _ rfl)
    (evalArgsTo_cons (hword 14 _ rfl) (evalArgsTo_cons (hword 15 _ rfl)
      evalArgsTo_nil)))))))))))))))) r h' body

theorem u64_eq_constrain_eval_sound {a b : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::u64_eq_constrain" [u64Val a, u64Val b] h r h') :
    a = b ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_u64_eq_constrain (by decide +kernel) ev
  dsimp only [Emitted.B2M16.u64_eq_constrain] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have hbyte : ∀ nm w i (v : UInt8),
      [("a", u64Val a), ("b", u64Val b)].find? (·.1 == nm) = some (nm, u64Val w) →
      (u64Bytes w)[i]? = some v →
      EvalTo h [("a", u64Val a), ("b", u64Val b)]
        (.call "UInt8::to_field" (some []) [.index (.var nm) i]) (.field (v.toNat : F)) := by
    intro nm w i v hnm hi
    exact evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var hnm)
        (by simp [List.getElem?_map, hi, u8Val])) evalArgsTo_nil)
      (fun _ _ e => u8_to_field_eval_sound e)
  obtain ⟨e0, body⟩ := step_assertEq (hbyte "a" a 0 _ rfl rfl) (hbyte "b" b 0 _ rfl rfl) body
  obtain ⟨e1, body⟩ := step_assertEq (hbyte "a" a 1 _ rfl rfl) (hbyte "b" b 1 _ rfl rfl) body
  obtain ⟨e2, body⟩ := step_assertEq (hbyte "a" a 2 _ rfl rfl) (hbyte "b" b 2 _ rfl rfl) body
  obtain ⟨e3, body⟩ := step_assertEq (hbyte "a" a 3 _ rfl rfl) (hbyte "b" b 3 _ rfl rfl) body
  obtain ⟨e4, body⟩ := step_assertEq (hbyte "a" a 4 _ rfl rfl) (hbyte "b" b 4 _ rfl rfl) body
  obtain ⟨e5, body⟩ := step_assertEq (hbyte "a" a 5 _ rfl rfl) (hbyte "b" b 5 _ rfl rfl) body
  obtain ⟨e6, body⟩ := step_assertEq (hbyte "a" a 6 _ rfl rfl) (hbyte "b" b 6 _ rfl rfl) body
  obtain ⟨e7, body⟩ := step_assertEq (hbyte "a" a 7 _ rfl rfl) (hbyte "b" b 7 _ rfl rfl) body
  obtain ⟨rfl, rfl⟩ := evalTo_tuple evalArgsTo_nil r h' body
  have injB : ∀ u v : UInt8, (u.toNat : F) = (v.toNat : F) → u.toNat = v.toNat := fun u v h =>
    natCast_inj (lt_trans u.toNat_lt (by decide)) (lt_trans v.toNat_lt (by decide)) h
  have b0 := injB _ _ e0; have b1 := injB _ _ e1; have b2 := injB _ _ e2; have b3 := injB _ _ e3
  have b4 := injB _ _ e4; have b5 := injB _ _ e5; have b6 := injB _ _ e6; have b7 := injB _ _ e7
  refine ⟨?_, rfl, rfl⟩
  apply UInt64.toNat_inj.mp
  rw [u64_toNat_decomp a, u64_toNat_decomp b, b0, b1, b2, b3, b4, b5, b6, b7]

private def b2mByteConsts : List (String × F) :=
  [("UInt8::BYTE_0", 0), ("UInt8::BYTE_1", 1), ("UInt8::BYTE_2", 2), ("UInt8::BYTE_9", 9),
   ("UInt8::BYTE_14", 14), ("UInt8::BYTE_22", 22), ("UInt8::BYTE_24", 24), ("UInt8::BYTE_27", 27),
   ("UInt8::BYTE_28", 28), ("UInt8::BYTE_60", 60), ("UInt8::BYTE_64", 64), ("UInt8::BYTE_69", 69),
   ("UInt8::BYTE_72", 72), ("UInt8::BYTE_81", 81), ("UInt8::BYTE_82", 82), ("UInt8::BYTE_91", 91),
   ("UInt8::BYTE_103", 103), ("UInt8::BYTE_106", 106), ("UInt8::BYTE_110", 110), ("UInt8::BYTE_111", 111),
   ("UInt8::BYTE_113", 113), ("UInt8::BYTE_115", 115), ("UInt8::BYTE_127", 127), ("UInt8::BYTE_130", 130),
   ("UInt8::BYTE_153", 153), ("UInt8::BYTE_172", 172), ("UInt8::BYTE_173", 173), ("UInt8::BYTE_180", 180),
   ("UInt8::BYTE_189", 189), ("UInt8::BYTE_197", 197), ("UInt8::BYTE_201", 201), ("UInt8::BYTE_208", 208),
   ("UInt8::BYTE_224", 224), ("UInt8::BYTE_230", 230), ("UInt8::BYTE_242", 242), ("UInt8::BYTE_252", 252)]

private theorem all_b2m_byte_consts_ok :
    b2mByteConsts.all (fun p => isConstLiteral (W.constant p.1 .field) p.2) = true := by
  decide +kernel

private theorem b2m_byte_ok (i : Nat) {name : String} {k : F}
    (hi : b2mByteConsts[i]? = some (name, k) := by rfl) :
    isConstLiteral (W.constant name .field) k = true :=
  List.all_eq_true.mp all_b2m_byte_consts_ok (name, k) (List.mem_of_getElem? hi)

theorem digest_eq_constrain_eval_sound {a b : Digest64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::digest_eq_constrain" [digestVal a, digestVal b] h r h') :
    a = b ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_digest_eq_constrain (by decide +kernel) ev
  dsimp only [Emitted.B2M16.digest_eq_constrain] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have stepW : ∀ i (wa wb : UInt64) (rest : Generic.Expr F) {res : SourceValue F} {hr : Heap F},
      [a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7][i]? = some wa →
      [b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7][i]? = some wb →
      EvalExpr W [] [("a", digestVal a), ("b", digestVal b)]
        (.letValue .wildcard (.call "B2M16::u64_eq_constrain" (some []) [.index (.var "a") i, .index (.var "b") i]) rest)
        h res hr →
      wa = wb ∧ EvalExpr W [] [("a", digestVal a), ("b", digestVal b)] rest h res hr := by
    intro i wa wb rest res hr hia hib ev'
    obtain ⟨_, m, bs, hC, hM, bdy⟩ := ev'.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨rfl, hm'⟩ :=
      (evalArgsTo_cons (evalTo_index (v := u64Val wa) (evalTo_var (n := "a") rfl)
          (by
            change ([a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7].map u64Val)[i]? = some (u64Val wa)
            rw [List.getElem?_map, hia]; rfl))
        (evalArgsTo_cons (evalTo_index (v := u64Val wb) (evalTo_var (n := "b") rfl)
          (by
            change ([b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7].map u64Val)[i]? = some (u64Val wb)
            rw [List.getElem?_map, hib]; rfl))
          evalArgsTo_nil)) vs m' hA
    subst m'
    simp only [instanceName_plain_some] at hF
    obtain ⟨hw, rfl, hm⟩ := u64_eq_constrain_eval_sound hF
    subst m
    rw [matchPattern_wildcard] at hM; cases hM
    exact ⟨hw, bdy⟩
  obtain ⟨w0, body⟩ := stepW 0 _ _ _ rfl rfl body
  obtain ⟨w1, body⟩ := stepW 1 _ _ _ rfl rfl body
  obtain ⟨w2, body⟩ := stepW 2 _ _ _ rfl rfl body
  obtain ⟨w3, body⟩ := stepW 3 _ _ _ rfl rfl body
  obtain ⟨w4, body⟩ := stepW 4 _ _ _ rfl rfl body
  obtain ⟨w5, body⟩ := stepW 5 _ _ _ rfl rfl body
  obtain ⟨w6, body⟩ := stepW 6 _ _ _ rfl rfl body
  obtain ⟨w7, body⟩ := stepW 7 _ _ _ rfl rfl body
  obtain ⟨rfl, rfl⟩ := evalTo_tuple evalArgsTo_nil r h' body
  cases a; cases b
  simp only at w0 w1 w2 w3 w4 w5 w6 w7
  subst w0 w1 w2 w3 w4 w5 w6 w7
  exact ⟨rfl, rfl, rfl⟩

/-- Exact `EvalFn` soundness of `B2M16::b2m_leaf_init`. -/
theorem b2m_leaf_init_eval_sound {idx : UInt64} {len : UInt32} {isRootF : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::b2m_leaf_init"
      [u64Val idx,
       .tuple [u8Val len.toUInt8, u8Val (len >>> 8).toUInt8,
               u8Val (len >>> 16).toUInt8, u8Val (len >>> 24).toUInt8],
       .field isRootF] h r h') :
    (isRootF = 0 ∨ isRootF = 1) ∧
    r = digestVal (initState512 (leafSalt idx len (decide (isRootF ≠ 0))) DomainTag.ixB2mLeaf.personal) ∧
    h' = h := by
  have body := EvalFn.function_inv find_b2m_leaf_init (by decide +kernel) ev
  dsimp only [Emitted.B2M16.b2m_leaf_init] at body
  simp only [List.map, List.zip, List.zipWith] at body
  obtain ⟨hbool, body⟩ := step_assertEq
    (evalTo_mul (evalTo_var (n := "is_root") rfl)
      (evalTo_sub (evalTo_var (n := "is_root") rfl) (evalTo_lit 1)))
    (evalTo_lit 0) body
  have h01 := bool_of_mul_sub_one hbool
  set isRootB : Bool := decide (isRootF ≠ 0)
  set isRootU8 : UInt8 := if isRootB then 1 else 0
  have hmatch : ∀ {locs : Environment F Nat},
      locs.find? (·.1 == "is_root") = some ("is_root", .field isRootF) →
      EvalTo h locs (.matchValue (.var "is_root")
      [(.literal 0, .global "UInt8::BYTE_0" (some .field)),
       (.wildcard, .global "UInt8::BYTE_1" (some .field))]) (u8Val isRootU8) := by
    intro locs hloc res hf em
    obtain ⟨inp, mM, bsM, brM, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp em
    obtain ⟨rfl, hmM⟩ := evalTo_var hloc inp mM hScrut; subst mM
    rcases h01 with rfl | rfl
    · simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      simpa [isRootB, isRootU8, u8Val] using
        evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0) res hf hBr
    · have hne : ¬ ((0 : F) = 1) := by decide
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        hne, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      have h10 : decide ((1 : F) ≠ 0) = true := by decide
      simpa [isRootB, isRootU8, h10, u8Val] using
        evalTo_byte_global (name := "UInt8::BYTE_1") (k := 1) (b2m_byte_ok 1) res hf hBr
  have body := step_let_bind (nm := "is_root_u8") (v := u8Val isRootU8) (evalTo_ascribe (hmatch rfl)) body
  have body := step_let_bind (nm := "iv_w") (v := digestVal iv)
    (evalTo_call evalArgsTo_nil (fun _ _ e => iv_eval_sound e)) body
  set p5 : UInt64 := packU64
    len.toUInt8.toNat (len >>> 8).toUInt8.toNat
    (len >>> 16).toUInt8.toNat (len >>> 24).toUInt8.toNat
    (if isRootB then 1 else 0) 0 0 0
  have hp5Val : u64Val p5 = .tuple [u8Val len.toUInt8, u8Val (len >>> 8).toUInt8,
      u8Val (len >>> 16).toUInt8, u8Val (len >>> 24).toUInt8,
      u8Val isRootU8, .field 0, .field 0, .field 0] := by
    have h := packU64_u64Val
      (b0 := len.toUInt8.toNat) (b1 := (len >>> 8).toUInt8.toNat)
      (b2 := (len >>> 16).toUInt8.toNat) (b3 := (len >>> 24).toUInt8.toNat)
      (b4 := if isRootB then 1 else 0) (b5 := 0) (b6 := 0) (b7 := 0)
      len.toUInt8.toNat_lt (len >>> 8).toUInt8.toNat_lt
      (len >>> 16).toUInt8.toNat_lt (len >>> 24).toUInt8.toNat_lt
      (by cases isRootB <;> decide) (by decide) (by decide) (by decide)
    rw [show u64Val p5 = _ from h]
    dsimp only [isRootU8]
    by_cases hR : isRootB = true <;> simp [hR, u8Val]
  have body := step_let_bind (nm := "p5") (v := u64Val p5)
    (by
      rw [hp5Val]
      exact evalTo_ascribe (evalTo_array
        (evalArgsTo_cons (evalTo_index (evalTo_var (n := "len_u32") rfl) rfl)
        (evalArgsTo_cons (evalTo_index (evalTo_var (n := "len_u32") rfl) rfl)
        (evalArgsTo_cons (evalTo_index (evalTo_var (n := "len_u32") rfl) rfl)
        (evalArgsTo_cons (evalTo_index (evalTo_var (n := "len_u32") rfl) rfl)
        (evalArgsTo_cons (evalTo_var (n := "is_root_u8") rfl)
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0)) evalArgsTo_nil)))))))))) body
  have body := step_let_bind (nm := "h4") (v := u64Val (iv.w4 ^^^ idx))
    (evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
        (evalArgsTo_cons (evalTo_var (n := "idx") rfl) evalArgsTo_nil))
      (fun _ _ e => u64_xor_eval_sound e)) body
  have body := step_let_bind (nm := "h5") (v := u64Val (iv.w5 ^^^ p5))
    (evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
        (evalArgsTo_cons (evalTo_var (n := "p5") rfl) evalArgsTo_nil))
      (fun _ _ e => u64_xor_eval_sound e)) body
  have hw := fun (n0 n1 n2 n3 n4 n5 n6 n7 : String) (k0 k1 k2 k3 k4 k5 k6 k7 : F) {locs : Environment F Nat}
      (h0 : isConstLiteral (W.constant n0 .field) k0 = true)
      (h1 : isConstLiteral (W.constant n1 .field) k1 = true)
      (h2 : isConstLiteral (W.constant n2 .field) k2 = true)
      (h3 : isConstLiteral (W.constant n3 .field) k3 = true)
      (h4 : isConstLiteral (W.constant n4 .field) k4 = true)
      (h5 : isConstLiteral (W.constant n5 .field) k5 = true)
      (h6 : isConstLiteral (W.constant n6 .field) k6 = true)
      (h7 : isConstLiteral (W.constant n7 .field) k7 = true) =>
    evalTo_array (h := h) (locals := locs)
      (evalArgsTo_cons (evalTo_byte_global h0) (evalArgsTo_cons (evalTo_byte_global h1)
      (evalArgsTo_cons (evalTo_byte_global h2) (evalArgsTo_cons (evalTo_byte_global h3)
      (evalArgsTo_cons (evalTo_byte_global h4) (evalArgsTo_cons (evalTo_byte_global h5)
      (evalArgsTo_cons (evalTo_byte_global h6) (evalArgsTo_cons (evalTo_byte_global h7) evalArgsTo_nil))))))))
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_array
      (evalArgsTo_cons (hw "UInt8::BYTE_72" "UInt8::BYTE_201" "UInt8::BYTE_189" "UInt8::BYTE_242" "UInt8::BYTE_103" "UInt8::BYTE_230" "UInt8::BYTE_9" "UInt8::BYTE_106" 72 201 189 242 103 230 9 106 (b2m_byte_ok 12) (b2m_byte_ok 30) (b2m_byte_ok 28) (b2m_byte_ok 34) (b2m_byte_ok 16) (b2m_byte_ok 33) (b2m_byte_ok 3) (b2m_byte_ok 17))
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_var (n := "h4") rfl)
      (evalArgsTo_cons (evalTo_var (n := "h5") rfl)
      (evalArgsTo_cons (hw "UInt8::BYTE_2" "UInt8::BYTE_197" "UInt8::BYTE_110" "UInt8::BYTE_153" "UInt8::BYTE_153" "UInt8::BYTE_180" "UInt8::BYTE_172" "UInt8::BYTE_115" 2 197 110 153 153 180 172 115 (b2m_byte_ok 2) (b2m_byte_ok 29) (b2m_byte_ok 18) (b2m_byte_ok 24) (b2m_byte_ok 24) (b2m_byte_ok 27) (b2m_byte_ok 25) (b2m_byte_ok 21))
      (evalArgsTo_cons (hw "UInt8::BYTE_28" "UInt8::BYTE_64" "UInt8::BYTE_24" "UInt8::BYTE_60" "UInt8::BYTE_111" "UInt8::BYTE_252" "UInt8::BYTE_224" "UInt8::BYTE_91" 28 64 24 60 111 252 224 91 (b2m_byte_ok 8) (b2m_byte_ok 10) (b2m_byte_ok 6) (b2m_byte_ok 9) (b2m_byte_ok 19) (b2m_byte_ok 35) (b2m_byte_ok 32) (b2m_byte_ok 15))
        evalArgsTo_nil))))))))) r h' body
  refine ⟨h01, ?_, rfl⟩
  rw [b2m_leaf_init_eq]
  have hw0 := packU64_u64Val (b0 := 72) (b1 := 201) (b2 := 189) (b3 := 242)
    (b4 := 103) (b5 := 230) (b6 := 9) (b7 := 106) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hw6 := packU64_u64Val (b0 := 2) (b1 := 197) (b2 := 110) (b3 := 153)
    (b4 := 153) (b5 := 180) (b6 := 172) (b7 := 115) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hw7 := packU64_u64Val (b0 := 28) (b1 := 64) (b2 := 24) (b3 := 60)
    (b4 := 111) (b5 := 252) (b6 := 224) (b7 := 91) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [digestVal, List.map_cons, List.map_nil, hw0, hw6, hw7]
  rfl

/-- Exact `EvalFn` soundness of `B2M16::b2m_node_init`. -/
theorem b2m_node_init_eval_sound {isRootF : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::b2m_node_init" [.field isRootF] h r h') :
    (isRootF = 0 ∨ isRootF = 1) ∧
    r = digestVal (initState512 (nodeSalt (decide (isRootF ≠ 0))) DomainTag.ixB2mNode.personal) ∧
    h' = h := by
  have body := EvalFn.function_inv find_b2m_node_init (by decide +kernel) ev
  dsimp only [Emitted.B2M16.b2m_node_init] at body
  simp only [List.map, List.zip, List.zipWith] at body
  obtain ⟨hbool, body⟩ := step_assertEq
    (evalTo_mul (evalTo_var (n := "is_root") rfl)
      (evalTo_sub (evalTo_var (n := "is_root") rfl) (evalTo_lit 1)))
    (evalTo_lit 0) body
  have h01 := bool_of_mul_sub_one hbool
  have body := step_let_bind (nm := "iv_w") (v := digestVal iv)
    (evalTo_call evalArgsTo_nil (fun _ _ e => iv_eval_sound e)) body
  set isRootB : Bool := decide (isRootF ≠ 0)
  set h4W : UInt64 := if isRootB then packU64 208 130 230 173 127 82 14 81 else iv.w4
  have h4Val := packU64_u64Val (b0 := 208) (b1 := 130) (b2 := 230) (b3 := 173)
    (b4 := 127) (b5 := 82) (b6 := 14) (b7 := 81) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hmatch : ∀ {locs : Environment F Nat},
      locs.find? (·.1 == "is_root") = some ("is_root", .field isRootF) →
      locs.find? (·.1 == "iv_w") = some ("iv_w", digestVal iv) →
      EvalTo h locs (.matchValue (.var "is_root")
      [(.literal 0, .index (.var "iv_w") 4),
       (.wildcard, .array [
         .global "UInt8::BYTE_208" (some .field), .global "UInt8::BYTE_130" (some .field),
         .global "UInt8::BYTE_230" (some .field), .global "UInt8::BYTE_173" (some .field),
         .global "UInt8::BYTE_127" (some .field), .global "UInt8::BYTE_82" (some .field),
         .global "UInt8::BYTE_14" (some .field), .global "UInt8::BYTE_81" (some .field)])]) (u64Val h4W) := by
    intro locs hloc hiv res hf em
    obtain ⟨inp, mM, bsM, brM, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp em
    obtain ⟨rfl, hmM⟩ := evalTo_var hloc inp mM hScrut; subst mM
    rcases h01 with rfl | rfl
    · simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      simpa [isRootB, h4W] using evalTo_index (i := 4) (evalTo_var hiv) rfl res hf hBr
    · have hne : ¬ ((0 : F) = 1) := by decide
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        hne, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      have h10 : decide ((1 : F) ≠ 0) = true := by decide
      have ha := evalTo_array (h := h) (locals := locs)
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_208") (k := 208) (b2m_byte_ok 31))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_130") (k := 130) (b2m_byte_ok 23))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_230") (k := 230) (b2m_byte_ok 33))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_173") (k := 173) (b2m_byte_ok 26))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_127") (k := 127) (b2m_byte_ok 22))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_82") (k := 82) (b2m_byte_ok 14))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_14") (k := 14) (b2m_byte_ok 4))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_81") (k := 81) (b2m_byte_ok 13)) evalArgsTo_nil)))))))) res hf hBr
      simpa [isRootB, h4W, h10, h4Val] using ha
  have body := step_let_bind (nm := "h4") (v := u64Val h4W) (evalTo_ascribe (hmatch rfl rfl)) body
  have hw := fun (n0 n1 n2 n3 n4 n5 n6 n7 : String) (k0 k1 k2 k3 k4 k5 k6 k7 : F) {locs : Environment F Nat}
      (h0 : isConstLiteral (W.constant n0 .field) k0 = true)
      (h1 : isConstLiteral (W.constant n1 .field) k1 = true)
      (h2 : isConstLiteral (W.constant n2 .field) k2 = true)
      (h3 : isConstLiteral (W.constant n3 .field) k3 = true)
      (h4 : isConstLiteral (W.constant n4 .field) k4 = true)
      (h5 : isConstLiteral (W.constant n5 .field) k5 = true)
      (h6 : isConstLiteral (W.constant n6 .field) k6 = true)
      (h7 : isConstLiteral (W.constant n7 .field) k7 = true) =>
    evalTo_array (h := h) (locals := locs)
      (evalArgsTo_cons (evalTo_byte_global h0) (evalArgsTo_cons (evalTo_byte_global h1)
      (evalArgsTo_cons (evalTo_byte_global h2) (evalArgsTo_cons (evalTo_byte_global h3)
      (evalArgsTo_cons (evalTo_byte_global h4) (evalArgsTo_cons (evalTo_byte_global h5)
      (evalArgsTo_cons (evalTo_byte_global h6) (evalArgsTo_cons (evalTo_byte_global h7) evalArgsTo_nil))))))))
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_array
      (evalArgsTo_cons (hw "UInt8::BYTE_72" "UInt8::BYTE_201" "UInt8::BYTE_189" "UInt8::BYTE_242" "UInt8::BYTE_103" "UInt8::BYTE_230" "UInt8::BYTE_9" "UInt8::BYTE_106" 72 201 189 242 103 230 9 106 (b2m_byte_ok 12) (b2m_byte_ok 30) (b2m_byte_ok 28) (b2m_byte_ok 34) (b2m_byte_ok 16) (b2m_byte_ok 33) (b2m_byte_ok 3) (b2m_byte_ok 17))
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (evalTo_var (n := "h4") rfl)
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "iv_w") rfl) rfl)
      (evalArgsTo_cons (hw "UInt8::BYTE_2" "UInt8::BYTE_197" "UInt8::BYTE_110" "UInt8::BYTE_153" "UInt8::BYTE_153" "UInt8::BYTE_180" "UInt8::BYTE_172" "UInt8::BYTE_113" 2 197 110 153 153 180 172 113 (b2m_byte_ok 2) (b2m_byte_ok 29) (b2m_byte_ok 18) (b2m_byte_ok 24) (b2m_byte_ok 24) (b2m_byte_ok 27) (b2m_byte_ok 25) (b2m_byte_ok 20))
      (evalArgsTo_cons (hw "UInt8::BYTE_22" "UInt8::BYTE_69" "UInt8::BYTE_27" "UInt8::BYTE_60" "UInt8::BYTE_111" "UInt8::BYTE_252" "UInt8::BYTE_224" "UInt8::BYTE_91" 22 69 27 60 111 252 224 91 (b2m_byte_ok 5) (b2m_byte_ok 11) (b2m_byte_ok 7) (b2m_byte_ok 9) (b2m_byte_ok 19) (b2m_byte_ok 35) (b2m_byte_ok 32) (b2m_byte_ok 15))
        evalArgsTo_nil))))))))) r h' body
  refine ⟨h01, ?_, rfl⟩
  rw [b2m_node_init_eq]
  have hw0 := packU64_u64Val (b0 := 72) (b1 := 201) (b2 := 189) (b3 := 242)
    (b4 := 103) (b5 := 230) (b6 := 9) (b7 := 106) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hw6 := packU64_u64Val (b0 := 2) (b1 := 197) (b2 := 110) (b3 := 153)
    (b4 := 153) (b5 := 180) (b6 := 172) (b7 := 113) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hw7 := packU64_u64Val (b0 := 22) (b1 := 69) (b2 := 27) (b3 := 60)
    (b4 := 111) (b5 := 252) (b6 := 224) (b7 := 91) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [digestVal, List.map_cons, List.map_nil, hw0, hw6, hw7]
  rfl

/-- Exact `EvalFn` soundness of `B2M16::leaf_init`. -/
theorem leaf_init_eval_sound {idx : UInt64} {len : UInt32} {isRootF : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::leaf_init"
      [u64Val idx,
       .tuple [u8Val len.toUInt8, u8Val (len >>> 8).toUInt8,
               u8Val (len >>> 16).toUInt8, u8Val (len >>> 24).toUInt8],
       .field isRootF] h r h') :
    (isRootF = 0 ∨ isRootF = 1) ∧
    r = digestVal (initState512 (leafSalt idx len (decide (isRootF ≠ 0))) DomainTag.ixB2mLeaf.personal) ∧
    h' = h := by
  have body := EvalFn.function_inv find_leaf_init (by decide +kernel) ev
  dsimp only [Emitted.B2M16.leaf_init] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have body := step_let_bind (nm := "idx_u") (v := u64Val idx)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "idx") rfl) evalArgsTo_nil)
      (fun _ _ e => u64_from_fields_on_u64Val e)) body
  have u8Pair : ∀ (a b : UInt8) {res : SourceValue F} {hr : Heap F},
      EvalFn W "UInt8::from_fields" [u8Val a, u8Val b] h res hr →
      res = .tuple [u8Val a, u8Val b] ∧ hr = h := by
    intro a b res hr e
    obtain ⟨a', b', ha, hb, rfl, rfl⟩ := u8_from_fields_eval_sound e
    have ea := UInt8.toNat_inj.mp (natCast_inj (lt_trans a.toNat_lt (by decide)) (lt_trans a'.toNat_lt (by decide)) ha)
    have eb := UInt8.toNat_inj.mp (natCast_inj (lt_trans b.toNat_lt (by decide)) (lt_trans b'.toNat_lt (by decide)) hb)
    subst ea eb; exact ⟨rfl, rfl⟩
  have body := step_let_tuple2
    (evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "len_u32") rfl) rfl)
        (evalArgsTo_cons (evalTo_index (evalTo_var (n := "len_u32") rfl) rfl) evalArgsTo_nil))
      (fun _ _ e => u8Pair _ _ e)) body
  have body := step_let_tuple2
    (evalTo_call
      (evalArgsTo_cons (evalTo_index (evalTo_var (n := "len_u32") rfl) rfl)
        (evalArgsTo_cons (evalTo_index (evalTo_var (n := "len_u32") rfl) rfl) evalArgsTo_nil))
      (fun _ _ e => u8Pair _ _ e)) body
  obtain ⟨vs, m', hA, hF⟩ := body.call_inv
  obtain ⟨v0, vs1, m0, rfl, hE0, hNil⟩ := hA.cons_inv
  obtain ⟨vsB, mB, hAB, hFB⟩ := hE0.call_inv
  obtain ⟨rfl, hmB⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "idx_u") rfl)
      (evalArgsTo_cons
        (evalTo_array
          (evalArgsTo_cons (evalTo_var (n := "l0") rfl) (evalArgsTo_cons (evalTo_var (n := "l1") rfl)
          (evalArgsTo_cons (evalTo_var (n := "l2") rfl) (evalArgsTo_cons (evalTo_var (n := "l3") rfl)
            evalArgsTo_nil)))))
        (evalArgsTo_cons (evalTo_var (n := "is_root") rfl) evalArgsTo_nil))) vsB mB hAB
  subst mB
  simp only [instanceName_plain_some] at hFB
  obtain ⟨h01, rfl, hm0⟩ := b2m_leaf_init_eval_sound hFB
  subst m0
  obtain ⟨rfl, hm'⟩ := hNil.nil_inv; subst m'
  simp only [instanceName_plain_some] at hF
  obtain ⟨rfl, rfl⟩ := digest_to_fields_eval_sound hF
  exact ⟨h01, rfl, rfl⟩

/-- Extract byte `k` (`0 ≤ k < 128`) of a 128-byte `Block` in little-endian word order. -/
def blockByte (m : Block) (k : Nat) : UInt8 :=
  let w : UInt64 := match k / 8 with
    | 0  => m.m0  | 1  => m.m1  | 2  => m.m2  | 3  => m.m3
    | 4  => m.m4  | 5  => m.m5  | 6  => m.m6  | 7  => m.m7
    | 8  => m.m8  | 9  => m.m9  | 10 => m.m10 | 11 => m.m11
    | 12 => m.m12 | 13 => m.m13 | 14 => m.m14 | _  => m.m15
  (w >>> (8 * (k % 8)).toUInt64).toUInt8

/-- Reconstruct the `len`-byte prefix `ByteArray` from a 128-byte `Block`. -/
def blockPrefixBytes (m : Block) (len : Nat) : ByteArray :=
  ⟨(Array.range len).map (blockByte m)⟩

theorem blockPrefixBytes_size (m : Block) (len : Nat) : (blockPrefixBytes m len).size = len := by
  simp [blockPrefixBytes, ByteArray.size]

/-- Exact active byte count of a `leaf_block_step(tLo, isLast)` block:
non-final (`isLast = false`) => 128; final with `tLo = 0` => 0;
final with `tLo > 0 ∧ tLo % 128 = 0` => 128; else `tLo % 128`. -/
def leafStepActiveLen (tLo : UInt64) (isLast : Bool) : Nat :=
  if !isLast then 128
  else if tLo = 0 then 0
  else if tLo.toNat % 128 = 0 then 128
  else tLo.toNat % 128

theorem leafStepActiveLen_le (tLo : UInt64) (isLast : Bool) :
    leafStepActiveLen tLo isLast ≤ 128 := by
  unfold leafStepActiveLen
  split
  · omega
  · split
    · omega
    · split
      · omega
      · exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

private theorem block_zero_pad_eq_bytesBlock (m : Block) (len : Nat) (_hlen : len ≤ 128)
    (hzero : ∀ k, len ≤ k → k < 128 → blockByte m k = 0) :
    m = bytesBlock (blockPrefixBytes m len) 0 := by
  have hbyte : ∀ k, k < 128 → byteOrZero (blockPrefixBytes m len) k = blockByte m k := by
    intro k hk
    unfold byteOrZero blockPrefixBytes
    by_cases hlt : k < len
    · have hsz : k < (ByteArray.mk ((Array.range len).map (blockByte m))).size := by
        simp [ByteArray.size, hlt]
      simp only [hsz, ↓reduceDIte]
      change ((Array.range len).map (blockByte m))[k]'(by simp [hlt]) = blockByte m k
      simp
    · have hsz : ¬ (k < (ByteArray.mk ((Array.range len).map (blockByte m))).size) := by
        simp [ByteArray.size]; omega
      simp only [hsz, ↓reduceDIte]
      exact (hzero k (by omega) hk).symm
  have hword : ∀ (wi : Nat) (w : UInt64), wi < 16 →
      (∀ j < 8, blockByte m (8 * wi + j) = (w >>> (8 * j).toUInt64).toUInt8) →
      w = word64 (blockPrefixBytes m len) (8 * wi) := by
    intro wi w hwi hbw
    rw [word64_eq_packU64]
    have hb : ∀ j < 8, byteOrZero (blockPrefixBytes m len) (8 * wi + j) = (w >>> (8 * j).toUInt64).toUInt8 :=
      fun j hj => (hbyte (8 * wi + j) (by omega)).trans (hbw j hj)
    have hb0 : byteOrZero (blockPrefixBytes m len) (8 * wi) = w.toUInt8 := by
      simpa using hb 0 (by omega)
    have hb1 := hb 1 (by omega); have hb2 := hb 2 (by omega); have hb3 := hb 3 (by omega)
    have hb4 := hb 4 (by omega); have hb5 := hb 5 (by omega); have hb6 := hb 6 (by omega); have hb7 := hb 7 (by omega)
    simp only [show (8 * 1 : Nat).toUInt64 = 8 from rfl, show (8 * 2 : Nat).toUInt64 = 16 from rfl,
      show (8 * 3 : Nat).toUInt64 = 24 from rfl, show (8 * 4 : Nat).toUInt64 = 32 from rfl,
      show (8 * 5 : Nat).toUInt64 = 40 from rfl, show (8 * 6 : Nat).toUInt64 = 48 from rfl,
      show (8 * 7 : Nat).toUInt64 = 56 from rfl] at hb1 hb2 hb3 hb4 hb5 hb6 hb7
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    apply UInt64.toNat_inj.mp
    rw [packU64_toNat w.toUInt8.toNat_lt (w >>> 8).toUInt8.toNat_lt
      (w >>> 16).toUInt8.toNat_lt (w >>> 24).toUInt8.toNat_lt
      (w >>> 32).toUInt8.toNat_lt (w >>> 40).toUInt8.toNat_lt
      (w >>> 48).toUInt8.toNat_lt (w >>> 56).toUInt8.toNat_lt]
    exact u64_toNat_decomp w
  have mkBW : ∀ (wi : Nat) (w : UInt64),
      (match wi with
        | 0 => m.m0 | 1 => m.m1 | 2 => m.m2 | 3 => m.m3
        | 4 => m.m4 | 5 => m.m5 | 6 => m.m6 | 7 => m.m7
        | 8 => m.m8 | 9 => m.m9 | 10 => m.m10 | 11 => m.m11
        | 12 => m.m12 | 13 => m.m13 | 14 => m.m14 | _ => m.m15) = w →
      ∀ j < 8, blockByte m (8 * wi + j) = (w >>> (8 * j).toUInt64).toUInt8 := by
    intro wi w hmw j hj
    unfold blockByte
    have hd : (8 * wi + j) / 8 = wi := by omega
    have hm : (8 * wi + j) % 8 = j := by omega
    rw [hd, hm, hmw]
  cases m with
  | mk m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 =>
    unfold bytesBlock
    simp only [Nat.zero_add]
    congr 1
    · exact hword 0  m0  (by omega) (mkBW 0  m0  rfl)
    · exact hword 1  m1  (by omega) (mkBW 1  m1  rfl)
    · exact hword 2  m2  (by omega) (mkBW 2  m2  rfl)
    · exact hword 3  m3  (by omega) (mkBW 3  m3  rfl)
    · exact hword 4  m4  (by omega) (mkBW 4  m4  rfl)
    · exact hword 5  m5  (by omega) (mkBW 5  m5  rfl)
    · exact hword 6  m6  (by omega) (mkBW 6  m6  rfl)
    · exact hword 7  m7  (by omega) (mkBW 7  m7  rfl)
    · exact hword 8  m8  (by omega) (mkBW 8  m8  rfl)
    · exact hword 9  m9  (by omega) (mkBW 9  m9  rfl)
    · exact hword 10 m10 (by omega) (mkBW 10 m10 rfl)
    · exact hword 11 m11 (by omega) (mkBW 11 m11 rfl)
    · exact hword 12 m12 (by omega) (mkBW 12 m12 rfl)
    · exact hword 13 m13 (by omega) (mkBW 13 m13 rfl)
    · exact hword 14 m14 (by omega) (mkBW 14 m14 rfl)
    · exact hword 15 m15 (by omega) (mkBW 15 m15 rfl)

/-- Exact `EvalFn` soundness of `B2M16::check_word_zero_pad`:
extracts an exact word-level prefix length `k ≤ 8` such that `r = remIn - k`,
`k < 8 → remIn - k = 0`, and every byte `i ≥ k` of `w` is zero! -/
theorem check_word_zero_pad_eval_sound {w : UInt64} {remIn : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::check_word_zero_pad" [u64Val w, .field remIn] h r h') :
    ∃ k : Nat, k ≤ 8 ∧ r = .field (remIn - (k : F)) ∧ h' = h ∧
      (k < 8 → remIn - (k : F) = 0) ∧
      (∀ i < 8, k ≤ i → (w >>> (8 * i).toUInt64).toUInt8 = 0) := by
  have body := EvalFn.function_inv find_check_word_zero_pad (by decide +kernel) ev
  dsimp only [Emitted.B2M16.check_word_zero_pad] at body
  simp only [List.map, List.zip, List.zipWith] at body
  obtain ⟨mV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, cM, hKey, hTyped, rfl⟩ := (Generic.SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := evalTo_var (n := "rem_in") rfl _ m0 hKey; subst m0
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, hcM⟩ :=
    constant_typed_field_tuple8 (by simpa [source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyped)
  rw [hcM, matchPattern_bind] at hM0; cases hM0
  set mL : List F := [d0, d1, d2, d3, d4, d5, d6, d7]
  change EvalExpr W [] [("m", .tuple (mL.map Value.field)), ("word", u64Val w), ("rem_in", .field remIn)] _ h r h' at body
  have body := step_let_bind (nm := "m0") (v := .field d0) (evalTo_index (evalTo_var (n := "m") rfl) rfl) body
  have body := step_let_bind (nm := "m1") (v := .field d1) (evalTo_index (evalTo_var (n := "m") rfl) rfl) body
  have body := step_let_bind (nm := "m2") (v := .field d2) (evalTo_index (evalTo_var (n := "m") rfl) rfl) body
  have body := step_let_bind (nm := "m3") (v := .field d3) (evalTo_index (evalTo_var (n := "m") rfl) rfl) body
  have body := step_let_bind (nm := "m4") (v := .field d4) (evalTo_index (evalTo_var (n := "m") rfl) rfl) body
  have body := step_let_bind (nm := "m5") (v := .field d5) (evalTo_index (evalTo_var (n := "m") rfl) rfl) body
  have body := step_let_bind (nm := "m6") (v := .field d6) (evalTo_index (evalTo_var (n := "m") rfl) rfl) body
  have body := step_let_bind (nm := "m7") (v := .field d7) (evalTo_index (evalTo_var (n := "m") rfl) rfl) body
  obtain ⟨hb0, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "m0") rfl) (evalTo_sub (evalTo_var (n := "m0") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hb1, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "m1") rfl) (evalTo_sub (evalTo_var (n := "m1") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hb2, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "m2") rfl) (evalTo_sub (evalTo_var (n := "m2") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hb3, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "m3") rfl) (evalTo_sub (evalTo_var (n := "m3") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hb4, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "m4") rfl) (evalTo_sub (evalTo_var (n := "m4") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hb5, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "m5") rfl) (evalTo_sub (evalTo_var (n := "m5") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hb6, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "m6") rfl) (evalTo_sub (evalTo_var (n := "m6") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hb7, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "m7") rfl) (evalTo_sub (evalTo_var (n := "m7") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hm01, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m0") rfl)) (evalTo_var (n := "m1") rfl)) (evalTo_lit 0) body
  obtain ⟨hm12, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m1") rfl)) (evalTo_var (n := "m2") rfl)) (evalTo_lit 0) body
  obtain ⟨hm23, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m2") rfl)) (evalTo_var (n := "m3") rfl)) (evalTo_lit 0) body
  obtain ⟨hm34, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m3") rfl)) (evalTo_var (n := "m4") rfl)) (evalTo_lit 0) body
  obtain ⟨hm45, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m4") rfl)) (evalTo_var (n := "m5") rfl)) (evalTo_lit 0) body
  obtain ⟨hm56, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m5") rfl)) (evalTo_var (n := "m6") rfl)) (evalTo_lit 0) body
  obtain ⟨hm67, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m6") rfl)) (evalTo_var (n := "m7") rfl)) (evalTo_lit 0) body
  obtain ⟨hz0, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m0") rfl)) (evalTo_index (evalTo_var (n := "word") rfl) rfl)) (evalTo_lit 0) body
  obtain ⟨hz1, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m1") rfl)) (evalTo_index (evalTo_var (n := "word") rfl) rfl)) (evalTo_lit 0) body
  obtain ⟨hz2, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m2") rfl)) (evalTo_index (evalTo_var (n := "word") rfl) rfl)) (evalTo_lit 0) body
  obtain ⟨hz3, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m3") rfl)) (evalTo_index (evalTo_var (n := "word") rfl) rfl)) (evalTo_lit 0) body
  obtain ⟨hz4, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m4") rfl)) (evalTo_index (evalTo_var (n := "word") rfl) rfl)) (evalTo_lit 0) body
  obtain ⟨hz5, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m5") rfl)) (evalTo_index (evalTo_var (n := "word") rfl) rfl)) (evalTo_lit 0) body
  obtain ⟨hz6, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m6") rfl)) (evalTo_index (evalTo_var (n := "word") rfl) rfl)) (evalTo_lit 0) body
  obtain ⟨hz7, body⟩ := step_assertEq (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m7") rfl)) (evalTo_index (evalTo_var (n := "word") rfl) rfl)) (evalTo_lit 0) body
  set remOut : F := remIn - (d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7)
  have body := step_let_bind (nm := "rem_out") (v := .field remOut)
    (evalTo_sub (evalTo_var (n := "rem_in") rfl)
      (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add
        (evalTo_var (n := "m0") rfl) (evalTo_var (n := "m1") rfl))
        (evalTo_var (n := "m2") rfl)) (evalTo_var (n := "m3") rfl))
        (evalTo_var (n := "m4") rfl)) (evalTo_var (n := "m5") rfl))
        (evalTo_var (n := "m6") rfl)) (evalTo_var (n := "m7") rfl))) body
  obtain ⟨hcross, body⟩ := step_assertEq
    (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "m7") rfl)) (evalTo_var (n := "rem_out") rfl))
    (evalTo_lit 0) body
  obtain ⟨rfl, rfl⟩ := evalTo_var (n := "rem_out") rfl r h' body
  have bZero : ∀ (u : UInt8), (u.toNat : F) = 0 → u = 0 := fun u hu =>
    UInt8.toNat_inj.mp (natCast_inj (lt_trans u.toNat_lt (by decide)) (by decide) (by simpa using hu))
  have h10 : (1 : F) ≠ 0 := by decide
  have c0 := bool_of_mul_sub_one hb0; have c1 := bool_of_mul_sub_one hb1
  have c2 := bool_of_mul_sub_one hb2; have c3 := bool_of_mul_sub_one hb3
  have c4 := bool_of_mul_sub_one hb4; have c5 := bool_of_mul_sub_one hb5
  have c6 := bool_of_mul_sub_one hb6; have c7 := bool_of_mul_sub_one hb7
  have toB : ∀ {b : F}, b = 0 ∨ b = 1 → ∃ n : Nat, (n = 0 ∨ n = 1) ∧ b = (n : F) := by
    rintro b (rfl | rfl)
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inr rfl, by simp⟩
  obtain ⟨n0, hn0, rfl⟩ := toB c0; obtain ⟨n1, hn1, rfl⟩ := toB c1
  obtain ⟨n2, hn2, rfl⟩ := toB c2; obtain ⟨n3, hn3, rfl⟩ := toB c3
  obtain ⟨n4, hn4, rfl⟩ := toB c4; obtain ⟨n5, hn5, rfl⟩ := toB c5
  obtain ⟨n6, hn6, rfl⟩ := toB c6; obtain ⟨n7, hn7, rfl⟩ := toB c7
  have monoN : ∀ {a b : Nat}, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → ((1 : F) - (a : F)) * (b : F) = 0 → b ≤ a := by
    intro a b ha hb hmul
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hmul ⊢
  have m01 := monoN hn0 hn1 hm01; have m12 := monoN hn1 hn2 hm12
  have m23 := monoN hn2 hn3 hm23; have m34 := monoN hn3 hn4 hm34
  have m45 := monoN hn4 hn5 hm45; have m56 := monoN hn5 hn6 hm56
  have m67 := monoN hn6 hn7 hm67
  set k : Nat := n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7
  have hsumF : ((n0 : F) + (n1 : F) + (n2 : F) + (n3 : F) + (n4 : F) + (n5 : F) + (n6 : F) + (n7 : F)) = (k : F) := by
    simp only [k]; push_cast; ring
  have hk_le : k ≤ 8 := by omega
  refine ⟨k, hk_le, ?_, rfl, ?_, ?_⟩
  · simp only [remOut, hsumF]
  · intro hklt
    have hn7_0 : n7 = 0 := by omega
    rw [hn7_0] at hcross
    simpa [remOut, hsumF] using hcross
  · intro i hi hki
    have zAt : ∀ (n : Nat) (u : UInt8), n = 0 → ((1 : F) - (n : F)) * (u.toNat : F) = 0 → u = 0 := by
      intro n u hn hz; rw [hn] at hz; simp only [Nat.cast_zero, sub_zero, one_mul] at hz; exact bZero u hz
    interval_cases i
    · have h0 : n0 = 0 := by omega
      simpa using zAt n0 _ h0 hz0
    · have h1 : n1 = 0 := by omega
      simpa using zAt n1 _ h1 hz1
    · have h2 : n2 = 0 := by omega
      simpa using zAt n2 _ h2 hz2
    · have h3 : n3 = 0 := by omega
      simpa using zAt n3 _ h3 hz3
    · have h4 : n4 = 0 := by omega
      simpa using zAt n4 _ h4 hz4
    · have h5 : n5 = 0 := by omega
      simpa using zAt n5 _ h5 hz5
    · have h6 : n6 = 0 := by omega
      simpa using zAt n6 _ h6 hz6
    · have h7 : n7 = 0 := by omega
      simpa using zAt n7 _ h7 hz7

/-- Exact `EvalFn` soundness of `B2M16::check_block_zero_pad`:
enforces `blockByte m k = 0` for EVERY `activeLen ≤ k < 128`! -/
theorem check_block_zero_pad_eval_sound {m : Block} {activeLen : Nat}
    (hlen : activeLen ≤ 128) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::check_block_zero_pad" [blockVal m, .field (activeLen : F)] h r h') :
    (∀ k, activeLen ≤ k → k < 128 → blockByte m k = 0) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_block_zero_pad (by decide +kernel) ev
  dsimp only [Emitted.B2M16.check_block_zero_pad] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have stepW : ∀ {locs : Environment F Nat} {inName outName : String} {wi : Nat} {w : UInt64}
      {remIn : F} {rest : Generic.Expr F} {res : SourceValue F} {hr : Heap F},
      locs.find? (·.1 == "block") = some ("block", blockVal m) →
      locs.find? (·.1 == inName) = some (inName, .field remIn) →
      [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
       m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][wi]? = some w →
      EvalExpr W [] locs
        (.letValue (.bind outName)
          (.call "B2M16::check_word_zero_pad" (some []) [.index (.var "block") wi, .var inName])
          rest) h res hr →
      ∃ k : Nat, k ≤ 8 ∧ (k < 8 → remIn - (k : F) = 0) ∧
        (∀ i < 8, k ≤ i → (w >>> (8 * i).toUInt64).toUInt8 = 0) ∧
        EvalExpr W [] ((outName, .field (remIn - (k : F))) :: locs) rest h res hr := by
    intro locs inName outName wi w remIn rest res hr hblk hin hwi ev'
    obtain ⟨v, m1, bs1, hC, hM, bdy⟩ := ev'.letValue_inv
    obtain ⟨vs, m1', hA, hF⟩ := hC.call_inv
    obtain ⟨rfl, hm1'⟩ :=
      (evalArgsTo_cons
        (evalTo_index (evalTo_var hblk)
          (by
            change ([m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
              m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15].map u64Val)[wi]? = some (u64Val w)
            rw [List.getElem?_map, hwi]; rfl))
        (evalArgsTo_cons (evalTo_var hin) evalArgsTo_nil)) vs m1' hA
    subst m1'
    simp only [instanceName_plain_some] at hF
    obtain ⟨k, hkle, rfl, hm1, hcross, hzero⟩ := check_word_zero_pad_eval_sound hF
    subst m1
    rw [matchPattern_bind] at hM; cases hM
    exact ⟨k, hkle, hcross, hzero, bdy⟩
  obtain ⟨k0,  le0,  cr0,  z0,  body⟩ := stepW (inName := "active_len") (outName := "r1")  (wi := 0)  rfl rfl rfl body
  obtain ⟨k1,  le1,  cr1,  z1,  body⟩ := stepW (inName := "r1")         (outName := "r2")  (wi := 1)  rfl rfl rfl body
  obtain ⟨k2,  le2,  cr2,  z2,  body⟩ := stepW (inName := "r2")         (outName := "r3")  (wi := 2)  rfl rfl rfl body
  obtain ⟨k3,  le3,  cr3,  z3,  body⟩ := stepW (inName := "r3")         (outName := "r4")  (wi := 3)  rfl rfl rfl body
  obtain ⟨k4,  le4,  cr4,  z4,  body⟩ := stepW (inName := "r4")         (outName := "r5")  (wi := 4)  rfl rfl rfl body
  obtain ⟨k5,  le5,  cr5,  z5,  body⟩ := stepW (inName := "r5")         (outName := "r6")  (wi := 5)  rfl rfl rfl body
  obtain ⟨k6,  le6,  cr6,  z6,  body⟩ := stepW (inName := "r6")         (outName := "r7")  (wi := 6)  rfl rfl rfl body
  obtain ⟨k7,  le7,  cr7,  z7,  body⟩ := stepW (inName := "r7")         (outName := "r8")  (wi := 7)  rfl rfl rfl body
  obtain ⟨k8,  le8,  cr8,  z8,  body⟩ := stepW (inName := "r8")         (outName := "r9")  (wi := 8)  rfl rfl rfl body
  obtain ⟨k9,  le9,  cr9,  z9,  body⟩ := stepW (inName := "r9")         (outName := "r10") (wi := 9)  rfl rfl rfl body
  obtain ⟨k10, le10, cr10, z10, body⟩ := stepW (inName := "r10")        (outName := "r11") (wi := 10) rfl rfl rfl body
  obtain ⟨k11, le11, cr11, z11, body⟩ := stepW (inName := "r11")        (outName := "r12") (wi := 11) rfl rfl rfl body
  obtain ⟨k12, le12, cr12, z12, body⟩ := stepW (inName := "r12")        (outName := "r13") (wi := 12) rfl rfl rfl body
  obtain ⟨k13, le13, cr13, z13, body⟩ := stepW (inName := "r13")        (outName := "r14") (wi := 13) rfl rfl rfl body
  obtain ⟨k14, le14, cr14, z14, body⟩ := stepW (inName := "r14")        (outName := "r15") (wi := 14) rfl rfl rfl body
  obtain ⟨k15, le15, cr15, z15, body⟩ := stepW (inName := "r15")        (outName := "r16") (wi := 15) rfl rfl rfl body
  obtain ⟨hr16, body⟩ := step_assertEq (evalTo_var (n := "r16") rfl) (evalTo_lit 0) body
  obtain ⟨rfl, rfl⟩ := evalTo_tuple evalArgsTo_nil r h' body
  have hmod := modulus_eq
  have hsumF : ((activeLen : F) = ((k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 +
      k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 : Nat) : F)) := by
    push_cast; linear_combination hr16
  have hsum : activeLen = k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 +
      k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 :=
    natCast_inj (by omega) (by omega) hsumF
  have tailZero : ∀ (pre tail : Nat), pre + tail = activeLen →
      (activeLen : F) - (pre : F) = 0 → tail = 0 := by
    intro pre tail hpt heq
    have htf : (tail : F) = 0 := by
      have : (activeLen : F) = (pre : F) + (tail : F) := by rw [← hpt]; push_cast; rfl
      linear_combination heq - this
    exact natCast_inj (by omega) (by decide) (by simpa using htf)
  have cz0 : k0 < 8 → k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero k0 _ (by omega) (by have := cr0 hlt; linear_combination this)
  have cz1 : k1 < 8 → k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1) _ (by omega) (by have := cr1 hlt; push_cast; linear_combination this)
  have cz2 : k2 < 8 → k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2) _ (by omega) (by have := cr2 hlt; push_cast; linear_combination this)
  have cz3 : k3 < 8 → k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3) _ (by omega) (by have := cr3 hlt; push_cast; linear_combination this)
  have cz4 : k4 < 8 → k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4) _ (by omega) (by have := cr4 hlt; push_cast; linear_combination this)
  have cz5 : k5 < 8 → k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5) _ (by omega) (by have := cr5 hlt; push_cast; linear_combination this)
  have cz6 : k6 < 8 → k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5 + k6) _ (by omega) (by have := cr6 hlt; push_cast; linear_combination this)
  have cz7 : k7 < 8 → k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7) _ (by omega) (by have := cr7 hlt; push_cast; linear_combination this)
  have cz8 : k8 < 8 → k9 + k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8) _ (by omega) (by have := cr8 hlt; push_cast; linear_combination this)
  have cz9 : k9 < 8 → k10 + k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9) _ (by omega) (by have := cr9 hlt; push_cast; linear_combination this)
  have cz10 : k10 < 8 → k11 + k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10) _ (by omega) (by have := cr10 hlt; push_cast; linear_combination this)
  have cz11 : k11 < 8 → k12 + k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11) _ (by omega) (by have := cr11 hlt; push_cast; linear_combination this)
  have cz12 : k12 < 8 → k13 + k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12) _ (by omega) (by have := cr12 hlt; push_cast; linear_combination this)
  have cz13 : k13 < 8 → k14 + k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13) _ (by omega) (by have := cr13 hlt; push_cast; linear_combination this)
  have cz14 : k14 < 8 → k15 = 0 :=
    fun hlt => tailZero (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14) _ (by omega) (by have := cr14 hlt; push_cast; linear_combination this)
  have hp1  : k1  > 0 → k0 = 8 := fun h => by by_cases h0 : k0 < 8; { have := cz0 h0; omega }; omega
  have hp2  : k2  > 0 → k0 + k1 = 16 := fun h => by by_cases h1 : k1 < 8; { have := cz1 h1; omega }; have := hp1 (by omega); omega
  have hp3  : k3  > 0 → k0 + k1 + k2 = 24 := fun h => by by_cases h2 : k2 < 8; { have := cz2 h2; omega }; have := hp2 (by omega); omega
  have hp4  : k4  > 0 → k0 + k1 + k2 + k3 = 32 := fun h => by by_cases h3 : k3 < 8; { have := cz3 h3; omega }; have := hp3 (by omega); omega
  have hp5  : k5  > 0 → k0 + k1 + k2 + k3 + k4 = 40 := fun h => by by_cases h4 : k4 < 8; { have := cz4 h4; omega }; have := hp4 (by omega); omega
  have hp6  : k6  > 0 → k0 + k1 + k2 + k3 + k4 + k5 = 48 := fun h => by by_cases h5 : k5 < 8; { have := cz5 h5; omega }; have := hp5 (by omega); omega
  have hp7  : k7  > 0 → k0 + k1 + k2 + k3 + k4 + k5 + k6 = 56 := fun h => by by_cases h6 : k6 < 8; { have := cz6 h6; omega }; have := hp6 (by omega); omega
  have hp8  : k8  > 0 → k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 = 64 := fun h => by by_cases h7 : k7 < 8; { have := cz7 h7; omega }; have := hp7 (by omega); omega
  have hp9  : k9  > 0 → k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 = 72 := fun h => by by_cases h8 : k8 < 8; { have := cz8 h8; omega }; have := hp8 (by omega); omega
  have hp10 : k10 > 0 → k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 = 80 := fun h => by by_cases h9 : k9 < 8; { have := cz9 h9; omega }; have := hp9 (by omega); omega
  have hp11 : k11 > 0 → k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 = 88 := fun h => by by_cases h10 : k10 < 8; { have := cz10 h10; omega }; have := hp10 (by omega); omega
  have hp12 : k12 > 0 → k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 = 96 := fun h => by by_cases h11 : k11 < 8; { have := cz11 h11; omega }; have := hp11 (by omega); omega
  have hp13 : k13 > 0 → k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 = 104 := fun h => by by_cases h12 : k12 < 8; { have := cz12 h12; omega }; have := hp12 (by omega); omega
  have hp14 : k14 > 0 → k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 = 112 := fun h => by by_cases h13 : k13 < 8; { have := cz13 h13; omega }; have := hp13 (by omega); omega
  have hp15 : k15 > 0 → k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 = 120 := fun h => by by_cases h14 : k14 < 8; { have := cz14 h14; omega }; have := hp14 (by omega); omega
  refine ⟨?_, rfl, rfl⟩
  intro k hge hlt
  have hwi : k / 8 < 16 := by omega
  have hrem : k % 8 < 8 := by omega
  unfold blockByte
  interval_cases hq : k / 8
  · exact z0  (k % 8) hrem (by omega)
  · exact z1  (k % 8) hrem (by by_cases h : k1  = 0; { omega }; have := hp1  (by omega); omega)
  · exact z2  (k % 8) hrem (by by_cases h : k2  = 0; { omega }; have := hp2  (by omega); omega)
  · exact z3  (k % 8) hrem (by by_cases h : k3  = 0; { omega }; have := hp3  (by omega); omega)
  · exact z4  (k % 8) hrem (by by_cases h : k4  = 0; { omega }; have := hp4  (by omega); omega)
  · exact z5  (k % 8) hrem (by by_cases h : k5  = 0; { omega }; have := hp5  (by omega); omega)
  · exact z6  (k % 8) hrem (by by_cases h : k6  = 0; { omega }; have := hp6  (by omega); omega)
  · exact z7  (k % 8) hrem (by by_cases h : k7  = 0; { omega }; have := hp7  (by omega); omega)
  · exact z8  (k % 8) hrem (by by_cases h : k8  = 0; { omega }; have := hp8  (by omega); omega)
  · exact z9  (k % 8) hrem (by by_cases h : k9  = 0; { omega }; have := hp9  (by omega); omega)
  · exact z10 (k % 8) hrem (by by_cases h : k10 = 0; { omega }; have := hp10 (by omega); omega)
  · exact z11 (k % 8) hrem (by by_cases h : k11 = 0; { omega }; have := hp11 (by omega); omega)
  · exact z12 (k % 8) hrem (by by_cases h : k12 = 0; { omega }; have := hp12 (by omega); omega)
  · exact z13 (k % 8) hrem (by by_cases h : k13 = 0; { omega }; have := hp13 (by omega); omega)
  · exact z14 (k % 8) hrem (by by_cases h : k14 = 0; { omega }; have := hp14 (by omega); omega)
  · exact z15 (k % 8) hrem (by by_cases h : k15 = 0; { omega }; have := hp15 (by omega); omega)

/-- Exact `EvalFn` soundness of `B2M16::leaf_step_active_len`. -/
theorem leaf_step_active_len_eval_sound {tLo : UInt64} {isLastF : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::leaf_step_active_len" [u64Val tLo, .field isLastF] h r h') :
    r = .field (leafStepActiveLen tLo (decide (isLastF ≠ 0)) : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_leaf_step_active_len (by decide +kernel) ev
  dsimp only [Emitted.B2M16.leaf_step_active_len] at body
  simp only [List.map, List.zip, List.zipWith] at body
  set tSumNat : Nat :=
    tLo.toUInt8.toNat + (tLo >>> 8).toUInt8.toNat + (tLo >>> 16).toUInt8.toNat +
    (tLo >>> 24).toUInt8.toNat + (tLo >>> 32).toUInt8.toNat + (tLo >>> 40).toUInt8.toNat +
    (tLo >>> 48).toUInt8.toNat + (tLo >>> 56).toUInt8.toNat
  set locs0 : Environment F Nat := [("t_lo", u64Val tLo), ("is_last", .field isLastF)]
  have htSumVal : EvalTo h locs0
      (.binary .add (.binary .add (.binary .add (.binary .add (.binary .add (.binary .add (.binary .add
        (.index (.var "t_lo") 0) (.index (.var "t_lo") 1))
        (.index (.var "t_lo") 2)) (.index (.var "t_lo") 3))
        (.index (.var "t_lo") 4)) (.index (.var "t_lo") 5))
        (.index (.var "t_lo") 6)) (.index (.var "t_lo") 7)) (.field (tSumNat : F)) := by
    have hvar : EvalTo h locs0 (.var "t_lo") (u64Val tLo) := evalTo_var (n := "t_lo") rfl
    have hadd := evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add
      (evalTo_index hvar (i := 0) rfl)
      (evalTo_index hvar (i := 1) rfl))
      (evalTo_index hvar (i := 2) rfl))
      (evalTo_index hvar (i := 3) rfl))
      (evalTo_index hvar (i := 4) rfl))
      (evalTo_index hvar (i := 5) rfl))
      (evalTo_index hvar (i := 6) rfl))
      (evalTo_index hvar (i := 7) rfl)
    simpa [tSumNat, u8Val, Nat.cast_add] using hadd
  have body := step_let_bind (nm := "t_sum") htSumVal body
  -- let tb = UInt8::raw_bit_decomposition(t_lo[0])
  obtain ⟨tbV, m0, bs0, hC0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hA0, hF0⟩ := hC0.call_inv
  obtain ⟨rfl, hm0'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var (n := "t_lo") rfl) rfl) evalArgsTo_nil) vs0 m0' hA0
  subst m0'
  simp only [instanceName_plain_some] at hF0
  obtain ⟨row0, hLook0, hVal0, hm0⟩ := evalFn_map_lookup_inv rawBitDecomp_not_fn hF0
  subst m0
  obtain ⟨t0n, ht0n256, ht0Eq, hBitsVal⟩ := lookup_rawBitDecomp_inv hLook0
  have ht0 : t0n = tLo.toUInt8.toNat :=
    natCast_inj (lt_trans ht0n256 (by decide)) (lt_trans tLo.toUInt8.toNat_lt (by decide))
      (Value.field.inj ht0Eq).symm
  subst ht0
  rw [hVal0, hBitsVal, matchPattern_bind] at hM0; cases hM0
  set tbF : Nat → F := fun i => (((tLo.toUInt8.toNat / 2 ^ i) % 2 : Nat) : F)
  have hRange8 : (List.range 8).map (fun i => (Value.field (((tLo.toUInt8.toNat / 2 ^ i) % 2 : Nat) : F) : SourceValue F)) =
      [.field (tbF 0), .field (tbF 1), .field (tbF 2), .field (tbF 3),
       .field (tbF 4), .field (tbF 5), .field (tbF 6), .field (tbF 7)] := rfl
  rw [hRange8] at body
  have hremNat : (tLo.toUInt8.toNat % 2) + 2 * (tLo.toUInt8.toNat / 2 % 2) + 4 * (tLo.toUInt8.toNat / 4 % 2) +
      8 * (tLo.toUInt8.toNat / 8 % 2) + 16 * (tLo.toUInt8.toNat / 16 % 2) + 32 * (tLo.toUInt8.toNat / 32 % 2) +
      64 * (tLo.toUInt8.toNat / 64 % 2) = tLo.toNat % 128 := by
    have hdec := byte_bit_decomp tLo.toUInt8.toNat tLo.toUInt8.toNat_lt
    have hb0 : tLo.toUInt8.toNat = tLo.toNat % 256 := UInt64.toNat_toUInt8 tLo
    have h7lt : tLo.toUInt8.toNat / 128 % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  set locs1 : Environment F Nat :=
    [("tb", .tuple [.field (tbF 0), .field (tbF 1), .field (tbF 2), .field (tbF 3),
                    .field (tbF 4), .field (tbF 5), .field (tbF 6), .field (tbF 7)]),
     ("t_sum", .field (tSumNat : F)), ("t_lo", u64Val tLo), ("is_last", .field isLastF)]
  have hremEval : EvalTo h locs1
      (.binary .add (.binary .add (.binary .add (.binary .add (.binary .add (.binary .add
        (.index (.var "tb") 0)
        (.binary .mul (.literal 2) (.index (.var "tb") 1)))
        (.binary .mul (.literal 4) (.index (.var "tb") 2)))
        (.binary .mul (.literal 8) (.index (.var "tb") 3)))
        (.binary .mul (.literal 16) (.index (.var "tb") 4)))
        (.binary .mul (.literal 32) (.index (.var "tb") 5)))
        (.binary .mul (.literal 64) (.index (.var "tb") 6)))
      (.field ((tLo.toNat % 128 : Nat) : F)) := by
    have htb : EvalTo h locs1 (.var "tb")
        (.tuple [.field (tbF 0), .field (tbF 1), .field (tbF 2), .field (tbF 3),
                 .field (tbF 4), .field (tbF 5), .field (tbF 6), .field (tbF 7)]) :=
      evalTo_var (n := "tb") rfl
    have he := evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add
      (evalTo_index htb (i := 0) rfl)
      (evalTo_mul (evalTo_lit 2) (evalTo_index htb (i := 1) rfl)))
      (evalTo_mul (evalTo_lit 4) (evalTo_index htb (i := 2) rfl)))
      (evalTo_mul (evalTo_lit 8) (evalTo_index htb (i := 3) rfl)))
      (evalTo_mul (evalTo_lit 16) (evalTo_index htb (i := 4) rfl)))
      (evalTo_mul (evalTo_lit 32) (evalTo_index htb (i := 5) rfl)))
      (evalTo_mul (evalTo_lit 64) (evalTo_index htb (i := 6) rfl))
    have hcast : tbF 0 + 2 * tbF 1 + 4 * tbF 2 + 8 * tbF 3 + 16 * tbF 4 + 32 * tbF 5 + 64 * tbF 6 =
        ((tLo.toNat % 128 : Nat) : F) := by
      rw [← hremNat]; simp only [tbF, Nat.pow_zero, Nat.div_one]; push_cast; rfl
    rwa [hcast] at he
  have body := step_let_bind (nm := "rem") hremEval body
  have htSum_zero_iff : (tSumNat : F) = 0 ↔ tLo = 0 := by
    have hlt : tSumNat < modulus := by
      have := tLo.toUInt8.toNat_lt; have := (tLo >>> 8).toUInt8.toNat_lt
      have := (tLo >>> 16).toUInt8.toNat_lt; have := (tLo >>> 24).toUInt8.toNat_lt
      have := (tLo >>> 32).toUInt8.toNat_lt; have := (tLo >>> 40).toUInt8.toNat_lt
      have := (tLo >>> 48).toUInt8.toNat_lt; have := (tLo >>> 56).toUInt8.toNat_lt
      have hm := modulus_eq
      dsimp only [tSumNat]; omega
    rw [natCast_eq_zero_iff hlt]
    constructor
    · intro hz
      apply UInt64.toNat_inj.mp
      rw [u64_toNat_decomp tLo, show (0 : UInt64).toNat = 0 from rfl]
      dsimp only [tSumNat] at hz; omega
    · rintro rfl; rfl
  have hrem_zero_iff : ((tLo.toNat % 128 : Nat) : F) = 0 ↔ tLo.toNat % 128 = 0 :=
    natCast_eq_zero_iff (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  set finalLenNat : Nat :=
    if tLo = 0 then 0 else if tLo.toNat % 128 = 0 then 128 else tLo.toNat % 128
  have hmatchFinal : EvalTo h (("rem", .field ((tLo.toNat % 128 : Nat) : F)) :: locs1)
      (.matchValue (.var "t_sum")
        [(.literal 0, .literal 0),
         (.wildcard, .matchValue (.var "rem")
           [(.literal 0, .literal 128), (.wildcard, .var "rem")])])
      (.field (finalLenNat : F)) := by
    intro res hf em
    obtain ⟨inp, mM, bsM, brM, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp em
    obtain ⟨rfl, hmM⟩ := evalTo_var (n := "t_sum") rfl inp mM hScrut; subst mM
    by_cases hz : tLo = 0
    · have hts0 : (tSumNat : F) = 0 := htSum_zero_iff.mpr hz
      rw [hts0] at hSel
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      simpa [finalLenNat, hz] using evalTo_lit 0 res hf hBr
    · have htsNe : ¬ ((0 : F) = (tSumNat : F)) := fun he => hz (htSum_zero_iff.mp he.symm)
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        htsNe, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      obtain ⟨inp2, mM2, bsM2, brM2, hScrut2, hSel2, hBr2⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hBr
      obtain ⟨rfl, hmM2⟩ := evalTo_var (n := "rem") rfl inp2 mM2 hScrut2; subst mM2
      by_cases hr0 : tLo.toNat % 128 = 0
      · have hrf0 : ((tLo.toNat % 128 : Nat) : F) = 0 := hrem_zero_iff.mpr hr0
        rw [hrf0] at hSel2
        simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
          Option.some.injEq, Prod.mk.injEq] at hSel2
        rcases hSel2 with ⟨rfl, rfl⟩
        simpa [finalLenNat, hz, hr0] using evalTo_lit 128 res hf hBr2
      · have hrfNe : ¬ ((0 : F) = ((tLo.toNat % 128 : Nat) : F)) :=
          fun he => hr0 (hrem_zero_iff.mp he.symm)
        simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          hrfNe, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
          Option.some.injEq, Prod.mk.injEq] at hSel2
        rcases hSel2 with ⟨rfl, rfl⟩
        simpa [finalLenNat, hz, hr0] using evalTo_var (n := "rem") rfl res hf hBr2
  have body := step_let_bind (nm := "final_len") hmatchFinal body
  obtain ⟨inp, mM, bsM, brM, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp body
  obtain ⟨rfl, hmM⟩ := evalTo_var (n := "is_last") rfl inp mM hScrut; subst mM
  by_cases hlast : isLastF = 0
  · subst hlast
    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
      ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
      Option.some.injEq, Prod.mk.injEq] at hSel
    rcases hSel with ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := evalTo_lit 128 r h' hBr
    simp [leafStepActiveLen]
  · have hne : ¬ ((0 : F) = isLastF) := Ne.symm hlast
    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
      hne, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
      Option.some.injEq, Prod.mk.injEq] at hSel
    rcases hSel with ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := evalTo_var (n := "final_len") rfl r h' hBr
    simp [leafStepActiveLen, finalLenNat, hlast]

/-- Exact `EvalFn` soundness of `B2M16::leaf_block_step`:
enforces `is_last ∈ {0, 1}`, trailing zero-padding `blockByte m k = 0` for all
`leafStepActiveLen tLo (decide (isLastF ≠ 0)) ≤ k < 128` (`P1-3.A`), and exact
`Ix.Crypto.Blake2b512.compress`! -/
theorem leaf_block_step_eval_sound {hv : Digest64} {m : Block} {tLo : UInt64} {isLastF : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::leaf_block_step"
      [digestVal hv, blockVal m, u64Val tLo, .field isLastF] h r h') :
    (isLastF = 0 ∨ isLastF = 1) ∧
    (∀ k, leafStepActiveLen tLo (decide (isLastF ≠ 0)) ≤ k → k < 128 → blockByte m k = 0) ∧
    r = digestVal (Ix.Crypto.Blake2b512.compress hv m tLo 0 (decide (isLastF ≠ 0))) ∧
    h' = h := by
  have body := EvalFn.function_inv find_leaf_block_step (by decide +kernel) ev
  dsimp only [Emitted.B2M16.leaf_block_step] at body
  simp only [List.map, List.zip, List.zipWith] at body
  obtain ⟨hbool, body⟩ := step_assertEq
    (evalTo_mul (evalTo_var (n := "is_last") rfl)
      (evalTo_sub (evalTo_var (n := "is_last") rfl) (evalTo_lit 1)))
    (evalTo_lit 0) body
  have h01 := bool_of_mul_sub_one hbool
  have body := step_let_bind (nm := "h_u") (v := digestVal hv)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "h_in") rfl) evalArgsTo_nil)
      (fun _ _ e => digest_from_fields_eval_sound e)) body
  have body := step_let_bind (nm := "m_u") (v := blockVal m)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "block") rfl) evalArgsTo_nil)
      (fun _ _ e => block_from_fields_eval_sound e)) body
  have body := step_let_bind (nm := "t_u") (v := u64Val tLo)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "t_lo") rfl) evalArgsTo_nil)
      (fun _ _ e => u64_from_fields_on_u64Val e)) body
  have body := step_let_bind (nm := "active_len")
    (evalTo_call
      (evalArgsTo_cons (evalTo_var (n := "t_lo") rfl)
        (evalArgsTo_cons (evalTo_var (n := "is_last") rfl) evalArgsTo_nil))
      (fun _ _ e => leaf_step_active_len_eval_sound e)) body
  obtain ⟨_, mZ, bsZ, hCZ, hMZ, body⟩ := body.letValue_inv
  obtain ⟨vsZ, mZ', hAZ, hFZ⟩ := hCZ.call_inv
  obtain ⟨rfl, hmZ'⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "block") rfl)
      (evalArgsTo_cons (evalTo_var (n := "active_len") rfl) evalArgsTo_nil)) vsZ mZ' hAZ
  subst mZ'
  simp only [instanceName_plain_some] at hFZ
  obtain ⟨hZeroPad, rfl, hmZ⟩ :=
    check_block_zero_pad_eval_sound (leafStepActiveLen_le tLo (decide (isLastF ≠ 0))) hFZ
  subst mZ
  rw [matchPattern_wildcard] at hMZ; cases hMZ
  obtain ⟨rfl, rfl⟩ :=
    (evalTo_call
      (evalArgsTo_cons
        (evalTo_call
          (evalArgsTo_cons (evalTo_var (n := "h_u") rfl)
          (evalArgsTo_cons (evalTo_var (n := "m_u") rfl)
          (evalArgsTo_cons (evalTo_var (n := "t_u") rfl)
          (evalArgsTo_cons evalTo_u64_zero_global
          (evalArgsTo_cons (evalTo_var (n := "is_last") rfl) evalArgsTo_nil)))))
          (fun _ _ e => compress_eval_sound e))
        evalArgsTo_nil)
      (fun _ _ e => digest_to_fields_eval_sound e)) r h' body
  exact ⟨h01, hZeroPad, rfl, rfl⟩

/-- **Untrusted-Committer `EvalFn` Soundness of `B2M16::verify_leaf_single_block` (`P1-3.A`)**:
for ANY arbitrary untrusted prover-supplied 128-byte block `m : Block` and ANY field element
`lenF : F` (with ZERO external host zero-padding assumption!), enforces in-circuit that:
- `lenF` decodes to a byte length `len ≤ 128`;
- ALL trailing bytes `m[len .. 127]` are strictly `0`, so `m = bytesBlock chunk 0` for the
  exact `len`-byte buffer `chunk := blockPrefixBytes m len`;
- `expectedCv = Ix.Address.B2M16.hashLeaf chunk idx (decide (isRootF ≠ 0))`! -/
theorem verify_leaf_single_block_untrusted_eval_sound {expectedCv : Digest64} {m : Block}
    {idx : UInt64} {lenF isRootF : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::verify_leaf_single_block"
      [digestVal expectedCv, blockVal m, u64Val idx, .field lenF, .field isRootF] h r h') :
    ∃ chunk : ByteArray,
      chunk.size ≤ 128 ∧
      lenF = (chunk.size : F) ∧
      m = bytesBlock chunk 0 ∧
      (isRootF = 0 ∨ isRootF = 1) ∧
      expectedCv = Ix.Address.B2M16.hashLeaf chunk idx (decide (isRootF ≠ 0)) ∧
      r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_leaf_single_block (by decide +kernel) ev
  dsimp only [Emitted.B2M16.verify_leaf_single_block] at body
  simp only [List.map, List.zip, List.zipWith] at body
  -- Step 1: let lb = UInt8::raw_bit_decomposition(len_byte)
  obtain ⟨lbV, m0, bs0, hC0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hA0, hF0⟩ := hC0.call_inv
  obtain ⟨rfl, hm0'⟩ := (evalArgsTo_cons (evalTo_var (n := "len_byte") rfl) evalArgsTo_nil) vs0 m0' hA0
  subst m0'
  simp only [instanceName_plain_some] at hF0
  obtain ⟨row0, hLook0, hVal0, hm0⟩ := evalFn_map_lookup_inv rawBitDecomp_not_fn hF0
  subst m0
  obtain ⟨ln, hln256, hlnEq, hBitsVal⟩ := lookup_rawBitDecomp_inv hLook0
  have hlenEq : lenF = (ln : F) := Value.field.inj hlnEq
  rw [hVal0, hBitsVal, matchPattern_bind] at hM0; cases hM0
  set bF : Nat → F := fun i => (((ln / 2 ^ i) % 2 : Nat) : F)
  have hRange8 : (List.range 8).map (fun i => (Value.field (((ln / 2 ^ i) % 2 : Nat) : F) : SourceValue F)) =
      [.field (bF 0), .field (bF 1), .field (bF 2), .field (bF 3),
       .field (bF 4), .field (bF 5), .field (bF 6), .field (bF 7)] := rfl
  rw [hRange8] at body
  -- Step 2: constrain_eq!(lb[7] * (lb[0] + ... + lb[6]), 0)
  obtain ⟨hle128F, body⟩ := step_assertEq
    (evalTo_mul (evalTo_index (evalTo_var (n := "lb") rfl) rfl)
      (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add
        (evalTo_index (evalTo_var (n := "lb") rfl) rfl)
        (evalTo_index (evalTo_var (n := "lb") rfl) rfl))
        (evalTo_index (evalTo_var (n := "lb") rfl) rfl))
        (evalTo_index (evalTo_var (n := "lb") rfl) rfl))
        (evalTo_index (evalTo_var (n := "lb") rfl) rfl))
        (evalTo_index (evalTo_var (n := "lb") rfl) rfl))
        (evalTo_index (evalTo_var (n := "lb") rfl) rfl)))
    (evalTo_lit 0) body
  have hle128 : ln ≤ 128 := by
    have hmod := modulus_eq
    rcases mul_eq_zero.mp hle128F with h7 | hsum
    · have h7n : (ln / 128) % 2 = 0 :=
        natCast_inj (by omega) (by decide) (by simpa [bF] using h7)
      omega
    · have hsum_n : (ln % 2) + (ln / 2 % 2) + (ln / 4 % 2) +
          (ln / 8 % 2) + (ln / 16 % 2) + (ln / 32 % 2) +
          (ln / 64 % 2) = 0 := by
        have hlt7 : (ln % 2) + (ln / 2 % 2) + (ln / 4 % 2) +
            (ln / 8 % 2) + (ln / 16 % 2) + (ln / 32 % 2) +
            (ln / 64 % 2) < 18446744069414584321 := by
          have := Nat.mod_lt ln (by decide : 0 < 2)
          have := Nat.mod_lt (ln / 2) (by decide : 0 < 2)
          have := Nat.mod_lt (ln / 4) (by decide : 0 < 2)
          have := Nat.mod_lt (ln / 8) (by decide : 0 < 2)
          have := Nat.mod_lt (ln / 16) (by decide : 0 < 2)
          have := Nat.mod_lt (ln / 32) (by decide : 0 < 2)
          have := Nat.mod_lt (ln / 64) (by decide : 0 < 2)
          linarith
        apply natCast_inj (by rw [hmod]; exact hlt7) (by decide)
        simpa [bF] using hsum
      have hdecomp := byte_bit_decomp ln hln256
      have h7le : ln / 128 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have ⟨h05, h6⟩ := Nat.add_eq_zero_iff.mp hsum_n
      have ⟨h04, h5⟩ := Nat.add_eq_zero_iff.mp h05
      have ⟨h03, h4⟩ := Nat.add_eq_zero_iff.mp h04
      have ⟨h02, h3⟩ := Nat.add_eq_zero_iff.mp h03
      have ⟨h01, h2⟩ := Nat.add_eq_zero_iff.mp h02
      have ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp h01
      rw [h0, h1, h2, h3, h4, h5, h6] at hdecomp
      linarith
  -- Step 3: let len_u8 = UInt8::from_field(len_byte)
  set lenU8 : UInt8 := ln.toUInt8
  have hlenU8Nat : lenU8.toNat = ln := by
    simp [lenU8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hln256]
  have hlenFromF : ∀ {locs : Environment F Nat},
      locs.find? (·.1 == "len_byte") = some ("len_byte", .field lenF) →
      EvalTo h locs (.call "UInt8::from_field" (some []) [.var "len_byte"]) (u8Val lenU8) := fun hloc =>
    evalTo_call (evalArgsTo_cons (evalTo_var hloc) evalArgsTo_nil)
      (fun _ _ e => by
        obtain ⟨b, hb, rfl, rfl⟩ := u8_from_field_eval_sound e
        have heq : b.toNat = ln :=
          natCast_inj (lt_trans b.toNat_lt (by decide)) (lt_trans hln256 (by decide)) (hb.symm.trans hlenEq)
        exact ⟨by simp [u8Val, heq, hlenU8Nat], rfl⟩)
  have body := step_let_bind (nm := "len_u8") (v := u8Val lenU8) (hlenFromF rfl) body
  have body := step_let_bind (nm := "exp_u") (v := digestVal expectedCv)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "expected_cv") rfl) evalArgsTo_nil)
      (fun _ _ e => digest_from_fields_eval_sound e)) body
  have body := step_let_bind (nm := "m_u") (v := blockVal m)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "block") rfl) evalArgsTo_nil)
      (fun _ _ e => block_from_fields_eval_sound e)) body
  -- Step 3b: check_block_zero_pad(block, len_byte)
  obtain ⟨_, mZ, bsZ, hCZ, hMZ, body⟩ := body.letValue_inv
  obtain ⟨vsZ, mZ', hAZ, hFZ⟩ := hCZ.call_inv
  obtain ⟨rfl, hmZ'⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "block") rfl)
      (evalArgsTo_cons (evalTo_var (n := "len_byte") rfl) evalArgsTo_nil)) vsZ mZ' hAZ
  subst mZ'
  simp only [instanceName_plain_some, hlenEq] at hFZ
  obtain ⟨hZeroPad, rfl, hmZ⟩ := check_block_zero_pad_eval_sound hle128 hFZ
  subst mZ
  rw [matchPattern_wildcard] at hMZ; cases hMZ
  set chunk : ByteArray := blockPrefixBytes m ln
  have hChunkSize : chunk.size = ln := blockPrefixBytes_size m ln
  have hmEqChunk : m = bytesBlock chunk 0 := block_zero_pad_eq_bytesBlock m ln hle128 hZeroPad
  have body := step_let_bind (nm := "idx_u") (v := u64Val idx)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "idx") rfl) evalArgsTo_nil)
      (fun _ _ e => u64_from_fields_on_u64Val e)) body
  -- Step 4: let h0 = b2m_leaf_init(idx_u, [len_u8, 0, 0, 0], is_root)
  have hlen32_bytes :
      (Value.tuple [u8Val lenU8, .field 0, .field 0, .field 0] : SourceValue F) =
      Value.tuple [u8Val chunk.size.toUInt32.toUInt8, u8Val (chunk.size.toUInt32 >>> 8).toUInt8,
              u8Val (chunk.size.toUInt32 >>> 16).toUInt8, u8Val (chunk.size.toUInt32 >>> 24).toUInt8] := by
    have hb0 : chunk.size.toUInt32.toUInt8.toNat = ln := by
      simp [Nat.toUInt32, hChunkSize]; omega
    have hb1 : (chunk.size.toUInt32 >>> 8).toUInt8.toNat = 0 := by
      simp [Nat.toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
        Nat.shiftRight_eq_div_pow, hChunkSize]; omega
    have hb2 : (chunk.size.toUInt32 >>> 16).toUInt8.toNat = 0 := by
      simp [Nat.toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
        Nat.shiftRight_eq_div_pow, hChunkSize]; omega
    have hb3 : (chunk.size.toUInt32 >>> 24).toUInt8.toNat = 0 := by
      simp [Nat.toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
        Nat.shiftRight_eq_div_pow, hChunkSize]; omega
    simp only [u8Val, hlenU8Nat, hb0, hb1, hb2, hb3, Nat.cast_zero]
  obtain ⟨h0V, m1, bs1, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨rfl, hm1'⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "idx_u") rfl)
      (evalArgsTo_cons
        (evalTo_array
          (evalArgsTo_cons (evalTo_var (n := "len_u8") rfl)
          (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
          (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
          (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0)) evalArgsTo_nil)))))
        (evalArgsTo_cons (evalTo_var (n := "is_root") rfl) evalArgsTo_nil))) vs1 m1' hA1
  subst m1'
  simp only [instanceName_plain_some, hlen32_bytes] at hF1
  obtain ⟨h01, rfl, hm1⟩ := b2m_leaf_init_eval_sound hF1
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1
  -- Step 5: t_lo = [len_u8, 0, ..., 0]
  have htLoVal : .tuple [u8Val lenU8, .field 0, .field 0, .field 0,
      .field 0, .field 0, .field 0, .field 0] = u64Val chunk.size.toUInt64 := by
    have hp := packU64_u64Val (b0 := ln) (b1 := 0) (b2 := 0) (b3 := 0)
      (b4 := 0) (b5 := 0) (b6 := 0) (b7 := 0)
      hln256 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hpeq : packU64 ln 0 0 0 0 0 0 0 = chunk.size.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [packU64_toNat (b0 := ln) (b1 := 0) (b2 := 0) (b3 := 0)
        (b4 := 0) (b5 := 0) (b6 := 0) (b7 := 0)
        hln256 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      simp [Nat.toUInt64, UInt64.toNat_ofNat', hChunkSize]; omega
    rw [← hpeq, hp]; simp [u8Val, hlenU8Nat]
  have body := step_let_bind (nm := "t_lo") (v := u64Val chunk.size.toUInt64)
    (by
      rw [← htLoVal]
      exact evalTo_ascribe (evalTo_array
        (evalArgsTo_cons (evalTo_var (n := "len_u8") rfl)
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0))
        (evalArgsTo_cons (evalTo_byte_global (name := "UInt8::BYTE_0") (k := 0) (b2m_byte_ok 0)) evalArgsTo_nil)))))))))) body
  -- Step 6: actual = Blake2b512::compress(h0, m_u, t_lo, 0, 1)
  have h10 : decide ((1 : F) ≠ 0) = true := by decide
  have body := step_let_bind (nm := "actual")
    (evalTo_call
      (evalArgsTo_cons (evalTo_var (n := "h0") rfl)
      (evalArgsTo_cons (evalTo_var (n := "m_u") rfl)
      (evalArgsTo_cons (evalTo_var (n := "t_lo") rfl)
      (evalArgsTo_cons evalTo_u64_zero_global
      (evalArgsTo_cons (evalTo_lit 1) evalArgsTo_nil)))))
      (fun _ _ e => compress_eval_sound e)) body
  -- Step 7: digest_eq_constrain(actual, exp_u); 1
  obtain ⟨_, m2, bs2, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨rfl, hm2'⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "actual") rfl)
      (evalArgsTo_cons (evalTo_var (n := "exp_u") rfl) evalArgsTo_nil)) vs2 m2' hA2
  subst m2'
  simp only [instanceName_plain_some] at hF2
  obtain ⟨hEqDig, rfl, hm2⟩ := digest_eq_constrain_eval_sound hF2
  subst m2
  rw [matchPattern_wildcard] at hM2; cases hM2
  obtain ⟨rfl, rfl⟩ := evalTo_lit 1 r h' body
  rw [h10] at hEqDig
  refine ⟨chunk, by omega, by rw [hChunkSize]; exact hlenEq, hmEqChunk, h01, ?_, rfl, rfl⟩
  rw [hashLeaf_single_block chunk idx _ (by omega), ← hmEqChunk, ← hEqDig]

/-- Exact `EvalFn` soundness of `B2M16::verify_leaf_single_block`:
enforces `len ≤ 128`, `is_root ∈ {0, 1}`, and `expected_cv = hashLeaf chunk idx isRoot`! -/
theorem verify_leaf_single_block_eval_sound {expectedCv : Digest64} {chunk : ByteArray}
    {idx : UInt64} {lenF isRootF : F} {r : SourceValue F} {h h' : Heap F}
    (hlenEq : lenF = (chunk.size : F)) (hlenLt : chunk.size < 256)
    (ev : EvalFn W "B2M16::verify_leaf_single_block"
      [digestVal expectedCv, blockVal (bytesBlock chunk 0), u64Val idx, .field lenF, .field isRootF] h r h') :
    chunk.size ≤ 128 ∧ (isRootF = 0 ∨ isRootF = 1) ∧
    expectedCv = Ix.Address.B2M16.hashLeaf chunk idx (decide (isRootF ≠ 0)) ∧
    r = .field 1 ∧ h' = h := by
  obtain ⟨chunk', hle', hlen', hmEq, h01, hHash, hr, hh⟩ :=
    verify_leaf_single_block_untrusted_eval_sound ev
  have hmod := modulus_eq
  have hszEq : chunk'.size = chunk.size :=
    natCast_inj (by omega) (by omega) (hlen'.symm.trans hlenEq)
  have hle : chunk.size ≤ 128 := by omega
  have hHash' : Ix.Address.B2M16.hashLeaf chunk' idx (decide (isRootF ≠ 0)) =
      Ix.Address.B2M16.hashLeaf chunk idx (decide (isRootF ≠ 0)) := by
    rw [hashLeaf_single_block chunk' idx _ hle', hashLeaf_single_block chunk idx _ hle, ← hmEq, hszEq]
  exact ⟨hle, h01, hHash.trans hHash', hr, hh⟩

/-- Exact `EvalFn` soundness of `B2M16::hash_node` matching `Ix.Address.B2M16.hashNode`. -/
theorem hash_node_eval_sound {left right : Digest64} {isRootF : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::hash_node" [digestVal left, digestVal right, .field isRootF] h r h') :
    (isRootF = 0 ∨ isRootF = 1) ∧
    r = digestVal (Ix.Address.B2M16.hashNode left right (decide (isRootF ≠ 0))) ∧
    h' = h := by
  have body := EvalFn.function_inv find_hash_node (by decide +kernel) ev
  dsimp only [Emitted.B2M16.hash_node] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have body := step_let_bind (nm := "l_u") (v := digestVal left)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "left") rfl) evalArgsTo_nil)
      (fun _ _ e => digest_from_fields_eval_sound e)) body
  have body := step_let_bind (nm := "r_u") (v := digestVal right)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "right") rfl) evalArgsTo_nil)
      (fun _ _ e => digest_from_fields_eval_sound e)) body
  obtain ⟨vs, m', hA, hF⟩ := body.call_inv
  obtain ⟨v0, vs1, m0, rfl, hE0, hNil⟩ := hA.cons_inv
  obtain ⟨vsP, mP, hAP, hFP⟩ := hE0.call_inv
  obtain ⟨vInit, vsP1, mInit, rfl, hInitE, hAP1⟩ := hAP.cons_inv
  obtain ⟨vsI, mI, hAI, hFI⟩ := hInitE.call_inv
  obtain ⟨rfl, hmI⟩ := (evalArgsTo_cons (evalTo_var (n := "is_root") rfl) evalArgsTo_nil) vsI mI hAI
  subst mI
  simp only [instanceName_plain_some] at hFI
  obtain ⟨h01, rfl, hmInit⟩ := b2m_node_init_eval_sound hFI
  subst mInit
  obtain ⟨rfl, hmP⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "l_u") rfl)
      (evalArgsTo_cons (evalTo_var (n := "r_u") rfl) evalArgsTo_nil)) vsP1 mP hAP1
  subst mP
  simp only [instanceName_plain_some] at hFP
  obtain ⟨rfl, hm0⟩ := compress_pair_eval_sound hFP
  subst m0
  obtain ⟨rfl, hm'⟩ := hNil.nil_inv; subst m'
  simp only [instanceName_plain_some] at hF
  obtain ⟨rfl, rfl⟩ := digest_to_fields_eval_sound hF
  exact ⟨h01, rfl, rfl⟩

/-- Exact `EvalFn` soundness of `B2M16::verify_merkle_step` matching `Ix.Address.B2M16.hashNode`. -/
theorem verify_merkle_step_eval_sound {parentCv childCv siblingCv : Digest64}
    {isRightF isRootF : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::verify_merkle_step"
      [digestVal parentCv, digestVal childCv, digestVal siblingCv, .field isRightF, .field isRootF]
      h r h') :
    (isRightF = 0 ∨ isRightF = 1) ∧ (isRootF = 0 ∨ isRootF = 1) ∧
    parentCv =
      (if decide (isRightF ≠ 0) then
        Ix.Address.B2M16.hashNode siblingCv childCv (decide (isRootF ≠ 0))
       else
        Ix.Address.B2M16.hashNode childCv siblingCv (decide (isRootF ≠ 0))) ∧
    r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_merkle_step (by decide +kernel) ev
  dsimp only [Emitted.B2M16.verify_merkle_step] at body
  simp only [List.map, List.zip, List.zipWith] at body
  obtain ⟨hRbool, body⟩ := step_assertEq
    (evalTo_mul (evalTo_var (n := "is_right") rfl)
      (evalTo_sub (evalTo_var (n := "is_right") rfl) (evalTo_lit 1)))
    (evalTo_lit 0) body
  have hR01 := bool_of_mul_sub_one hRbool
  have body := step_let_bind (nm := "parent_u") (v := digestVal parentCv)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "parent_cv") rfl) evalArgsTo_nil)
      (fun _ _ e => digest_from_fields_eval_sound e)) body
  have body := step_let_bind (nm := "child_u") (v := digestVal childCv)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "child_cv") rfl) evalArgsTo_nil)
      (fun _ _ e => digest_from_fields_eval_sound e)) body
  have body := step_let_bind (nm := "sibling_u") (v := digestVal siblingCv)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "sibling_cv") rfl) evalArgsTo_nil)
      (fun _ _ e => digest_from_fields_eval_sound e)) body
  set leftD : Digest64 := if decide (isRightF ≠ 0) then siblingCv else childCv
  set rightD : Digest64 := if decide (isRightF ≠ 0) then childCv else siblingCv
  have hmatch : ∀ {locs : Environment F Nat},
      locs.find? (·.1 == "is_right") = some ("is_right", .field isRightF) →
      locs.find? (·.1 == "child_u") = some ("child_u", digestVal childCv) →
      locs.find? (·.1 == "sibling_u") = some ("sibling_u", digestVal siblingCv) →
      EvalTo h locs (.matchValue (.var "is_right")
      [(.literal 0, .tuple [.var "child_u", .var "sibling_u"]),
       (.wildcard, .tuple [.var "sibling_u", .var "child_u"])])
      (.tuple [digestVal leftD, digestVal rightD]) := by
    intro locs hloc hch hsb res hf em
    obtain ⟨inp, mM, bsM, brM, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp em
    obtain ⟨rfl, hmM⟩ := evalTo_var hloc inp mM hScrut; subst mM
    rcases hR01 with rfl | rfl
    · simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      simpa [leftD, rightD] using
        (evalTo_tuple (evalArgsTo_cons (evalTo_var hch)
          (evalArgsTo_cons (evalTo_var hsb) evalArgsTo_nil))) res hf hBr
    · have hne : ¬ ((0 : F) = 1) := by decide
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        hne, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      have h10 : decide ((1 : F) ≠ 0) = true := by decide
      simpa [leftD, rightD, h10] using
        (evalTo_tuple (evalArgsTo_cons (evalTo_var hsb)
          (evalArgsTo_cons (evalTo_var hch) evalArgsTo_nil))) res hf hBr
  have body := step_let_tuple2 (hmatch rfl rfl rfl) body
  obtain ⟨compV, m1, bs1, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vsP, mP, hAP, hFP⟩ := hC1.call_inv
  obtain ⟨vInit, vsP1, mInit, rfl, hInitE, hAP1⟩ := hAP.cons_inv
  obtain ⟨vsI, mI, hAI, hFI⟩ := hInitE.call_inv
  obtain ⟨rfl, hmI⟩ := (evalArgsTo_cons (evalTo_var (n := "is_root") rfl) evalArgsTo_nil) vsI mI hAI
  subst mI
  simp only [instanceName_plain_some] at hFI
  obtain ⟨hRoot01, rfl, hmInit⟩ := b2m_node_init_eval_sound hFI
  subst mInit
  obtain ⟨rfl, hmP⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "l_u") rfl)
      (evalArgsTo_cons (evalTo_var (n := "r_u") rfl) evalArgsTo_nil)) vsP1 mP hAP1
  subst mP
  simp only [instanceName_plain_some] at hFP
  obtain ⟨rfl, hm1⟩ := compress_pair_eval_sound hFP
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1
  obtain ⟨_, m2, bs2, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨rfl, hm2'⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "computed") rfl)
      (evalArgsTo_cons (evalTo_var (n := "parent_u") rfl) evalArgsTo_nil)) vs2 m2' hA2
  subst m2'
  simp only [instanceName_plain_some] at hF2
  obtain ⟨hEqDig, rfl, hm2⟩ := digest_eq_constrain_eval_sound hF2
  subst m2
  rw [matchPattern_wildcard] at hM2; cases hM2
  obtain ⟨rfl, rfl⟩ := evalTo_lit 1 r h' body
  refine ⟨hR01, hRoot01, ?_, rfl, rfl⟩
  rw [← hEqDig]
  by_cases hr : isRightF ≠ 0 <;> simp [leftD, rightD, hr] <;> rfl

/-- Pure predicate asserting bytes `0..6` of a buffer form a valid finite-only `Ix.TensorBlobV1`
(`0xE9 14`, `IxVersion.current = [0x00, 0x06]`, `finiteOnly = 1`, `canonicalQNaNOnly = 1`) wire header. -/
def ValidTensorBlobV1Header (bytes : ByteArray) : Prop :=
  byteOrZero bytes 0 = 0xE9 ∧
  byteOrZero bytes 1 = 0x14 ∧
  byteOrZero bytes 2 = Ix.IxVersion.current.major ∧
  byteOrZero bytes 3 = Ix.IxVersion.current.minor ∧
  (Ix.TensorBlobV1.DType.ofCode? (byteOrZero bytes 4)).isSome ∧
  (byteOrZero bytes 5 &&& Ix.TensorBlobV1.flagFiniteOnly) ≠ 0 ∧
  (byteOrZero bytes 5 &&& Ix.TensorBlobV1.flagCanonicalQNaNOnly) ≠ 0 ∧
  (byteOrZero bytes 5 &&& Ix.TensorBlobV1.flagReservedMask) = 0 ∧
  (byteOrZero bytes 6).toNat ≤ Ix.TensorBlobV1.maxRank

/-- Exact `EvalFn` soundness of `B2M16::check_tensor_blob_v1_header`. -/
theorem check_tensor_blob_v1_header_eval_sound {bytes : ByteArray} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::check_tensor_blob_v1_header" [u64Val (word64 bytes 0)] h r h') :
    ValidTensorBlobV1Header bytes ∧ r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_check_tensor_blob_v1_header (by decide +kernel) ev
  dsimp only [Emitted.B2M16.check_tensor_blob_v1_header] at body
  simp only [List.map, List.zip, List.zipWith] at body
  have hw0Val : u64Val (word64 bytes 0) =
      .tuple [u8Val (byteOrZero bytes 0), u8Val (byteOrZero bytes 1),
              u8Val (byteOrZero bytes 2), u8Val (byteOrZero bytes 3),
              u8Val (byteOrZero bytes 4), u8Val (byteOrZero bytes 5),
              u8Val (byteOrZero bytes 6), u8Val (byteOrZero bytes 7)] := by
    rw [word64_eq_packU64]
    exact packU64_u64Val (byteOrZero bytes 0).toNat_lt (byteOrZero bytes 1).toNat_lt
      (byteOrZero bytes 2).toNat_lt (byteOrZero bytes 3).toNat_lt
      (byteOrZero bytes 4).toNat_lt (byteOrZero bytes 5).toNat_lt
      (byteOrZero bytes 6).toNat_lt (byteOrZero bytes 7).toNat_lt
  rw [hw0Val] at body
  -- Magic + version bytes [0xE9, 0x14, 0x00, 0x06]
  obtain ⟨e0, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "word0") rfl) rfl) (evalTo_lit 233) body
  obtain ⟨e1, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "word0") rfl) rfl) (evalTo_lit 20) body
  obtain ⟨e2, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "word0") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨e3, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "word0") rfl) rfl) (evalTo_lit 6) body
  have h0 : byteOrZero bytes 0 = 0xE9 := UInt8.toNat_inj.mp (natCast_inj (lt_trans (UInt8.toNat_lt _) (by decide)) (by decide) e0)
  have h1 : byteOrZero bytes 1 = 0x14 := UInt8.toNat_inj.mp (natCast_inj (lt_trans (UInt8.toNat_lt _) (by decide)) (by decide) e1)
  have h2 : byteOrZero bytes 2 = 0x00 := UInt8.toNat_inj.mp (natCast_inj (lt_trans (UInt8.toNat_lt _) (by decide)) (by decide) e2)
  have h3 : byteOrZero bytes 3 = 0x06 := UInt8.toNat_inj.mp (natCast_inj (lt_trans (UInt8.toNat_lt _) (by decide)) (by decide) e3)
  -- Helper: invert `let nm = UInt8::raw_bit_decomposition(word0[idx]); rest`
  have stepBits : ∀ {locs : Environment F Nat} {nm : String} {k : Nat} {bk : UInt8}
      {rest : Generic.Expr F} {res : SourceValue F} {hr : Heap F},
      locs.find? (·.1 == "word0") = some ("word0", .tuple [
        u8Val (byteOrZero bytes 0), u8Val (byteOrZero bytes 1),
        u8Val (byteOrZero bytes 2), u8Val (byteOrZero bytes 3),
        u8Val (byteOrZero bytes 4), u8Val (byteOrZero bytes 5),
        u8Val (byteOrZero bytes 6), u8Val (byteOrZero bytes 7)]) →
      [u8Val (byteOrZero bytes 0), u8Val (byteOrZero bytes 1),
       u8Val (byteOrZero bytes 2), u8Val (byteOrZero bytes 3),
       u8Val (byteOrZero bytes 4), u8Val (byteOrZero bytes 5),
       u8Val (byteOrZero bytes 6), u8Val (byteOrZero bytes 7)][k]? = some (u8Val bk) →
      EvalExpr W [] locs
        (.letValue (.bind nm) (.call "UInt8::raw_bit_decomposition" (some []) [.index (.var "word0") k]) rest)
        h res hr →
      EvalExpr W [] ((nm, .tuple [
        .field (((bk.toNat / 2 ^ 0) % 2 : Nat) : F), .field (((bk.toNat / 2 ^ 1) % 2 : Nat) : F),
        .field (((bk.toNat / 2 ^ 2) % 2 : Nat) : F), .field (((bk.toNat / 2 ^ 3) % 2 : Nat) : F),
        .field (((bk.toNat / 2 ^ 4) % 2 : Nat) : F), .field (((bk.toNat / 2 ^ 5) % 2 : Nat) : F),
        .field (((bk.toNat / 2 ^ 6) % 2 : Nat) : F), .field (((bk.toNat / 2 ^ 7) % 2 : Nat) : F)]) :: locs)
        rest h res hr := by
    intro locs nm k bk rest res hr hw hk ev'
    obtain ⟨v, m, bs, hC, hM, bdy⟩ := ev'.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨rfl, hm'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var hw) hk) evalArgsTo_nil) vs m' hA
    subst m'
    simp only [instanceName_plain_some] at hF
    obtain ⟨row, hLook, hVal, hm⟩ := evalFn_map_lookup_inv rawBitDecomp_not_fn hF
    subst m
    obtain ⟨an, ha256, haEq, hBits⟩ := lookup_rawBitDecomp_inv hLook
    have han : an = bk.toNat :=
      natCast_inj (lt_trans ha256 (by decide)) (lt_trans bk.toNat_lt (by decide)) (Value.field.inj haEq).symm
    subst han
    rw [hVal, hBits, matchPattern_bind] at hM; cases hM
    exact bdy
  -- dtype (byte 4)
  have body := stepBits (nm := "db") (k := 4) rfl rfl body
  obtain ⟨db5, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "db") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨db6, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "db") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨db7, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "db") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨db3c, body⟩ := step_assertEq
    (evalTo_mul (evalTo_index (evalTo_var (n := "db") rfl) rfl)
      (evalTo_add (evalTo_add (evalTo_add
        (evalTo_index (evalTo_var (n := "db") rfl) rfl)
        (evalTo_index (evalTo_var (n := "db") rfl) rfl))
        (evalTo_index (evalTo_var (n := "db") rfl) rfl))
        (evalTo_index (evalTo_var (n := "db") rfl) rfl)))
    (evalTo_lit 0) body
  have body := step_let_bind (nm := "db01")
    (evalTo_mul (evalTo_index (evalTo_var (n := "db") rfl) rfl)
      (evalTo_index (evalTo_var (n := "db") rfl) rfl)) body
  obtain ⟨db4c, body⟩ := step_assertEq
    (evalTo_mul (evalTo_index (evalTo_var (n := "db") rfl) rfl)
      (evalTo_add (evalTo_index (evalTo_var (n := "db") rfl) rfl) (evalTo_var (n := "db01") rfl)))
    (evalTo_lit 0) body
  have body := step_let_bind (nm := "dz01")
    (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "db") rfl) rfl))
      (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "db") rfl) rfl))) body
  have body := step_let_bind (nm := "dz23")
    (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "db") rfl) rfl))
      (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "db") rfl) rfl))) body
  have body := step_let_bind (nm := "dz03")
    (evalTo_mul (evalTo_var (n := "dz01") rfl) (evalTo_var (n := "dz23") rfl)) body
  obtain ⟨dbnz, body⟩ := step_assertEq
    (evalTo_mul (evalTo_var (n := "dz03") rfl)
      (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "db") rfl) rfl)))
    (evalTo_lit 0) body
  -- flags (byte 5)
  have body := stepBits (nm := "fb") (k := 5) rfl rfl body
  obtain ⟨fb0, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "fb") rfl) rfl) (evalTo_lit 1) body
  obtain ⟨fb1, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "fb") rfl) rfl) (evalTo_lit 1) body
  obtain ⟨fb3, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "fb") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨fb4, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "fb") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨fb5, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "fb") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨fb6, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "fb") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨fb7, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "fb") rfl) rfl) (evalTo_lit 0) body
  -- rank (byte 6)
  have body := stepBits (nm := "rb") (k := 6) rfl rfl body
  obtain ⟨rb4, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "rb") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨rb5, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "rb") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨rb6, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "rb") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨rb7, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "rb") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨rb3c, body⟩ := step_assertEq
    (evalTo_mul (evalTo_index (evalTo_var (n := "rb") rfl) rfl)
      (evalTo_add (evalTo_add
        (evalTo_index (evalTo_var (n := "rb") rfl) rfl)
        (evalTo_index (evalTo_var (n := "rb") rfl) rfl))
        (evalTo_index (evalTo_var (n := "rb") rfl) rfl)))
    (evalTo_lit 0) body
  -- let _ = UInt8::from_field(word0[7]); 1
  obtain ⟨_, m7, bs7, hC7, hM7, body⟩ := body.letValue_inv
  obtain ⟨vs7, m7', hA7, hF7⟩ := hC7.call_inv
  obtain ⟨rfl, hm7'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var (n := "word0") rfl) rfl) evalArgsTo_nil) vs7 m7' hA7
  subst m7'
  simp only [instanceName_plain_some] at hF7
  obtain ⟨_, _, rfl, hm7⟩ := u8_from_field_eval_sound hF7
  subst m7
  rw [matchPattern_wildcard] at hM7; cases hM7
  obtain ⟨rfl, rfl⟩ := evalTo_lit 1 r h' body
  -- Discharge dtype, flags, rank facts from exact bit equations
  have hmod := modulus_eq
  have hdtype : (Ix.TensorBlobV1.DType.ofCode? (byteOrZero bytes 4)).isSome := by
    set d := (byteOrZero bytes 4).toNat
    have hdlt : d < 256 := UInt8.toNat_lt _
    have h5 : d / 32 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [d] using db5)
    have h6 : d / 64 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [d] using db6)
    have h7 : d / 128 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [d] using db7)
    have hd32 : d < 32 := by
      have hdec := byte_bit_decomp d hdlt
      have := Nat.mod_lt d (by decide : 0 < 2)
      have := Nat.mod_lt (d / 2) (by decide : 0 < 2)
      have := Nat.mod_lt (d / 4) (by decide : 0 < 2)
      have := Nat.mod_lt (d / 8) (by decide : 0 < 2)
      have := Nat.mod_lt (d / 16) (by decide : 0 < 2)
      linarith
    have hbyte_eq : byteOrZero bytes 4 = UInt8.ofNat d := by
      apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hdlt]
    rw [hbyte_eq]
    interval_cases d
    all_goals first
      | decide
      | (simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.cast_zero, Nat.cast_one,
          add_zero, zero_add, sub_zero, sub_self, mul_zero, zero_mul, mul_one, one_mul] at db3c db4c dbnz
         first
         | exact absurd db3c (by decide)
         | exact absurd db4c (by decide)
         | exact absurd dbnz (by decide))
  have hflags : (byteOrZero bytes 5 &&& Ix.TensorBlobV1.flagFiniteOnly) ≠ 0 ∧
      (byteOrZero bytes 5 &&& Ix.TensorBlobV1.flagCanonicalQNaNOnly) ≠ 0 ∧
      (byteOrZero bytes 5 &&& Ix.TensorBlobV1.flagReservedMask) = 0 := by
    set fl := (byteOrZero bytes 5).toNat
    have hfllt : fl < 256 := UInt8.toNat_lt _
    have hf0 : fl % 2 = 1 := natCast_inj (by omega) (by decide) (by simpa [fl] using fb0)
    have hf1 : fl / 2 % 2 = 1 := natCast_inj (by omega) (by decide) (by simpa [fl] using fb1)
    have hf3 : fl / 8 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [fl] using fb3)
    have hf4 : fl / 16 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [fl] using fb4)
    have hf5 : fl / 32 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [fl] using fb5)
    have hf6 : fl / 64 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [fl] using fb6)
    have hf7 : fl / 128 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [fl] using fb7)
    have hfl8 : fl < 8 := by
      have hdec := byte_bit_decomp fl hfllt
      have := Nat.mod_lt fl (by decide : 0 < 2)
      have := Nat.mod_lt (fl / 2) (by decide : 0 < 2)
      have := Nat.mod_lt (fl / 4) (by decide : 0 < 2)
      linarith
    have hbyte_eq : byteOrZero bytes 5 = UInt8.ofNat fl := by
      apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hfllt]
    rw [hbyte_eq]
    have hflCases : fl = 3 ∨ fl = 7 := by omega
    rcases hflCases with hfl | hfl <;> (rw [hfl]; decide)
  have hrank : (byteOrZero bytes 6).toNat ≤ Ix.TensorBlobV1.maxRank := by
    set rk := (byteOrZero bytes 6).toNat
    have hrklt : rk < 256 := UInt8.toNat_lt _
    have hr4 : rk / 16 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [rk] using rb4)
    have hr5 : rk / 32 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [rk] using rb5)
    have hr6 : rk / 64 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [rk] using rb6)
    have hr7 : rk / 128 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [rk] using rb7)
    have hrk16 : rk < 16 := by
      have hdec := byte_bit_decomp rk hrklt
      have := Nat.mod_lt rk (by decide : 0 < 2)
      have := Nat.mod_lt (rk / 2) (by decide : 0 < 2)
      have := Nat.mod_lt (rk / 4) (by decide : 0 < 2)
      have := Nat.mod_lt (rk / 8) (by decide : 0 < 2)
      linarith
    change rk ≤ 8
    by_cases hlt8 : rk < 8
    · omega
    · have hr3 : rk / 8 % 2 = 1 := by omega
      have hrb3 : ((((rk / 8 % 2 : Nat) : F)) *
          ((((rk % 2 : Nat) : F) + ((rk / 2 % 2 : Nat) : F)) + ((rk / 4 % 2 : Nat) : F))) = 0 := by
        simpa [rk] using rb3c
      rw [hr3, Nat.cast_one, one_mul] at hrb3
      have hsumZ : (rk % 2) + (rk / 2 % 2) + (rk / 4 % 2) = 0 := by
        apply natCast_inj (by omega) (by decide)
        push_cast; exact hrb3
      have hdec := byte_bit_decomp rk hrklt
      omega
  exact ⟨⟨h0, h1, h2, h3, hdtype, hflags.1, hflags.2.1, hflags.2.2, hrank⟩, rfl, rfl⟩

/-- **Untrusted-Committer `EvalFn` Soundness of `B2M16::verify_tensor_blob_v1_single_block` (`P1-3.A`, `P1-3.B`)**:
for ANY arbitrary untrusted 128-byte block `m : Block` and `lenF : F`, proves there EXISTS a real
`wire : ByteArray` (`wire.size ≤ 128`, `lenF = wire.size`, `m = bytesBlock wire 0`) with a valid
finite-only `TensorBlobV1` header whose exact `Ix.Address.B2M16.root wire = root64`! -/
theorem verify_tensor_blob_v1_single_block_untrusted_eval_sound {root64 : Digest64} {m : Block}
    {lenF : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "B2M16::verify_tensor_blob_v1_single_block"
      [digestVal root64, blockVal m, .field lenF] h r h') :
    ∃ wire : ByteArray,
      wire.size ≤ 128 ∧
      lenF = (wire.size : F) ∧
      m = bytesBlock wire 0 ∧
      ValidTensorBlobV1Header wire ∧
      Ix.Address.B2M16.root wire = root64 ∧
      r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_tensor_blob_v1_single_block (by decide +kernel) ev
  dsimp only [Emitted.B2M16.verify_tensor_blob_v1_single_block] at body
  simp only [List.map, List.zip, List.zipWith] at body
  obtain ⟨_, m0, bs0, hC0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hA0, hF0⟩ := hC0.call_inv
  obtain ⟨rfl, hm0'⟩ :=
    (evalArgsTo_cons (evalTo_index (evalTo_var (n := "block0") rfl) rfl) evalArgsTo_nil) vs0 m0' hA0
  subst m0'
  simp only [instanceName_plain_some] at hF0
  have hF0_save : EvalFn W "B2M16::check_tensor_blob_v1_header" [u64Val m.m0] h _ m0 := hF0
  have hHdrM0 : m.m0 = word64 (blockPrefixBytes m 128) 0 := by
    have := block_zero_pad_eq_bytesBlock m 128 (by omega) (fun k _ hk => by omega)
    exact congrArg (fun b : Block => b.m0) this
  rw [hHdrM0] at hF0
  obtain ⟨_, rfl, hm0⟩ := check_tensor_blob_v1_header_eval_sound hF0
  subst m0
  rw [matchPattern_wildcard] at hM0; cases hM0
  obtain ⟨vs1, m1', hA1, hF1⟩ := body.call_inv
  obtain ⟨rfl, hm1'⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "root64") rfl)
    (evalArgsTo_cons (evalTo_var (n := "block0") rfl)
    (evalArgsTo_cons
      (evalTo_array (vs := (u64Bytes 0).map u8Val)
        (evalArgsTo_cons (evalTo_lit 0) (evalArgsTo_cons (evalTo_lit 0)
        (evalArgsTo_cons (evalTo_lit 0) (evalArgsTo_cons (evalTo_lit 0)
        (evalArgsTo_cons (evalTo_lit 0) (evalArgsTo_cons (evalTo_lit 0)
        (evalArgsTo_cons (evalTo_lit 0) (evalArgsTo_cons (evalTo_lit 0) evalArgsTo_nil)))))))))
    (evalArgsTo_cons (evalTo_var (n := "len_byte") rfl)
    (evalArgsTo_cons (evalTo_lit 1) evalArgsTo_nil))))) vs1 m1' hA1
  subst m1'
  simp only [instanceName_plain_some] at hF1
  obtain ⟨wire, hle128, hlenEq, hmEqWire, _, hRootEq, rfl, rfl⟩ :=
    verify_leaf_single_block_untrusted_eval_sound hF1
  have h10 : decide ((1 : F) ≠ 0) = true := by decide
  rw [h10] at hRootEq
  have hRoot : Ix.Address.B2M16.root wire = root64 := by
    rw [b2m16_root_single_chunk wire (by unfold chunkSize; omega), hRootEq]
  have hm0Wire : m.m0 = word64 wire 0 := congrArg (fun b : Block => b.m0) hmEqWire
  rw [hm0Wire] at hF0_save
  obtain ⟨hHdr, _, _⟩ := check_tensor_blob_v1_header_eval_sound hF0_save
  exact ⟨wire, hle128, hlenEq, hmEqWire, hHdr, hRoot, rfl, rfl⟩

/-- Exact `EvalFn` soundness of `B2M16::verify_tensor_blob_v1_single_block`. -/
theorem verify_tensor_blob_v1_single_block_eval_sound {root64 : Digest64} {wire : ByteArray}
    {lenF : F} {r : SourceValue F} {h h' : Heap F}
    (hlenEq : lenF = (wire.size : F)) (hlenLt : wire.size < 256)
    (ev : EvalFn W "B2M16::verify_tensor_blob_v1_single_block"
      [digestVal root64, blockVal (bytesBlock wire 0), .field lenF] h r h') :
    wire.size ≤ 128 ∧ ValidTensorBlobV1Header wire ∧
    Ix.Address.B2M16.root wire = root64 ∧ r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_tensor_blob_v1_single_block (by decide +kernel) ev
  dsimp only [Emitted.B2M16.verify_tensor_blob_v1_single_block] at body
  simp only [List.map, List.zip, List.zipWith] at body
  obtain ⟨_, m0, bs0, hC0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hA0, hF0⟩ := hC0.call_inv
  obtain ⟨rfl, hm0'⟩ :=
    (evalArgsTo_cons (evalTo_index (evalTo_var (n := "block0") rfl) rfl) evalArgsTo_nil) vs0 m0' hA0
  subst m0'
  simp only [instanceName_plain_some] at hF0
  obtain ⟨hHdr, rfl, hm0⟩ := check_tensor_blob_v1_header_eval_sound hF0
  subst m0
  rw [matchPattern_wildcard] at hM0; cases hM0
  obtain ⟨vs1, m1', hA1, hF1⟩ := body.call_inv
  obtain ⟨rfl, hm1'⟩ :=
    (evalArgsTo_cons (evalTo_var (n := "root64") rfl)
    (evalArgsTo_cons (evalTo_var (n := "block0") rfl)
    (evalArgsTo_cons
      (evalTo_array (vs := (u64Bytes 0).map u8Val)
        (evalArgsTo_cons (evalTo_lit 0) (evalArgsTo_cons (evalTo_lit 0)
        (evalArgsTo_cons (evalTo_lit 0) (evalArgsTo_cons (evalTo_lit 0)
        (evalArgsTo_cons (evalTo_lit 0) (evalArgsTo_cons (evalTo_lit 0)
        (evalArgsTo_cons (evalTo_lit 0) (evalArgsTo_cons (evalTo_lit 0) evalArgsTo_nil)))))))))
    (evalArgsTo_cons (evalTo_var (n := "len_byte") rfl)
    (evalArgsTo_cons (evalTo_lit 1) evalArgsTo_nil))))) vs1 m1' hA1
  subst m1'
  simp only [instanceName_plain_some] at hF1
  obtain ⟨hle128, _, hRootEq, rfl, rfl⟩ := verify_leaf_single_block_eval_sound hlenEq hlenLt hF1
  have h10 : decide ((1 : F) ≠ 0) = true := by decide
  rw [h10] at hRootEq
  have hRoot : Ix.Address.B2M16.root wire = root64 := by
    rw [b2m16_root_single_chunk wire (by unfold chunkSize; omega), hRootEq]
  exact ⟨hle128, hHdr, hRoot, rfl, rfl⟩

/-! ## Section 4: Headline Multi-Block & Merkle-Path AIR Soundness Theorems -/

/-- One Merkle inclusion path step from child to parent. -/
structure MerkleStep where
  sibling : Digest64
  isRight : Bool
  isRoot : Bool
  deriving BEq, DecidableEq

/-- Pure Lean `Ix.Address.B2M16` Merkle root computation from a leaf CV and path. -/
def evalMerklePath (cv : Digest64) : List MerkleStep → Digest64
  | [] => cv
  | step :: rest =>
    let parent :=
      if step.isRight then Ix.Address.B2M16.hashNode step.sibling cv step.isRoot
      else Ix.Address.B2M16.hashNode cv step.sibling step.isRoot
    evalMerklePath parent rest

/-- Canonical pointer-free entry encoding for a single `SourceValue F`. -/
def entryValue (v : SourceValue F) : Value F :=
  v.mapAddress (fun _ => 0)

/-- Helper lifting `Optimized.GenericArtifact.check_sound` to `EvalFn` for a `Digest64` output. -/
theorem genericArtifact_check_sound_digest {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {name : String} {args : List (SourceValue F)} {outD : Digest64}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨name, wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some (entryValue (digestVal outD))) :
    ∃ heap, EvalFn source.world name args [] (digestVal outD) heap := by
  obtain ⟨value, heap, ⟨_, heap', hev⟩, hrep⟩ :=
    compiled.check_sound checked arguments decoded
  have hrepU64 : ∀ {rom' : ROM F} {v : SourceValue F} {w : UInt64},
      Represents rom' heap v (entryValue (u64Val w)) → v = u64Val w := by
    intro rom' v w h
    have hmap : entryValue (u64Val w) = Value.tuple (((u64Bytes w).map fun b => (b.toNat : F)).map Value.field) := by
      simp [entryValue, u64Val, u8Val, Value.mapAddress, List.map_map, Function.comp_def]
    rw [hmap] at h
    have hv := represents_tuple_fields_inv h
    rw [hv]; simp [u64Val, u8Val, List.map_map, Function.comp_def]
  have hrepD : value = digestVal outD := by
    have hmapD : entryValue (digestVal outD) =
        Value.tuple [entryValue (u64Val outD.w0), entryValue (u64Val outD.w1),
          entryValue (u64Val outD.w2), entryValue (u64Val outD.w3),
          entryValue (u64Val outD.w4), entryValue (u64Val outD.w5),
          entryValue (u64Val outD.w6), entryValue (u64Val outD.w7)] := by
      simp [entryValue, digestVal, Value.mapAddress]
    rw [hmapD] at hrep
    cases hrep with
    | tuple items =>
      cases items with | cons h0 t0 =>
      cases t0 with | cons h1 t1 =>
      cases t1 with | cons h2 t2 =>
      cases t2 with | cons h3 t3 =>
      cases t3 with | cons h4 t4 =>
      cases t4 with | cons h5 t5 =>
      cases t5 with | cons h6 t6 =>
      cases t6 with | cons h7 t7 =>
      cases t7
      rw [hrepU64 h0, hrepU64 h1, hrepU64 h2, hrepU64 h3,
          hrepU64 h4, hrepU64 h5, hrepU64 h6, hrepU64 h7]
      rfl
  subst hrepD
  exact ⟨heap', hev⟩

/-- Chained AIR trace for `n` full 128-byte non-final leaf blocks starting at `(hIn, blockIdx, tLo)`. -/
def ChainedFullBlocksTrace {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    (chunk : ByteArray) : Digest64 → Nat → UInt64 → Nat → Digest64 → Prop
  | hIn, _, _, 0, hOut => hIn = hOut
  | hIn, blkIdx, tLo, n + 1, hOut =>
    ∃ (hMid : Digest64) (rom : WireROM F) (wires : List (WireValue F))
      (output : WireValue F) (rows : List (Circuit.Row F)),
      compiled.artifact.check rom ⟨"B2M16::leaf_block_step", wires, output⟩ rows = .ok () ∧
      DecodesValues specialized.program.enums wires
        (entryValues [digestVal hIn, blockVal (bytesBlock chunk (128 * blkIdx)),
          u64Val (tLo + 128), .field 0]) ∧
      output.decode specialized.program.enums = some (entryValue (digestVal hMid)) ∧
      ChainedFullBlocksTrace compiled chunk hMid (blkIdx + 1) (tLo + 128) n hOut

private theorem digestVal_inj {d1 d2 : Digest64} (hEq : digestVal d1 = digestVal d2) : d1 = d2 := by
  have injW : ∀ w1 w2 : UInt64, u64Val w1 = u64Val w2 → w1 = w2 := by
    intro w1 w2 hw
    have htu := Value.tuple.inj hw
    simp only [u64Bytes, u8Val, List.map_cons, List.map_nil, List.cons.injEq,
      Value.field.injEq, and_true] at htu
    rcases htu with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    have fix : ∀ u v : UInt8, (u.toNat : F) = (v.toNat : F) → u.toNat = v.toNat := fun u v h =>
      natCast_inj (lt_trans u.toNat_lt (by decide)) (lt_trans v.toNat_lt (by decide)) h
    have c0 := fix _ _ b0; have c1 := fix _ _ b1; have c2 := fix _ _ b2; have c3 := fix _ _ b3
    have c4 := fix _ _ b4; have c5 := fix _ _ b5; have c6 := fix _ _ b6; have c7 := fix _ _ b7
    apply UInt64.toNat_inj.mp
    rw [u64_toNat_decomp w1, u64_toNat_decomp w2, c0, c1, c2, c3, c4, c5, c6, c7]
  have htu := Value.tuple.inj hEq
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at htu
  rcases htu with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
  cases d1; cases d2
  simp only at w0 w1 w2 w3 w4 w5 w6 w7
  rw [injW _ _ w0, injW _ _ w1, injW _ _ w2, injW _ _ w3,
      injW _ _ w4, injW _ _ w5, injW _ _ w6, injW _ _ w7]

private theorem chainedFullBlocks_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    (chunk : ByteArray) (hIn : Digest64) (blkIdx : Nat) (tLo : UInt64) (n : Nat) (hOut : Digest64)
    (hsmall : tLo.toNat + 128 * n < 2 ^ 64)
    (htrace : ChainedFullBlocksTrace compiled chunk hIn blkIdx tLo n hOut) :
    (chainBlocks hIn (fun i => bytesBlock chunk (128 * i)) tLo 0 blkIdx n).1 = hOut ∧
    (chainBlocks hIn (fun i => bytesBlock chunk (128 * i)) tLo 0 blkIdx n).2.1 = tLo + (128 * n).toUInt64 ∧
    (chainBlocks hIn (fun i => bytesBlock chunk (128 * i)) tLo 0 blkIdx n).2.2 = 0 := by
  induction n generalizing hIn blkIdx tLo with
  | zero =>
    simp only [ChainedFullBlocksTrace] at htrace
    subst htrace
    simp [chainBlocks]
  | succ n ih =>
    obtain ⟨hMid, rom, wires, output, rows, hchk, hargs, hdec, hrest⟩ := htrace
    obtain ⟨_, hev⟩ := genericArtifact_check_sound_digest compiled hchk hargs hdec
    obtain ⟨_, _, hDigVal, _⟩ := leaf_block_step_eval_sound hev
    have h0false : decide ((0 : F) ≠ 0) = false := by decide
    rw [h0false] at hDigVal
    have hMidEq : hMid = Ix.Crypto.Blake2b512.compress hIn (bytesBlock chunk (128 * blkIdx)) (tLo + 128) 0 false :=
      digestVal_inj hDigVal
    subst hMidEq
    have h128 : (128 : UInt64).toNat = 128 := rfl
    have ht128 : (tLo + 128).toNat = tLo.toNat + 128 := by
      rw [UInt64.toNat_add, h128, Nat.mod_eq_of_lt (by omega)]
    rw [chainBlocks_step hIn _ tLo blkIdx n (by omega)]
    obtain ⟨h1, h2, h3⟩ := ih _ (blkIdx + 1) (tLo + 128) (by omega) hrest
    refine ⟨h1, ?_, h3⟩
    rw [h2]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat', h128]
    have hlt1 : 128 * n < 2 ^ 64 := by omega
    have hlt2 : 128 * (n + 1) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Complete multi-block (`0 ≤ L ≤ 16,384` bytes) `IxB2mLeaf` AIR trace predicate:
runs `B2M16::leaf_init` followed by `numFull` non-final `leaf_block_step`s and 1 final `leaf_block_step`. -/
def ChainedLeafTrace {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    (idx : UInt64) (isRoot : Bool) (chunk : ByteArray) (leafCv : Digest64) : Prop :=
  let len32 := chunk.size.toUInt32
  let numFull := if chunk.size = 0 then 0 else (chunk.size - 1) / 128
  ∃ (h0 hPre : Digest64)
    (rom0 : WireROM F) (wires0 : List (WireValue F)) (out0 : WireValue F) (rows0 : List (Circuit.Row F))
    (romF : WireROM F) (wiresF : List (WireValue F)) (outF : WireValue F) (rowsF : List (Circuit.Row F)),
    compiled.artifact.check rom0 ⟨"B2M16::leaf_init", wires0, out0⟩ rows0 = .ok () ∧
    DecodesValues specialized.program.enums wires0
      (entryValues [u64Val idx,
        .tuple [u8Val len32.toUInt8, u8Val (len32 >>> 8).toUInt8,
                u8Val (len32 >>> 16).toUInt8, u8Val (len32 >>> 24).toUInt8],
        .field (if isRoot then 1 else 0)]) ∧
    out0.decode specialized.program.enums = some (entryValue (digestVal h0)) ∧
    ChainedFullBlocksTrace compiled chunk h0 0 0 numFull hPre ∧
    compiled.artifact.check romF ⟨"B2M16::leaf_block_step", wiresF, outF⟩ rowsF = .ok () ∧
    DecodesValues specialized.program.enums wiresF
      (entryValues [digestVal hPre, blockVal (bytesBlock chunk (128 * numFull)),
        u64Val chunk.size.toUInt64, .field 1]) ∧
    outF.decode specialized.program.enums = some (entryValue (digestVal leafCv))

/-- Chained AIR trace for an arbitrary-depth `B2M16` Merkle inclusion path via `B2M16::verify_merkle_step`. -/
def ChainedMerklePathTrace {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    Digest64 → List MerkleStep → Digest64 → Prop
  | cv, [], root64 => cv = root64
  | cv, step :: rest, root64 =>
    ∃ (parentCv : Digest64) (rom : WireROM F) (wires : List (WireValue F))
      (output : WireValue F) (rows : List (Circuit.Row F)),
      compiled.artifact.check rom ⟨"B2M16::verify_merkle_step", wires, output⟩ rows = .ok () ∧
      DecodesValues specialized.program.enums wires
        (entryValues [digestVal parentCv, digestVal cv, digestVal step.sibling,
          .field (if step.isRight then 1 else 0), .field (if step.isRoot then 1 else 0)]) ∧
      output.decode specialized.program.enums = some (.field 1) ∧
      ChainedMerklePathTrace compiled parentCv rest root64

/-- Soundness of multi-block (`0 ≤ L ≤ 16,384`) `ChainedLeafTrace`: matches `Ix.Address.B2M16.hashLeaf`
bit-for-bit! -/
theorem chainedLeafTrace_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {idx : UInt64} {isRoot : Bool} {chunk : ByteArray} {leafCv : Digest64}
    (hlen : chunk.size ≤ chunkSize)
    (htrace : ChainedLeafTrace compiled idx isRoot chunk leafCv) :
    Ix.Address.B2M16.hashLeaf chunk idx isRoot = leafCv := by
  obtain ⟨h0, hPre, rom0, wires0, out0, rows0, romF, wiresF, outF, rowsF,
    hchk0, hargs0, hdec0, hfull, hchkF, hargsF, hdecF⟩ := htrace
  obtain ⟨_, hev0⟩ := genericArtifact_check_sound_digest compiled hchk0 hargs0 hdec0
  obtain ⟨_, h0EqV, _⟩ := leaf_init_eval_sound hev0
  have hBoolDec : decide ((if isRoot then (1 : F) else 0) ≠ 0) = isRoot := by
    cases isRoot <;> decide
  rw [hBoolDec] at h0EqV
  have h0Eq : h0 = initState512 (leafSalt idx chunk.size.toUInt32 isRoot) DomainTag.ixB2mLeaf.personal :=
    digestVal_inj h0EqV
  subst h0Eq
  obtain ⟨_, hevF⟩ := genericArtifact_check_sound_digest compiled hchkF hargsF hdecF
  obtain ⟨_, _, hFEqV, _⟩ := leaf_block_step_eval_sound hevF
  have h10 : decide ((1 : F) ≠ 0) = true := by decide
  rw [h10] at hFEqV
  have hLeafEq : leafCv = Ix.Crypto.Blake2b512.compress hPre
      (bytesBlock chunk (128 * (if chunk.size = 0 then 0 else (chunk.size - 1) / 128)))
      chunk.size.toUInt64 0 true := digestVal_inj hFEqV
  subst hLeafEq
  unfold Ix.Address.B2M16.hashLeaf hashWithSaltPersonal hashWithInit hashBlocksFrom
  by_cases hz : chunk.size = 0
  · simp only [hz, ↓reduceIte, Nat.mul_zero] at hfull ⊢
    simp only [ChainedFullBlocksTrace] at hfull
    subst hfull
    have hzero : bytesBlock chunk 0 = Block.zero := by
      have hboz : ∀ i, byteOrZero chunk i = 0 := fun i => by simp [byteOrZero, hz]
      have hw0 : ∀ i, word64 chunk i = 0 := fun i => by simp [word64, hboz]
      simp [bytesBlock, Block.zero, hw0]
    rw [hzero]; rfl
  · simp only [hz, ↓reduceIte] at hfull ⊢
    set numFull := (chunk.size - 1) / 128
    have hsmall : (0 : UInt64).toNat + 128 * numFull < 2 ^ 64 := by
      have h0n : (0 : UInt64).toNat = 0 := rfl
      unfold chunkSize at hlen; omega
    obtain ⟨hc1, hc2, hc3⟩ := chainedFullBlocks_sound compiled chunk _ 0 0 numFull hPre hsmall hfull
    have hchainEq : chainBlocks (initState512 (leafSalt idx chunk.size.toUInt32 isRoot) DomainTag.ixB2mLeaf.personal)
        (fun i => bytesBlock chunk (128 * i)) 0 0 0 numFull = (hPre, (128 * numFull).toUInt64, 0) := by
      cases hcb : chainBlocks (initState512 (leafSalt idx chunk.size.toUInt32 isRoot) DomainTag.ixB2mLeaf.personal)
          (fun i => bytesBlock chunk (128 * i)) 0 0 0 numFull with
      | mk ha hb =>
        cases hb with | mk tL tH =>
        rw [hcb] at hc1 hc2 hc3
        simp only [UInt64.zero_add] at hc1 hc2 hc3
        subst hc1 hc2 hc3; rfl
    rw [hchainEq]
    simp only [addCounter]
    have hsum : (128 * numFull).toUInt64 + (chunk.size - 128 * numFull).toUInt64 = chunk.size.toUInt64 := by
      apply UInt64.toNat_inj.mp
      unfold chunkSize at hlen
      simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hno : ¬ (chunk.size.toUInt64 < (128 * numFull).toUInt64) := by
      intro hlt
      have hltN := UInt64.lt_iff_toNat_lt.mp hlt
      unfold chunkSize at hlen
      simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : chunk.size < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 128 * numFull < 2 ^ 64)] at hltN
      omega
    rw [hsum]; simp only [hno, ↓reduceIte]

/-- Soundness of `ChainedMerklePathTrace`: matches iterated `Ix.Address.B2M16.hashNode` bit-for-bit! -/
theorem chainedMerklePath_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {cv : Digest64} {path : List MerkleStep} {root64 : Digest64}
    (htrace : ChainedMerklePathTrace compiled cv path root64) :
    evalMerklePath cv path = root64 := by
  induction path generalizing cv with
  | nil => exact htrace
  | cons step rest ih =>
    obtain ⟨parentCv, rom, wires, output, rows, hchk, hargs, hdec, hrest⟩ := htrace
    obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hchk hargs hdec
    obtain ⟨_, _, hParentEq, _, _⟩ := verify_merkle_step_eval_sound hev
    have hR : decide ((if step.isRight then (1 : F) else 0) ≠ 0) = step.isRight := by
      cases step.isRight <;> decide
    have hRoot : decide ((if step.isRoot then (1 : F) else 0) ≠ 0) = step.isRoot := by
      cases step.isRoot <;> decide
    rw [hR, hRoot] at hParentEq
    simp only [evalMerklePath, ← hParentEq]
    exact ih hrest

/-- **Headline Theorem 1 (`b2m16SingleChunkAir_sound`)**: Any accepting single-chunk (`N = 1`,
`L ≤ 16 KiB`) Formal Aiur `B2M16` AIR trace on `(root64, chunk)` guarantees that pure Lean
`Ix.Address.B2M16.root chunk` equals `root64` bit-for-bit! -/
theorem b2m16SingleChunkAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {chunk : ByteArray} {root64 : Digest64}
    (hlen : chunk.size ≤ chunkSize)
    (htrace : ChainedLeafTrace compiled 0 true chunk root64) :
    Ix.Address.B2M16.root chunk = root64 := by
  rw [b2m16_root_single_chunk chunk hlen]
  exact chainedLeafTrace_sound compiled hlen htrace

/-- **Headline Theorem 2 (`b2m16OpeningAir_sound`)**: Any accepting Formal Aiur `B2M16`
commitment opening trace on `(root64, chunk, idx, path)` guarantees that hashing `chunk`
with `Ix.Address.B2M16.hashLeaf` and folding `path` with `Ix.Address.B2M16.hashNode`
equals `root64` bit-for-bit! -/
theorem b2m16OpeningAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {idx : UInt64} {isRootLeaf : Bool} {chunk : ByteArray}
    {leafCv root64 : Digest64} {path : List MerkleStep}
    (hlen : chunk.size ≤ chunkSize)
    (hleaf : ChainedLeafTrace compiled idx isRootLeaf chunk leafCv)
    (hpath : ChainedMerklePathTrace compiled leafCv path root64) :
    evalMerklePath (Ix.Address.B2M16.hashLeaf chunk idx isRootLeaf) path = root64 := by
  rw [chainedLeafTrace_sound compiled hlen hleaf]
  exact chainedMerklePath_sound compiled hpath

/-- **Headline Theorem 3 (`tensorBlobV1OpeningAir_sound`)**: Any accepting Formal Aiur
`TensorBlobV1` (`0xE9 14`, `[0x00, 0x06]`) header check + `B2M16` opening trace guarantees
both a valid `TensorBlobV1` wire header (magic `[0xE9, 0x14, 0x00, 0x06]`, valid `DType`,
`canonicalQNaNOnly = 1`, reserved flags = 0, `rank ≤ 8`) AND exact bit-for-bit `B2M16`
commitment equality against `root64`! -/
theorem tensorBlobV1OpeningAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {wire : ByteArray} {root64 : Digest64}
    {romH : WireROM F} {wiresH : List (WireValue F)} {outH : WireValue F} {rowsH : List (Circuit.Row F)}
    (hlen : wire.size ≤ chunkSize)
    (hHdrChk : compiled.artifact.check romH ⟨"B2M16::check_tensor_blob_v1_header", wiresH, outH⟩ rowsH = .ok ())
    (hHdrArgs : DecodesValues specialized.program.enums wiresH (entryValues [u64Val (word64 wire 0)]))
    (hHdrDec : outH.decode specialized.program.enums = some (.field 1))
    (hleaf : ChainedLeafTrace compiled 0 true wire root64) :
    ValidTensorBlobV1Header wire ∧ Ix.Address.B2M16.root wire = root64 := by
  obtain ⟨_, hevH⟩ := genericArtifact_check_sound_field compiled hHdrChk hHdrArgs hHdrDec
  obtain ⟨hHdr, _, _⟩ := check_tensor_blob_v1_header_eval_sound hevH
  exact ⟨hHdr, b2m16SingleChunkAir_sound compiled hlen hleaf⟩

/-- **Single-Block `TensorBlobV1` Convenience Theorem (`tensorBlobV1SingleBlockAir_sound`)**:
One-shot AIR verification of a `≤ 128`-byte `TensorBlobV1` wire buffer. -/
theorem tensorBlobV1SingleBlockAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {wire : ByteArray} {root64 : Digest64}
    {rom : WireROM F} {wires : List (WireValue F)} {out : WireValue F} {rows : List (Circuit.Row F)}
    (hlenLt : wire.size < 256)
    (hChk : compiled.artifact.check rom ⟨"B2M16::verify_tensor_blob_v1_single_block", wires, out⟩ rows = .ok ())
    (hArgs : DecodesValues specialized.program.enums wires
      (entryValues [digestVal root64, blockVal (bytesBlock wire 0), .field (wire.size : F)]))
    (hDec : out.decode specialized.program.enums = some (.field 1)) :
    wire.size ≤ 128 ∧ ValidTensorBlobV1Header wire ∧ Ix.Address.B2M16.root wire = root64 := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hChk hArgs hDec
  obtain ⟨hle128, hHdr, hRoot, _, _⟩ := verify_tensor_blob_v1_single_block_eval_sound rfl hlenLt hev
  exact ⟨hle128, hHdr, hRoot⟩

/-- **Untrusted-Committer Single-Block `TensorBlobV1` Theorem (`tensorBlobV1SingleBlockUntrustedAir_sound`)**:
Even against an untrusted committer supplying an arbitrary 128-byte block `m : Block` and `lenF : F`
(ZERO external host zero-padding assumption!), proves there EXISTS a real `wire : ByteArray`
(`wire.size ≤ 128`, `lenF = wire.size`, `m = bytesBlock wire 0`) with a valid finite-only
`TensorBlobV1` header (`finiteOnly = 1`, `canonicalQNaNOnly = 1`) and `Ix.Address.B2M16.root wire = root64`! -/
theorem tensorBlobV1SingleBlockUntrustedAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {m : Block} {root64 : Digest64} {lenF : F}
    {rom : WireROM F} {wires : List (WireValue F)} {out : WireValue F} {rows : List (Circuit.Row F)}
    (hChk : compiled.artifact.check rom ⟨"B2M16::verify_tensor_blob_v1_single_block", wires, out⟩ rows = .ok ())
    (hArgs : DecodesValues specialized.program.enums wires
      (entryValues [digestVal root64, blockVal m, .field lenF]))
    (hDec : out.decode specialized.program.enums = some (.field 1)) :
    ∃ wire : ByteArray,
      wire.size ≤ 128 ∧
      lenF = (wire.size : F) ∧
      m = bytesBlock wire 0 ∧
      ValidTensorBlobV1Header wire ∧
      Ix.Address.B2M16.root wire = root64 := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hChk hArgs hDec
  obtain ⟨wire, hle128, hlenEq, hmEq, hHdr, hRoot, _, _⟩ :=
    verify_tensor_blob_v1_single_block_untrusted_eval_sound hev
  exact ⟨wire, hle128, hlenEq, hmEq, hHdr, hRoot⟩

/-! ## Section 5: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Blake2b512.b2m16SingleChunkAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms b2m16SingleChunkAir_sound

/-- info: 'IxCCAiurZkml.Blake2b512.b2m16OpeningAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms b2m16OpeningAir_sound

/-- info: 'IxCCAiurZkml.Blake2b512.tensorBlobV1OpeningAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensorBlobV1OpeningAir_sound

/-- info: 'IxCCAiurZkml.Blake2b512.tensorBlobV1SingleBlockAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensorBlobV1SingleBlockAir_sound

/-- info: 'IxCCAiurZkml.Blake2b512.tensorBlobV1SingleBlockUntrustedAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensorBlobV1SingleBlockUntrustedAir_sound

/-- info: 'IxCCAiurZkml.Blake2b512.verify_leaf_single_block_untrusted_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_leaf_single_block_untrusted_eval_sound

end IxCCAiurZkml.Blake2b512
