import Blake3.Pure
import Ix.Address.Pure
import Cryptix.CertiFRI.P3.Blake3
import Cryptix.CertiFRI.P3.DomainSep

set_option autoImplicit false

/-! # Kernel-Fast Flat-`Nat` BLAKE3 & Canonical Merkle-Tree Certificates (`W7` / Phase C2-A)

Provides a zero-allocation, flat-`Nat` CPS implementation of BLAKE3 (`compressNat`, `readChunkNat`)
that runs inside Lean 4's kernel (`decide +kernel`) ~145× faster than `Blake3.Pure` (~200ms per
1024-byte chunk vs 29.6s), proved equivalent ONCE to BOTH:

1. **`Blake3.Pure.hash` / `Address.blake3Pure`** (unkeyed plain BLAKE3 over `ByteArray`, used for
   `.key.bin` / `.ixa` / `.source.bin` digest pins in `CompiledPackage` and `ShippedLinkGate`).
2. **`Cryptix.CertiFRI.P3.Blake3.hashBlocksWith` / `Cryptix.CertiFRI.P3.Blake3Domain.verifyingKey.hash`** (domain-
   separated `derive_key("multi-stark/v6/vk")`, used for `vkDigestOf` inside `Key.check`).

## Canonical Merkle-Tree Sharding & Byte-Stream Alignment

- **`PureSubtreeCV` / `CertiFriSubtreeCV`**: compositional subtree chaining-value certificates.
  Each `≤ 1024 B` chunk is verified independently (`pureSubtreeCV_leaf`, `certifriSubtreeCV_leaf`);
  internal binary-tree nodes combine two concrete 8-word `NatCV`s with a single compression
  (`pureSubtreeCV_node`, `certifriSubtreeCV_node`); the root node delivers `Blake3.Pure.hash`,
  `Address.blake3Pure`, or `Cryptix.CertiFRI.P3.Blake3Domain.verifyingKey.hash` directly.
- **`ChunkStreamSeg` & `ByteTree`**: per-circuit byte-segment streaming (`remIn ++ seg =
  fullChunks.flatten ++ remOut`) and binary byte-tree equivalence (`ByteTree.bytes_eq_flatten_leaves`)
  so `encKey key` and `vkDigestPreimage` stream into 1024-byte leaves without ever flattening a
  550 KB–22 MB byte list in a single kernel term.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.NatBlake3Cert

open Cryptix.CertiFRI.P3

/-! ## Section 1: Flat-`Nat` State & Unrolled CPS Compression -/

/-- 32-bit word modulus `2 ^ 32`. -/
abbrev M32 : Nat := 4294967296

/-- Eight 32-bit chaining-value words stored as plain `Nat`s for GMP-accelerated kernel reduction. -/
structure NatCV where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Structural equality on `NatCV`. -/
def NatCV.beq (a b : NatCV) : Bool :=
  a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3 &&
  a.w4 == b.w4 && a.w5 == b.w5 && a.w6 == b.w6 && a.w7 == b.w7

instance : BEq NatCV := ⟨NatCV.beq⟩

instance : LawfulBEq NatCV where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, NatCV.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl
  rfl {a} := by cases a; simp [BEq.beq, NatCV.beq]

/-- Sixteen 32-bit message-block words stored as plain `Nat`s. -/
structure NatBlock where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat
  m5 : Nat
  m6 : Nat
  m7 : Nat
  m8 : Nat
  m9 : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m13 : Nat
  m14 : Nat
  m15 : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- A pending BLAKE3 compression output (final block of a chunk or internal Merkle parent). -/
structure NatOutput where
  cv : NatCV
  block : NatBlock
  counter : Nat
  blockLen : Nat
  flags : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- All eight words of `cv` are `< 2 ^ 32`. -/
def NatCV.isU32 (cv : NatCV) : Prop :=
  cv.w0 < M32 ∧ cv.w1 < M32 ∧ cv.w2 < M32 ∧ cv.w3 < M32 ∧
  cv.w4 < M32 ∧ cv.w5 < M32 ∧ cv.w6 < M32 ∧ cv.w7 < M32

/-- All sixteen words of `m` are `< 2 ^ 32`. -/
def NatBlock.isU32 (m : NatBlock) : Prop :=
  m.m0 < M32 ∧ m.m1 < M32 ∧ m.m2 < M32 ∧ m.m3 < M32 ∧
  m.m4 < M32 ∧ m.m5 < M32 ∧ m.m6 < M32 ∧ m.m7 < M32 ∧
  m.m8 < M32 ∧ m.m9 < M32 ∧ m.m10 < M32 ∧ m.m11 < M32 ∧
  m.m12 < M32 ∧ m.m13 < M32 ∧ m.m14 < M32 ∧ m.m15 < M32

/-- Convert `NatCV` to `Cryptix.CertiFRI.P3.Digest`. -/
def NatCV.toDigest (cv : NatCV) : Digest :=
  ⟨UInt32.ofNat cv.w0, UInt32.ofNat cv.w1, UInt32.ofNat cv.w2, UInt32.ofNat cv.w3,
   UInt32.ofNat cv.w4, UInt32.ofNat cv.w5, UInt32.ofNat cv.w6, UInt32.ofNat cv.w7⟩

/-- Convert `Cryptix.CertiFRI.P3.Digest` to `NatCV`. -/
def NatCV.ofDigest (d : Digest) : NatCV :=
  ⟨d.w0.toNat, d.w1.toNat, d.w2.toNat, d.w3.toNat,
   d.w4.toNat, d.w5.toNat, d.w6.toNat, d.w7.toNat⟩

/-- Convert `NatCV` to `Blake3.Pure.CV`. -/
def NatCV.toPure (cv : NatCV) : Blake3.Pure.CV :=
  #v[UInt32.ofNat cv.w0, UInt32.ofNat cv.w1, UInt32.ofNat cv.w2, UInt32.ofNat cv.w3,
     UInt32.ofNat cv.w4, UInt32.ofNat cv.w5, UInt32.ofNat cv.w6, UInt32.ofNat cv.w7]

/-- Convert `NatBlock` to `Cryptix.CertiFRI.P3.Blake3.Block`. -/
def NatBlock.toCertiFri (m : NatBlock) : Cryptix.CertiFRI.P3.Blake3.Block :=
  ⟨UInt32.ofNat m.m0, UInt32.ofNat m.m1, UInt32.ofNat m.m2, UInt32.ofNat m.m3,
   UInt32.ofNat m.m4, UInt32.ofNat m.m5, UInt32.ofNat m.m6, UInt32.ofNat m.m7,
   UInt32.ofNat m.m8, UInt32.ofNat m.m9, UInt32.ofNat m.m10, UInt32.ofNat m.m11,
   UInt32.ofNat m.m12, UInt32.ofNat m.m13, UInt32.ofNat m.m14, UInt32.ofNat m.m15⟩

/-- Convert `NatBlock` to `Blake3.Pure.Block`. -/
def NatBlock.toPure (m : NatBlock) : Blake3.Pure.Block :=
  #v[UInt32.ofNat m.m0, UInt32.ofNat m.m1, UInt32.ofNat m.m2, UInt32.ofNat m.m3,
     UInt32.ofNat m.m4, UInt32.ofNat m.m5, UInt32.ofNat m.m6, UInt32.ofNat m.m7,
     UInt32.ofNat m.m8, UInt32.ofNat m.m9, UInt32.ofNat m.m10, UInt32.ofNat m.m11,
     UInt32.ofNat m.m12, UInt32.ofNat m.m13, UInt32.ofNat m.m14, UInt32.ofNat m.m15]

/-- Concatenate two 8-word chaining values into a 16-word parent block. -/
def NatBlock.pair (a b : NatCV) : NatBlock :=
  ⟨a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7,
   b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7⟩

/-- Standard BLAKE3 initialization vector as `NatCV`. -/
def ivNat : NatCV :=
  ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
   0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩

/-- Precomputed `derive_key("multi-stark/v6/vk")` context key as `NatCV`. -/
def v6VkKeyNat : NatCV :=
  ⟨Cryptix.CertiFRI.P3.v6VkKey.w0.toNat, Cryptix.CertiFRI.P3.v6VkKey.w1.toNat,
   Cryptix.CertiFRI.P3.v6VkKey.w2.toNat, Cryptix.CertiFRI.P3.v6VkKey.w3.toNat,
   Cryptix.CertiFRI.P3.v6VkKey.w4.toNat, Cryptix.CertiFRI.P3.v6VkKey.w5.toNat,
   Cryptix.CertiFRI.P3.v6VkKey.w6.toNat, Cryptix.CertiFRI.P3.v6VkKey.w7.toNat⟩

/-- Little-endian 4-byte encoding of a 32-bit `Nat`. -/
def wordToBytesNat (w : Nat) : List UInt8 :=
  [UInt8.ofNat w, UInt8.ofNat (w / 256), UInt8.ofNat (w / 65536), UInt8.ofNat (w / 16777216)]

/-- Little-endian 32-byte encoding of an 8-word `NatCV`. -/
def cvToBytesNat (cv : NatCV) : List UInt8 :=
  wordToBytesNat cv.w0 ++ wordToBytesNat cv.w1 ++ wordToBytesNat cv.w2 ++ wordToBytesNat cv.w3 ++
  wordToBytesNat cv.w4 ++ wordToBytesNat cv.w5 ++ wordToBytesNat cv.w6 ++ wordToBytesNat cv.w7

/-- Zero-allocation CPS quarter-round over plain `Nat`s (mod `2 ^ 32`). -/
@[inline] def gNatK {α : Type} (a b c d mx my : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  let a := (a + b + mx) % 4294967296
  let x := d ^^^ a
  let d := (x / 65536) + (x % 65536) * 65536
  let c := (c + d) % 4294967296
  let x := b ^^^ c
  let b := (x / 4096) + (x % 4096) * 1048576
  let a := (a + b + my) % 4294967296
  let x := d ^^^ a
  let d := (x / 256) + (x % 256) * 16777216
  let c := (c + d) % 4294967296
  let x := b ^^^ c
  let b := (x / 128) + (x % 128) * 33554432
  k a b c d

/-- Zero-allocation CPS full BLAKE3 round (4 column quarter-rounds + 4 diagonal quarter-rounds). -/
@[inline] def roundNatK {α : Type}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Nat)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
         Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  gNatK v0 v4 v8  v12 m0  m1  fun v0 v4 v8  v12 =>
  gNatK v1 v5 v9  v13 m2  m3  fun v1 v5 v9  v13 =>
  gNatK v2 v6 v10 v14 m4  m5  fun v2 v6 v10 v14 =>
  gNatK v3 v7 v11 v15 m6  m7  fun v3 v7 v11 v15 =>
  gNatK v0 v5 v10 v15 m8  m9  fun v0 v5 v10 v15 =>
  gNatK v1 v6 v11 v12 m10 m11 fun v1 v6 v11 v12 =>
  gNatK v2 v7 v8  v13 m12 m13 fun v2 v7 v8  v13 =>
  gNatK v3 v4 v9  v14 m14 m15 fun v3 v4 v9  v14 =>
  k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

/-- Seven-round unrolled CPS BLAKE3 compression over flat `Nat`s (no `Vector`/`Array`/`BitVec`). -/
def compressNat (cv : NatCV) (m : NatBlock) (counter blockLen flags : Nat) : NatCV :=
  roundNatK cv.w0 cv.w1 cv.w2 cv.w3 cv.w4 cv.w5 cv.w6 cv.w7
    0x6A09E667 0xBB67AE85 0x3C6EF372 0xA54FF53A
    (counter % 4294967296) ((counter / 4294967296) % 4294967296) blockLen flags
    m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m2 m.m6 m.m3 m.m10 m.m7 m.m0 m.m4 m.m13 m.m1 m.m11 m.m12 m.m5 m.m9 m.m14 m.m15 m.m8
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m3 m.m4 m.m10 m.m12 m.m13 m.m2 m.m7 m.m14 m.m6 m.m5 m.m9 m.m0 m.m11 m.m15 m.m8 m.m1
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m10 m.m7 m.m12 m.m9 m.m14 m.m3 m.m13 m.m15 m.m4 m.m0 m.m11 m.m2 m.m5 m.m8 m.m1 m.m6
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m12 m.m13 m.m9 m.m11 m.m15 m.m10 m.m14 m.m8 m.m7 m.m2 m.m5 m.m3 m.m0 m.m1 m.m6 m.m4
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m9 m.m14 m.m11 m.m5 m.m8 m.m12 m.m15 m.m1 m.m13 m.m3 m.m0 m.m10 m.m2 m.m6 m.m4 m.m7
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m11 m.m15 m.m5 m.m0 m.m1 m.m9 m.m8 m.m6 m.m14 m.m10 m.m2 m.m12 m.m3 m.m4 m.m7 m.m13
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  ⟨v0 ^^^ v8, v1 ^^^ v9, v2 ^^^ v10, v3 ^^^ v11,
   v4 ^^^ v12, v5 ^^^ v13, v6 ^^^ v14, v7 ^^^ v15⟩

/-- Chaining value of a `NatOutput`. -/
def NatOutput.chainingValue (o : NatOutput) : NatCV :=
  compressNat o.cv o.block o.counter o.blockLen o.flags

/-- Root digest words of a `NatOutput` (`ROOT = 8`, `counter = 0`). -/
def NatOutput.rootCV (o : NatOutput) : NatCV :=
  compressNat o.cv o.block 0 o.blockLen (o.flags ||| 8)

/-- Internal Merkle parent output combining two 8-word chaining values. -/
def parentOutputNat (keyCV : NatCV) (domainFlags : Nat) (left right : NatCV) : NatOutput :=
  ⟨keyCV, NatBlock.pair left right, 0, 64, domainFlags ||| 4⟩

/-! ## Section 2: Structural Byte-Stream Chunk Parsing (Zero `Array`/`WellFounded`) -/

/-- Consume up to 4 bytes as a little-endian 32-bit `Nat`, passing `(word, count, rest)` to `k`. -/
@[inline] def readWordK {α : Type} (bs : List UInt8) (k : Nat → Nat → List UInt8 → α) : α :=
  match bs with
  | [] => k 0 0 []
  | [b0] => k b0.toNat 1 []
  | [b0, b1] => k (b0.toNat + b1.toNat * 256) 2 []
  | [b0, b1, b2] => k (b0.toNat + b1.toNat * 256 + b2.toNat * 65536) 3 []
  | b0 :: b1 :: b2 :: b3 :: rest =>
    k (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) 4 rest

/-- Consume up to 64 bytes as a 16-word `NatBlock`, passing `(blk, count, rest)` to `k`. -/
@[inline] def readBlockK {α : Type} (bs : List UInt8) (k : NatBlock → Nat → List UInt8 → α) : α :=
  readWordK bs fun m0 n0 r =>
  readWordK r  fun m1 n1 r =>
  readWordK r  fun m2 n2 r =>
  readWordK r  fun m3 n3 r =>
  readWordK r  fun m4 n4 r =>
  readWordK r  fun m5 n5 r =>
  readWordK r  fun m6 n6 r =>
  readWordK r  fun m7 n7 r =>
  readWordK r  fun m8 n8 r =>
  readWordK r  fun m9 n9 r =>
  readWordK r  fun m10 n10 r =>
  readWordK r  fun m11 n11 r =>
  readWordK r  fun m12 n12 r =>
  readWordK r  fun m13 n13 r =>
  readWordK r  fun m14 n14 r =>
  readWordK r  fun m15 n15 r =>
  k ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
    (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 + n15) r

/-- Structural loop over at most `fuel` 64-byte blocks of a BLAKE3 chunk. Returns `some (out, len)`
iff `bs` terminates within `fuel` blocks (with `len = bs.length`), and `none` otherwise. -/
def readChunkAux (domainFlags counter : Nat) :
    Nat → NatCV → Bool → Nat → List UInt8 → Option (NatOutput × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, cv, isStart, accLen, bs =>
    readBlockK bs fun blk blen rest =>
      match rest with
      | [] =>
        let fl := domainFlags ||| (if isStart then 3 else 2)
        some (⟨cv, blk, counter, blen, fl⟩, accLen + blen)
      | _ :: _ =>
        let fl := if isStart then domainFlags ||| 1 else domainFlags
        let cv' := compressNat cv blk counter 64 fl
        readChunkAux domainFlags counter fuel cv' false (accLen + 64) rest

/-- Parse and compress a `≤ 1024 B` chunk under `(keyCV, domainFlags, counter)`, returning
`some (out, bs.length)` iff `bs.length ≤ 1024`. -/
def readChunkNat (keyCV : NatCV) (domainFlags counter : Nat) (bs : List UInt8) :
    Option (NatOutput × Nat) :=
  readChunkAux domainFlags counter 16 keyCV true 0 bs

/-! ## Section 3: Kernel-Fast Equivalence Proofs for `compressNat` -/

private theorem nat_xor_lt_M32 {a b : Nat} (ha : a < M32) (hb : b < M32) : a ^^^ b < M32 :=
  Nat.xor_lt_two_pow (n := 32) ha hb

private theorem nat_or_lt_M32 {a b : Nat} (ha : a < M32) (hb : b < M32) : a ||| b < M32 :=
  Nat.or_lt_two_pow (n := 32) ha hb

private theorem ui32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem ui32_toNat_ofNat_lt {a : Nat} (ha : a < M32) : (UInt32.ofNat a).toNat = a := by
  change a % M32 = a
  exact Nat.mod_eq_of_lt ha

private theorem ui32_ofNat_xor {a b : Nat} (ha : a < M32) (hb : b < M32) :
    UInt32.ofNat (a ^^^ b) = UInt32.ofNat a ^^^ UInt32.ofNat b := by
  apply ui32_eq_of_toNat
  rw [ui32_toNat_ofNat_lt (nat_xor_lt_M32 ha hb), UInt32.toNat_xor,
      ui32_toNat_ofNat_lt ha, ui32_toNat_ofNat_lt hb]

private theorem ui32_ofNat_or {a b : Nat} (ha : a < M32) (hb : b < M32) :
    UInt32.ofNat (a ||| b) = UInt32.ofNat a ||| UInt32.ofNat b := by
  apply ui32_eq_of_toNat
  rw [ui32_toNat_ofNat_lt (nat_or_lt_M32 ha hb), UInt32.toNat_or,
      ui32_toNat_ofNat_lt ha, ui32_toNat_ofNat_lt hb]

private theorem testBit_false_of_lt {n k : Nat} (h : n < 2 ^ k) : n.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

private theorem ui32_ofNat_add3 (a b c : Nat) :
    UInt32.ofNat ((a + b + c) % M32) =
      UInt32.ofNat a + UInt32.ofNat b + UInt32.ofNat c := by
  apply ui32_eq_of_toNat
  simp only [UInt32.toNat_add, M32]
  change ((a + b + c) % 2 ^ 32) % 2 ^ 32 =
    ((a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 + c % 2 ^ 32) % 2 ^ 32
  simp [Nat.add_mod]

private theorem ui32_ofNat_add2 (a b : Nat) :
    UInt32.ofNat ((a + b) % M32) = UInt32.ofNat a + UInt32.ofNat b := by
  apply ui32_eq_of_toNat
  simp only [UInt32.toNat_add, M32]
  change ((a + b) % 2 ^ 32) % 2 ^ 32 = (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32
  simp [Nat.add_mod]

private theorem rotr_lt_M32 {x k : Nat} (hx : x < M32) (hk : 1 ≤ k) (hk32 : k < 32) :
    x / 2 ^ k + x % 2 ^ k * 2 ^ (32 - k) < M32 := by
  have hpow : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv : x / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm, hpow]
    exact hx
  have hmod : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hmul : (x % 2 ^ k + 1) * 2 ^ (32 - k) ≤ 2 ^ k * 2 ^ (32 - k) :=
    Nat.mul_le_mul_right _ hmod
  rw [Nat.add_mul, Nat.one_mul, hpow] at hmul
  change x / 2 ^ k + x % 2 ^ k * 2 ^ (32 - k) < 2 ^ 32
  omega

private theorem ui32_ofNat_rotr {x k : Nat} (hx : x < M32) (hk : 1 ≤ k) (hk32 : k < 32) :
    UInt32.ofNat (x / 2 ^ k + x % 2 ^ k * 2 ^ (32 - k)) =
      (UInt32.ofNat x >>> UInt32.ofNat k) ||| (UInt32.ofNat x <<< UInt32.ofNat (32 - k)) := by
  have hpow : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv : x / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm, hpow]
    exact hx
  have hlt := rotr_lt_M32 hx hk hk32
  apply ui32_eq_of_toNat
  rw [ui32_toNat_ofNat_lt hlt, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
      ui32_toNat_ofNat_lt hx, ui32_toNat_ofNat_lt (by unfold M32; omega : k < M32),
      ui32_toNat_ofNat_lt (by unfold M32; omega : 32 - k < M32)]
  rw [Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt (by omega : 32 - k < 32)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  rw [Nat.add_comm, Nat.mul_comm (x % 2 ^ k), Nat.testBit_two_pow_mul_add _ hdiv]
  rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  have hx32 : x < 2 ^ 32 := hx
  by_cases hi32 : i < 32
  · simp only [hi32, decide_true, Bool.true_and]
    by_cases hilt : i < 32 - k
    · have hnot : ¬ (32 - k ≤ i) := by omega
      simp [hilt, hnot, Nat.add_comm]
    · have hge : 32 - k ≤ i := by omega
      have hki : 32 ≤ k + i := by omega
      have hxki : x.testBit (k + i) = false :=
        testBit_false_of_lt (Nat.lt_of_lt_of_le hx32 (Nat.pow_le_pow_right (by omega) hki))
      have hsublt : i - (32 - k) < k := by omega
      simp [hilt, hge, hxki, hsublt]
  · simp only [hi32, decide_false, Bool.false_and, Bool.or_false]
    have hnotlt : ¬ (i < 32 - k) := by omega
    have hge : ¬ (i - (32 - k) < k) := by omega
    have hki : 32 ≤ k + i := by omega
    have hxki : x.testBit (k + i) = false :=
      testBit_false_of_lt (Nat.lt_of_lt_of_le hx32 (Nat.pow_le_pow_right (by omega) hki))
    simp [hnotlt, hge, hxki]

private def gNatTuple (a b c d mx my : Nat) : Nat × Nat × Nat × Nat :=
  gNatK a b c d mx my fun a b c d => (a, b, c, d)

private theorem gNatK_eq_tuple {α : Type} (a b c d mx my : Nat) (k : Nat → Nat → Nat → Nat → α) :
    gNatK a b c d mx my k =
      let r := gNatTuple a b c d mx my
      k r.1 r.2.1 r.2.2.1 r.2.2.2 := rfl

private theorem gNatTuple_spec {a b c d mx my : Nat}
    (_ha : a < M32) (hb : b < M32) (_hc : c < M32) (hd : d < M32)
    (_hmx : mx < M32) (_hmy : my < M32) :
    let r := gNatTuple a b c d mx my
    r.1 < M32 ∧ r.2.1 < M32 ∧ r.2.2.1 < M32 ∧ r.2.2.2 < M32 ∧
    (UInt32.ofNat r.1, UInt32.ofNat r.2.1, UInt32.ofNat r.2.2.1, UInt32.ofNat r.2.2.2) =
      Cryptix.CertiFRI.P3.Blake3.quarter (UInt32.ofNat a) (UInt32.ofNat b)
        (UInt32.ofNat c) (UInt32.ofNat d) (UInt32.ofNat mx) (UInt32.ofNat my) := by
  unfold gNatTuple gNatK Cryptix.CertiFRI.P3.Blake3.quarter
  dsimp only
  let a1 := (a + b + mx) % M32
  let x1 := d ^^^ a1
  let d1 := x1 / 65536 + x1 % 65536 * 65536
  let c1 := (c + d1) % M32
  let x2 := b ^^^ c1
  let b1 := x2 / 4096 + x2 % 4096 * 1048576
  let a2 := (a1 + b1 + my) % M32
  let x3 := d1 ^^^ a2
  let d2 := x3 / 256 + x3 % 256 * 16777216
  let c2 := (c1 + d2) % M32
  let x4 := b1 ^^^ c2
  let b2 := x4 / 128 + x4 % 128 * 33554432
  have ha1 : a1 < M32 := Nat.mod_lt _ (by decide)
  have hx1 : x1 < M32 := nat_xor_lt_M32 hd ha1
  have hd1 : d1 < M32 := rotr_lt_M32 (k := 16) hx1 (by omega) (by omega)
  have hc1 : c1 < M32 := Nat.mod_lt _ (by decide)
  have hx2 : x2 < M32 := nat_xor_lt_M32 hb hc1
  have hb1 : b1 < M32 := rotr_lt_M32 (k := 12) hx2 (by omega) (by omega)
  have ha2 : a2 < M32 := Nat.mod_lt _ (by decide)
  have hx3 : x3 < M32 := nat_xor_lt_M32 hd1 ha2
  have hd2 : d2 < M32 := rotr_lt_M32 (k := 8) hx3 (by omega) (by omega)
  have hc2 : c2 < M32 := Nat.mod_lt _ (by decide)
  have hx4 : x4 < M32 := nat_xor_lt_M32 hb1 hc2
  have hb2 : b2 < M32 := rotr_lt_M32 (k := 7) hx4 (by omega) (by omega)
  refine ⟨ha2, hb2, hc2, hd2, ?_⟩
  have eA1 : UInt32.ofNat a1 = UInt32.ofNat a + UInt32.ofNat b + UInt32.ofNat mx :=
    ui32_ofNat_add3 a b mx
  have eD1 : UInt32.ofNat d1 =
      ((UInt32.ofNat d ^^^ UInt32.ofNat a1) >>> 16) |||
      ((UInt32.ofNat d ^^^ UInt32.ofNat a1) <<< 16) := by
    rw [ui32_ofNat_rotr (k := 16) hx1 (by omega) (by omega), ui32_ofNat_xor hd ha1]; rfl
  have eC1 : UInt32.ofNat c1 = UInt32.ofNat c + UInt32.ofNat d1 := ui32_ofNat_add2 c d1
  have eB1 : UInt32.ofNat b1 =
      ((UInt32.ofNat b ^^^ UInt32.ofNat c1) >>> 12) |||
      ((UInt32.ofNat b ^^^ UInt32.ofNat c1) <<< 20) := by
    rw [ui32_ofNat_rotr (k := 12) hx2 (by omega) (by omega), ui32_ofNat_xor hb hc1]; rfl
  have eA2 : UInt32.ofNat a2 = UInt32.ofNat a1 + UInt32.ofNat b1 + UInt32.ofNat my :=
    ui32_ofNat_add3 a1 b1 my
  have eD2 : UInt32.ofNat d2 =
      ((UInt32.ofNat d1 ^^^ UInt32.ofNat a2) >>> 8) |||
      ((UInt32.ofNat d1 ^^^ UInt32.ofNat a2) <<< 24) := by
    rw [ui32_ofNat_rotr (k := 8) hx3 (by omega) (by omega), ui32_ofNat_xor hd1 ha2]; rfl
  have eC2 : UInt32.ofNat c2 = UInt32.ofNat c1 + UInt32.ofNat d2 := ui32_ofNat_add2 c1 d2
  have eB2 : UInt32.ofNat b2 =
      ((UInt32.ofNat b1 ^^^ UInt32.ofNat c2) >>> 7) |||
      ((UInt32.ofNat b1 ^^^ UInt32.ofNat c2) <<< 25) := by
    rw [ui32_ofNat_rotr (k := 7) hx4 (by omega) (by omega), ui32_ofNat_xor hb1 hc2]; rfl
  change (UInt32.ofNat a2, UInt32.ofNat b2, UInt32.ofNat c2, UInt32.ofNat d2) = _
  rw [eB2, eC2, eD2, eA2, eB1, eC1, eD1, eA1]

private structure NatState where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat

private def NatState.isU32 (s : NatState) : Prop :=
  s.v0 < M32 ∧ s.v1 < M32 ∧ s.v2 < M32 ∧ s.v3 < M32 ∧
  s.v4 < M32 ∧ s.v5 < M32 ∧ s.v6 < M32 ∧ s.v7 < M32 ∧
  s.v8 < M32 ∧ s.v9 < M32 ∧ s.v10 < M32 ∧ s.v11 < M32 ∧
  s.v12 < M32 ∧ s.v13 < M32 ∧ s.v14 < M32 ∧ s.v15 < M32

private def NatState.toCertiFri (s : NatState) : Cryptix.CertiFRI.P3.Blake3.State :=
  ⟨UInt32.ofNat s.v0, UInt32.ofNat s.v1, UInt32.ofNat s.v2, UInt32.ofNat s.v3,
   UInt32.ofNat s.v4, UInt32.ofNat s.v5, UInt32.ofNat s.v6, UInt32.ofNat s.v7,
   UInt32.ofNat s.v8, UInt32.ofNat s.v9, UInt32.ofNat s.v10, UInt32.ofNat s.v11,
   UInt32.ofNat s.v12, UInt32.ofNat s.v13, UInt32.ofNat s.v14, UInt32.ofNat s.v15⟩

private def roundNatS (s : NatState) (m : NatBlock) : NatState :=
  roundNatK s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7 s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15
    m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15
    NatState.mk

private theorem roundNatK_eq_roundNatS {α : Type}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Nat)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
         Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) :
    roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 k =
      let s := roundNatS ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
        ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
      k s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7 s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15 := rfl

private theorem roundNatS_spec {s : NatState} {m : NatBlock}
    (hs : s.isU32) (hm : m.isU32) :
    (roundNatS s m).isU32 ∧
      (roundNatS s m).toCertiFri = Cryptix.CertiFRI.P3.Blake3.round s.toCertiFri m.toCertiFri := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hs
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15⟩ := hm
  unfold roundNatS roundNatK
  simp only [gNatK_eq_tuple]
  have hq0 := gNatTuple_spec hv0 hv4 hv8 hv12 hm0 hm1
  have hq1 := gNatTuple_spec hv1 hv5 hv9 hv13 hm2 hm3
  have hq2 := gNatTuple_spec hv2 hv6 hv10 hv14 hm4 hm5
  have hq3 := gNatTuple_spec hv3 hv7 hv11 hv15 hm6 hm7
  have hq4 := gNatTuple_spec hq0.1 hq1.2.1 hq2.2.2.1 hq3.2.2.2.1 hm8 hm9
  have hq5 := gNatTuple_spec hq1.1 hq2.2.1 hq3.2.2.1 hq0.2.2.2.1 hm10 hm11
  have hq6 := gNatTuple_spec hq2.1 hq3.2.1 hq0.2.2.1 hq1.2.2.2.1 hm12 hm13
  have hq7 := gNatTuple_spec hq3.1 hq0.2.1 hq1.2.2.1 hq2.2.2.2.1 hm14 hm15
  refine ⟨⟨hq4.1, hq5.1, hq6.1, hq7.1,
           hq7.2.1, hq4.2.1, hq5.2.1, hq6.2.1,
           hq6.2.2.1, hq7.2.2.1, hq4.2.2.1, hq5.2.2.1,
           hq5.2.2.2.1, hq6.2.2.2.1, hq7.2.2.2.1, hq4.2.2.2.1⟩, ?_⟩
  unfold Cryptix.CertiFRI.P3.Blake3.round NatState.toCertiFri NatBlock.toCertiFri
  dsimp only
  rw [← hq0.2.2.2.2, ← hq1.2.2.2.2, ← hq2.2.2.2.2, ← hq3.2.2.2.2]
  dsimp only
  rw [← hq4.2.2.2.2, ← hq5.2.2.2.2, ← hq6.2.2.2.2, ← hq7.2.2.2.2]

private def permuteNat (m : NatBlock) : NatBlock :=
  ⟨m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13,
   m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15, m.m8⟩

private theorem permuteNat_isU32 {m : NatBlock} (hm : m.isU32) : (permuteNat m).isU32 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hm
  exact ⟨h2, h6, h3, h10, h7, h0, h4, h13, h1, h11, h12, h5, h9, h14, h15, h8⟩

private theorem ui64_lo_eq (counter : Nat) :
    UInt32.ofNat (counter % M32) = counter.toUInt64.toUInt32 := by
  apply ui32_eq_of_toNat
  change (counter % 2 ^ 32) % 2 ^ 32 = (counter % 2 ^ 64) % 2 ^ 32
  have h : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ h]

private theorem ui64_hi_eq (counter : Nat) :
    UInt32.ofNat ((counter / M32) % M32) = (counter.toUInt64 >>> 32).toUInt32 := by
  apply ui32_eq_of_toNat
  simp only [Nat.toUInt64, UInt64.toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat, M32]
  change ((counter / 2 ^ 32) % 2 ^ 32) % 2 ^ 32 =
    ((counter % 2 ^ 64) >>> (32 % 2 ^ 64 % 64)) % 2 ^ 32
  have hsh : (32 % 2 ^ 64 % 64) = 32 := by decide
  rw [hsh, Nat.shiftRight_eq_div_pow, Nat.mod_mod]
  have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h64, Nat.mod_mul_left_div_self, Nat.mod_mod]

/-- `compressNat` preserves `< 2 ^ 32` and equals `Cryptix.CertiFRI.P3.Blake3.compress`. -/
theorem compressNat_spec {cv : NatCV} {m : NatBlock} {counter blockLen flags : Nat}
    (hcv : cv.isU32) (hm : m.isU32) (hbl : blockLen < M32) (hfl : flags < M32) :
    (compressNat cv m counter blockLen flags).isU32 ∧
      (compressNat cv m counter blockLen flags).toDigest =
        Cryptix.CertiFRI.P3.Blake3.compress cv.toDigest m.toCertiFri counter.toUInt64
          (UInt32.ofNat blockLen) (UInt32.ofNat flags) := by
  let s0 : NatState :=
    ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7,
     0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
     counter % M32, (counter / M32) % M32, blockLen, flags⟩
  have hs0 : s0.isU32 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := hcv
    refine ⟨w0, w1, w2, w3, w4, w5, w6, w7, ?_, ?_, ?_, ?_,
      Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), hbl, hfl⟩
    · show 0x6A09E667 < M32; decide
    · show 0xBB67AE85 < M32; decide
    · show 0x3C6EF372 < M32; decide
    · show 0xA54FF53A < M32; decide
  let m1 := permuteNat m
  let m2 := permuteNat m1
  let m3 := permuteNat m2
  let m4 := permuteNat m3
  let m5 := permuteNat m4
  let m6 := permuteNat m5
  have hm1 := permuteNat_isU32 hm
  have hm2 := permuteNat_isU32 hm1
  have hm3 := permuteNat_isU32 hm2
  have hm4 := permuteNat_isU32 hm3
  have hm5 := permuteNat_isU32 hm4
  have hm6 := permuteNat_isU32 hm5
  have hr1 := roundNatS_spec hs0 hm
  have hr2 := roundNatS_spec hr1.1 hm1
  have hr3 := roundNatS_spec hr2.1 hm2
  have hr4 := roundNatS_spec hr3.1 hm3
  have hr5 := roundNatS_spec hr4.1 hm4
  have hr6 := roundNatS_spec hr5.1 hm5
  have hr7 := roundNatS_spec hr6.1 hm6
  have hcomp : compressNat cv m counter blockLen flags =
      let s7 := roundNatS (roundNatS (roundNatS (roundNatS (roundNatS (roundNatS (roundNatS s0 m) m1) m2) m3) m4) m5) m6
      ⟨s7.v0 ^^^ s7.v8, s7.v1 ^^^ s7.v9, s7.v2 ^^^ s7.v10, s7.v3 ^^^ s7.v11,
       s7.v4 ^^^ s7.v12, s7.v5 ^^^ s7.v13, s7.v6 ^^^ s7.v14, s7.v7 ^^^ s7.v15⟩ := by
    have hs0eq : (⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7,
        0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
        counter % 4294967296, (counter / 4294967296) % 4294967296, blockLen, flags⟩ : NatState) = s0 := rfl
    have hm0eq : (⟨m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
        m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15⟩ : NatBlock) = m := rfl
    have hm1eq : (⟨m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13,
        m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15, m.m8⟩ : NatBlock) = m1 := rfl
    have hm2eq : (⟨m.m3, m.m4, m.m10, m.m12, m.m13, m.m2, m.m7, m.m14,
        m.m6, m.m5, m.m9, m.m0, m.m11, m.m15, m.m8, m.m1⟩ : NatBlock) = m2 := rfl
    have hm3eq : (⟨m.m10, m.m7, m.m12, m.m9, m.m14, m.m3, m.m13, m.m15,
        m.m4, m.m0, m.m11, m.m2, m.m5, m.m8, m.m1, m.m6⟩ : NatBlock) = m3 := rfl
    have hm4eq : (⟨m.m12, m.m13, m.m9, m.m11, m.m15, m.m10, m.m14, m.m8,
        m.m7, m.m2, m.m5, m.m3, m.m0, m.m1, m.m6, m.m4⟩ : NatBlock) = m4 := rfl
    have hm5eq : (⟨m.m9, m.m14, m.m11, m.m5, m.m8, m.m12, m.m15, m.m1,
        m.m13, m.m3, m.m0, m.m10, m.m2, m.m6, m.m4, m.m7⟩ : NatBlock) = m5 := rfl
    have hm6eq : (⟨m.m11, m.m15, m.m5, m.m0, m.m1, m.m9, m.m8, m.m6,
        m.m14, m.m10, m.m2, m.m12, m.m3, m.m4, m.m7, m.m13⟩ : NatBlock) = m6 := rfl
    unfold compressNat
    rw [roundNatK_eq_roundNatS]; dsimp only; rw [hs0eq, hm0eq]
    generalize roundNatS s0 m = r1
    rw [roundNatK_eq_roundNatS]; dsimp only; rw [hm1eq]
    generalize roundNatS r1 m1 = r2
    rw [roundNatK_eq_roundNatS]; dsimp only; rw [hm2eq]
    generalize roundNatS r2 m2 = r3
    rw [roundNatK_eq_roundNatS]; dsimp only; rw [hm3eq]
    generalize roundNatS r3 m3 = r4
    rw [roundNatK_eq_roundNatS]; dsimp only; rw [hm4eq]
    generalize roundNatS r4 m4 = r5
    rw [roundNatK_eq_roundNatS]; dsimp only; rw [hm5eq]
    generalize roundNatS r5 m5 = r6
    rw [roundNatK_eq_roundNatS]; dsimp only; rw [hm6eq]
  rw [hcomp]
  dsimp only
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := hr7.1
  refine ⟨⟨nat_xor_lt_M32 v0 v8, nat_xor_lt_M32 v1 v9, nat_xor_lt_M32 v2 v10, nat_xor_lt_M32 v3 v11,
           nat_xor_lt_M32 v4 v12, nat_xor_lt_M32 v5 v13, nat_xor_lt_M32 v6 v14, nat_xor_lt_M32 v7 v15⟩, ?_⟩
  have hs7Eq : (roundNatS (roundNatS (roundNatS (roundNatS (roundNatS (roundNatS (roundNatS s0 m) m1) m2) m3) m4) m5) m6).toCertiFri =
      Cryptix.CertiFRI.P3.Blake3.rounds 7
        ⟨cv.toDigest.w0, cv.toDigest.w1, cv.toDigest.w2, cv.toDigest.w3,
         cv.toDigest.w4, cv.toDigest.w5, cv.toDigest.w6, cv.toDigest.w7,
         Cryptix.CertiFRI.P3.Blake3.iv.w0, Cryptix.CertiFRI.P3.Blake3.iv.w1,
         Cryptix.CertiFRI.P3.Blake3.iv.w2, Cryptix.CertiFRI.P3.Blake3.iv.w3,
         counter.toUInt64.toUInt32, (counter.toUInt64 >>> 32).toUInt32,
         UInt32.ofNat blockLen, UInt32.ofNat flags⟩ m.toCertiFri := by
    rw [hr7.2, hr6.2, hr5.2, hr4.2, hr3.2, hr2.2, hr1.2]
    have hs0Eq : s0.toCertiFri =
        ⟨cv.toDigest.w0, cv.toDigest.w1, cv.toDigest.w2, cv.toDigest.w3,
         cv.toDigest.w4, cv.toDigest.w5, cv.toDigest.w6, cv.toDigest.w7,
         Cryptix.CertiFRI.P3.Blake3.iv.w0, Cryptix.CertiFRI.P3.Blake3.iv.w1,
         Cryptix.CertiFRI.P3.Blake3.iv.w2, Cryptix.CertiFRI.P3.Blake3.iv.w3,
         counter.toUInt64.toUInt32, (counter.toUInt64 >>> 32).toUInt32,
         UInt32.ofNat blockLen, UInt32.ofNat flags⟩ := by
      unfold s0 NatState.toCertiFri NatCV.toDigest Cryptix.CertiFRI.P3.Blake3.iv
      dsimp only
      rw [ui64_hi_eq, ui64_lo_eq]
      rfl
    rw [hs0Eq]
    rfl
  unfold Cryptix.CertiFRI.P3.Blake3.compress
  dsimp only
  rw [← hs7Eq]
  unfold NatCV.toDigest NatState.toCertiFri
  dsimp only
  rw [ui32_ofNat_xor v0 v8, ui32_ofNat_xor v1 v9, ui32_ofNat_xor v2 v10, ui32_ofNat_xor v3 v11,
      ui32_ofNat_xor v4 v12, ui32_ofNat_xor v5 v13, ui32_ofNat_xor v6 v14, ui32_ofNat_xor v7 v15]

/-! ## Section 4: Equivalence Between `Cryptix.CertiFRI.P3.Blake3.compress` and `Blake3.Pure.compress` -/

/-- Convert a `Cryptix.CertiFRI.P3.Digest` to a `Blake3.Pure.CV`. -/
def digestToPure (d : Digest) : Blake3.Pure.CV :=
  #v[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

private def stateToPure (s : Cryptix.CertiFRI.P3.Blake3.State) : Blake3.Pure.Block :=
  #v[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
     s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15]

private def blockToPure (m : Cryptix.CertiFRI.P3.Blake3.Block) : Blake3.Pure.Block :=
  #v[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
     m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]

private theorem g_step0 (s : Cryptix.CertiFRI.P3.Blake3.State) (x y : UInt32) :
    Blake3.Pure.g (stateToPure s) 0 4 8 12 x y =
      let (v0, v4, v8, v12) := Cryptix.CertiFRI.P3.Blake3.quarter s.v0 s.v4 s.v8 s.v12 x y
      stateToPure { s with v0, v4, v8, v12 } := rfl

private theorem g_step1 (s : Cryptix.CertiFRI.P3.Blake3.State) (x y : UInt32) :
    Blake3.Pure.g (stateToPure s) 1 5 9 13 x y =
      let (v1, v5, v9, v13) := Cryptix.CertiFRI.P3.Blake3.quarter s.v1 s.v5 s.v9 s.v13 x y
      stateToPure { s with v1, v5, v9, v13 } := rfl

private theorem g_step2 (s : Cryptix.CertiFRI.P3.Blake3.State) (x y : UInt32) :
    Blake3.Pure.g (stateToPure s) 2 6 10 14 x y =
      let (v2, v6, v10, v14) := Cryptix.CertiFRI.P3.Blake3.quarter s.v2 s.v6 s.v10 s.v14 x y
      stateToPure { s with v2, v6, v10, v14 } := rfl

private theorem g_step3 (s : Cryptix.CertiFRI.P3.Blake3.State) (x y : UInt32) :
    Blake3.Pure.g (stateToPure s) 3 7 11 15 x y =
      let (v3, v7, v11, v15) := Cryptix.CertiFRI.P3.Blake3.quarter s.v3 s.v7 s.v11 s.v15 x y
      stateToPure { s with v3, v7, v11, v15 } := rfl

private theorem g_step4 (s : Cryptix.CertiFRI.P3.Blake3.State) (x y : UInt32) :
    Blake3.Pure.g (stateToPure s) 0 5 10 15 x y =
      let (v0, v5, v10, v15) := Cryptix.CertiFRI.P3.Blake3.quarter s.v0 s.v5 s.v10 s.v15 x y
      stateToPure { s with v0, v5, v10, v15 } := rfl

private theorem g_step5 (s : Cryptix.CertiFRI.P3.Blake3.State) (x y : UInt32) :
    Blake3.Pure.g (stateToPure s) 1 6 11 12 x y =
      let (v1, v6, v11, v12) := Cryptix.CertiFRI.P3.Blake3.quarter s.v1 s.v6 s.v11 s.v12 x y
      stateToPure { s with v1, v6, v11, v12 } := rfl

private theorem g_step6 (s : Cryptix.CertiFRI.P3.Blake3.State) (x y : UInt32) :
    Blake3.Pure.g (stateToPure s) 2 7 8 13 x y =
      let (v2, v7, v8, v13) := Cryptix.CertiFRI.P3.Blake3.quarter s.v2 s.v7 s.v8 s.v13 x y
      stateToPure { s with v2, v7, v8, v13 } := rfl

private theorem g_step7 (s : Cryptix.CertiFRI.P3.Blake3.State) (x y : UInt32) :
    Blake3.Pure.g (stateToPure s) 3 4 9 14 x y =
      let (v3, v4, v9, v14) := Cryptix.CertiFRI.P3.Blake3.quarter s.v3 s.v4 s.v9 s.v14 x y
      stateToPure { s with v3, v4, v9, v14 } := rfl

private theorem pure_round_eq_certifri (s : Cryptix.CertiFRI.P3.Blake3.State)
    (m : Cryptix.CertiFRI.P3.Blake3.Block) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : UInt32)
    (sched : Vector (Fin 16) 16)
    (h0 : (blockToPure m)[sched[0]] = m0) (h1 : (blockToPure m)[sched[1]] = m1)
    (h2 : (blockToPure m)[sched[2]] = m2) (h3 : (blockToPure m)[sched[3]] = m3)
    (h4 : (blockToPure m)[sched[4]] = m4) (h5 : (blockToPure m)[sched[5]] = m5)
    (h6 : (blockToPure m)[sched[6]] = m6) (h7 : (blockToPure m)[sched[7]] = m7)
    (h8 : (blockToPure m)[sched[8]] = m8) (h9 : (blockToPure m)[sched[9]] = m9)
    (h10 : (blockToPure m)[sched[10]] = m10) (h11 : (blockToPure m)[sched[11]] = m11)
    (h12 : (blockToPure m)[sched[12]] = m12) (h13 : (blockToPure m)[sched[13]] = m13)
    (h14 : (blockToPure m)[sched[14]] = m14) (h15 : (blockToPure m)[sched[15]] = m15) :
    Blake3.Pure.round (stateToPure s) (blockToPure m) sched =
      stateToPure (Cryptix.CertiFRI.P3.Blake3.round s
        ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩) := by
  unfold Blake3.Pure.round Cryptix.CertiFRI.P3.Blake3.round
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  dsimp only
  rw [g_step0]
  rcases Cryptix.CertiFRI.P3.Blake3.quarter s.v0 s.v4 s.v8 s.v12 m0 m1 with ⟨v0, v4, v8, v12⟩
  dsimp only
  rw [g_step1]
  rcases Cryptix.CertiFRI.P3.Blake3.quarter s.v1 s.v5 s.v9 s.v13 m2 m3 with ⟨v1, v5, v9, v13⟩
  dsimp only
  rw [g_step2]
  rcases Cryptix.CertiFRI.P3.Blake3.quarter s.v2 s.v6 s.v10 s.v14 m4 m5 with ⟨v2, v6, v10, v14⟩
  dsimp only
  rw [g_step3]
  rcases Cryptix.CertiFRI.P3.Blake3.quarter s.v3 s.v7 s.v11 s.v15 m6 m7 with ⟨v3, v7, v11, v15⟩
  dsimp only
  rw [g_step4]
  rcases Cryptix.CertiFRI.P3.Blake3.quarter v0 v5 v10 v15 m8 m9 with ⟨v0', v5', v10', v15'⟩
  dsimp only
  rw [g_step5]
  rcases Cryptix.CertiFRI.P3.Blake3.quarter v1 v6 v11 v12 m10 m11 with ⟨v1', v6', v11', v12'⟩
  dsimp only
  rw [g_step6]
  rcases Cryptix.CertiFRI.P3.Blake3.quarter v2 v7 v8 v13 m12 m13 with ⟨v2', v7', v8', v13'⟩
  dsimp only
  rw [g_step7]

/-- `Cryptix.CertiFRI.P3.Blake3.compress` and `Blake3.Pure.compress` compute the exact same 8 words. -/
theorem certifri_compress_eq_pure (cv : Digest) (m : Cryptix.CertiFRI.P3.Blake3.Block)
    (counter : UInt64) (blockLen flags : UInt32) :
    digestToPure (Cryptix.CertiFRI.P3.Blake3.compress cv m counter blockLen flags) =
      Blake3.Pure.compress (digestToPure cv) (blockToPure m) counter blockLen flags := by
  unfold Blake3.Pure.compress Cryptix.CertiFRI.P3.Blake3.compress
  have hfold :
      Blake3.Pure.schedules.foldl (fun state schedule => Blake3.Pure.round state (blockToPure m) schedule)
        (Blake3.Pure.initialWords (digestToPure cv) counter blockLen flags) =
      stateToPure (Cryptix.CertiFRI.P3.Blake3.rounds 7
        ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7,
         Cryptix.CertiFRI.P3.Blake3.iv.w0, Cryptix.CertiFRI.P3.Blake3.iv.w1,
         Cryptix.CertiFRI.P3.Blake3.iv.w2, Cryptix.CertiFRI.P3.Blake3.iv.w3,
         counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags⟩ m) := by
    let s0 : Cryptix.CertiFRI.P3.Blake3.State :=
      ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7,
       Cryptix.CertiFRI.P3.Blake3.iv.w0, Cryptix.CertiFRI.P3.Blake3.iv.w1,
       Cryptix.CertiFRI.P3.Blake3.iv.w2, Cryptix.CertiFRI.P3.Blake3.iv.w3,
       counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags⟩
    have hinit : Blake3.Pure.initialWords (digestToPure cv) counter blockLen flags = stateToPure s0 := rfl
    rw [hinit]
    change Blake3.Pure.round (Blake3.Pure.round (Blake3.Pure.round (Blake3.Pure.round
      (Blake3.Pure.round (Blake3.Pure.round (Blake3.Pure.round (stateToPure s0)
        (blockToPure m) Blake3.Pure.schedules[0])
        (blockToPure m) Blake3.Pure.schedules[1])
        (blockToPure m) Blake3.Pure.schedules[2])
        (blockToPure m) Blake3.Pure.schedules[3])
        (blockToPure m) Blake3.Pure.schedules[4])
        (blockToPure m) Blake3.Pure.schedules[5])
        (blockToPure m) Blake3.Pure.schedules[6] = _
    rw [pure_round_eq_certifri s0 m m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
      m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15 Blake3.Pure.schedules[0]
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [pure_round_eq_certifri _ m m.m2 m.m6 m.m3 m.m10 m.m7 m.m0 m.m4 m.m13
      m.m1 m.m11 m.m12 m.m5 m.m9 m.m14 m.m15 m.m8 Blake3.Pure.schedules[1]
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [pure_round_eq_certifri _ m m.m3 m.m4 m.m10 m.m12 m.m13 m.m2 m.m7 m.m14
      m.m6 m.m5 m.m9 m.m0 m.m11 m.m15 m.m8 m.m1 Blake3.Pure.schedules[2]
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [pure_round_eq_certifri _ m m.m10 m.m7 m.m12 m.m9 m.m14 m.m3 m.m13 m.m15
      m.m4 m.m0 m.m11 m.m2 m.m5 m.m8 m.m1 m.m6 Blake3.Pure.schedules[3]
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [pure_round_eq_certifri _ m m.m12 m.m13 m.m9 m.m11 m.m15 m.m10 m.m14 m.m8
      m.m7 m.m2 m.m5 m.m3 m.m0 m.m1 m.m6 m.m4 Blake3.Pure.schedules[4]
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [pure_round_eq_certifri _ m m.m9 m.m14 m.m11 m.m5 m.m8 m.m12 m.m15 m.m1
      m.m13 m.m3 m.m0 m.m10 m.m2 m.m6 m.m4 m.m7 Blake3.Pure.schedules[5]
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [pure_round_eq_certifri _ m m.m11 m.m15 m.m5 m.m0 m.m1 m.m9 m.m8 m.m6
      m.m14 m.m10 m.m2 m.m12 m.m3 m.m4 m.m7 m.m13 Blake3.Pure.schedules[6]
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rfl
  rw [hfold]
  rfl

/-- `compressNat` equals `Blake3.Pure.compress`. -/
theorem compressNat_eq_pure {cv : NatCV} {m : NatBlock} {counter blockLen flags : Nat}
    (hcv : cv.isU32) (hm : m.isU32) (hbl : blockLen < M32) (hfl : flags < M32) :
    (compressNat cv m counter blockLen flags).toPure =
      Blake3.Pure.compress cv.toPure m.toPure counter.toUInt64
        (UInt32.ofNat blockLen) (UInt32.ofNat flags) := by
  have hc := (compressNat_spec (counter := counter) hcv hm hbl hfl).2
  have h1 : (compressNat cv m counter blockLen flags).toPure =
      digestToPure (compressNat cv m counter blockLen flags).toDigest := rfl
  rw [h1, hc, certifri_compress_eq_pure]
  rfl

/-- `cvToBytesNat` equals `(Blake3.Pure.cvBytes cv.toPure).toList`. -/
theorem cvToBytesNat_eq_pure {cv : NatCV} (hcv : cv.isU32) :
    cvToBytesNat cv = (Blake3.Pure.cvBytes cv.toPure).toList := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hcv
  have hword : ∀ w, w < M32 →
      wordToBytesNat w = (Blake3.Pure.wordBytes (UInt32.ofNat w)).toList := by
    intro w hw
    have hto : (UInt32.ofNat w).toNat = w := ui32_toNat_ofNat_lt hw
    unfold wordToBytesNat Blake3.Pure.wordBytes
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < 4 := by simpa using hi1
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [hto, Nat.toUInt8]
  have happ2 : ∀ (a b : List UInt8) (i : Nat) (h : i < (a ++ b).length),
      (a ++ b)[i]'h = if hlt : i < a.length then a[i]'hlt else b[i - a.length]'(by simp at h; omega) := by
    intro a b i h
    by_cases hlt : i < a.length
    · simp [hlt, List.getElem_append_left]
    · simp only [hlt, ↓reduceDIte]
      exact List.getElem_append_right (Nat.le_of_not_lt hlt)
  unfold cvToBytesNat
  rw [hword _ h0, hword _ h1, hword _ h2, hword _ h3,
      hword _ h4, hword _ h5, hword _ h6, hword _ h7]
  apply List.ext_getElem
  · simp [Blake3.Pure.cvBytes]
  · intro i hi1 hi2
    have hi : i < 32 := by simpa [Blake3.Pure.cvBytes] using hi2
    simp only [Blake3.Pure.cvBytes, Vector.getElem_toList, Vector.getElem_ofFn]
    have hq : i / 4 < 8 := by omega
    have hcvGet : ∀ j (hj : j < 8),
        (Blake3.Pure.wordBytes (cv.toPure[j]'hj)).toList[i % 4]'(by simp; omega) =
          (Blake3.Pure.wordBytes (cv.toPure[j]'hj))[i % 4]'(by omega) := fun _ _ => rfl
    -- Peeling 7 right-most appends using `happ2`
    rw [happ2]; simp only [List.length_append, Vector.length_toList]
    split
    · rename_i h28
      rw [happ2]; simp only [List.length_append, Vector.length_toList]
      split
      · rename_i h24
        rw [happ2]; simp only [List.length_append, Vector.length_toList]
        split
        · rename_i h20
          rw [happ2]; simp only [List.length_append, Vector.length_toList]
          split
          · rename_i h16
            rw [happ2]; simp only [List.length_append, Vector.length_toList]
            split
            · rename_i h12
              rw [happ2]; simp only [List.length_append, Vector.length_toList]
              split
              · rename_i h8
                rw [happ2]; simp only [Vector.length_toList]
                split
                · rename_i h4
                  have hdiv : i / 4 = 0 := by omega
                  have hmod : i % 4 = i := by omega
                  simp only [hdiv, hmod]; rfl
                · rename_i h4
                  have hdiv : i / 4 = 1 := by omega
                  have hmod : i % 4 = i - 4 := by omega
                  simp only [hdiv, hmod]; rfl
              · rename_i h8
                have hdiv : i / 4 = 2 := by omega
                have hmod : i % 4 = i - 8 := by omega
                simp only [hdiv, hmod]; rfl
            · rename_i h12
              have hdiv : i / 4 = 3 := by omega
              have hmod : i % 4 = i - 12 := by omega
              simp only [hdiv, hmod]; rfl
          · rename_i h16
            have hdiv : i / 4 = 4 := by omega
            have hmod : i % 4 = i - 16 := by omega
            simp only [hdiv, hmod]; rfl
        · rename_i h20
          have hdiv : i / 4 = 5 := by omega
          have hmod : i % 4 = i - 20 := by omega
          simp only [hdiv, hmod]; rfl
      · rename_i h24
        have hdiv : i / 4 = 6 := by omega
        have hmod : i % 4 = i - 24 := by omega
        simp only [hdiv, hmod]; rfl
    · rename_i h28
      have hdiv : i / 4 = 7 := by omega
      have hmod : i % 4 = i - 28 := by omega
      simp only [hdiv, hmod]; rfl

/-! ## Section 5: Chunk Reading Equivalence (`readChunkNat` ↔ `Blake3.Pure` & `Cryptix.CertiFRI.P3.Blake3`) -/

private def readWord (bs : List UInt8) : Nat × Nat × List UInt8 :=
  readWordK bs fun w n r => (w, n, r)

private theorem readWordK_eq {α : Type} (bs : List UInt8) (k : Nat → Nat → List UInt8 → α) :
    readWordK bs k = k (readWord bs).1 (readWord bs).2.1 (readWord bs).2.2 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> rfl

private theorem readWord_spec (bs : List UInt8) :
    (readWord bs).1 < M32 ∧ (readWord bs).2.1 = min 4 bs.length ∧
    (readWord bs).2.2 = bs.drop 4 ∧
    UInt32.ofNat (readWord bs).1 =
      Blake3.Pure.bytesWord (Vector.ofFn fun i : Fin 4 => bs[i.val]?.getD 0) := by
  have hb : ∀ x : UInt8, x.toNat < 256 := fun x => x.toBitVec.isLt
  have hvec4 : ∀ (a0 a1 a2 a3 : UInt8) (f : Fin 4 → UInt8),
      f 0 = a0 → f 1 = a1 → f 2 = a2 → f 3 = a3 →
      (Vector.ofFn f).toList = [a0, a1, a2, a3] := by
    intro a0 a1 a2 a3 f h0 h1 h2 h3
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < 4 := by simpa using hi1
      match i, hi with
      | 0, _ => simpa using h0
      | 1, _ => simpa using h1
      | 2, _ => simpa using h2
      | 3, _ => simpa using h3
  match bs with
  | [] => refine ⟨by decide, rfl, rfl, rfl⟩
  | [b0] =>
    have h0 := hb b0
    unfold readWord readWordK; dsimp only
    refine ⟨by unfold M32; omega, rfl, rfl, ?_⟩
    unfold Blake3.Pure.bytesWord Blake3.Pure.littleEndian
    rw [hvec4 b0 0 0 0 _ rfl rfl rfl rfl]; simp
  | [b0, b1] =>
    have h0 := hb b0; have h1 := hb b1
    unfold readWord readWordK; dsimp only
    refine ⟨by unfold M32; omega, rfl, rfl, ?_⟩
    unfold Blake3.Pure.bytesWord Blake3.Pure.littleEndian
    rw [hvec4 b0 b1 0 0 _ rfl rfl rfl rfl]
    congr 1; simp; omega
  | [b0, b1, b2] =>
    have h0 := hb b0; have h1 := hb b1; have h2 := hb b2
    unfold readWord readWordK; dsimp only
    refine ⟨by unfold M32; omega, rfl, rfl, ?_⟩
    unfold Blake3.Pure.bytesWord Blake3.Pure.littleEndian
    rw [hvec4 b0 b1 b2 0 _ rfl rfl rfl rfl]
    congr 1; simp; omega
  | b0 :: b1 :: b2 :: b3 :: rest =>
    have h0 := hb b0; have h1 := hb b1; have h2 := hb b2; have h3 := hb b3
    unfold readWord readWordK; dsimp only
    refine ⟨by unfold M32; omega, by simp, rfl, ?_⟩
    unfold Blake3.Pure.bytesWord Blake3.Pure.littleEndian
    rw [hvec4 b0 b1 b2 b3 _ rfl rfl rfl rfl]
    congr 1; simp; omega

private def readBlock (bs : List UInt8) : NatBlock × Nat × List UInt8 :=
  readBlockK bs fun b n r => (b, n, r)

private theorem readBlockK_eq {α : Type} (bs : List UInt8) (k : NatBlock → Nat → List UInt8 → α) :
    readBlockK bs k = k (readBlock bs).1 (readBlock bs).2.1 (readBlock bs).2.2 := by
  unfold readBlock
  unfold readBlockK
  simp only [readWordK_eq]

private theorem bytesWord_eq_littleEndianWord32 (bs : List UInt8) (offset : Nat) :
    Blake3.Pure.bytesWord (Vector.ofFn fun i : Fin 4 => bs[offset + i.val]?.getD 0) =
      LittleEndian.word32 ⟨bs.toArray⟩ offset := by
  have get_eq : ∀ j, LittleEndian.byteOrZero ⟨bs.toArray⟩ (offset + j) = bs[offset + j]?.getD 0 := by
    intro j
    unfold LittleEndian.byteOrZero
    by_cases h : offset + j < bs.length
    · have hsz : offset + j < (ByteArray.mk bs.toArray).size := by
        simpa [ByteArray.size] using h
      simp only [hsz, ↓reduceDIte, List.getElem?_eq_getElem h]
      rfl
    · have hsz : ¬ (offset + j < (ByteArray.mk bs.toArray).size) := by
        simpa [ByteArray.size] using h
      have hge : bs.length ≤ offset + j := by omega
      simp only [hsz, ↓reduceDIte, List.getElem?_eq_none hge]
      rfl
  unfold Blake3.Pure.bytesWord Blake3.Pure.littleEndian LittleEndian.word32
  have hvec : (Vector.ofFn fun i : Fin 4 => bs[offset + i.val]?.getD 0).toList =
      [bs[offset]?.getD 0, bs[offset + 1]?.getD 0, bs[offset + 2]?.getD 0, bs[offset + 3]?.getD 0] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < 4 := by simpa using hi1
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp
  rw [hvec]
  simp only [List.foldr_cons, List.foldr_nil]
  have hb0 : (bs[offset]?.getD 0).toNat < 256 := (bs[offset]?.getD 0).toBitVec.isLt
  have hb1 : (bs[offset + 1]?.getD 0).toNat < 256 := (bs[offset + 1]?.getD 0).toBitVec.isLt
  have hb2 : (bs[offset + 2]?.getD 0).toNat < 256 := (bs[offset + 2]?.getD 0).toBitVec.isLt
  have hb3 : (bs[offset + 3]?.getD 0).toNat < 256 := (bs[offset + 3]?.getD 0).toBitVec.isLt
  have hge0 := get_eq 0
  have hge1 := get_eq 1
  have hge2 := get_eq 2
  have hge3 := get_eq 3
  simp only [Nat.add_zero] at hge0
  rw [hge0, hge1, hge2, hge3]
  apply ui32_eq_of_toNat
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft]
  have htoU : ∀ b : UInt8, b.toUInt32.toNat = b.toNat := fun _ => rfl
  have h8  : (8 : UInt32).toNat % 32 = 8 := by decide
  have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
  have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
  rw [htoU, htoU, htoU, htoU, h8, h16, h24]
  generalize (bs[offset]?.getD 0).toNat = a0 at hb0 ⊢
  generalize (bs[offset + 1]?.getD 0).toNat = a1 at hb1 ⊢
  generalize (bs[offset + 2]?.getD 0).toNat = a2 at hb2 ⊢
  generalize (bs[offset + 3]?.getD 0).toNat = a3 at hb3 ⊢
  have hb0' : a0 < 2 ^ 8 := hb0
  have hb1' : a1 < 2 ^ 8 := hb1
  have hb2' : a2 < 2 ^ 8 := hb2
  have hlt : a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * 0))) < M32 := by unfold M32; omega
  have hlt32 : a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * 0))) < 2 ^ 32 := hlt
  rw [ui32_toNat_ofNat_lt hlt]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hk : k < 32
  · simp only [hk, decide_true, Bool.true_and]
    have hsum : a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * 0))) =
        a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * a3)) := by omega
    rw [hsum, Nat.add_comm a0, Nat.testBit_two_pow_mul_add _ hb0]
    by_cases hk8 : k < 8
    · have h16' : ¬ (16 ≤ k) := by omega
      have h24' : ¬ (24 ≤ k) := by omega
      have h8' : ¬ (8 ≤ k) := by omega
      simp [hk8, h8', h16', h24']
    · rw [Nat.add_comm a1, Nat.testBit_two_pow_mul_add _ hb1]
      by_cases hk16 : k < 16
      · have hsub8 : k - 8 < 8 := by omega
        have h8' : 8 ≤ k := by omega
        have h16' : ¬ (16 ≤ k) := by omega
        have h24' : ¬ (24 ≤ k) := by omega
        have ha0 : a0.testBit k = false :=
          testBit_false_of_lt (Nat.lt_of_lt_of_le hb0' (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hk8, hsub8, h8', h16', h24', ha0]
      · rw [Nat.add_comm a2, Nat.testBit_two_pow_mul_add _ hb2]
        by_cases hk24 : k < 24
        · have hsub8 : ¬ (k - 8 < 8) := by omega
          have hsub16 : k - 8 - 8 < 8 := by omega
          have hsub16' : k - 16 = k - 8 - 8 := by omega
          have h8' : 8 ≤ k := by omega
          have h16' : 16 ≤ k := by omega
          have h24' : ¬ (24 ≤ k) := by omega
          have ha0 : a0.testBit k = false :=
            testBit_false_of_lt (Nat.lt_of_lt_of_le hb0' (Nat.pow_le_pow_right (by omega) (by omega)))
          have ha1 : a1.testBit (k - 8) = false :=
            testBit_false_of_lt (Nat.lt_of_lt_of_le hb1' (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hk8, hsub8, hsub16, hsub16', h8', h16', h24', ha0, ha1]
        · have hsub8 : ¬ (k - 8 < 8) := by omega
          have hsub16 : ¬ (k - 8 - 8 < 8) := by omega
          have hsub24 : k - 24 = k - 8 - 8 - 8 := by omega
          have h8' : 8 ≤ k := by omega
          have h16' : 16 ≤ k := by omega
          have h24' : 24 ≤ k := by omega
          have ha0 : a0.testBit k = false :=
            testBit_false_of_lt (Nat.lt_of_lt_of_le hb0' (Nat.pow_le_pow_right (by omega) (by omega)))
          have ha1 : a1.testBit (k - 8) = false :=
            testBit_false_of_lt (Nat.lt_of_lt_of_le hb1' (Nat.pow_le_pow_right (by omega) (by omega)))
          have ha2 : a2.testBit (k - 16) = false :=
            testBit_false_of_lt (Nat.lt_of_lt_of_le hb2' (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hk8, hsub8, hsub16, hsub24, h8', h16', h24', ha0, ha1, ha2]
  · simp only [hk, decide_false, Bool.false_and]
    have hlt' : a0 + 256 * (a1 + 256 * (a2 + 256 * a3)) < 2 ^ k := by
      have : a0 + 256 * (a1 + 256 * (a2 + 256 * a3)) < 2 ^ 32 := by simpa using hlt32
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    have h0 : a0 < 2 ^ k := Nat.lt_of_lt_of_le hb0' (Nat.pow_le_pow_right (by omega) (by omega))
    simp [testBit_false_of_lt hlt', testBit_false_of_lt h0]

private theorem readBlock_spec (bs : List UInt8) :
    let (blk, n, r) := readBlock bs
    blk.isU32 ∧ n = min 64 bs.length ∧ r = bs.drop 64 ∧
    blk.toPure = Blake3.Pure.blockWords (bs.take 64) ∧
    blk.toCertiFri = Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩ 0 := by
  unfold readBlock readBlockK
  simp only [readWordK_eq]
  rcases h0 : readWord bs with ⟨m0, n0, r1⟩
  have s0 := readWord_spec bs; rw [h0] at s0
  rcases h1 : readWord r1 with ⟨m1, n1, r2⟩
  have s1 := readWord_spec r1; rw [h1] at s1
  rcases h2 : readWord r2 with ⟨m2, n2, r3⟩
  have s2 := readWord_spec r2; rw [h2] at s2
  rcases h3 : readWord r3 with ⟨m3, n3, r4⟩
  have s3 := readWord_spec r3; rw [h3] at s3
  rcases h4 : readWord r4 with ⟨m4, n4, r5⟩
  have s4 := readWord_spec r4; rw [h4] at s4
  rcases h5 : readWord r5 with ⟨m5, n5, r6⟩
  have s5 := readWord_spec r5; rw [h5] at s5
  rcases h6 : readWord r6 with ⟨m6, n6, r7⟩
  have s6 := readWord_spec r6; rw [h6] at s6
  rcases h7 : readWord r7 with ⟨m7, n7, r8⟩
  have s7 := readWord_spec r7; rw [h7] at s7
  rcases h8 : readWord r8 with ⟨m8, n8, r9⟩
  have s8 := readWord_spec r8; rw [h8] at s8
  rcases h9 : readWord r9 with ⟨m9, n9, r10⟩
  have s9 := readWord_spec r9; rw [h9] at s9
  rcases h10 : readWord r10 with ⟨m10, n10, r11⟩
  have s10 := readWord_spec r10; rw [h10] at s10
  rcases h11 : readWord r11 with ⟨m11, n11, r12⟩
  have s11 := readWord_spec r11; rw [h11] at s11
  rcases h12 : readWord r12 with ⟨m12, n12, r13⟩
  have s12 := readWord_spec r12; rw [h12] at s12
  rcases h13 : readWord r13 with ⟨m13, n13, r14⟩
  have s13 := readWord_spec r13; rw [h13] at s13
  rcases h14 : readWord r14 with ⟨m14, n14, r15⟩
  have s14 := readWord_spec r14; rw [h14] at s14
  rcases h15 : readWord r15 with ⟨m15, n15, r16⟩
  have s15 := readWord_spec r15; rw [h15] at s15
  dsimp only at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 ⊢
  have d1  : r1  = bs.drop 4  := s0.2.2.1
  have d2  : r2  = bs.drop 8  := by rw [s1.2.2.1, d1, List.drop_drop]
  have d3  : r3  = bs.drop 12 := by rw [s2.2.2.1, d2, List.drop_drop]
  have d4  : r4  = bs.drop 16 := by rw [s3.2.2.1, d3, List.drop_drop]
  have d5  : r5  = bs.drop 20 := by rw [s4.2.2.1, d4, List.drop_drop]
  have d6  : r6  = bs.drop 24 := by rw [s5.2.2.1, d5, List.drop_drop]
  have d7  : r7  = bs.drop 28 := by rw [s6.2.2.1, d6, List.drop_drop]
  have d8  : r8  = bs.drop 32 := by rw [s7.2.2.1, d7, List.drop_drop]
  have d9  : r9  = bs.drop 36 := by rw [s8.2.2.1, d8, List.drop_drop]
  have d10 : r10 = bs.drop 40 := by rw [s9.2.2.1, d9, List.drop_drop]
  have d11 : r11 = bs.drop 44 := by rw [s10.2.2.1, d10, List.drop_drop]
  have d12 : r12 = bs.drop 48 := by rw [s11.2.2.1, d11, List.drop_drop]
  have d13 : r13 = bs.drop 52 := by rw [s12.2.2.1, d12, List.drop_drop]
  have d14 : r14 = bs.drop 56 := by rw [s13.2.2.1, d13, List.drop_drop]
  have d15 : r15 = bs.drop 60 := by rw [s14.2.2.1, d14, List.drop_drop]
  have d16 : r16 = bs.drop 64 := by rw [s15.2.2.1, d15, List.drop_drop]
  have hminStep : ∀ a b : Nat, min 4 a + min b (a - 4) = min (b + 4) a := fun a b => by omega
  have nEq : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 + n15 =
      min 64 bs.length := by
    rw [s0.2.1, s1.2.1, s2.2.1, s3.2.1, s4.2.1, s5.2.1, s6.2.1, s7.2.1,
        s8.2.1, s9.2.1, s10.2.1, s11.2.1, s12.2.1, s13.2.1, s14.2.1, s15.2.1,
        d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
    simp only [List.length_drop, Nat.add_assoc]
    have h14 : min 4 (bs.length - 56) + min 4 (bs.length - 60) = min 8 (bs.length - 56) := by omega
    have h13 : min 4 (bs.length - 52) + min 8 (bs.length - 56) = min 12 (bs.length - 52) := by omega
    have h12 : min 4 (bs.length - 48) + min 12 (bs.length - 52) = min 16 (bs.length - 48) := by omega
    have h11 : min 4 (bs.length - 44) + min 16 (bs.length - 48) = min 20 (bs.length - 44) := by omega
    have h10 : min 4 (bs.length - 40) + min 20 (bs.length - 44) = min 24 (bs.length - 40) := by omega
    have h9' : min 4 (bs.length - 36) + min 24 (bs.length - 40) = min 28 (bs.length - 36) := by omega
    have h8' : min 4 (bs.length - 32) + min 28 (bs.length - 36) = min 32 (bs.length - 32) := by omega
    have h7' : min 4 (bs.length - 28) + min 32 (bs.length - 32) = min 36 (bs.length - 28) := by omega
    have h6' : min 4 (bs.length - 24) + min 36 (bs.length - 28) = min 40 (bs.length - 24) := by omega
    have h5' : min 4 (bs.length - 20) + min 40 (bs.length - 24) = min 44 (bs.length - 20) := by omega
    have h4' : min 4 (bs.length - 16) + min 44 (bs.length - 20) = min 48 (bs.length - 16) := by omega
    have h3' : min 4 (bs.length - 12) + min 48 (bs.length - 16) = min 52 (bs.length - 12) := by omega
    have h2' : min 4 (bs.length - 8) + min 52 (bs.length - 12) = min 56 (bs.length - 8) := by omega
    have h1' : min 4 (bs.length - 4) + min 56 (bs.length - 8) = min 60 (bs.length - 4) := by omega
    have h0' : min 4 bs.length + min 60 (bs.length - 4) = min 64 bs.length := hminStep bs.length 60
    rw [h14, h13, h12, h11, h10, h9', h8', h7', h6', h5', h4', h3', h2', h1', h0']
  have wEq : ∀ (k : Nat) (x : Nat)
      (h : UInt32.ofNat x = Blake3.Pure.bytesWord (Vector.ofFn fun i : Fin 4 => (bs.drop (4 * k))[i.val]?.getD 0)),
      k < 16 →
      UInt32.ofNat x = Blake3.Pure.bytesWord (Vector.ofFn fun i : Fin 4 => (bs.take 64).toArray[k * 4 + i.val]?.getD 0) ∧
      UInt32.ofNat x = LittleEndian.word32 ⟨bs.toArray⟩ (4 * k) := by
    intro k x h hk
    rw [h]
    constructor
    · congr 1
      ext i hi
      simp only [Vector.getElem_ofFn, List.getElem?_drop, List.getElem?_toArray, List.getElem?_take]
      have hlt : k * 4 + i < 64 := by omega
      simp [hlt, Nat.mul_comm]
    · have : (Vector.ofFn fun i : Fin 4 => (bs.drop (4 * k))[i.val]?.getD 0) =
          (Vector.ofFn fun i : Fin 4 => bs[4 * k + i.val]?.getD 0) := by
        ext i hi; simp [List.getElem?_drop]
      rw [this, bytesWord_eq_littleEndianWord32]
  have hw0 := wEq 0 _ (by simpa using s0.2.2.2) (by omega)
  have hw1 := wEq 1 _ (by simpa [d1] using s1.2.2.2) (by omega)
  have hw2 := wEq 2 _ (by simpa [d2] using s2.2.2.2) (by omega)
  have hw3 := wEq 3 _ (by simpa [d3] using s3.2.2.2) (by omega)
  have hw4 := wEq 4 _ (by simpa [d4] using s4.2.2.2) (by omega)
  have hw5 := wEq 5 _ (by simpa [d5] using s5.2.2.2) (by omega)
  have hw6 := wEq 6 _ (by simpa [d6] using s6.2.2.2) (by omega)
  have hw7 := wEq 7 _ (by simpa [d7] using s7.2.2.2) (by omega)
  have hw8 := wEq 8 _ (by simpa [d8] using s8.2.2.2) (by omega)
  have hw9 := wEq 9 _ (by simpa [d9] using s9.2.2.2) (by omega)
  have hw10 := wEq 10 _ (by simpa [d10] using s10.2.2.2) (by omega)
  have hw11 := wEq 11 _ (by simpa [d11] using s11.2.2.2) (by omega)
  have hw12 := wEq 12 _ (by simpa [d12] using s12.2.2.2) (by omega)
  have hw13 := wEq 13 _ (by simpa [d13] using s13.2.2.2) (by omega)
  have hw14 := wEq 14 _ (by simpa [d14] using s14.2.2.2) (by omega)
  have hw15 := wEq 15 _ (by simpa [d15] using s15.2.2.2) (by omega)
  refine ⟨⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1,
           s8.1, s9.1, s10.1, s11.1, s12.1, s13.1, s14.1, s15.1⟩,
          nEq, d16, ?_, ?_⟩
  · unfold NatBlock.toPure Blake3.Pure.blockWords
    ext i hi
    simp only [Vector.getElem_ofFn]
    match i, hi with
    | 0, _ => exact hw0.1
    | 1, _ => exact hw1.1
    | 2, _ => exact hw2.1
    | 3, _ => exact hw3.1
    | 4, _ => exact hw4.1
    | 5, _ => exact hw5.1
    | 6, _ => exact hw6.1
    | 7, _ => exact hw7.1
    | 8, _ => exact hw8.1
    | 9, _ => exact hw9.1
    | 10, _ => exact hw10.1
    | 11, _ => exact hw11.1
    | 12, _ => exact hw12.1
    | 13, _ => exact hw13.1
    | 14, _ => exact hw14.1
    | 15, _ => exact hw15.1
    | _ + 16, hi => omega
  · unfold NatBlock.toCertiFri Cryptix.CertiFRI.P3.Blake3.bytesBlock
    simp only [Nat.mul_zero, Nat.zero_add, hw0.2, hw1.2, hw2.2, hw3.2, hw4.2, hw5.2, hw6.2, hw7.2,
      hw8.2, hw9.2, hw10.2, hw11.2, hw12.2, hw13.2, hw14.2, hw15.2]

/-- `NatOutput` converted to `Blake3.Pure.Output`. -/
def NatOutput.toPure (o : NatOutput) : Blake3.Pure.Output :=
  ⟨o.cv.toPure, o.block.toPure, UInt32.ofNat o.blockLen, o.counter.toUInt64, UInt32.ofNat o.flags⟩

/-- `NatOutput` converted to `Cryptix.CertiFRI.P3.Blake3.Node`. -/
def NatOutput.toCertiFri (o : NatOutput) : Cryptix.CertiFRI.P3.Blake3.Node :=
  ⟨o.cv.toDigest, o.block.toCertiFri, o.counter.toUInt64, UInt32.ofNat o.blockLen, UInt32.ofNat o.flags⟩

/-- Validity invariant on `NatOutput`. -/
def NatOutput.isU32 (o : NatOutput) : Prop :=
  o.cv.isU32 ∧ o.block.isU32 ∧ o.blockLen < M32 ∧ o.flags < M32

private theorem readChunkAux_pure_spec (counter : Nat) :
    ∀ (fuel : Nat) (cv : NatCV) (isStart : Bool) (accLen : Nat) (bs : List UInt8)
      (out : NatOutput) (len : Nat),
      cv.isU32 →
      readChunkAux 0 counter fuel cv isStart accLen bs = some (out, len) →
      len = accLen + bs.length ∧ bs.length ≤ 64 * fuel ∧ out.isU32 ∧
      out.toPure = Blake3.Pure.chunkLoop counter.toUInt64 cv.toPure isStart bs := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro cv isStart accLen bs out len hcv h
    unfold readChunkAux at h
    rw [readBlockK_eq] at h
    have hrb := readBlock_spec bs
    dsimp only at h hrb
    obtain ⟨hblkU, hblen, hrest, hblkPure, _⟩ := hrb
    match hrm : (readBlock bs).2.2 with
    | [] =>
      rw [hrm] at h hrest
      have hle : bs.length ≤ 64 := by
        have := congrArg List.length hrest
        simp at this
        omega
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hblEq : (readBlock bs).2.1 = bs.length := by rw [hblen]; omega
      have htake : bs.take 64 = bs := List.take_of_length_le hle
      rw [htake] at hblkPure
      have hblLt : (readBlock bs).2.1 < M32 := by unfold M32; omega
      have hflLt : (0 ||| if isStart = true then 3 else 2) < M32 := by
        cases isStart <;> decide
      refine ⟨by omega, by omega, ⟨hcv, hblkU, hblLt, hflLt⟩, ?_⟩
      rw [Blake3.Pure.chunkLoop]
      simp only [hle, ↓reduceDIte, NatOutput.toPure, hblkPure, hblEq, Nat.toUInt32]
      cases isStart <;> rfl
    | b :: rs =>
      rw [hrm] at h hrest
      have hgt : ¬ (bs.length ≤ 64) := by
        have := congrArg List.length hrest
        simp at this
        omega
      have hflLt : (if isStart then (0 : Nat) ||| 1 else 0) < M32 := by
        cases isStart <;> decide
      have hcomp := compressNat_spec (counter := counter) (blockLen := 64)
        (flags := if isStart then 0 ||| 1 else 0) hcv hblkU (by decide) hflLt
      have hcompPure := compressNat_eq_pure (counter := counter) (blockLen := 64)
        (flags := if isStart then 0 ||| 1 else 0) hcv hblkU (by decide) hflLt
      have hrec := ih _ false (accLen + 64) (b :: rs) out len hcomp.1 h
      have hlenRest : (b :: rs).length = bs.length - 64 := by
        have := congrArg List.length hrest
        simpa using this
      refine ⟨by omega, by omega, hrec.2.2.1, ?_⟩
      rw [Blake3.Pure.chunkLoop]
      simp only [hgt, ↓reduceDIte]
      rw [hrec.2.2.2, hrest, hcompPure, hblkPure]
      have hflEq : UInt32.ofNat (if isStart then (0 : Nat) ||| 1 else 0) = if isStart then 1 else 0 := by
        cases isStart <;> rfl
      rw [hflEq]
      rfl

/-- `readChunkNat` on plain mode (`ivNat`, `0`) matches `Blake3.Pure.chunkOutput`. -/
theorem readChunkNat_pure_spec {counter : Nat} {bs : List UInt8} {out : NatOutput} {len : Nat}
    (h : readChunkNat ivNat 0 counter bs = some (out, len)) :
    bs.length = len ∧ len ≤ 1024 ∧ out.isU32 ∧
      out.toPure = Blake3.Pure.chunkOutput counter.toUInt64 bs := by
  have hiv : ivNat.isU32 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hspec := readChunkAux_pure_spec counter 16 ivNat true 0 bs out len hiv h
  refine ⟨by omega, by omega, hspec.2.2.1, ?_⟩
  have hivEq : ivNat.toPure = Blake3.Pure.iv := rfl
  unfold Blake3.Pure.chunkOutput
  rw [← hivEq]
  exact hspec.2.2.2

/-- `Cryptix.CertiFRI.P3.Blake3` single-chunk node on a `≤ 1024 B` byte slice `bs` at chunk index `counter`. -/
def certifriChunkNode (key : Digest) (flags : UInt32) (counter : Nat) (bs : List UInt8) :
    Cryptix.CertiFRI.P3.Blake3.Node :=
  let blocks := max 1 ((bs.length + 63) / 64)
  { cv := Cryptix.CertiFRI.P3.Blake3.chainBlocksWith flags (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩)
      0 counter.toUInt64 (blocks - 1) 0 key
    block := Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩ (blocks - 1)
    counter := counter.toUInt64
    blockLen := (bs.length - 64 * (blocks - 1)).toUInt32
    flags := flags ||| if blocks = 1 then
      Cryptix.CertiFRI.P3.Blake3.flagChunkStart ||| Cryptix.CertiFRI.P3.Blake3.flagChunkEnd
    else Cryptix.CertiFRI.P3.Blake3.flagChunkEnd }

private theorem bytesBlock_drop64 (bs : List UInt8) (i : Nat) :
    Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨(bs.drop 64).toArray⟩ i =
      Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩ (i + 1) := by
  have hw : ∀ k, LittleEndian.word32 ⟨(bs.drop 64).toArray⟩ (64 * i + 4 * k) =
      LittleEndian.word32 ⟨bs.toArray⟩ (64 * (i + 1) + 4 * k) := by
    intro k
    rw [← bytesWord_eq_littleEndianWord32, ← bytesWord_eq_littleEndianWord32]
    congr 1
    ext j
    simp only [Vector.getElem_ofFn, List.getElem?_drop]
    congr 2
    omega
  unfold Cryptix.CertiFRI.P3.Blake3.bytesBlock
  simp only [hw]

private theorem chainBlocksWith_congr_ge (flags : UInt32)
    (f g : Nat → Cryptix.CertiFRI.P3.Blake3.Block) (counter : UInt64) :
    ∀ (count j : Nat) (cv : Digest),
      (∀ i, j ≤ i → i < j + count → f i = g i) →
      Cryptix.CertiFRI.P3.Blake3.chainBlocksWith flags f 0 counter count j cv =
      Cryptix.CertiFRI.P3.Blake3.chainBlocksWith flags g 0 counter count j cv := by
  intro count
  induction count with
  | zero => intro _ _ _; rfl
  | succ count ih =>
    intro j cv hfg
    unfold Cryptix.CertiFRI.P3.Blake3.chainBlocksWith
    simp only [Nat.zero_add]
    rw [hfg j (Nat.le_refl _) (by omega)]
    exact ih (j + 1) _ (fun i h1 h2 => hfg i (by omega) (by omega))

private theorem chainBlocksWith_shift_ge1 (flags : UInt32)
    (f : Nat → Cryptix.CertiFRI.P3.Blake3.Block) (counter : UInt64) :
    ∀ (count j : Nat) (cv : Digest),
      1 ≤ j →
      Cryptix.CertiFRI.P3.Blake3.chainBlocksWith flags (fun i => f (i + 1)) 0 counter count j cv =
      Cryptix.CertiFRI.P3.Blake3.chainBlocksWith flags f 0 counter count (j + 1) cv := by
  intro count
  induction count with
  | zero => intro _ _ _; rfl
  | succ count ih =>
    intro j cv hj
    unfold Cryptix.CertiFRI.P3.Blake3.chainBlocksWith
    have hj0 : j ≠ 0 := by omega
    have hj1 : j + 1 ≠ 0 := by omega
    simp only [hj0, hj1, ↓reduceIte, Nat.zero_add]
    exact ih (j + 1) _ (by omega)

private theorem readChunkAux_certifri_spec (domainFlags counter : Nat) (hdfl : domainFlags < M32) :
    ∀ (fuel : Nat) (cv : NatCV) (isStart : Bool) (accLen : Nat) (bs : List UInt8)
      (out : NatOutput) (len : Nat),
      cv.isU32 →
      readChunkAux domainFlags counter fuel cv isStart accLen bs = some (out, len) →
      len = accLen + bs.length ∧ bs.length ≤ 64 * fuel ∧ out.isU32 ∧
      let blocks := max 1 ((bs.length + 63) / 64)
      let j0 := if isStart then 0 else 1
      out.toCertiFri =
        { cv := Cryptix.CertiFRI.P3.Blake3.chainBlocksWith (UInt32.ofNat domainFlags)
            (fun i => Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩ (i - j0))
            0 counter.toUInt64 (blocks - 1) j0 cv.toDigest
          block := Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩ (blocks - 1)
          counter := counter.toUInt64
          blockLen := (bs.length - 64 * (blocks - 1)).toUInt32
          flags := UInt32.ofNat domainFlags |||
            if isStart && blocks == 1 then
              Cryptix.CertiFRI.P3.Blake3.flagChunkStart ||| Cryptix.CertiFRI.P3.Blake3.flagChunkEnd
            else Cryptix.CertiFRI.P3.Blake3.flagChunkEnd } := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro cv isStart accLen bs out len hcv h
    unfold readChunkAux at h
    rw [readBlockK_eq] at h
    have hrb := readBlock_spec bs
    dsimp only at h hrb
    obtain ⟨hblkU, hblen, hrest, _, hblkCF⟩ := hrb
    match hrm : (readBlock bs).2.2 with
    | [] =>
      rw [hrm] at h hrest
      have hle : bs.length ≤ 64 := by
        have := congrArg List.length hrest; simp at this; omega
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hblEq : (readBlock bs).2.1 = bs.length := by rw [hblen]; omega
      have hblocks : max 1 ((bs.length + 63) / 64) = 1 := by omega
      have hblLt : (readBlock bs).2.1 < M32 := by unfold M32; omega
      have hflLt : (domainFlags ||| (if isStart then 3 else 2)) < M32 :=
        nat_or_lt_M32 hdfl (by cases isStart <;> decide)
      refine ⟨by omega, by omega, ⟨hcv, hblkU, hblLt, hflLt⟩, ?_⟩
      simp only [hblocks, Nat.sub_self, Nat.mul_zero, Nat.sub_zero, beq_self_eq_true, Bool.and_true,
        Cryptix.CertiFRI.P3.Blake3.chainBlocksWith, NatOutput.toCertiFri, hblkCF, hblEq, Nat.toUInt32]
      cases isStart
      · simp only [Bool.false_eq_true, ↓reduceIte, ui32_ofNat_or hdfl (by decide : 2 < M32)]
        rfl
      · simp only [↓reduceIte, ui32_ofNat_or hdfl (by decide : 3 < M32)]
        rfl
    | b :: rs =>
      rw [hrm] at h hrest
      have hgt : 64 < bs.length := by
        have := congrArg List.length hrest; simp at this; omega
      have hflLt : (if isStart then domainFlags ||| 1 else domainFlags) < M32 := by
        cases isStart
        · exact hdfl
        · exact nat_or_lt_M32 hdfl (by decide)
      have hcomp := compressNat_spec (counter := counter) (blockLen := 64)
        (flags := if isStart then domainFlags ||| 1 else domainFlags) hcv hblkU (by decide) hflLt
      have hrec := ih _ false (accLen + 64) (b :: rs) out len hcomp.1 h
      have hlenRest : (b :: rs).length = bs.length - 64 := by
        have := congrArg List.length hrest; simpa using this
      refine ⟨by omega, by omega, hrec.2.2.1, ?_⟩
      have hrecEq := hrec.2.2.2
      dsimp only at hrecEq ⊢
      have hblocksNe : max 1 ((bs.length + 63) / 64) ≠ 1 := by omega
      have hsub1 : max 1 ((bs.length + 63) / 64) - 1 = (max 1 (((b :: rs).length + 63) / 64) - 1) + 1 := by
        omega
      rw [hrecEq, hrest]
      simp only [hsub1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hbeqf : (isStart && (max 1 ((bs.length + 63) / 64) == 1)) = false := by
        have : (max 1 ((bs.length + 63) / 64) == 1) = false := beq_false_of_ne hblocksNe
        simp [this]
      rw [hbeqf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hblkEq : Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨(bs.drop 64).toArray⟩ (max 1 (((b :: rs).length + 63) / 64) - 1) =
          Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩ (max 1 (((b :: rs).length + 63) / 64) - 1 + 1) :=
        bytesBlock_drop64 bs _
      have hblenEq : (b :: rs).length - 64 * (max 1 (((b :: rs).length + 63) / 64) - 1) =
          bs.length - 64 * (max 1 (((b :: rs).length + 63) / 64) - 1 + 1) := by omega
      have hlenRest' : (bs.drop 64).length = (b :: rs).length := by rw [← hrest]
      rw [hlenRest', hblkEq, hblenEq]
      congr 1
      rw [hcomp.2, hblkCF]
      have hflU : UInt32.ofNat (if isStart then domainFlags ||| 1 else domainFlags) =
          UInt32.ofNat domainFlags |||
            if (if isStart then 0 else 1) = 0 then Cryptix.CertiFRI.P3.Blake3.flagChunkStart else 0 := by
        cases isStart
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h10 : (1 : Nat) ≠ 0 := by omega
          simp only [h10, ↓reduceIte, UInt32.or_zero]
        · simp only [↓reduceIte, ui32_ofNat_or hdfl (by decide : 1 < M32)]
          rfl
      rw [hflU]
      conv => rhs; rw [Cryptix.CertiFRI.P3.Blake3.chainBlocksWith]
      simp only [Nat.zero_add, Nat.sub_self]
      cases isStart
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← chainBlocksWith_shift_ge1 (UInt32.ofNat domainFlags)
          (fun i => Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩ (i - 1)) counter.toUInt64 _ 1 _ (by omega)]
        exact chainBlocksWith_congr_ge _ _ _ _ _ 1 _ fun i hi _ => by
          rw [bytesBlock_drop64 bs (i - 1)]
          have : i - 1 + 1 = i + 1 - 1 := by omega
          rw [this]
      · simp only [↓reduceIte, Nat.sub_zero]
        exact chainBlocksWith_congr_ge _ _ _ _ _ 1 _ fun i hi _ => by
          rw [bytesBlock_drop64 bs (i - 1)]
          have : i - 1 + 1 = i := by omega
          rw [this]

private theorem readChunkAux_counter (domainFlags counter : Nat) :
    ∀ (fuel : Nat) (cv : NatCV) (isStart : Bool) (accLen : Nat) (bs : List UInt8)
      (out : NatOutput) (len : Nat),
      readChunkAux domainFlags counter fuel cv isStart accLen bs = some (out, len) →
      out.counter = counter := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro cv isStart accLen bs out len h
    unfold readChunkAux at h
    rw [readBlockK_eq] at h
    dsimp only at h
    match hrm : (readBlock bs).2.2 with
    | [] =>
      rw [hrm] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | b :: rs =>
      rw [hrm] at h
      exact ih _ false (accLen + 64) (b :: rs) out len h

/-- `readChunkNat` matches `certifriChunkNode` for any key CV and domain flags `< 2 ^ 32`. -/
theorem readChunkNat_certifri_spec {keyCV : NatCV} {domainFlags counter : Nat}
    {bs : List UInt8} {out : NatOutput} {len : Nat}
    (hkey : keyCV.isU32) (hdfl : domainFlags < M32)
    (h : readChunkNat keyCV domainFlags counter bs = some (out, len)) :
    bs.length = len ∧ len ≤ 1024 ∧ out.isU32 ∧
      out.toCertiFri = certifriChunkNode keyCV.toDigest (UInt32.ofNat domainFlags) counter bs := by
  have hspec := readChunkAux_certifri_spec domainFlags counter hdfl 16 keyCV true 0 bs out len hkey h
  refine ⟨by omega, by omega, hspec.2.2.1, ?_⟩
  simpa [certifriChunkNode] using hspec.2.2.2

/-! ## Section 6: Canonical BLAKE3 Merkle-Tree Composition (`Blake3.Pure`) -/

/-- For a full power-of-two left chunk block (`2 ^ k * 1024` bytes) followed by `0 < r ≤ l` bytes,
`Blake3.Pure.leftLen (l + r) = l`. -/
theorem leftLen_add_pow2 (k r : Nat) (hrPos : 0 < r) (hrLe : r ≤ 2 ^ k * 1024) :
    Blake3.Pure.leftLen (2 ^ k * 1024 + r) = 2 ^ k * 1024 := by
  unfold Blake3.Pure.leftLen
  have h1024 : (1024 : Nat) = 2 ^ 10 := by decide
  have hpow : 2 ^ k * 1024 = 2 ^ (k + 10) := by rw [h1024, ← Nat.pow_add]
  have hne : 2 ^ k * 1024 + r - 1 ≠ 0 := by
    have := Nat.two_pow_pos k; omega
  have hlog : (2 ^ k * 1024 + r - 1).log2 = k + 10 := by
    rw [Nat.log2_eq_iff hne, ← hpow]
    have hpow1 : 2 ^ (k + 10 + 1) = 2 * (2 ^ k * 1024) := by
      rw [Nat.pow_succ, ← hpow, Nat.mul_comm]
    omega
  rw [hlog, hpow]

/-- Canonical BLAKE3 tree split on `bsL ++ bsR` when `bsL.length = 2 ^ k * 1024` and
`0 < bsR.length ≤ bsL.length`. -/
theorem subtree_append_pow2 {counter k : Nat} {bsL bsR : List UInt8}
    (hlLen : bsL.length = 2 ^ k * 1024) (hrPos : 0 < bsR.length)
    (hrLe : bsR.length ≤ 2 ^ k * 1024) :
    Blake3.Pure.subtree counter (bsL ++ bsR) =
      Blake3.Pure.parentOutput
        (Blake3.Pure.subtree counter bsL).chainingValue
        (Blake3.Pure.subtree (counter + 2 ^ k) bsR).chainingValue := by
  have hbig : ¬ ((bsL ++ bsR).length ≤ 1024) := by
    have := Nat.two_pow_pos k
    simp only [List.length_append, hlLen]
    omega
  rw [Blake3.Pure.subtree]
  simp only [hbig, ↓reduceDIte]
  simp only [List.length_append, hlLen]
  rw [leftLen_add_pow2 k bsR.length hrPos hrLe]
  have htake : (bsL ++ bsR).take (2 ^ k * 1024) = bsL := by
    rw [← hlLen, List.take_left]
  have hdrop : (bsL ++ bsR).drop (2 ^ k * 1024) = bsR := by
    rw [← hlLen, List.drop_left]
  have hdiv : 2 ^ k * 1024 / 1024 = 2 ^ k := Nat.mul_div_cancel _ (by decide)
  rw [htake, hdrop, hdiv]

/-- Compositional subtree chaining-value certificate for `Blake3.Pure.subtree`. -/
def PureSubtreeCV (counter : Nat) (bs : List UInt8) (len : Nat) (cv : NatCV) : Prop :=
  bs.length = len ∧ cv.isU32 ∧ cv.toPure = (Blake3.Pure.subtree counter bs).chainingValue

/-- Transport `PureSubtreeCV` across byte-list equality. -/
theorem pureSubtreeCV_of_eq {counter len : Nat} {bs₁ bs₂ : List UInt8} {cv : NatCV}
    (heq : bs₁ = bs₂) (h : PureSubtreeCV counter bs₁ len cv) :
    PureSubtreeCV counter bs₂ len cv := heq ▸ h

/-- Executable kernel-fast leaf check for a `≤ 1024 B` chunk under `Blake3.Pure`. -/
def checkPureLeaf (counter : Nat) (bs : List UInt8) (len : Nat) (expectedCV : NatCV) : Bool :=
  match readChunkNat ivNat 0 counter bs with
  | some (out, n) => (n == len) && (out.chainingValue == expectedCV)
  | none => false

/-- Executable kernel-fast internal-node check combining two chaining values under `Blake3.Pure`. -/
def checkPureParent (cvL cvR expectedCV : NatCV) : Bool :=
  (parentOutputNat ivNat 0 cvL cvR).chainingValue == expectedCV

/-- Executable kernel-fast single-chunk (`≤ 1024 B`) root check for `Blake3.Pure.hash`. -/
def checkPureSingleRoot (bs : List UInt8) (expected : ByteArray) : Bool :=
  match readChunkNat ivNat 0 0 bs with
  | some (out, _) => cvToBytesNat out.rootCV == expected.data.toList
  | none => false

/-- Executable kernel-fast multi-chunk root-parent check for `Blake3.Pure.hash`. -/
def checkPureRootParent (cvL cvR : NatCV) (expected : ByteArray) : Bool :=
  cvToBytesNat (parentOutputNat ivNat 0 cvL cvR).rootCV == expected.data.toList

/-- Leaf certificate for `PureSubtreeCV` (verified via `decide +kernel` in ~200ms per 1024 B). -/
theorem pureSubtreeCV_leaf {counter : Nat} {bs : List UInt8} {len : Nat} {cv : NatCV}
    (h : checkPureLeaf counter bs len cv = true) :
    PureSubtreeCV counter bs len cv := by
  unfold checkPureLeaf at h
  cases hr : readChunkNat ivNat 0 counter bs with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨out, n⟩ := p
    simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hle, houtU, houtP⟩ := readChunkNat_pure_spec hr
    obtain ⟨hcvU, hblkU, hblU, hflU⟩ := houtU
    have hcomp := compressNat_spec (counter := out.counter) hcvU hblkU hblU hflU
    have hcompP := compressNat_eq_pure (counter := out.counter) hcvU hblkU hblU hflU
    refine ⟨hlen, hcomp.1, ?_⟩
    rw [Blake3.Pure.subtree]
    have hle' : bs.length ≤ 1024 := by omega
    simp only [hle', ↓reduceDIte, ← houtP]
    exact hcompP

/-- Internal binary-tree node certificate for `PureSubtreeCV` (1 compression, ~13ms). -/
theorem pureSubtreeCV_node {counter k lenR : Nat} {bsL bsR : List UInt8}
    {cvL cvR cvP : NatCV}
    (hL : PureSubtreeCV counter bsL (2 ^ k * 1024) cvL)
    (hR : PureSubtreeCV (counter + 2 ^ k) bsR lenR cvR)
    (hrPos : 0 < lenR) (hrLe : lenR ≤ 2 ^ k * 1024)
    (hP : checkPureParent cvL cvR cvP = true) :
    PureSubtreeCV counter (bsL ++ bsR) (2 ^ k * 1024 + lenR) cvP := by
  unfold checkPureParent at hP
  simp only [beq_iff_eq] at hP
  subst hP
  obtain ⟨hLenL, hU32L, hEqL⟩ := hL
  obtain ⟨hLenR, hU32R, hEqR⟩ := hR
  have hiv : ivNat.isU32 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hpairU : (NatBlock.pair cvL cvR).isU32 := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hU32L
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hU32R
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7⟩
  have hcomp := compressNat_spec (counter := 0) (blockLen := 64) (flags := 0 ||| 4)
    hiv hpairU (by decide) (by decide)
  have hcompP := compressNat_eq_pure (counter := 0) (blockLen := 64) (flags := 0 ||| 4)
    hiv hpairU (by decide) (by decide)
  refine ⟨by simp [hLenL, hLenR], hcomp.1, ?_⟩
  rw [subtree_append_pow2 hLenL (by omega) (by omega)]
  rw [← hEqL, ← hEqR]
  unfold NatOutput.chainingValue parentOutputNat Blake3.Pure.Output.chainingValue Blake3.Pure.parentOutput
  dsimp only
  rw [hcompP]
  have hpairP : (NatBlock.pair cvL cvR).toPure = cvL.toPure ++ cvR.toPure := rfl
  rw [hpairP]
  rfl

private theorem byteArray_of_vector_toList {v : Vector UInt8 32} {expected : ByteArray}
    (h : v.toList = expected.data.toList) :
    (⟨v.toArray⟩ : ByteArray) = expected := by
  cases expected with
  | mk edata =>
    congr 1
    apply Array.ext'
    simpa [Vector.toList_toArray] using h

/-- Single-chunk (`≤ 1024 B`) root theorem for `Blake3.Pure.hash`. -/
theorem blake3Pure_hash_of_single_chunk {bs : List UInt8} {expected : ByteArray}
    (h : checkPureSingleRoot bs expected = true) :
    (Blake3.Pure.hash ⟨bs.toArray⟩).val = expected := by
  unfold checkPureSingleRoot at h
  cases hr : readChunkNat ivNat 0 0 bs with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨out, n⟩ := p
    simp only [hr, beq_iff_eq] at h
    obtain ⟨hlen, hle, houtU, houtP⟩ := readChunkNat_pure_spec hr
    obtain ⟨hcvU, hblkU, hblU, hflU⟩ := houtU
    have hfl8 : out.flags ||| 8 < M32 := nat_or_lt_M32 hflU (by decide)
    have hcomp := compressNat_spec (counter := 0) hcvU hblkU hblU hfl8
    have hcompP := compressNat_eq_pure (counter := 0) hcvU hblkU hblU hfl8
    have hbytes := cvToBytesNat_eq_pure hcomp.1
    have hdig : (Blake3.Pure.digest bs).toList = expected.data.toList := by
      rw [← h]
      unfold Blake3.Pure.digest NatOutput.rootCV
      rw [hbytes, Blake3.Pure.subtree]
      have hle' : bs.length ≤ 1024 := by omega
      simp only [hle', ↓reduceDIte, ← houtP, Blake3.Pure.Output.rootHash]
      rw [hcompP]
      simp only [NatOutput.toPure, ui32_ofNat_or hflU (by decide : 8 < M32)]
      rfl
    exact byteArray_of_vector_toList hdig

/-- Single-chunk (`≤ 1024 B`) root theorem for `Address.blake3Pure`. -/
theorem address_blake3Pure_of_single_chunk {bs : List UInt8} {expected : ByteArray}
    (h : checkPureSingleRoot bs expected = true) :
    Address.blake3Pure ⟨bs.toArray⟩ = ⟨expected⟩ := by
  unfold Address.blake3Pure
  rw [blake3Pure_hash_of_single_chunk h]

/-- Multi-chunk root theorem for `Blake3.Pure.hash`. -/
theorem blake3Pure_hash_of_root_node {k lenR : Nat} {bsL bsR : List UInt8}
    {cvL cvR : NatCV} {expected : ByteArray}
    (hL : PureSubtreeCV 0 bsL (2 ^ k * 1024) cvL)
    (hR : PureSubtreeCV (2 ^ k) bsR lenR cvR)
    (hrPos : 0 < lenR) (hrLe : lenR ≤ 2 ^ k * 1024)
    (hRoot : checkPureRootParent cvL cvR expected = true) :
    (Blake3.Pure.hash ⟨(bsL ++ bsR).toArray⟩).val = expected := by
  unfold checkPureRootParent at hRoot
  simp only [beq_iff_eq] at hRoot
  obtain ⟨hLenL, hU32L, hEqL⟩ := hL
  obtain ⟨hLenR, hU32R, hEqR⟩ := hR
  have hiv : ivNat.isU32 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hpairU : (NatBlock.pair cvL cvR).isU32 := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hU32L
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hU32R
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7⟩
  have hcomp := compressNat_spec (counter := 0) (blockLen := 64) (flags := (0 ||| 4) ||| 8)
    hiv hpairU (by decide) (by decide)
  have hcompP := compressNat_eq_pure (counter := 0) (blockLen := 64) (flags := (0 ||| 4) ||| 8)
    hiv hpairU (by decide) (by decide)
  have hbytes := cvToBytesNat_eq_pure hcomp.1
  have hdig : (Blake3.Pure.digest (bsL ++ bsR)).toList = expected.data.toList := by
    rw [← hRoot]
    unfold Blake3.Pure.digest NatOutput.rootCV parentOutputNat
    dsimp only
    rw [hbytes, subtree_append_pow2 hLenL (by omega) (by omega)]
    simp only [Nat.zero_add, Blake3.Pure.Output.rootHash, Blake3.Pure.parentOutput]
    rw [hcompP, ← hEqL, ← hEqR]
    have hpairP : (NatBlock.pair cvL cvR).toPure = cvL.toPure ++ cvR.toPure := rfl
    rw [hpairP]
    rfl
  exact byteArray_of_vector_toList hdig

/-- Multi-chunk root theorem for `Blake3.Pure.hash` with explicit byte-list equality `bs = bsL ++ bsR`. -/
theorem blake3Pure_hash_of_root_node_eq {k lenR : Nat} {bs bsL bsR : List UInt8}
    {cvL cvR : NatCV} {expected : ByteArray}
    (hbs : bs = bsL ++ bsR)
    (hL : PureSubtreeCV 0 bsL (2 ^ k * 1024) cvL)
    (hR : PureSubtreeCV (2 ^ k) bsR lenR cvR)
    (hrPos : 0 < lenR) (hrLe : lenR ≤ 2 ^ k * 1024)
    (hRoot : checkPureRootParent cvL cvR expected = true) :
    (Blake3.Pure.hash ⟨bs.toArray⟩).val = expected := by
  subst hbs
  exact blake3Pure_hash_of_root_node hL hR hrPos hrLe hRoot

/-- Multi-chunk root theorem for `Address.blake3Pure`. -/
theorem address_blake3Pure_of_root_node {k lenR : Nat} {bs bsL bsR : List UInt8}
    {cvL cvR : NatCV} {expected : ByteArray}
    (hbs : bs = bsL ++ bsR)
    (hL : PureSubtreeCV 0 bsL (2 ^ k * 1024) cvL)
    (hR : PureSubtreeCV (2 ^ k) bsR lenR cvR)
    (hrPos : 0 < lenR) (hrLe : lenR ≤ 2 ^ k * 1024)
    (hRoot : checkPureRootParent cvL cvR expected = true) :
    Address.blake3Pure ⟨bs.toArray⟩ = ⟨expected⟩ := by
  unfold Address.blake3Pure
  rw [blake3Pure_hash_of_root_node_eq hbs hL hR hrPos hrLe hRoot]

/-! ## Section 7: Canonical BLAKE3 Merkle-Tree Composition (`Cryptix.CertiFRI.P3.Blake3` & `vkDigestOf`) -/

/-- Canonical binary-tree specification matching `Cryptix.CertiFRI.P3.Blake3.rootNodeWith` under explicit
`(key, flags)`. -/
def subtreeWith (key : Digest) (flags : UInt32) (counter : Nat) (input : List UInt8) :
    Cryptix.CertiFRI.P3.Blake3.Node :=
  if _h : input.length ≤ 1024 then
    certifriChunkNode key flags counter input
  else
    let split := Blake3.Pure.leftLen input.length
    let left := subtreeWith key flags counter (input.take split)
    let right := subtreeWith key flags (counter + split / 1024) (input.drop split)
    Cryptix.CertiFRI.P3.Blake3.parentNodeWith key flags left.chainingValue right.chainingValue
termination_by input.length
decreasing_by
  · have := Blake3.Pure.leftLen_lt (size := input.length) (by omega)
    simp only [List.length_take]; omega
  · have := Blake3.Pure.leftLen_positive input.length
    simp only [List.length_drop]; omega

theorem subtreeWith_append_pow2 {key : Digest} {flags : UInt32} {counter k : Nat}
    {bsL bsR : List UInt8}
    (hlLen : bsL.length = 2 ^ k * 1024) (hrPos : 0 < bsR.length)
    (hrLe : bsR.length ≤ 2 ^ k * 1024) :
    subtreeWith key flags counter (bsL ++ bsR) =
      Cryptix.CertiFRI.P3.Blake3.parentNodeWith key flags
        (subtreeWith key flags counter bsL).chainingValue
        (subtreeWith key flags (counter + 2 ^ k) bsR).chainingValue := by
  have hbig : ¬ ((bsL ++ bsR).length ≤ 1024) := by
    have := Nat.two_pow_pos k
    simp only [List.length_append, hlLen]; omega
  rw [subtreeWith]
  simp only [hbig, ↓reduceDIte]
  simp only [List.length_append, hlLen]
  rw [leftLen_add_pow2 k bsR.length hrPos hrLe]
  have htake : (bsL ++ bsR).take (2 ^ k * 1024) = bsL := by rw [← hlLen, List.take_left]
  have hdrop : (bsL ++ bsR).drop (2 ^ k * 1024) = bsR := by rw [← hlLen, List.drop_left]
  have hdiv : 2 ^ k * 1024 / 1024 = 2 ^ k := Nat.mul_div_cancel _ (by decide)
  rw [htake, hdrop, hdiv]

/-! ### Stack-to-Tree Equivalence for `Cryptix.CertiFRI.P3.Blake3.rootNodeWith` -/

private theorem bytesBlock_slice_eq (bs : List UInt8) (chunk j : Nat) (hj : j < 16) :
    Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩ (16 * chunk + j) =
      Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨((bs.drop (1024 * chunk)).take 1024).toArray⟩ j := by
  have hw : ∀ k, k < 16 →
      LittleEndian.word32 ⟨bs.toArray⟩ (64 * (16 * chunk + j) + 4 * k) =
      LittleEndian.word32 ⟨((bs.drop (1024 * chunk)).take 1024).toArray⟩ (64 * j + 4 * k) := by
    intro k hk
    rw [← bytesWord_eq_littleEndianWord32, ← bytesWord_eq_littleEndianWord32]
    congr 1
    ext i hi
    simp only [Vector.getElem_ofFn, List.getElem?_take, List.getElem?_drop]
    have hlt : 64 * j + 4 * k + i < 1024 := by omega
    simp only [hlt, ↓reduceIte]
    congr 2
    omega
  unfold Cryptix.CertiFRI.P3.Blake3.bytesBlock
  simp only [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega),
    hw 4 (by omega), hw 5 (by omega), hw 6 (by omega), hw 7 (by omega),
    hw 8 (by omega), hw 9 (by omega), hw 10 (by omega), hw 11 (by omega),
    hw 12 (by omega), hw 13 (by omega), hw 14 (by omega), hw 15 (by omega)]

private theorem chainBlocksWith_chunkSlice (flags : UInt32) (bs : List UInt8)
    (chunk : Nat) (counter : UInt64) :
    ∀ (count j : Nat) (cv : Digest),
      j + count ≤ 16 →
      Cryptix.CertiFRI.P3.Blake3.chainBlocksWith flags (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩)
        (16 * chunk) counter count j cv =
      Cryptix.CertiFRI.P3.Blake3.chainBlocksWith flags
        (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨((bs.drop (1024 * chunk)).take 1024).toArray⟩)
        0 counter count j cv := by
  intro count
  induction count with
  | zero => intro _ _ _; rfl
  | succ count ih =>
    intro j cv hle
    unfold Cryptix.CertiFRI.P3.Blake3.chainBlocksWith
    simp only [Nat.zero_add]
    rw [bytesBlock_slice_eq bs chunk j (by omega)]
    exact ih (j + 1) _ (by omega)

private theorem chunkNodeWith_eq_certifriChunkNode (key : Digest) (flags : UInt32)
    (bs : List UInt8) (chunk : Nat) :
    Cryptix.CertiFRI.P3.Blake3.chunkNodeWith key flags bs.length
      (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩) chunk =
    certifriChunkNode key flags chunk ((bs.drop (1024 * chunk)).take 1024) := by
  unfold Cryptix.CertiFRI.P3.Blake3.chunkNodeWith certifriChunkNode
  have hlen : ((bs.drop (1024 * chunk)).take 1024).length = min 1024 (bs.length - 1024 * chunk) := by
    simp [List.length_take, List.length_drop]
  rw [hlen]
  dsimp only
  have hblLe : max 1 ((min 1024 (bs.length - 1024 * chunk) + 63) / 64) - 1 < 16 := by omega
  rw [chainBlocksWith_chunkSlice flags bs chunk chunk.toUInt64 _ 0 key (by omega)]
  rw [bytesBlock_slice_eq bs chunk _ hblLe]

private theorem pushChunksWith_add (key : Digest) (flags : UInt32) (len : Nat)
    (block : Nat → Cryptix.CertiFRI.P3.Blake3.Block) (a b start : Nat) (stack : List Digest) :
    Cryptix.CertiFRI.P3.Blake3.pushChunksWith key flags len block (a + b) start stack =
      Cryptix.CertiFRI.P3.Blake3.pushChunksWith key flags len block b (start + a)
        (Cryptix.CertiFRI.P3.Blake3.pushChunksWith key flags len block a start stack) := by
  induction a generalizing start stack with
  | zero => simp [Cryptix.CertiFRI.P3.Blake3.pushChunksWith]
  | succ a ih =>
    rw [Nat.succ_add]
    conv => lhs; rw [Cryptix.CertiFRI.P3.Blake3.pushChunksWith]
    rw [ih (start + 1)]
    have hst : start + 1 + a = start + (a + 1) := by omega
    rw [hst]
    rfl

private theorem subtreeWith_slice_pow2 (key : Digest) (flags : UInt32) (bs : List UInt8) :
    ∀ (k start : Nat) (stack : List Digest),
      2 ^ k ∣ start →
      (start + 2 ^ k) * 1024 ≤ bs.length →
      Cryptix.CertiFRI.P3.Blake3.pushChunksWith key flags bs.length
        (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩) (2 ^ k) start stack =
      Cryptix.CertiFRI.P3.Blake3.pushChunkWith key flags stack
        (subtreeWith key flags start ((bs.drop (1024 * start)).take (2 ^ k * 1024))).chainingValue
        (start / 2 ^ k + 1) := by
  intro k
  induction k with
  | zero =>
    intro start stack _ _
    simp only [Nat.pow_zero, Nat.one_mul, Nat.div_one]
    conv => lhs; rw [Cryptix.CertiFRI.P3.Blake3.pushChunksWith]
    conv => lhs; rw [Cryptix.CertiFRI.P3.Blake3.pushChunksWith]
    rw [chunkNodeWith_eq_certifriChunkNode]
    rw [subtreeWith]
    have hle : ((bs.drop (1024 * start)).take 1024).length ≤ 1024 := by
      simp only [List.length_take]; exact Nat.min_le_left _ _
    simp only [hle, ↓reduceDIte]
  | succ k ih =>
    intro start stack hdvd hbound
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdvdK : 2 ^ k ∣ start := Nat.dvd_trans ⟨2, by rw [Nat.pow_succ]⟩ hdvd
    have hdvdR : 2 ^ k ∣ start + 2 ^ k := Nat.dvd_add hdvdK (Nat.dvd_refl _)
    have hbound1 : (start + 2 ^ k) * 1024 ≤ bs.length := by
      have hle : start + 2 ^ k ≤ start + 2 ^ (k + 1) := by rw [hpow]; omega
      exact Nat.le_trans (Nat.mul_le_mul_right 1024 hle) hbound
    have hbound2 : (start + 2 ^ k + 2 ^ k) * 1024 ≤ bs.length := by
      rw [Nat.add_assoc, ← hpow]; exact hbound
    conv => lhs; rw [hpow, pushChunksWith_add]
    rw [ih start stack hdvdK hbound1]
    obtain ⟨q, hq⟩ := hdvd
    have hdivL : start / 2 ^ k = 2 * q := by
      rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
    have hodd : (start / 2 ^ k + 1) % 2 ≠ 0 := by omega
    have hpushOdd : ∀ (s : List Digest) (c : Digest),
        Cryptix.CertiFRI.P3.Blake3.pushChunkWith key flags s c (start / 2 ^ k + 1) = c :: s := by
      intro s c
      cases s with
      | nil => rfl
      | cons top rest =>
        unfold Cryptix.CertiFRI.P3.Blake3.pushChunkWith
        simp [hodd]
    rw [hpushOdd]
    rw [ih (start + 2 ^ k) _ hdvdR hbound2]
    have hdivR : (start + 2 ^ k) / 2 ^ k + 1 = 2 * (q + 1) := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos k), hdivL]; omega
    have heven : ((start + 2 ^ k) / 2 ^ k + 1) % 2 = 0 := by omega
    have hhalf : ((start + 2 ^ k) / 2 ^ k + 1) / 2 = start / 2 ^ (k + 1) + 1 := by
      have hdivS : start / 2 ^ (k + 1) = q := by
        rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos (k + 1))]
      omega
    conv => lhs; rw [Cryptix.CertiFRI.P3.Blake3.pushChunkWith]
    simp only [heven, ↓reduceIte, hhalf]
    have hsplit : (bs.drop (1024 * start)).take (2 ^ (k + 1) * 1024) =
        (bs.drop (1024 * start)).take (2 ^ k * 1024) ++
        (bs.drop (1024 * (start + 2 ^ k))).take (2 ^ k * 1024) := by
      have hmul : 2 ^ (k + 1) * 1024 = 2 ^ k * 1024 + 2 ^ k * 1024 := by
        rw [hpow, Nat.add_mul]
      rw [hmul, List.take_add, List.drop_drop]
      have hidx : 1024 * start + 2 ^ k * 1024 = 1024 * (start + 2 ^ k) := by omega
      rw [hidx]
    have hlLen : ((bs.drop (1024 * start)).take (2 ^ k * 1024)).length = 2 ^ k * 1024 := by
      simp only [List.length_take, List.length_drop]; omega
    have hrLen : ((bs.drop (1024 * (start + 2 ^ k))).take (2 ^ k * 1024)).length = 2 ^ k * 1024 := by
      simp only [List.length_take, List.length_drop]; omega
    have hrPos : 0 < ((bs.drop (1024 * (start + 2 ^ k))).take (2 ^ k * 1024)).length := by
      have := Nat.two_pow_pos k; omega
    have hsub := subtreeWith_append_pow2 (key := key) (flags := flags) (counter := start)
      hlLen hrPos (by omega)
    rw [hsplit, hsub]

private theorem finishNodeWith_eq_subtreeWith_strict (key : Digest) (flags : UInt32) (bs : List UInt8) :
    ∀ (count start : Nat) (stack : List Digest),
      1 ≤ count →
      (∀ m, 2 ^ m < count → 2 ^ (m + 1) ∣ start) →
      (count = 1 ∨ (start + count - 1) * 1024 < bs.length) →
      bs.length ≤ (start + count) * 1024 →
      Cryptix.CertiFRI.P3.Blake3.finishNodeWith key flags
        (Cryptix.CertiFRI.P3.Blake3.pushChunksWith key flags bs.length
          (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩) (count - 1) start stack)
        (Cryptix.CertiFRI.P3.Blake3.chunkNodeWith key flags bs.length
          (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩) (start + count - 1)) =
      Cryptix.CertiFRI.P3.Blake3.finishNodeWith key flags stack
        (subtreeWith key flags start (bs.drop (1024 * start))) := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    intro start stack hc1 hdvd hlo hhi
    by_cases h1 : count = 1
    · subst h1
      simp only [Nat.sub_self, Nat.add_sub_cancel, Cryptix.CertiFRI.P3.Blake3.pushChunksWith]
      rw [chunkNodeWith_eq_certifriChunkNode]
      have hdropLen : (bs.drop (1024 * start)).length ≤ 1024 := by
        simp only [List.length_drop]; omega
      rw [List.take_of_length_le hdropLen]
      rw [subtreeWith]
      simp only [hdropLen, ↓reduceDIte]
    · have hloStrict : (start + count - 1) * 1024 < bs.length := hlo.resolve_left h1
      let k := (count - 1).log2
      have hne : count - 1 ≠ 0 := by omega
      have hpowLt : 2 ^ k < count := by
        have h1' : 2 ^ k ≤ count - 1 := Nat.log2_self_le hne
        omega
      have hpowLe : count ≤ 2 ^ (k + 1) := by
        have h2' : count - 1 < 2 ^ (k + 1) := Nat.lt_log2_self (n := count - 1)
        omega
      have hdvdK1 : 2 ^ (k + 1) ∣ start := hdvd k hpowLt
      have hdvdK : 2 ^ k ∣ start := Nat.dvd_trans ⟨2, by rw [Nat.pow_succ]⟩ hdvdK1
      have hsub : count - 1 = 2 ^ k + (count - 2 ^ k - 1) := by omega
      rw [hsub, pushChunksWith_add]
      have hboundL : (start + 2 ^ k) * 1024 < bs.length := by
        have : start + 2 ^ k ≤ start + count - 1 := by omega
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 1024 this) hloStrict
      rw [subtreeWith_slice_pow2 key flags bs k start stack hdvdK (Nat.le_of_lt hboundL)]
      obtain ⟨q, hq⟩ := hdvdK1
      have hdivL : start / 2 ^ k = 2 * q := by
        rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
      have hodd : (start / 2 ^ k + 1) % 2 ≠ 0 := by omega
      have hpushOdd : ∀ (s : List Digest) (c : Digest),
          Cryptix.CertiFRI.P3.Blake3.pushChunkWith key flags s c (start / 2 ^ k + 1) = c :: s := by
        intro s c
        cases s with
        | nil => rfl
        | cons top rest =>
          unfold Cryptix.CertiFRI.P3.Blake3.pushChunkWith; simp [hodd]
      rw [hpushOdd]
      have hidxEq : start + count - 1 = (start + 2 ^ k) + (count - 2 ^ k) - 1 := by omega
      rw [hidxEq]
      have hdvdR : ∀ m, 2 ^ m < count - 2 ^ k → 2 ^ (m + 1) ∣ start + 2 ^ k := by
        intro m hm
        have hmLt : m < k := Nat.lt_of_not_ge fun hge => by
          have : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hge
          have hpow2' : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have h1' : 2 ^ (m + 1) ∣ 2 ^ k := by
          refine ⟨2 ^ (k - (m + 1)), ?_⟩
          rw [← Nat.pow_add]; congr 1; omega
        exact Nat.dvd_add (Nat.dvd_trans h1' hdvdK) h1'
      have hrec := ih (count - 2 ^ k) (by have := Nat.two_pow_pos k; omega)
        (start + 2 ^ k)
        ((subtreeWith key flags start ((bs.drop (1024 * start)).take (2 ^ k * 1024))).chainingValue :: stack)
        (by omega) hdvdR (Or.inr (by rw [← hidxEq]; exact hloStrict))
        (by have hsum : start + 2 ^ k + (count - 2 ^ k) = start + count := by omega
            rwa [hsum])
      rw [hrec]
      conv => lhs; rw [Cryptix.CertiFRI.P3.Blake3.finishNodeWith]
      have hsplit : bs.drop (1024 * start) =
          (bs.drop (1024 * start)).take (2 ^ k * 1024) ++
          bs.drop (1024 * (start + 2 ^ k)) := by
        have h := (List.take_append_drop (2 ^ k * 1024) (bs.drop (1024 * start))).symm
        rw [List.drop_drop] at h
        have hidx : 1024 * start + 2 ^ k * 1024 = 1024 * (start + 2 ^ k) := by omega
        rwa [hidx] at h
      have hboundL' : 1024 * (start + 2 ^ k) < bs.length := by
        rw [Nat.mul_comm]; exact hboundL
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlLen : ((bs.drop (1024 * start)).take (2 ^ k * 1024)).length = 2 ^ k * 1024 := by
        simp only [List.length_take, List.length_drop]; omega
      have hrPos : 0 < (bs.drop (1024 * (start + 2 ^ k))).length := by
        simp only [List.length_drop]; omega
      have hrLe : (bs.drop (1024 * (start + 2 ^ k))).length ≤ 2 ^ k * 1024 := by
        simp only [List.length_drop]; omega
      have hsub' := subtreeWith_append_pow2 (key := key) (flags := flags) (counter := start)
        hlLen hrPos hrLe
      rw [← hsplit] at hsub'
      rw [hsub']

/-- `Cryptix.CertiFRI.P3.Blake3.rootNodeWith` equals the canonical binary tree `subtreeWith`. -/
theorem certifri_rootNodeWith_eq_subtreeWith (key : Digest) (flags : UInt32) (bs : List UInt8) :
    Cryptix.CertiFRI.P3.Blake3.rootNodeWith key flags bs.length
      (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩) =
    subtreeWith key flags 0 bs := by
  unfold Cryptix.CertiFRI.P3.Blake3.rootNodeWith
  have h := finishNodeWith_eq_subtreeWith_strict key flags bs
    (max 1 ((bs.length + 1023) / 1024)) 0 []
    (by omega) (fun _ _ => Nat.dvd_zero _)
    (by by_cases hlen : bs.length ≤ 1024
        · left; omega
        · right; omega)
    (by omega)
  simpa [Cryptix.CertiFRI.P3.Blake3.finishNodeWith] using h

/-- Compositional subtree chaining-value certificate for `Cryptix.CertiFRI.P3.Blake3.hashBlocksWith`
(including `Blake3Domain.verifyingKey.hash` / `vkDigestOf`). -/
def CertiFriSubtreeCV (keyCV : NatCV) (domainFlags counter : Nat)
    (bs : List UInt8) (len : Nat) (cv : NatCV) : Prop :=
  bs.length = len ∧ cv.isU32 ∧
    cv.toDigest = (subtreeWith keyCV.toDigest (UInt32.ofNat domainFlags) counter bs).chainingValue

/-- Transport `CertiFriSubtreeCV` across byte-list equality. -/
theorem certifriSubtreeCV_of_eq {keyCV : NatCV} {domainFlags counter len : Nat}
    {bs₁ bs₂ : List UInt8} {cv : NatCV}
    (heq : bs₁ = bs₂) (h : CertiFriSubtreeCV keyCV domainFlags counter bs₁ len cv) :
    CertiFriSubtreeCV keyCV domainFlags counter bs₂ len cv := heq ▸ h

/-- Executable kernel-fast leaf check for a `≤ 1024 B` chunk under `(keyCV, domainFlags)`. -/
def checkCertiFriLeaf (keyCV : NatCV) (domainFlags counter : Nat)
    (bs : List UInt8) (len : Nat) (expectedCV : NatCV) : Bool :=
  match readChunkNat keyCV domainFlags counter bs with
  | some (out, n) => (n == len) && (out.chainingValue == expectedCV)
  | none => false

/-- Executable kernel-fast internal parent check under `(keyCV, domainFlags)`. -/
def checkCertiFriParent (keyCV : NatCV) (domainFlags : Nat)
    (cvL cvR expectedCV : NatCV) : Bool :=
  (parentOutputNat keyCV domainFlags cvL cvR).chainingValue == expectedCV

/-- Executable kernel-fast single-chunk (`≤ 1024 B`) root check returning a `Cryptix.CertiFRI.P3.Digest`. -/
def checkCertiFriSingleRoot (keyCV : NatCV) (domainFlags : Nat)
    (bs : List UInt8) (expected : Digest) : Bool :=
  match readChunkNat keyCV domainFlags 0 bs with
  | some (out, _) => out.rootCV.toDigest == expected
  | none => false

/-- Executable kernel-fast multi-chunk root-parent check returning a `Cryptix.CertiFRI.P3.Digest`. -/
def checkCertiFriRootParent (keyCV : NatCV) (domainFlags : Nat)
    (cvL cvR : NatCV) (expected : Digest) : Bool :=
  (parentOutputNat keyCV domainFlags cvL cvR).rootCV.toDigest == expected

/-- Leaf certificate for `CertiFriSubtreeCV`. -/
theorem certifriSubtreeCV_leaf {keyCV : NatCV} {domainFlags counter : Nat}
    {bs : List UInt8} {len : Nat} {cv : NatCV}
    (hkey : keyCV.isU32) (hdfl : domainFlags < M32)
    (h : checkCertiFriLeaf keyCV domainFlags counter bs len cv = true) :
    CertiFriSubtreeCV keyCV domainFlags counter bs len cv := by
  unfold checkCertiFriLeaf at h
  cases hr : readChunkNat keyCV domainFlags counter bs with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨out, n⟩ := p
    simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hle, houtU, houtCF⟩ := readChunkNat_certifri_spec hkey hdfl hr
    obtain ⟨hcvU, hblkU, hblU, hflU⟩ := houtU
    have hcomp := compressNat_spec (counter := out.counter) hcvU hblkU hblU hflU
    refine ⟨hlen, hcomp.1, ?_⟩
    rw [subtreeWith]
    have hle' : bs.length ≤ 1024 := by omega
    simp only [hle', ↓reduceDIte, ← houtCF]
    exact hcomp.2

/-- Internal binary-tree node certificate for `CertiFriSubtreeCV`. -/
theorem certifriSubtreeCV_node {keyCV : NatCV} {domainFlags counter k lenR : Nat}
    {bsL bsR : List UInt8} {cvL cvR cvP : NatCV}
    (hkey : keyCV.isU32) (hdfl : domainFlags < M32)
    (hL : CertiFriSubtreeCV keyCV domainFlags counter bsL (2 ^ k * 1024) cvL)
    (hR : CertiFriSubtreeCV keyCV domainFlags (counter + 2 ^ k) bsR lenR cvR)
    (hrPos : 0 < lenR) (hrLe : lenR ≤ 2 ^ k * 1024)
    (hP : checkCertiFriParent keyCV domainFlags cvL cvR cvP = true) :
    CertiFriSubtreeCV keyCV domainFlags counter (bsL ++ bsR) (2 ^ k * 1024 + lenR) cvP := by
  unfold checkCertiFriParent at hP
  simp only [beq_iff_eq] at hP
  subst hP
  obtain ⟨hLenL, hU32L, hEqL⟩ := hL
  obtain ⟨hLenR, hU32R, hEqR⟩ := hR
  have hpairU : (NatBlock.pair cvL cvR).isU32 := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hU32L
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hU32R
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7⟩
  have hflLt : (domainFlags ||| 4) < M32 := nat_or_lt_M32 hdfl (by decide)
  have hcomp := compressNat_spec (counter := 0) (blockLen := 64) (flags := domainFlags ||| 4)
    hkey hpairU (by decide) hflLt
  refine ⟨by simp [hLenL, hLenR], hcomp.1, ?_⟩
  rw [subtreeWith_append_pow2 hLenL (by omega) (by omega)]
  rw [← hEqL, ← hEqR]
  unfold NatOutput.chainingValue parentOutputNat Cryptix.CertiFRI.P3.Blake3.Node.chainingValue
    Cryptix.CertiFRI.P3.Blake3.parentNodeWith
  dsimp only
  rw [hcomp.2]
  have hflEq : UInt32.ofNat (domainFlags ||| 4) =
      Cryptix.CertiFRI.P3.Blake3.flagParent ||| UInt32.ofNat domainFlags := by
    rw [ui32_ofNat_or hdfl (by decide : 4 < M32)]
    exact UInt32.or_comm _ _
  rw [hflEq]
  rfl

/-- Single-chunk (`≤ 1024 B`) root theorem for `Cryptix.CertiFRI.P3.Blake3.hashBlocksWith`. -/
theorem certifriHashWith_of_single_chunk {keyCV : NatCV} {domainFlags : Nat}
    {bs : List UInt8} {expected : Digest}
    (hkey : keyCV.isU32) (hdfl : domainFlags < M32)
    (h : checkCertiFriSingleRoot keyCV domainFlags bs expected = true) :
    Cryptix.CertiFRI.P3.Blake3.hashBlocksWith keyCV.toDigest (UInt32.ofNat domainFlags)
      bs.length (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨bs.toArray⟩) = expected := by
  unfold checkCertiFriSingleRoot at h
  cases hr : readChunkNat keyCV domainFlags 0 bs with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨out, n⟩ := p
    simp only [hr, beq_iff_eq] at h
    obtain ⟨hlen, hle, houtU, houtCF⟩ := readChunkNat_certifri_spec hkey hdfl hr
    obtain ⟨hcvU, hblkU, hblU, hflU⟩ := houtU
    have hfl8 : out.flags ||| 8 < M32 := nat_or_lt_M32 hflU (by decide)
    have hcomp := compressNat_spec (counter := 0) hcvU hblkU hblU hfl8
    have hcnt : out.counter = 0 := readChunkAux_counter domainFlags 0 16 keyCV true 0 bs out n hr
    unfold Cryptix.CertiFRI.P3.Blake3.hashBlocksWith
    rw [certifri_rootNodeWith_eq_subtreeWith, subtreeWith]
    have hle' : bs.length ≤ 1024 := by omega
    simp only [hle', ↓reduceDIte, ← houtCF, Cryptix.CertiFRI.P3.Blake3.Node.rootDigest]
    rw [← h, NatOutput.rootCV, hcomp.2]
    simp only [NatOutput.toCertiFri, hcnt, ui32_ofNat_or hflU (by decide : 8 < M32)]
    rfl

/-- Multi-chunk root theorem for `Cryptix.CertiFRI.P3.Blake3.hashBlocksWith`. -/
theorem certifriHashWith_of_root_node {keyCV : NatCV} {domainFlags k lenR : Nat}
    {bsL bsR : List UInt8} {cvL cvR : NatCV} {expected : Digest}
    (hkey : keyCV.isU32) (hdfl : domainFlags < M32)
    (hL : CertiFriSubtreeCV keyCV domainFlags 0 bsL (2 ^ k * 1024) cvL)
    (hR : CertiFriSubtreeCV keyCV domainFlags (2 ^ k) bsR lenR cvR)
    (hrPos : 0 < lenR) (hrLe : lenR ≤ 2 ^ k * 1024)
    (hRoot : checkCertiFriRootParent keyCV domainFlags cvL cvR expected = true) :
    Cryptix.CertiFRI.P3.Blake3.hashBlocksWith keyCV.toDigest (UInt32.ofNat domainFlags)
      (bsL ++ bsR).length (Cryptix.CertiFRI.P3.Blake3.bytesBlock ⟨(bsL ++ bsR).toArray⟩) = expected := by
  unfold checkCertiFriRootParent at hRoot
  simp only [beq_iff_eq] at hRoot
  obtain ⟨hLenL, hU32L, hEqL⟩ := hL
  obtain ⟨hLenR, hU32R, hEqR⟩ := hR
  have hpairU : (NatBlock.pair cvL cvR).isU32 := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hU32L
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hU32R
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7⟩
  have hfl4 : (domainFlags ||| 4) < M32 := nat_or_lt_M32 hdfl (by decide)
  have hfl48 : ((domainFlags ||| 4) ||| 8) < M32 := nat_or_lt_M32 hfl4 (by decide)
  have hcomp := compressNat_spec (counter := 0) (blockLen := 64) (flags := (domainFlags ||| 4) ||| 8)
    hkey hpairU (by decide) hfl48
  unfold Cryptix.CertiFRI.P3.Blake3.hashBlocksWith
  rw [certifri_rootNodeWith_eq_subtreeWith, subtreeWith_append_pow2 hLenL (by omega) (by omega)]
  simp only [Nat.zero_add, Cryptix.CertiFRI.P3.Blake3.Node.rootDigest, Cryptix.CertiFRI.P3.Blake3.parentNodeWith]
  rw [← hRoot, NatOutput.rootCV, parentOutputNat]
  dsimp only
  rw [hcomp.2, ← hEqL, ← hEqR]
  have hflEq : UInt32.ofNat ((domainFlags ||| 4) ||| 8) =
      (Cryptix.CertiFRI.P3.Blake3.flagParent ||| UInt32.ofNat domainFlags) ||| Cryptix.CertiFRI.P3.Blake3.flagRoot := by
    rw [ui32_ofNat_or hfl4 (by decide : 8 < M32), ui32_ofNat_or hdfl (by decide : 4 < M32)]
    rw [UInt32.or_comm (UInt32.ofNat domainFlags)]
    rfl
  rw [hflEq]
  rfl

/-- `v6VkKeyNat` is valid `< 2 ^ 32` and equals `Cryptix.CertiFRI.P3.v6VkKey`. -/
theorem v6VkKeyNat_isU32 : v6VkKeyNat.isU32 :=
  ⟨Cryptix.CertiFRI.P3.v6VkKey.w0.toBitVec.isLt, Cryptix.CertiFRI.P3.v6VkKey.w1.toBitVec.isLt,
   Cryptix.CertiFRI.P3.v6VkKey.w2.toBitVec.isLt, Cryptix.CertiFRI.P3.v6VkKey.w3.toBitVec.isLt,
   Cryptix.CertiFRI.P3.v6VkKey.w4.toBitVec.isLt, Cryptix.CertiFRI.P3.v6VkKey.w5.toBitVec.isLt,
   Cryptix.CertiFRI.P3.v6VkKey.w6.toBitVec.isLt, Cryptix.CertiFRI.P3.v6VkKey.w7.toBitVec.isLt⟩

theorem v6VkKeyNat_toDigest : v6VkKeyNat.toDigest = Cryptix.CertiFRI.P3.v6VkKey := by
  simp [v6VkKeyNat, NatCV.toDigest]

/-- Specialized leaf certificate for `Blake3Domain.verifyingKey` (`derive_key("multi-stark/v6/vk")`). -/
theorem vkDigestSubtreeCV_leaf {counter : Nat} {bs : List UInt8} {len : Nat} {cv : NatCV}
    (h : checkCertiFriLeaf v6VkKeyNat 64 counter bs len cv = true) :
    CertiFriSubtreeCV v6VkKeyNat 64 counter bs len cv :=
  certifriSubtreeCV_leaf v6VkKeyNat_isU32 (by decide) h

/-- Specialized internal node certificate for `Blake3Domain.verifyingKey`. -/
theorem vkDigestSubtreeCV_node {counter k lenR : Nat} {bsL bsR : List UInt8}
    {cvL cvR cvP : NatCV}
    (hL : CertiFriSubtreeCV v6VkKeyNat 64 counter bsL (2 ^ k * 1024) cvL)
    (hR : CertiFriSubtreeCV v6VkKeyNat 64 (counter + 2 ^ k) bsR lenR cvR)
    (hrPos : 0 < lenR) (hrLe : lenR ≤ 2 ^ k * 1024)
    (hP : checkCertiFriParent v6VkKeyNat 64 cvL cvR cvP = true) :
    CertiFriSubtreeCV v6VkKeyNat 64 counter (bsL ++ bsR) (2 ^ k * 1024 + lenR) cvP :=
  certifriSubtreeCV_node v6VkKeyNat_isU32 (by decide) hL hR hrPos hrLe hP

/-- Single-chunk root theorem for `Cryptix.CertiFRI.P3.Blake3Domain.verifyingKey.hash` (`vkDigestOf`). -/
theorem certifriVerifyingKeyHash_of_single_chunk {bs : List UInt8} {expected : Digest}
    (h : checkCertiFriSingleRoot v6VkKeyNat 64 bs expected = true) :
    Cryptix.CertiFRI.P3.Blake3Domain.verifyingKey.hash ⟨bs.toArray⟩ = expected := by
  have h1 := certifriHashWith_of_single_chunk v6VkKeyNat_isU32 (by decide : 64 < M32) h
  simpa [Cryptix.CertiFRI.P3.Blake3Domain.hash, Cryptix.CertiFRI.P3.Blake3Domain.keyWords,
    Cryptix.CertiFRI.P3.Blake3Domain.domainFlags, Cryptix.CertiFRI.P3.Blake3.flagDeriveKeyMaterial,
    v6VkKeyNat_toDigest, ByteArray.size] using h1

/-- Multi-chunk root theorem for `Cryptix.CertiFRI.P3.Blake3Domain.verifyingKey.hash` (`vkDigestOf`). -/
theorem certifriVerifyingKeyHash_of_root_node {k lenR : Nat} {bs bsL bsR : List UInt8}
    {cvL cvR : NatCV} {expected : Digest}
    (hbs : bs = bsL ++ bsR)
    (hL : CertiFriSubtreeCV v6VkKeyNat 64 0 bsL (2 ^ k * 1024) cvL)
    (hR : CertiFriSubtreeCV v6VkKeyNat 64 (2 ^ k) bsR lenR cvR)
    (hrPos : 0 < lenR) (hrLe : lenR ≤ 2 ^ k * 1024)
    (hRoot : checkCertiFriRootParent v6VkKeyNat 64 cvL cvR expected = true) :
    Cryptix.CertiFRI.P3.Blake3Domain.verifyingKey.hash ⟨bs.toArray⟩ = expected := by
  subst hbs
  have h1 := certifriHashWith_of_root_node v6VkKeyNat_isU32 (by decide : 64 < M32)
    hL hR hrPos hrLe hRoot
  simpa [Cryptix.CertiFRI.P3.Blake3Domain.hash, Cryptix.CertiFRI.P3.Blake3Domain.keyWords,
    Cryptix.CertiFRI.P3.Blake3Domain.domainFlags, Cryptix.CertiFRI.P3.Blake3.flagDeriveKeyMaterial,
    v6VkKeyNat_toDigest, ByteArray.size] using h1

/-! ## Section 8: Per-Segment Byte-Stream & Binary Byte-Tree Alignment -/

/-- Segment alignment invariant: prepending carry bytes `remIn` to byte segment `seg` equals
the concatenation of complete chunks `fullChunks` followed by carry bytes `remOut`.
Allows per-circuit `encKeyCircuit c_i` / `vkDigestPreimage` segments to align to 1024-byte
BLAKE3 leaf chunks independently without ever flattening the full key in one kernel term. -/
def ChunkStreamSeg (remIn seg : List UInt8) (fullChunks : List (List UInt8))
    (remOut : List UInt8) : Prop :=
  remIn ++ seg = fullChunks.flatten ++ remOut

/-- Associative composition of two adjacent byte-stream segment alignments (`O(1)` proof term). -/
theorem chunkStreamSeg_append {r0 s1 r1 s2 r2 : List UInt8}
    {c1 c2 : List (List UInt8)}
    (h1 : ChunkStreamSeg r0 s1 c1 r1)
    (h2 : ChunkStreamSeg r1 s2 c2 r2) :
    ChunkStreamSeg r0 (s1 ++ s2) (c1 ++ c2) r2 := by
  unfold ChunkStreamSeg at *
  rw [← List.append_assoc, h1, List.append_assoc, h2, List.flatten_append, List.append_assoc]

/-- Empty segment preserves carry bytes. -/
theorem chunkStreamSeg_nil (r : List UInt8) : ChunkStreamSeg r [] [] r := by
  simp [ChunkStreamSeg]

/-- Finish a stream whose final carry `remOut` is empty. -/
theorem chunkStreamSeg_finish_empty {seg : List UInt8} {chunks : List (List UInt8)}
    (h : ChunkStreamSeg [] seg chunks []) :
    seg = chunks.flatten := by
  simpa [ChunkStreamSeg] using h

/-- Finish a stream with a non-empty final carry chunk `remOut`. -/
theorem chunkStreamSeg_finish_last {seg remOut : List UInt8} {chunks : List (List UInt8)}
    (h : ChunkStreamSeg [] seg chunks remOut) :
    seg = (chunks ++ [remOut]).flatten := by
  simpa [ChunkStreamSeg] using h

/-- Binary tree of byte chunks whose flat concatenation equals the Merkle tree's byte order
without reducing or flattening any chunk bytes at the root. -/
inductive ByteTree where
  | leaf (bs : List UInt8)
  | node (l r : ByteTree)

/-- The byte list represented by a `ByteTree`, parenthesized identically to the Merkle tree. -/
def ByteTree.bytes : ByteTree → List UInt8
  | .leaf bs => bs
  | .node l r => l.bytes ++ r.bytes

/-- The list of leaf chunks of a `ByteTree`, in left-to-right order. -/
def ByteTree.leaves : ByteTree → List (List UInt8)
  | .leaf bs => [bs]
  | .node l r => l.leaves ++ r.leaves

/-- `t.bytes = t.leaves.flatten` without reducing any leaf bytes. -/
theorem ByteTree.bytes_eq_flatten_leaves (t : ByteTree) : t.bytes = t.leaves.flatten := by
  induction t with
  | leaf bs => simp [bytes, leaves]
  | node l r ihl ihr => simp [bytes, leaves, ihl, ihr]

/-- Combine `ChunkStreamSeg` with `ByteTree`: if `seg` streams into `t.leaves`, then `seg = t.bytes`. -/
theorem eq_byteTree_of_stream {seg : List UInt8} {t : ByteTree}
    (h : ChunkStreamSeg [] seg t.leaves []) : seg = t.bytes := by
  rw [chunkStreamSeg_finish_empty h, ← ByteTree.bytes_eq_flatten_leaves]

/-! ## Section 9: Axiom Fences -/

section AxiomFences

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.compressNat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressNat_spec

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.compressNat_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressNat_eq_pure

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.pureSubtreeCV_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pureSubtreeCV_leaf

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.pureSubtreeCV_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pureSubtreeCV_node

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.blake3Pure_hash_of_single_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3Pure_hash_of_single_chunk

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.blake3Pure_hash_of_root_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3Pure_hash_of_root_node

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.address_blake3Pure_of_root_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms address_blake3Pure_of_root_node

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.certifri_rootNodeWith_eq_subtreeWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifri_rootNodeWith_eq_subtreeWith

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.certifriSubtreeCV_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifriSubtreeCV_leaf

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.certifriSubtreeCV_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifriSubtreeCV_node

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.certifriVerifyingKeyHash_of_single_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifriVerifyingKeyHash_of_single_chunk

/-- info: 'Ix.Cert.ProgramBridge.NatBlake3Cert.certifriVerifyingKeyHash_of_root_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifriVerifyingKeyHash_of_root_node

end AxiomFences

end Ix.Cert.ProgramBridge.NatBlake3Cert
