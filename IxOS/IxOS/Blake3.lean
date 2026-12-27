import IxOS.FsAbi

/-!
# `IxOS.Blake3` — Pure-Ix, Zero-`NatLib`, `IxCC`-Compilable BLAKE3-256

100% pure-`Init` BLAKE3-256 cryptographic hash implementation matching
`IxOS/tender/blake3_mini.c` and the official BLAKE3 specification bit-for-bit across both
single-chunk (`≤ 1024` bytes) and arbitrary multi-chunk (`> 1024` bytes) inputs.

## `IxCC` Compilation & Soundness Properties
- **Zero `NatLib`:** Every runtime function uses strictly 32-bit masked `UInt64` arithmetic
  and bitwise operations (`&&&`, `|||`, `^^^`, `<<<`, `>>>`, `+`, `-`), branchless `u64Eq`,
  and flat unboxed structures (`CV8`, `Block16`, `State16`) whose fields stay `< 2^32 < 2^63`
  (immediate tagged words in `IxCC` with zero array indexing overhead).
- **Pure structural recursion:** `hashLoop` (4 bytes/step over `List UInt8`), `mergeStack`,
  and `finalizeStack` (over `List CV8`) are all tail-recursive and structurally decreasing,
  with zero `partial`, zero `unsafe`, and zero well-founded recursion overhead.
- **Big-endian `Hash256` lanes:** `bswap32` converts each little-endian BLAKE3 output word
  into the corresponding big-endian 32-bit hex lane of `Hash256`, matching `hash256ToHexStr`
  and `Hash256.toDigest`.
- **Machine-checked official test vectors:** Empty (`0 B`), `"abc"` (`3 B`), `64 B`, `65 B`
  (2 blocks), `1024 B` (1 full chunk), `1025 B` (2 chunks + parent Merkle merge),
  `2049 B` (3 chunks + multi-level Merkle stack), and `3073 B` (4 chunks + odd-nonempty
  `mergeStack` and 2-deep `finalizeStack`) are all kernel-verified by `decide +kernel`
  / `decide` (pure kernel reduction, zero `native_decide`, standard axioms only),
  alongside `bswap32_lt_2p32` and `blake3Bytes_lanes_lt_2p32`.
-/

set_option autoImplicit false

namespace IxOS.Blake3

open IxOS.Fs IxOS.Abi IxOS.FsAbi

/-! ## 1. 32-Bit Masked Word Primitives & Flat Unboxed State Structures -/

/-- Addition modulo `2^32` on 32-bit masked `UInt64`. -/
def add32 (a b : UInt64) : UInt64 :=
  (a + b) &&& 0xFFFFFFFF

/-- Right-rotation by `s` bits (`0 < s < 32`) on a 32-bit lane (pre-masks upper 32 bits of `x`). -/
def rotr32 (x s : UInt64) : UInt64 :=
  let x32 := x &&& 0xFFFFFFFF
  ((x32 >>> s) ||| (x32 <<< (32 - s))) &&& 0xFFFFFFFF

/-- Byte-swap a 32-bit little-endian BLAKE3 output word into a big-endian `Hash256` lane. -/
def bswap32 (w : UInt64) : UInt64 :=
  ((w &&& 0xFF) <<< 24) |||
  (((w >>> 8) &&& 0xFF) <<< 16) |||
  (((w >>> 16) &&& 0xFF) <<< 8) |||
  ((w >>> 24) &&& 0xFF)

/-- 8-word (256-bit) BLAKE3 chaining value; every word is `< 2^32`. -/
structure CV8 where
  c0 : UInt64
  c1 : UInt64
  c2 : UInt64
  c3 : UInt64
  c4 : UInt64
  c5 : UInt64
  c6 : UInt64
  c7 : UInt64

/-- 16-word (64-byte) BLAKE3 message block; every word is `< 2^32`. -/
structure Block16 where
  m0  : UInt64
  m1  : UInt64
  m2  : UInt64
  m3  : UInt64
  m4  : UInt64
  m5  : UInt64
  m6  : UInt64
  m7  : UInt64
  m8  : UInt64
  m9  : UInt64
  m10 : UInt64
  m11 : UInt64
  m12 : UInt64
  m13 : UInt64
  m14 : UInt64
  m15 : UInt64

/-- 16-word BLAKE3 compression state; every word is `< 2^32`. -/
structure State16 where
  s0  : UInt64
  s1  : UInt64
  s2  : UInt64
  s3  : UInt64
  s4  : UInt64
  s5  : UInt64
  s6  : UInt64
  s7  : UInt64
  s8  : UInt64
  s9  : UInt64
  s10 : UInt64
  s11 : UInt64
  s12 : UInt64
  s13 : UInt64
  s14 : UInt64
  s15 : UInt64

/-- 4-word register / 16-byte block quad; every word is `< 2^32`. -/
private structure Quad4 where
  q0 : UInt64
  q1 : UInt64
  q2 : UInt64
  q3 : UInt64

/-! ## 2. Constants, Quarter-Round, Round, Permutation & Compression -/

private def flagChunkStart : UInt64 := 1
private def flagChunkEnd   : UInt64 := 2
private def flagParent     : UInt64 := 4
private def flagRoot       : UInt64 := 8

private def ivCV : CV8 :=
  { c0 := 0x6A09E667, c1 := 0xBB67AE85, c2 := 0x3C6EF372, c3 := 0xA54FF53A
    c4 := 0x510E527F, c5 := 0x9B05688C, c6 := 0x1F83D9AB, c7 := 0x5BE0CD19 }

private def zeroQuad : Quad4 :=
  { q0 := 0, q1 := 0, q2 := 0, q3 := 0 }

private def mkBlock (x0 x1 x2 x3 : Quad4) : Block16 :=
  { m0  := x0.q0, m1  := x0.q1, m2  := x0.q2, m3  := x0.q3
    m4  := x1.q0, m5  := x1.q1, m6  := x1.q2, m7  := x1.q3
    m8  := x2.q0, m9  := x2.q1, m10 := x2.q2, m11 := x2.q3
    m12 := x3.q0, m13 := x3.q1, m14 := x3.q2, m15 := x3.q3 }

/-- BLAKE3 quarter-round mixing function `G`. -/
private def b3G (a b c d mx my : UInt64) : Quad4 :=
  let a := add32 (add32 a b) mx
  let d := rotr32 (d ^^^ a) 16
  let c := add32 c d
  let b := rotr32 (b ^^^ c) 12
  let a := add32 (add32 a b) my
  let d := rotr32 (d ^^^ a) 8
  let c := add32 c d
  let b := rotr32 (b ^^^ c) 7
  { q0 := a, q1 := b, q2 := c, q3 := d }

/-- One full BLAKE3 round (4 column quarter-rounds followed by 4 diagonal quarter-rounds). -/
private def b3Round (s : State16) (m : Block16) : State16 :=
  let c0 := b3G s.s0 s.s4 s.s8  s.s12 m.m0 m.m1
  let c1 := b3G s.s1 s.s5 s.s9  s.s13 m.m2 m.m3
  let c2 := b3G s.s2 s.s6 s.s10 s.s14 m.m4 m.m5
  let c3 := b3G s.s3 s.s7 s.s11 s.s15 m.m6 m.m7
  let d0 := b3G c0.q0 c1.q1 c2.q2 c3.q3 m.m8  m.m9
  let d1 := b3G c1.q0 c2.q1 c3.q2 c0.q3 m.m10 m.m11
  let d2 := b3G c2.q0 c3.q1 c0.q2 c1.q3 m.m12 m.m13
  let d3 := b3G c3.q0 c0.q1 c1.q2 c2.q3 m.m14 m.m15
  { s0  := d0.q0, s1  := d1.q0, s2  := d2.q0, s3  := d3.q0
    s4  := d3.q1, s5  := d0.q1, s6  := d1.q1, s7  := d2.q1
    s8  := d2.q2, s9  := d3.q2, s10 := d0.q2, s11 := d1.q2
    s12 := d1.q3, s13 := d2.q3, s14 := d3.q3, s15 := d0.q3 }

/-- BLAKE3 message schedule permutation (`[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]`). -/
private def permuteBlock (m : Block16) : Block16 :=
  { m0  := m.m2,  m1  := m.m6,  m2  := m.m3,  m3  := m.m10
    m4  := m.m7,  m5  := m.m0,  m6  := m.m4,  m7  := m.m13
    m8  := m.m1,  m9  := m.m11, m10 := m.m12, m11 := m.m5
    m12 := m.m9,  m13 := m.m14, m14 := m.m15, m15 := m.m8 }

/-- BLAKE3 7-round compression returning the truncated 8-word chaining value / root output. -/
private def compressCV (cv : CV8) (m0 : Block16) (blockLen counter flags : UInt64) : CV8 :=
  let s0 : State16 :=
    { s0  := cv.c0, s1 := cv.c1, s2 := cv.c2, s3 := cv.c3
      s4  := cv.c4, s5 := cv.c5, s6 := cv.c6, s7 := cv.c7
      s8  := 0x6A09E667, s9 := 0xBB67AE85, s10 := 0x3C6EF372, s11 := 0xA54FF53A
      s12 := counter &&& 0xFFFFFFFF
      s13 := (counter >>> 32) &&& 0xFFFFFFFF
      s14 := blockLen &&& 0xFFFFFFFF
      s15 := flags &&& 0xFFFFFFFF }
  let s1 := b3Round s0 m0
  let m1 := permuteBlock m0
  let s2 := b3Round s1 m1
  let m2 := permuteBlock m1
  let s3 := b3Round s2 m2
  let m3 := permuteBlock m2
  let s4 := b3Round s3 m3
  let m4 := permuteBlock m3
  let s5 := b3Round s4 m4
  let m5 := permuteBlock m4
  let s6 := b3Round s5 m5
  let m6 := permuteBlock m5
  let s7 := b3Round s6 m6
  { c0 := (s7.s0 ^^^ s7.s8)  &&& 0xFFFFFFFF
    c1 := (s7.s1 ^^^ s7.s9)  &&& 0xFFFFFFFF
    c2 := (s7.s2 ^^^ s7.s10) &&& 0xFFFFFFFF
    c3 := (s7.s3 ^^^ s7.s11) &&& 0xFFFFFFFF
    c4 := (s7.s4 ^^^ s7.s12) &&& 0xFFFFFFFF
    c5 := (s7.s5 ^^^ s7.s13) &&& 0xFFFFFFFF
    c6 := (s7.s6 ^^^ s7.s14) &&& 0xFFFFFFFF
    c7 := (s7.s7 ^^^ s7.s15) &&& 0xFFFFFFFF }

/-! ## 3. Merkle Tree Stack & Structurally-Recursive Streaming Hasher -/

/-- Output node awaiting either parent chaining-value extraction or final `ROOT` compression. -/
private structure OutNode where
  cv       : CV8
  block    : Block16
  blockLen : UInt64
  counter  : UInt64
  flags    : UInt64

private def outCv (o : OutNode) : CV8 :=
  compressCV o.cv o.block o.blockLen o.counter o.flags

private def parentOut (left right : CV8) : OutNode :=
  { cv := ivCV
    block :=
      { m0  := left.c0,  m1  := left.c1,  m2  := left.c2,  m3  := left.c3
        m4  := left.c4,  m5  := left.c5,  m6  := left.c6,  m7  := left.c7
        m8  := right.c0, m9  := right.c1, m10 := right.c2, m11 := right.c3
        m12 := right.c4, m13 := right.c5, m14 := right.c6, m15 := right.c7 }
    blockLen := 64
    counter := 0
    flags := flagParent }

private def parentCv (left right : CV8) : CV8 :=
  outCv (parentOut left right)

/-- Merge a completed chunk CV onto the BLAKE3 Merkle stack while `total` is even
(pure structural recursion on `List CV8`). -/
private def mergeStack (total : UInt64) (newCv : CV8) : List CV8 → List CV8
  | [] => [newCv]
  | left :: rest =>
    if u64Eq (total &&& 1) 0 then
      mergeStack (total >>> 1) (parentCv left newCv) rest
    else
      newCv :: left :: rest

/-- Collapse all remaining left subtrees on the Merkle stack into the final root output node. -/
private def finalizeStack (out : OutNode) : List CV8 → OutNode
  | [] => out
  | left :: rest =>
    finalizeStack (parentOut left (outCv out)) rest

private def finalizeOut (cv : CV8) (chunkIdx blks : UInt64) (stack : List CV8)
    (blk : Block16) (blockLen : UInt64) : CV8 :=
  let startFlag := if u64Eq blks 0 then flagChunkStart else 0
  let chunkNode : OutNode :=
    { cv := cv
      block := blk
      blockLen := blockLen
      counter := chunkIdx
      flags := startFlag ||| flagChunkEnd }
  let rootNode := finalizeStack chunkNode stack
  compressCV rootNode.cv rootNode.block rootNode.blockLen rootNode.counter
    (rootNode.flags ||| flagRoot)

/-- 0..3 accumulated 32-bit LE words inside the current 16-byte quad. -/
private inductive QuadBuf where
  | q0
  | q1 (w0 : UInt64)
  | q2 (w0 w1 : UInt64)
  | q3 (w0 w1 w2 : UInt64)

/-- 0..3 accumulated 16-byte quads (`0, 16, 32, 48` bytes) inside the current 64-byte block. -/
private inductive BlockBuf where
  | b0
  | b1 (x0 : Quad4)
  | b2 (x0 x1 : Quad4)
  | b3 (x0 x1 x2 : Quad4)

private def finalizeWithQuad (cv : CV8) (chunkIdx blks : UInt64) (stack : List CV8)
    (bb : BlockBuf) (lastQ : Quad4) (qBytes : UInt64) : CV8 :=
  match bb with
  | BlockBuf.b0 =>
    finalizeOut cv chunkIdx blks stack (mkBlock lastQ zeroQuad zeroQuad zeroQuad) qBytes
  | BlockBuf.b1 x0 =>
    finalizeOut cv chunkIdx blks stack (mkBlock x0 lastQ zeroQuad zeroQuad) (16 + qBytes)
  | BlockBuf.b2 x0 x1 =>
    finalizeOut cv chunkIdx blks stack (mkBlock x0 x1 lastQ zeroQuad) (32 + qBytes)
  | BlockBuf.b3 x0 x1 x2 =>
    finalizeOut cv chunkIdx blks stack (mkBlock x0 x1 x2 lastQ) (48 + qBytes)

private def finalizeEmptyTail (cv : CV8) (chunkIdx blks : UInt64) (stack : List CV8)
    (bb : BlockBuf) (qb : QuadBuf) : CV8 :=
  match qb with
  | QuadBuf.q0 =>
    finalizeWithQuad cv chunkIdx blks stack bb zeroQuad 0
  | QuadBuf.q1 w0 =>
    finalizeWithQuad cv chunkIdx blks stack bb { q0 := w0, q1 := 0, q2 := 0, q3 := 0 } 4
  | QuadBuf.q2 w0 w1 =>
    finalizeWithQuad cv chunkIdx blks stack bb { q0 := w0, q1 := w1, q2 := 0, q3 := 0 } 8
  | QuadBuf.q3 w0 w1 w2 =>
    finalizeWithQuad cv chunkIdx blks stack bb { q0 := w0, q1 := w1, q2 := w2, q3 := 0 } 12

private def finalizePartialWord (cv : CV8) (chunkIdx blks : UInt64) (stack : List CV8)
    (bb : BlockBuf) (qb : QuadBuf) (w : UInt64) (pLen : UInt64) : CV8 :=
  match qb with
  | QuadBuf.q0 =>
    finalizeWithQuad cv chunkIdx blks stack bb { q0 := w, q1 := 0, q2 := 0, q3 := 0 } pLen
  | QuadBuf.q1 w0 =>
    finalizeWithQuad cv chunkIdx blks stack bb { q0 := w0, q1 := w, q2 := 0, q3 := 0 } (4 + pLen)
  | QuadBuf.q2 w0 w1 =>
    finalizeWithQuad cv chunkIdx blks stack bb { q0 := w0, q1 := w1, q2 := w, q3 := 0 } (8 + pLen)
  | QuadBuf.q3 w0 w1 w2 =>
    finalizeWithQuad cv chunkIdx blks stack bb { q0 := w0, q1 := w1, q2 := w2, q3 := w } (12 + pLen)

/-- Structurally-recursive, tail-recursive BLAKE3 streaming loop consuming up to 4 bytes per step. -/
private def hashLoop (cv : CV8) (chunkIdx blks : UInt64) (stack : List CV8)
    (bb : BlockBuf) (qb : QuadBuf) : List UInt8 → CV8
  | [] => finalizeEmptyTail cv chunkIdx blks stack bb qb
  | b0 :: [] =>
    finalizePartialWord cv chunkIdx blks stack bb qb b0.toUInt64 1
  | b0 :: b1 :: [] =>
    let w := b0.toUInt64 ||| (b1.toUInt64 <<< 8)
    finalizePartialWord cv chunkIdx blks stack bb qb w 2
  | b0 :: b1 :: b2 :: [] =>
    let w := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16)
    finalizePartialWord cv chunkIdx blks stack bb qb w 3
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let w := b0.toUInt64 ||| (b1.toUInt64 <<< 8) |||
             (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)
    match qb with
    | QuadBuf.q0 => hashLoop cv chunkIdx blks stack bb (QuadBuf.q1 w) rest
    | QuadBuf.q1 w0 => hashLoop cv chunkIdx blks stack bb (QuadBuf.q2 w0 w) rest
    | QuadBuf.q2 w0 w1 => hashLoop cv chunkIdx blks stack bb (QuadBuf.q3 w0 w1 w) rest
    | QuadBuf.q3 w0 w1 w2 =>
      let q : Quad4 := { q0 := w0, q1 := w1, q2 := w2, q3 := w }
      match bb with
      | BlockBuf.b0 => hashLoop cv chunkIdx blks stack (BlockBuf.b1 q) QuadBuf.q0 rest
      | BlockBuf.b1 x0 => hashLoop cv chunkIdx blks stack (BlockBuf.b2 x0 q) QuadBuf.q0 rest
      | BlockBuf.b2 x0 x1 => hashLoop cv chunkIdx blks stack (BlockBuf.b3 x0 x1 q) QuadBuf.q0 rest
      | BlockBuf.b3 x0 x1 x2 =>
        let blk := mkBlock x0 x1 x2 q
        match rest with
        | [] => finalizeOut cv chunkIdx blks stack blk 64
        | _ :: _ =>
          if u64Eq blks 15 then
            let chunkCv := compressCV cv blk 64 chunkIdx flagChunkEnd
            let nextIdx := chunkIdx + 1
            let stack' := mergeStack nextIdx chunkCv stack
            hashLoop ivCV nextIdx 0 stack' BlockBuf.b0 QuadBuf.q0 rest
          else
            let fl := if u64Eq blks 0 then flagChunkStart else 0
            let cv' := compressCV cv blk 64 chunkIdx fl
            hashLoop cv' chunkIdx (blks + 1) stack BlockBuf.b0 QuadBuf.q0 rest

private def cvToHash256 (c : CV8) : Hash256 :=
  Hash256.mk8
    (bswap32 c.c0) (bswap32 c.c1) (bswap32 c.c2) (bswap32 c.c3)
    (bswap32 c.c4) (bswap32 c.c5) (bswap32 c.c6) (bswap32 c.c7)

/-! ## 4. Public API -/

/-- Compute the 256-bit BLAKE3 hash of `input` as a big-endian 8-lane `Hash256`. -/
def blake3Bytes (input : List UInt8) : Hash256 :=
  cvToHash256 (hashLoop ivCV 0 0 [] BlockBuf.b0 QuadBuf.q0 input)

/-- Compute the 256-bit BLAKE3 hash of a `ByteArray` as an immediate-safe `Hash256`. -/
def blake3ByteArray (input : ByteArray) : Hash256 :=
  blake3Bytes (listOfByteArray input)

/-- Compute the 256-bit BLAKE3 hash of a `ByteArray` as a Monitor `Digest`. -/
def blake3Digest (input : ByteArray) : Digest :=
  (blake3ByteArray input).toDigest

/-! ## 5. Lane-Bound Theorems & Official BLAKE3-256 Known-Answer Proofs -/

private theorem u64_and_ff_lt (x : UInt64) : (x &&& 0xFF).toNat < 256 := by
  rw [UInt64.toNat_and]
  have hle : x.toNat &&& (0xFF : UInt64).toNat ≤ (0xFF : UInt64).toNat := Nat.and_le_right
  have hff : (0xFF : UInt64).toNat = 255 := by decide
  omega

private theorem u64_shl_byte_lt (x : UInt64) (k : UInt64) (hk : k.toNat ≤ 24) :
    ((x &&& 0xFF) <<< k).toNat < 2 ^ 32 := by
  have hx : (x &&& 0xFF).toNat < 256 := u64_and_ff_lt x
  rw [UInt64.toNat_shiftLeft]
  have hmod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hmod, Nat.shiftLeft_eq]
  have hpow : 2 ^ k.toNat ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hk
  have hprod : (x &&& 0xFF).toNat * 2 ^ k.toNat < 2 ^ 32 := by
    calc (x &&& 0xFF).toNat * 2 ^ k.toNat
        ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) hpow
      _ < 2 ^ 32 := by decide
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hprod

/-- `rotr32` ignores upper 32 bits of `x` (safe even when called on unmasked `UInt64`). -/
theorem rotr32_masks_upper32 (x s : UInt64) : rotr32 x s = rotr32 (x &&& 0xFFFFFFFF) s := by
  unfold rotr32
  have h : (x &&& 0xFFFFFFFF) &&& 0xFFFFFFFF = x &&& 0xFFFFFFFF := by
    apply UInt64.toBitVec_inj.mp
    simp [BitVec.and_assoc]
  rw [h]

/-- Every output of `bswap32` fits strictly below `2^32`. -/
theorem bswap32_lt_2p32 (w : UInt64) : (bswap32 w).toNat < 2 ^ 32 := by
  unfold bswap32
  have h0 : ((w &&& 0xFF) <<< 24).toNat < 2 ^ 32 := u64_shl_byte_lt w 24 (by decide)
  have h1 : (((w >>> 8) &&& 0xFF) <<< 16).toNat < 2 ^ 32 := u64_shl_byte_lt (w >>> 8) 16 (by decide)
  have h2 : (((w >>> 16) &&& 0xFF) <<< 8).toNat < 2 ^ 32 := u64_shl_byte_lt (w >>> 16) 8 (by decide)
  have h3 : ((w >>> 24) &&& 0xFF).toNat < 2 ^ 32 :=
    Nat.lt_trans (u64_and_ff_lt (w >>> 24)) (by decide)
  simp only [UInt64.toNat_or]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3

/-- Every 32-bit lane `h0..h7` of `blake3Bytes input` is strictly `< 2^32`, guaranteeing
unboxed immediate tagged-word representation in `IxCC`. -/
theorem blake3Bytes_lanes_lt_2p32 (input : List UInt8) :
    let h := blake3Bytes input
    h.h0.toNat < 2 ^ 32 ∧ h.h1.toNat < 2 ^ 32 ∧ h.h2.toNat < 2 ^ 32 ∧ h.h3.toNat < 2 ^ 32 ∧
    h.h4.toNat < 2 ^ 32 ∧ h.h5.toNat < 2 ^ 32 ∧ h.h6.toNat < 2 ^ 32 ∧ h.h7.toNat < 2 ^ 32 := by
  dsimp only [blake3Bytes, cvToHash256, Hash256.mk8]
  exact ⟨bswap32_lt_2p32 _, bswap32_lt_2p32 _, bswap32_lt_2p32 _, bswap32_lt_2p32 _,
         bswap32_lt_2p32 _, bswap32_lt_2p32 _, bswap32_lt_2p32 _, bswap32_lt_2p32 _⟩

/-- Soundness bridge from branchless `Hash256.eq` to propositional equality `=`. -/
private theorem hash256_eq_of_eq (a b : Hash256) (h : Hash256.eq a b = true) : a = b := by
  cases a; cases b
  unfold Hash256.eq at h
  simp only [Bool.and_eq_true, u64Eq_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  rfl

/-- Official BLAKE3 test input of length `n`: `[0 % 251, 1 % 251, ..., (n - 1) % 251]`
(equals `[0, 1, ..., n - 1]` for all `n ≤ 251`). Used only in kernel-checked test theorems. -/
private def testPattern (n : Nat) : List UInt8 :=
  (List.range n).map fun i => (i % 251).toUInt8

/-- Official BLAKE3-256 vector for empty input `""` (`0 B`). -/
theorem blake3_empty :
    blake3Bytes [] =
      Hash256.mk8 0xaf1349b9 0xf5f9a1a6 0xa0404dea 0x36dcc949
                  0x9bcb25c9 0xadc112b7 0xcc9a93ca 0xe41f3262 :=
  hash256_eq_of_eq _ _ (by decide +kernel)

/-- Official BLAKE3-256 hex digest of `""`. -/
theorem blake3_empty_hex :
    hash256ToHexStr (blake3Bytes []) =
      "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" := by
  rw [blake3_empty]
  decide

/-- Official BLAKE3-256 vector for `"abc"` (`[0x61, 0x62, 0x63]`). -/
theorem blake3_abc :
    blake3Bytes (bytesOfStr "abc") =
      Hash256.mk8 0x6437b3ac 0x38465133 0xffb63b75 0x273a8db5
                  0x48c55846 0x5d79db03 0xfd359c6c 0xd5bd9d85 := by
  have hbytes : bytesOfStr "abc" = [0x61, 0x62, 0x63] := by decide
  rw [hbytes]
  exact hash256_eq_of_eq _ _ (by decide +kernel)

/-- Official BLAKE3-256 hex digest of `"abc"`. -/
theorem blake3_abc_hex :
    hash256ToHexStr (blake3Bytes (bytesOfStr "abc")) =
      "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85" := by
  rw [blake3_abc]
  decide

/-- Official BLAKE3-256 vector for the 64-byte pattern `[0, 1, ..., 63]` (1 full block). -/
theorem blake3_64B :
    blake3Bytes (testPattern 64) =
      Hash256.mk8 0x4eed7141 0xea4a5cd4 0xb788606b 0xd23f46e2
                  0x12af9cac 0xebacdc7d 0x1f4c6dc7 0xf2511b98 :=
  hash256_eq_of_eq _ _ (by decide +kernel)

/-- Official BLAKE3-256 vector for the 65-byte pattern `[0, 1, ..., 64]` (2 blocks in 1 chunk). -/
theorem blake3_65B :
    blake3Bytes (testPattern 65) =
      Hash256.mk8 0xde1e5fa0 0xbe70df6d 0x2be8fffd 0x0e99ceaa
                  0x8eb6e8c9 0x3a63f2d8 0xd1c30ecb 0x6b263dee :=
  hash256_eq_of_eq _ _ (by decide +kernel)

/-- Official BLAKE3-256 vector for the 1024-byte pattern (1 full 16-block chunk). -/
theorem blake3_1024B :
    blake3Bytes (testPattern 1024) =
      Hash256.mk8 0x42214739 0xf095a406 0xf3fc83de 0xb889744a
                  0xc00df831 0xc10daa55 0x189b5d12 0x1c855af7 :=
  hash256_eq_of_eq _ _ (by decide +kernel)

/-- Official BLAKE3-256 vector for the 1025-byte pattern (2 chunks -> parent Merkle merge). -/
theorem blake3_1025B :
    blake3Bytes (testPattern 1025) =
      Hash256.mk8 0xd00278ae 0x47eb27b3 0x4faecf67 0xb4fe263f
                  0x82d54129 0x16c1ffd9 0x7c8cb7fb 0x814b8444 :=
  hash256_eq_of_eq _ _ (by decide +kernel)

/-- Official BLAKE3-256 vector for the 2049-byte pattern (3 chunks -> multi-level Merkle stack). -/
theorem blake3_2049B :
    blake3Bytes (testPattern 2049) =
      Hash256.mk8 0x5f4d72f4 0x0d7a5f82 0xb15ca2b2 0xe44b1de3
                  0xc2ef86c4 0x26c95c1a 0xf0b68795 0x22563030 :=
  hash256_eq_of_eq _ _ (by decide +kernel)

/-- Official BLAKE3-256 vector for the 3073-byte pattern (4 chunks -> exercises the
odd-nonempty `mergeStack` branch on chunk 3 and the 2-deep `finalizeStack` branch). -/
theorem blake3_3073B :
    blake3Bytes (testPattern 3073) =
      Hash256.mk8 0x7124b495 0x01012f81 0xcc7f11ca 0x069ec922
                  0x6cecb8a2 0xc850cfe6 0x44e327d2 0x2d3e1cd3 :=
  hash256_eq_of_eq _ _ (by decide +kernel)

end IxOS.Blake3
