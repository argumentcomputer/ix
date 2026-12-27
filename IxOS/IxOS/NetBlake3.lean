import IxOS.Types
import IxOS.Fs

/-!
# Pure-Ix, Zero-`NatLib` BLAKE3-256 Cryptographic Hash & KDF (`IxOS.NetBlake3`)

Kernel-pure, universe-0 (`Type 0`, `Init`-only) implementation of the complete BLAKE3-256
specification (standard hashing, 32-byte `KEYED_HASH` MAC, and two-pass `DERIVE_KEY` KDF)
matching `IxOS/tender/blake3_mini.c` and the official BLAKE3 specification bit-for-bit across
all input sizes (empty, single-block, multi-block single-chunk, and arbitrary multi-chunk
binary Merkle trees).

## `IxCC` Zero-`NatLib` & Soundness Properties
- **Zero `NatLib` in all runtime paths:** Every executable entry point (`blake3HashList`,
  `blake3Hash`, `blake3HashBytes`, `blake3KeyedHash`, `blake3KeyedHashBytes`,
  `blake3DeriveKey`, `blake3DeriveKeyBytes`, `blake3DigestOfList`, `blake3DigestOfBytes`,
  `blake3BytesEq`) uses exclusively fixed-width word primitives (`UInt8`, `UInt32`, `UInt64`),
  branchless `IxOS.Fs.{u8Eq, u64Eq}`, `List`, `ByteArray`, and structural recursion on
  non-`Nat`-shaped inductives (`Fuel`, `List`), compiling directly through `ix-compile` ->
  `ixcc compile --ixos --replay-only` with zero `NatLib` dependencies.
- **Exact `Digest` ABI agreement (endianness note):** `blake3DigestOfList` /
  `blake3DigestOfBytes` pack the 32-byte BLAKE3 digest into `IxOS.Digest { w0, w1, w2, w3 }`
  in **little-endian** 64-bit word order, matching `memcpy(w, digest, 32)` in
  `IxOS/tender/native_daemon.c`, `IxOS/tender/tender.c`, `IxOSDaemon/Main.lean`, and
  `IxOSCompile/Main.lean` (proved universally by `blake3DigestOfList_eq_digestOfBytes32`).
  By contrast, `IxOS.Blake3.blake3Digest` returns a **big-endian** `Digest` (`bswap32` word
  order) matching `IxOS.Abi.Hash256` hex display. Do not mix the two without explicit byte
  swapping.
- **O(1)-slab incremental streaming API (`Blake3Stream`):** `blake3StreamUpdate`,
  `blake3StreamUpdateBytes`, `blake3StreamUpdateChunks`, `blake3StreamFinalize`, and
  `blake3HashChunks` hash arbitrary multi-chunk byte streams buffering at most 1,024 bytes
  (never flattening multi-hundred-KiB payloads into a single `List UInt8`), and are proved
  universally equivalent to `blake3HashList` (`blake3StreamFinalize_eq_blake3HashList`,
  `blake3HashChunks_eq_blake3HashList`).
- **Standard axioms only:** Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`;
  all theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxOS.NetBlake3

open IxOS
open IxOS.Fs

/-! ## 1. BLAKE3 Constants, State Structures & Non-`Nat`-Shaped Fuel -/

/-- BLAKE3 `CHUNK_START` domain flag (`1 << 0`). -/
def flagChunkStart : UInt32 := 1

/-- BLAKE3 `CHUNK_END` domain flag (`1 << 1`). -/
def flagChunkEnd : UInt32 := 2

/-- BLAKE3 `PARENT` domain flag (`1 << 2`). -/
def flagParent : UInt32 := 4

/-- BLAKE3 `ROOT` domain flag (`1 << 3`). -/
def flagRoot : UInt32 := 8

/-- BLAKE3 `KEYED_HASH` domain flag (`1 << 4`). -/
def flagKeyedHash : UInt32 := 16

/-- BLAKE3 `DERIVE_KEY_CONTEXT` domain flag (`1 << 5`). -/
def flagDeriveKeyContext : UInt32 := 32

/-- BLAKE3 `DERIVE_KEY_MATERIAL` domain flag (`1 << 6`). -/
def flagDeriveKeyMaterial : UInt32 := 64

/-- 8-word (256-bit) BLAKE3 chaining value / key state. -/
structure CV where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- 16-word (64-byte) BLAKE3 message block. -/
structure Block16 where
  m0  : UInt32
  m1  : UInt32
  m2  : UInt32
  m3  : UInt32
  m4  : UInt32
  m5  : UInt32
  m6  : UInt32
  m7  : UInt32
  m8  : UInt32
  m9  : UInt32
  m10 : UInt32
  m11 : UInt32
  m12 : UInt32
  m13 : UInt32
  m14 : UInt32
  m15 : UInt32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- 16-word (512-bit) BLAKE3 compression state matrix. -/
structure Blake3State where
  s0  : UInt32
  s1  : UInt32
  s2  : UInt32
  s3  : UInt32
  s4  : UInt32
  s5  : UInt32
  s6  : UInt32
  s7  : UInt32
  s8  : UInt32
  s9  : UInt32
  s10 : UInt32
  s11 : UInt32
  s12 : UInt32
  s13 : UInt32
  s14 : UInt32
  s15 : UInt32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Deferred BLAKE3 compression node (`B3Out` in `blake3_mini.c`), finalized either as an
internal chaining value (`outputCV`) or with `flagRoot` (`outputRootCV`). -/
structure Blake3Output where
  cv       : CV
  block    : Block16
  blockLen : UInt32
  counter  : UInt64
  flags    : UInt32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Chunk accumulator state for a single 1,024-byte (16-block) BLAKE3 chunk. -/
structure ChunkState where
  cv               : CV
  chunkCounter     : UInt64
  blocksCompressed : UInt8
  flags            : UInt32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Standard BLAKE3 initialization vector (`B3_IV[8]` in `blake3_mini.c`). -/
def blake3IV : CV :=
  { w0 := 0x6A09E667
    w1 := 0xBB67AE85
    w2 := 0x3C6EF372
    w3 := 0xA54FF53A
    w4 := 0x510E527F
    w5 := 0x9B05688C
    w6 := 0x1F83D9AB
    w7 := 0x5BE0CD19 }

/-- Initialize a `ChunkState` for chunk index `chunkCounter` under chaining key `key` and
domain flags `domainFlags`. -/
def chunkState (key : CV) (chunkCounter : UInt64) (domainFlags : UInt32) : ChunkState :=
  { cv := key
    chunkCounter := chunkCounter
    blocksCompressed := 0
    flags := domainFlags }

/-- Non-`Nat`-shaped structural fuel inductive (dummy `UInt64` payload prevents `IxCC` from
classifying it as a `Nat`-shaped inductive, while keeping structural recursion free of
`WellFounded.fix` and `NatLib`). Also used as an out-of-line call barrier (`Fuel.stop`) so
`IxCC`'s `SmallInline` does not duplicate multi-branch helpers or trigger narrow-word
`NatDemand` join guards. -/
private inductive Fuel where
  | stop
  | more (tag : UInt64) (next : Fuel)

/-- 6 additional steps after the base step (7 total BLAKE3 rounds). -/
private def fuel6 : Fuel :=
  Fuel.more 0 (Fuel.more 0 (Fuel.more 0 (Fuel.more 0 (Fuel.more 0 (Fuel.more 0 Fuel.stop)))))

/-- 15 additional steps after the base step (16 total 64-byte blocks = 1,024-byte chunk). -/
private def fuel15 : Fuel :=
  Fuel.more 0 (Fuel.more 0 (Fuel.more 0 (Fuel.more 0 (Fuel.more 0
    (Fuel.more 0 (Fuel.more 0 (Fuel.more 0 (Fuel.more 0 (Fuel.more 0
      (Fuel.more 0 (Fuel.more 0 (Fuel.more 0 (Fuel.more 0 (Fuel.more 0
        Fuel.stop))))))))))))))

/-! ## 2. Core Compression Function (`rotr32`, `g`, `round`, `permuteBlock`, `compress`) -/

/-- 32-bit cyclic right rotation `x >>>ᵣ n` (matches `rotr32` in `blake3_mini.c`). -/
def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- BLAKE3 quarter-round mixing function `G` (rotations 16, 12, 8, 7; matches `b3_g`). -/
def g (a b c d mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b + mx
  let d := rotr32 (d ^^^ a) 16
  let c := c + d
  let b := rotr32 (b ^^^ c) 12
  let a := a + b + my
  let d := rotr32 (d ^^^ a) 8
  let c := c + d
  let b := rotr32 (b ^^^ c) 7
  (a, b, c, d)

/-- Single BLAKE3 round: 4 column quarter rounds followed by 4 diagonal quarter rounds
(matches `b3_round` in `blake3_mini.c`). -/
def round (s : Blake3State) (m : Block16) : Blake3State :=
  -- Column step
  let (s0, s4, s8,  s12) := g s.s0 s.s4 s.s8  s.s12 m.m0  m.m1
  let (s1, s5, s9,  s13) := g s.s1 s.s5 s.s9  s.s13 m.m2  m.m3
  let (s2, s6, s10, s14) := g s.s2 s.s6 s.s10 s.s14 m.m4  m.m5
  let (s3, s7, s11, s15) := g s.s3 s.s7 s.s11 s.s15 m.m6  m.m7
  -- Diagonal step
  let (s0, s5, s10, s15) := g s0 s5 s10 s15 m.m8  m.m9
  let (s1, s6, s11, s12) := g s1 s6 s11 s12 m.m10 m.m11
  let (s2, s7, s8,  s13) := g s2 s7 s8  s13 m.m12 m.m13
  let (s3, s4, s9,  s14) := g s3 s4 s9  s14 m.m14 m.m15
  { s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15 }

/-- BLAKE3 message-word schedule permutation `B3_MSG_PERM = [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]`. -/
def permuteBlock (m : Block16) : Block16 :=
  { m0  := m.m2,  m1  := m.m6,  m2  := m.m3,  m3  := m.m10
    m4  := m.m7,  m5  := m.m0,  m6  := m.m4,  m7  := m.m13
    m8  := m.m1,  m9  := m.m11, m10 := m.m12, m11 := m.m5
    m12 := m.m9,  m13 := m.m14, m14 := m.m15, m15 := m.m8 }

private def compressRounds : Fuel → Blake3State → Block16 → Blake3State
  | Fuel.stop, s, m => round s m
  | Fuel.more _ next, s, m => compressRounds next (round s m) (permuteBlock m)

/-- Full 16-word BLAKE3 compression function (7 rounds with message permutation and final
XOR feed-forward, matching `b3_compress` in `blake3_mini.c`). -/
def compress (cv : CV) (m : Block16) (blockLen : UInt32) (counter : UInt64)
    (flags : UInt32) : Blake3State :=
  let init : Blake3State :=
    { s0  := cv.w0, s1  := cv.w1, s2  := cv.w2, s3  := cv.w3
      s4  := cv.w4, s5  := cv.w5, s6  := cv.w6, s7  := cv.w7
      s8  := blake3IV.w0
      s9  := blake3IV.w1
      s10 := blake3IV.w2
      s11 := blake3IV.w3
      s12 := counter.toUInt32
      s13 := (counter >>> 32).toUInt32
      s14 := blockLen
      s15 := flags }
  let s := compressRounds fuel6 init m
  { s0  := s.s0  ^^^ s.s8,  s1  := s.s1  ^^^ s.s9
    s2  := s.s2  ^^^ s.s10, s3  := s.s3  ^^^ s.s11
    s4  := s.s4  ^^^ s.s12, s5  := s.s5  ^^^ s.s13
    s6  := s.s6  ^^^ s.s14, s7  := s.s7  ^^^ s.s15
    s8  := s.s8  ^^^ cv.w0, s9  := s.s9  ^^^ cv.w1
    s10 := s.s10 ^^^ cv.w2, s11 := s.s11 ^^^ cv.w3
    s12 := s.s12 ^^^ cv.w4, s13 := s.s13 ^^^ cv.w5
    s14 := s.s14 ^^^ cv.w6, s15 := s.s15 ^^^ cv.w7 }

/-- Truncated 8-word (256-bit) BLAKE3 chaining value produced by `compress`. -/
def compressCV (cv : CV) (m : Block16) (blockLen : UInt32) (counter : UInt64)
    (flags : UInt32) : CV :=
  let out := compress cv m blockLen counter flags
  { w0 := out.s0, w1 := out.s1, w2 := out.s2, w3 := out.s3
    w4 := out.s4, w5 := out.s5, w6 := out.s6, w7 := out.s7 }

/-! ## 3. Zero-`NatLib` Little-Endian Block / CV Codecs -/

/-- Consume up to 4 bytes from `bs` into a little-endian `UInt32`, returning
`(word, bytesConsumedU64, remainingBytes)`. Non-tail self-recursion on `Fuel` keeps `IxCC`'s
`SmallInline` from inlining 16 copies of the 5-arm list match into `takeBlock64`, and
accumulating the byte count in `UInt64` avoids narrow-word `NatDemand` join guards. -/
private def takeU32LeGo (f : Fuel) (bs : List UInt8) : UInt32 × UInt64 × List UInt8 :=
  match f with
  | Fuel.stop =>
    match bs with
    | [] => (0, 0, [])
    | [b0] => (b0.toUInt32, 1, [])
    | [b0, b1] => (b0.toUInt32 ||| (b1.toUInt32 <<< 8), 2, [])
    | [b0, b1, b2] =>
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16), 3, [])
    | b0 :: b1 :: b2 :: b3 :: rest =>
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24),
       4, rest)
  | Fuel.more _ next =>
    let (w, c, r) := takeU32LeGo next bs
    (w, c, r)

private def takeU32Le (bs : List UInt8) : UInt32 × UInt64 × List UInt8 :=
  takeU32LeGo Fuel.stop bs

/-- Consume up to 64 bytes from `bs` into a zero-padded `Block16`, returning
`(block, blockLen, remainingBytes)`. `remainingBytes` is `[]` iff `bs` had `≤ 64` bytes. -/
private def takeBlock64Go (f : Fuel) (bs : List UInt8) : Block16 × UInt32 × List UInt8 :=
  match f with
  | Fuel.stop =>
    let (m0,  c0,  r0)  := takeU32Le bs
    let (m1,  c1,  r1)  := takeU32Le r0
    let (m2,  c2,  r2)  := takeU32Le r1
    let (m3,  c3,  r3)  := takeU32Le r2
    let (m4,  c4,  r4)  := takeU32Le r3
    let (m5,  c5,  r5)  := takeU32Le r4
    let (m6,  c6,  r6)  := takeU32Le r5
    let (m7,  c7,  r7)  := takeU32Le r6
    let (m8,  c8,  r8)  := takeU32Le r7
    let (m9,  c9,  r9)  := takeU32Le r8
    let (m10, c10, r10) := takeU32Le r9
    let (m11, c11, r11) := takeU32Le r10
    let (m12, c12, r12) := takeU32Le r11
    let (m13, c13, r13) := takeU32Le r12
    let (m14, c14, r14) := takeU32Le r13
    let (m15, c15, r15) := takeU32Le r14
    let len64 : UInt64 :=
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 +
      c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15
    ({ m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15 },
     len64.toUInt32, r15)
  | Fuel.more _ next =>
    let (b, l, r) := takeBlock64Go next bs
    (b, l, r)

private def takeBlock64 (bs : List UInt8) : Block16 × UInt32 × List UInt8 :=
  takeBlock64Go Fuel.stop bs

/-- Prepend the 4 little-endian bytes of a `UInt32` onto `rest` (zero `NatLib`, zero `++`). -/
private def u32LeCons (v : UInt32) (rest : List UInt8) : List UInt8 :=
  v.toUInt8 :: (v >>> 8).toUInt8 :: (v >>> 16).toUInt8 :: (v >>> 24).toUInt8 :: rest

/-- Serialize an 8-word BLAKE3 chaining value into exactly 32 little-endian bytes. -/
def cvToBytes (cv : CV) : List UInt8 :=
  u32LeCons cv.w0
    (u32LeCons cv.w1
      (u32LeCons cv.w2
        (u32LeCons cv.w3
          (u32LeCons cv.w4
            (u32LeCons cv.w5
              (u32LeCons cv.w6
                (u32LeCons cv.w7 [])))))))

/-- Deserialize up to 32 bytes (zero-padded if shorter) into an 8-word little-endian `CV`
(used to load a 32-byte key for `blake3KeyedHash`). -/
def cvOfBytes (bs : List UInt8) : CV :=
  let (w0, _, r0) := takeU32Le bs
  let (w1, _, r1) := takeU32Le r0
  let (w2, _, r2) := takeU32Le r1
  let (w3, _, r3) := takeU32Le r2
  let (w4, _, r4) := takeU32Le r3
  let (w5, _, r5) := takeU32Le r4
  let (w6, _, r6) := takeU32Le r5
  let (w7, _, _)  := takeU32Le r6
  { w0, w1, w2, w3, w4, w5, w6, w7 }

/-- Pack an 8-word BLAKE3 chaining value directly into `IxOS.Digest { w0, w1, w2, w3 }`
in little-endian 64-bit word order, matching `memcpy(w, digest, 32)` on x86-64. -/
def cvToDigest (cv : CV) : IxOS.Digest :=
  { w0 := cv.w0.toUInt64 ||| (cv.w1.toUInt64 <<< 32)
    w1 := cv.w2.toUInt64 ||| (cv.w3.toUInt64 <<< 32)
    w2 := cv.w4.toUInt64 ||| (cv.w5.toUInt64 <<< 32)
    w3 := cv.w6.toUInt64 ||| (cv.w7.toUInt64 <<< 32) }

/-- Pack 32 little-endian digest bytes into `IxOS.Digest` (matching `memcpy(w, digest, 32)`). -/
def digestOfBytes32 (bs : List UInt8) : IxOS.Digest :=
  cvToDigest (cvOfBytes bs)

/-! ## 4. Multi-Block Chunks & Binary Merkle Tree Chaining -/

/-- Compress a deferred `Blake3Output` into an internal 8-word chaining value (`b3_out_cv`). -/
def outputCV (out : Blake3Output) : CV :=
  compressCV out.cv out.block out.blockLen out.counter out.flags

/-- Compress the root `Blake3Output` with `flagRoot` OR'd into its flags. -/
def outputRootCV (out : Blake3Output) : CV :=
  compressCV out.cv out.block out.blockLen out.counter (out.flags ||| flagRoot)

/-- Construct the deferred parent `Blake3Output` combining two child chaining values under
key `key` and domain flags `domainFlags` (`b3_parent_out` generalized to keyed/KDF modes). -/
def parentOutput (key : CV) (domainFlags : UInt32) (left right : CV) : Blake3Output :=
  { cv := key
    block :=
      { m0 := left.w0,  m1 := left.w1,  m2 := left.w2,  m3 := left.w3
        m4 := left.w4,  m5 := left.w5,  m6 := left.w6,  m7 := left.w7
        m8 := right.w0, m9 := right.w1, m10 := right.w2, m11 := right.w3
        m12 := right.w4, m13 := right.w5, m14 := right.w6, m15 := right.w7 }
    blockLen := 64
    counter := 0
    flags := domainFlags ||| flagParent }

/-- Compute the internal 8-word chaining value of a parent Merkle node combining `left` and
`right` under key `key` and domain flags `domainFlags`. -/
def parentCV (key : CV) (domainFlags : UInt32) (left right : CV) : CV :=
  outputCV (parentOutput key domainFlags left right)

/-- Process up to 16 blocks (1,024 bytes) of one chunk from `bs`, returning the chunk's
deferred `Blake3Output` and the remaining input bytes (empty iff this was the final chunk).
Carries `startFlag : UInt32` (`flagChunkStart` on block 0, `0` thereafter) directly as a
parameter to avoid narrow-word join points in `IxCC`. -/
private def takeChunkLoop (domainFlags : UInt32) (chunkIdx : UInt64)
    (remAfter : Fuel) (cv : CV) (startFlag : UInt32) (bs : List UInt8) :
    Blake3Output × List UInt8 :=
  let (blk, blkLen, rest) := takeBlock64 bs
  match rest with
  | [] =>
    ({ cv := cv, block := blk, blockLen := blkLen, counter := chunkIdx,
       flags := domainFlags ||| startFlag ||| flagChunkEnd }, [])
  | b :: bs' =>
    match remAfter with
    | Fuel.stop =>
      ({ cv := cv, block := blk, blockLen := blkLen, counter := chunkIdx,
         flags := domainFlags ||| startFlag ||| flagChunkEnd }, b :: bs')
    | Fuel.more _ next =>
      let cv' := compressCV cv blk blkLen chunkIdx (domainFlags ||| startFlag)
      takeChunkLoop domainFlags chunkIdx next cv' 0 (b :: bs')

/-- Consume one chunk (up to 1,024 bytes) starting from `st : ChunkState`, returning its
deferred `Blake3Output` and the unconsumed tail of `bs`. -/
def chunkOutput (st : ChunkState) (bs : List UInt8) : Blake3Output × List UInt8 :=
  if u8Eq st.blocksCompressed 0 then
    takeChunkLoop st.flags st.chunkCounter fuel15 st.cv flagChunkStart bs
  else
    takeChunkLoop st.flags st.chunkCounter fuel15 st.cv 0 bs

/-- Push a completed chunk CV onto the BLAKE3 binary Merkle subtree stack, collapsing every
completed power-of-two subtree while `total` (`chunkIdx + 1`) is even. Structurally recursive
on `stack` (zero `NatLib`). -/
private def mergeStack (key : CV) (domainFlags : UInt32) (total : UInt64)
    (newCv : CV) : List CV → List CV
  | [] => [newCv]
  | left :: rest =>
    if u64Eq (total &&& 1) 0 then
      let merged := parentCV key domainFlags left newCv
      mergeStack key domainFlags (total >>> 1) merged rest
    else
      newCv :: left :: rest

/-- Collapse all remaining left-subtree CVs on the Merkle stack into the final root
`Blake3Output`. Structurally recursive on `stack` (zero `NatLib`). -/
private def finalizeStack (key : CV) (domainFlags : UInt32)
    (out : Blake3Output) : List CV → Blake3Output
  | [] => out
  | left :: rest =>
    let rightCv := outputCV out
    finalizeStack key domainFlags (parentOutput key domainFlags left rightCv) rest

/-- Structurally recursive multi-chunk Merkle tree builder over `bs` using `fuel` (initialized
to `bs`). Because each recursive chunk consumes 1,024 bytes from `bs` while dropping only 1
element from `fuel`, `fuel` never exhausts before `bs` for any finite input list. -/
private def hashChunksGo (key : CV) (domainFlags : UInt32) (chunkIdx : UInt64)
    (stack : List CV) (bs : List UInt8) : List UInt8 → Blake3Output
  | [] =>
    let res := chunkOutput (chunkState key chunkIdx domainFlags) bs
    finalizeStack key domainFlags res.1 stack
  | _ :: fuelRest =>
    let res := chunkOutput (chunkState key chunkIdx domainFlags) bs
    match res.2 with
    | [] => finalizeStack key domainFlags res.1 stack
    | b :: rest =>
      let cv := outputCV res.1
      let nextIdx := chunkIdx + 1
      let stack' := mergeStack key domainFlags nextIdx cv stack
      hashChunksGo key domainFlags nextIdx stack' (b :: rest) fuelRest

/-- Compute the final 8-word BLAKE3-256 root chaining value under explicit `key` and
`domainFlags` for an arbitrary-length byte list `msg`. -/
def blake3HashCVWith (key : CV) (domainFlags : UInt32) (msg : List UInt8) : CV :=
  outputRootCV (hashChunksGo key domainFlags 0 [] msg msg)

/-! ## 5. Public BLAKE3-256 Hashing, Keyed MAC, KDF, `Digest` & Equality APIs -/

/-- Standard BLAKE3-256 hash of a `List UInt8`, returning exactly 32 digest bytes
(matches `ixos_blake3_256` in `IxOS/tender/blake3_mini.c` bit-for-bit). -/
def blake3HashList (msg : List UInt8) : List UInt8 :=
  cvToBytes (blake3HashCVWith blake3IV 0 msg)

/-- Standard BLAKE3-256 hash of a `ByteArray`, returning a 32-byte `ByteArray`. -/
def blake3Hash (bs : ByteArray) : ByteArray :=
  ByteArray.mk (blake3HashList bs.data.toList).toArray

/-- Alias of `blake3Hash` for explicit `ByteArray` callers in pure-Ix SIPs. -/
def blake3HashBytes (bs : ByteArray) : ByteArray :=
  blake3Hash bs

/-- BLAKE3-256 keyed hash (`KEYED_HASH` flag `16`) using a 32-byte little-endian `key`
(zero-padded if shorter than 32 bytes), returning a 32-byte authentication tag. -/
def blake3KeyedHash (key : List UInt8) (msg : List UInt8) : List UInt8 :=
  cvToBytes (blake3HashCVWith (cvOfBytes key) flagKeyedHash msg)

/-- `ByteArray` wrapper for `blake3KeyedHash`. -/
def blake3KeyedHashBytes (key msg : ByteArray) : ByteArray :=
  ByteArray.mk (blake3KeyedHash key.data.toList msg.data.toList).toArray

/-- Two-pass BLAKE3 key derivation function (`DERIVE_KEY_CONTEXT = 32` on `context`, then
`DERIVE_KEY_MATERIAL = 64` on `keyMaterial` keyed by the context chaining value), returning
32 derived key bytes. -/
def blake3DeriveKey (context : List UInt8) (keyMaterial : List UInt8) : List UInt8 :=
  let ctxCV := blake3HashCVWith blake3IV flagDeriveKeyContext context
  cvToBytes (blake3HashCVWith ctxCV flagDeriveKeyMaterial keyMaterial)

/-- `ByteArray` wrapper for `blake3DeriveKey`. -/
def blake3DeriveKeyBytes (context keyMaterial : ByteArray) : ByteArray :=
  ByteArray.mk (blake3DeriveKey context.data.toList keyMaterial.data.toList).toArray

/-- Standard BLAKE3-256 hash of `bs : List UInt8` packed into `IxOS.Digest` in little-endian
64-bit word order (`memcpy(w, digest, 32)`). -/
def blake3DigestOfList (bs : List UInt8) : IxOS.Digest :=
  cvToDigest (blake3HashCVWith blake3IV 0 bs)

/-- Standard BLAKE3-256 hash of `bs : ByteArray` packed into `IxOS.Digest` in little-endian
64-bit word order (`memcpy(w, digest, 32)`). -/
def blake3DigestOfBytes (bs : ByteArray) : IxOS.Digest :=
  blake3DigestOfList bs.data.toList

private def blake3BytesEqGo (acc : UInt8) : List UInt8 → List UInt8 → Bool
  | [], [] => u8Eq acc 0
  | x :: xs, y :: ys => blake3BytesEqGo (acc ||| (x ^^^ y)) xs ys
  | _, _ => false

/-- Constant-time-style XOR-accumulating byte-list equality (zero `NatLib`).
Accumulates `acc ||| (x ^^^ y)` across the full length of equal-length lists without
short-circuiting on byte differences. -/
def blake3BytesEq (a b : List UInt8) : Bool :=
  blake3BytesEqGo 0 a b

/-! ## 6. Machine-Checked Output-Length, Equality & `Digest`-Packing Theorems -/

/-- Every serialized `CV` has exact length 32 bytes. -/
theorem cvToBytes_length (cv : CV) : (cvToBytes cv).length = 32 := rfl

/-- `blake3HashList` always produces an exact 32-byte digest. -/
theorem blake3HashList_length (msg : List UInt8) : (blake3HashList msg).length = 32 := rfl

/-- `blake3Hash` always produces a 32-byte `ByteArray`. -/
theorem blake3Hash_size (bs : ByteArray) : (blake3Hash bs).size = 32 := by
  simp [blake3Hash, ByteArray.size, blake3HashList_length]

/-- `blake3HashBytes` always produces a 32-byte `ByteArray`. -/
theorem blake3HashBytes_size (bs : ByteArray) : (blake3HashBytes bs).size = 32 :=
  blake3Hash_size bs

/-- `blake3KeyedHash` always produces an exact 32-byte authentication tag. -/
theorem blake3KeyedHash_length (key msg : List UInt8) :
    (blake3KeyedHash key msg).length = 32 := rfl

/-- `blake3KeyedHashBytes` always produces a 32-byte `ByteArray`. -/
theorem blake3KeyedHashBytes_size (key msg : ByteArray) :
    (blake3KeyedHashBytes key msg).size = 32 := by
  simp [blake3KeyedHashBytes, ByteArray.size, blake3KeyedHash_length]

/-- `blake3DeriveKey` always produces an exact 32-byte derived key. -/
theorem blake3DeriveKey_length (ctx mat : List UInt8) :
    (blake3DeriveKey ctx mat).length = 32 := rfl

/-- `blake3DeriveKeyBytes` always produces a 32-byte `ByteArray`. -/
theorem blake3DeriveKeyBytes_size (ctx mat : ByteArray) :
    (blake3DeriveKeyBytes ctx mat).size = 32 := by
  simp [blake3DeriveKeyBytes, ByteArray.size, blake3DeriveKey_length]

private theorem u8_xor_eq_zero_iff (a b : UInt8) : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    have hb : a.toBitVec ^^^ b.toBitVec = 0#8 := by
      simpa [UInt8.toBitVec_xor] using congrArg UInt8.toBitVec h
    apply UInt8.toBitVec_inj.mp
    calc a.toBitVec
        = (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec := by
            rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      _ = 0#8 ^^^ b.toBitVec := by rw [hb]
      _ = b.toBitVec := BitVec.zero_xor
  · intro h
    subst h
    apply UInt8.toBitVec_inj.mp
    simp

private theorem u8Eq_true_iff (a b : UInt8) : u8Eq a b = true ↔ a = b := by
  unfold u8Eq
  cases h : (a ^^^ b).toNat with
  | zero =>
    have hz : a ^^^ b = 0 := UInt8.toNat_inj.mp h
    simp [(u8_xor_eq_zero_iff a b).mp hz]
  | succ n =>
    simp only [Bool.false_eq_true, false_iff]
    intro heq
    subst heq
    have hz : (a ^^^ a).toNat = 0 := by
      have : a ^^^ a = 0 := (u8_xor_eq_zero_iff a a).mpr rfl
      rw [this]; rfl
    omega

private theorem u8_or_eq_zero_iff (a b : UInt8) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hnat : a.toNat ||| b.toNat = 0 := by
      simpa [UInt8.toNat_or] using congrArg UInt8.toNat h
    have htb : ∀ i, a.toNat.testBit i = false ∧ b.toNat.testBit i = false := by
      intro i
      have hi := congrArg (fun n => n.testBit i) hnat
      rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
      exact hi
    constructor
    · apply UInt8.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      rw [(htb i).1]; simp
    · apply UInt8.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      rw [(htb i).2]; simp
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem blake3BytesEqGo_iff (acc : UInt8) (a b : List UInt8) :
    blake3BytesEqGo acc a b = true ↔ acc = 0 ∧ a = b := by
  induction a generalizing acc b with
  | nil =>
    cases b with
    | nil =>
      simp only [blake3BytesEqGo, u8Eq_true_iff, and_true]
    | cons _ _ =>
      simp [blake3BytesEqGo]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp [blake3BytesEqGo]
    | cons y ys =>
      simp only [blake3BytesEqGo, ih, u8_or_eq_zero_iff, u8_xor_eq_zero_iff,
        List.cons.injEq, and_assoc]

/-- `blake3BytesEq` is a sound and complete decision procedure for byte-list equality. -/
theorem blake3BytesEq_iff (a b : List UInt8) : blake3BytesEq a b = true ↔ a = b := by
  simp [blake3BytesEq, blake3BytesEqGo_iff]

private theorem u32_toUInt8_toUInt32_testBit (v : UInt32) (shift i : Nat) :
    ((v >>> UInt32.ofNat shift).toUInt8.toUInt32).toNat.testBit i =
      (decide (i < 8) && v.toNat.testBit (shift % 32 + i)) := by
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
    show (UInt32.ofNat shift).toNat % 32 = shift % 32 by
      rw [UInt32.toNat_ofNat']; omega,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private theorem takeU32Le_u32LeCons (v : UInt32) (rest : List UInt8) :
    takeU32Le (u32LeCons v rest) = (v, 4, rest) := by
  simp only [u32LeCons, takeU32Le, takeU32LeGo, Prod.mk.injEq, and_true]
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt32 : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  have h8  : (8  : UInt32).toNat % 32 = 8  := by decide
  have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
  have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h8, h16, h24]
  by_cases hi32 : i < 32
  · simp only [hi32, decide_true, Bool.true_and]
    have hb0 : v.toUInt8.toUInt32.toNat.testBit i = (decide (i < 8) && v.toNat.testBit i) := by
      rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow]
    have hb1 := u32_toUInt8_toUInt32_testBit v 8 (i - 8)
    have hb2 := u32_toUInt8_toUInt32_testBit v 16 (i - 16)
    have hb3 := u32_toUInt8_toUInt32_testBit v 24 (i - 24)
    change (((v.toUInt8.toUInt32.toNat.testBit i ||
      (decide (8 ≤ i) && ((v >>> UInt32.ofNat 8).toUInt8.toUInt32).toNat.testBit (i - 8))) ||
      (decide (16 ≤ i) && ((v >>> UInt32.ofNat 16).toUInt8.toUInt32).toNat.testBit (i - 16))) ||
      (decide (24 ≤ i) && ((v >>> UInt32.ofNat 24).toUInt8.toUInt32).toNat.testBit (i - 24))) =
      v.toNat.testBit i
    rw [hb0, hb1, hb2, hb3]
    by_cases h0 : i < 8
    · simp [h0, decide_eq_false (by omega : ¬ 8 ≤ i),
        decide_eq_false (by omega : ¬ 16 ≤ i), decide_eq_false (by omega : ¬ 24 ≤ i)]
    · by_cases h1 : i < 16
      · simp [h0, decide_eq_true (by omega : 8 ≤ i), decide_eq_true (by omega : i - 8 < 8),
          decide_eq_false (by omega : ¬ 16 ≤ i), decide_eq_false (by omega : ¬ 24 ≤ i),
          show 8 % 32 + (i - 8) = i by omega]
      · by_cases h2 : i < 24
        · simp [h0, decide_eq_true (by omega : 8 ≤ i), decide_eq_false (by omega : ¬ i - 8 < 8),
            decide_eq_true (by omega : 16 ≤ i), decide_eq_true (by omega : i - 16 < 8),
            decide_eq_false (by omega : ¬ 24 ≤ i), show 16 % 32 + (i - 16) = i by omega]
        · simp [h0, decide_eq_true (by omega : 8 ≤ i), decide_eq_false (by omega : ¬ i - 8 < 8),
            decide_eq_true (by omega : 16 ≤ i), decide_eq_false (by omega : ¬ i - 16 < 8),
            decide_eq_true (by omega : 24 ≤ i), decide_eq_true (by omega : i - 24 < 8),
            show 24 % 32 + (i - 24) = i by omega]
  · have hv0 : v.toNat.testBit i = false := by
      have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt32 hpow)]
      rfl
    have hb0 : v.toUInt8.toUInt32.toNat.testBit i = false := by
      rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow]
      simp [decide_eq_false (by omega : ¬ i < 8)]
    rw [decide_eq_false hi32, Bool.false_and, Bool.false_and, Bool.false_and,
      Bool.or_false, Bool.or_false, Bool.or_false, hb0, hv0]

/-- Roundtrip: deserializing a serialized `CV` recovers the exact same 8 `UInt32` words. -/
theorem cvOfBytes_cvToBytes (cv : CV) : cvOfBytes (cvToBytes cv) = cv := by
  cases cv
  simp only [cvToBytes, cvOfBytes, takeU32Le_u32LeCons]

/-- Universal ABI agreement: `blake3DigestOfList bs` packs the exact 32 bytes of
`blake3HashList bs` in little-endian 64-bit word order (`memcpy(w, digest, 32)`). -/
theorem blake3DigestOfList_eq_digestOfBytes32 (bs : List UInt8) :
    blake3DigestOfList bs = digestOfBytes32 (blake3HashList bs) := by
  simp only [blake3DigestOfList, blake3HashList, digestOfBytes32, cvOfBytes_cvToBytes]

/-! ## 7. Official BLAKE3 Known-Answer & Security Property Theorems -/

/-- Helper producing `[0, 1, ..., n-1]` modulo 256 (used solely in test-vector statements). -/
private def seqBytes (n : Nat) : List UInt8 :=
  (List.range n).map Nat.toUInt8

/-- Helper producing official BLAKE3 test-vector pattern `i % 251` (used solely in specs). -/
private def officialBytes (n : Nat) : List UInt8 :=
  (List.range n).map fun i => (i % 251).toUInt8

/-- Official BLAKE3-256 vector for the empty input `[]`:
`af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262`. -/
theorem blake3HashList_empty_vector :
    blake3HashList [] =
      [ 0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6
      , 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49
      , 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7
      , 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62 ] := by
  decide +kernel

/-- Official BLAKE3-256 vector for `"abc"` (`[0x61, 0x62, 0x63]`):
`6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85`. -/
theorem blake3HashList_abc_vector :
    blake3HashList [0x61, 0x62, 0x63] =
      [ 0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33
      , 0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5
      , 0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03
      , 0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85 ] := by
  decide +kernel

/-- Official BLAKE3-256 2-block single-chunk vector for 65-byte input `[0, 1, ..., 64]`
(cross-checked bit-for-bit against `IxOS/tender/blake3_mini.c`):
`de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee`. -/
theorem blake3HashList_65bytes_vector :
    blake3HashList (seqBytes 65) =
      [ 0xde, 0x1e, 0x5f, 0xa0, 0xbe, 0x70, 0xdf, 0x6d
      , 0x2b, 0xe8, 0xff, 0xfd, 0x0e, 0x99, 0xce, 0xaa
      , 0x8e, 0xb6, 0xe8, 0xc9, 0x3a, 0x63, 0xf2, 0xd8
      , 0xd1, 0xc3, 0x0e, 0xcb, 0x6b, 0x26, 0x3d, 0xee ] := by
  decide +kernel

/-- Multi-chunk binary Merkle tree vector for 1,025-byte input `[0..255, 0..255, 0..255, 0..255, 0]`
(16 blocks in chunk 0 + 1 block in chunk 1 + root parent compression; cross-checked
bit-for-bit against `IxOS/tender/blake3_mini.c`):
`3e85e5a7ffcd07c23794c079d43ebb27372d06bb1f75e4b47732fcaaf1a8cf3d`. -/
theorem blake3HashList_1025bytes_vector :
    blake3HashList (seqBytes 1025) =
      [ 0x3e, 0x85, 0xe5, 0xa7, 0xff, 0xcd, 0x07, 0xc2
      , 0x37, 0x94, 0xc0, 0x79, 0xd4, 0x3e, 0xbb, 0x27
      , 0x37, 0x2d, 0x06, 0xbb, 0x1f, 0x75, 0xe4, 0xb4
      , 0x77, 0x32, 0xfc, 0xaa, 0xf1, 0xa8, 0xcf, 0x3d ] := by
  decide +kernel

/-- Official BLAKE3 `test_vectors.json` 1,025-byte vector (`i % 251`, cross-checked against
both `blake3_mini.c` and `BLAKE3-team/BLAKE3`):
`d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444`. -/
theorem blake3HashList_1025bytes_official_vector :
    blake3HashList (officialBytes 1025) =
      [ 0xd0, 0x02, 0x78, 0xae, 0x47, 0xeb, 0x27, 0xb3
      , 0x4f, 0xae, 0xcf, 0x67, 0xb4, 0xfe, 0x26, 0x3f
      , 0x82, 0xd5, 0x41, 0x29, 0x16, 0xc1, 0xff, 0xd9
      , 0x7c, 0x8c, 0xb7, 0xfb, 0x81, 0x4b, 0x84, 0x44 ] := by
  decide +kernel

/-- 3-chunk binary Merkle tree vector for 2,049-byte input `[0..255, ...]` exercising
`mergeStack` subtree collapse (chunks 0+1 merged into internal parent node, then merged
with chunk 2 at the root; cross-checked bit-for-bit against `IxOS/tender/blake3_mini.c`):
`269adcbf3297820ea274b35cc122660bc0c4c69e3c4f20725dd43e6870f28864`. -/
theorem blake3HashList_2049bytes_vector :
    blake3HashList (seqBytes 2049) =
      [ 0x26, 0x9a, 0xdc, 0xbf, 0x32, 0x97, 0x82, 0x0e
      , 0xa2, 0x74, 0xb3, 0x5c, 0xc1, 0x22, 0x66, 0x0b
      , 0xc0, 0xc4, 0xc6, 0x9e, 0x3c, 0x4f, 0x20, 0x72
      , 0x5d, 0xd4, 0x3e, 0x68, 0x70, 0xf2, 0x88, 0x64 ] := by
  decide +kernel

/-- Non-trivial 32-byte sample key for keyed BLAKE3 vector verification. -/
private def sampleKey : List UInt8 :=
  [   3, 123,  16, 175,   8, 196, 101, 134
  , 144, 184, 221,  34,  25, 106, 122, 200
  , 213,  14, 159, 189,  82, 166,  91, 107
  ,  33,  78,  26, 226,  89,  65, 188,  92 ]

/-- `sampleKey` with bit 0 of byte 0 flipped (`3 ^^^ 1 = 2`). -/
private def sampleKeyFlippedBit0 : List UInt8 :=
  [   2, 123,  16, 175,   8, 196, 101, 134
  , 144, 184, 221,  34,  25, 106, 122, 200
  , 213,  14, 159, 189,  82, 166,  91, 107
  ,  33,  78,  26, 226,  89,  65, 188,  92 ]

/-- Keyed BLAKE3-256 (`KEYED_HASH = 16`) vector:
1. Matches the exact BLAKE3 reference keyed-hash output for `(sampleKey, [0])`:
   `91bbdceace8bcd8adc672341c760d21291c983fe4fd0e59d021d0c201176b5e8`;
2. Differs from unkeyed `blake3HashList [0]`;
3. Changes when 1 bit of the key flips (`sampleKeyFlippedBit0`);
4. Changes when 1 bit of the message flips (`[1]`). -/
theorem blake3KeyedHash_vector :
    blake3KeyedHash sampleKey [0] =
      [ 0x91, 0xbb, 0xdc, 0xea, 0xce, 0x8b, 0xcd, 0x8a
      , 0xdc, 0x67, 0x23, 0x41, 0xc7, 0x60, 0xd2, 0x12
      , 0x91, 0xc9, 0x83, 0xfe, 0x4f, 0xd0, 0xe5, 0x9d
      , 0x02, 0x1d, 0x0c, 0x20, 0x11, 0x76, 0xb5, 0xe8 ] ∧
    blake3KeyedHash sampleKey [0] ≠ blake3HashList [0] ∧
    blake3KeyedHash sampleKeyFlippedBit0 [0] ≠ blake3KeyedHash sampleKey [0] ∧
    blake3KeyedHash sampleKey [1] ≠ blake3KeyedHash sampleKey [0] := by
  decide +kernel

/-- Official two-pass BLAKE3 `derive_key` reference vector for context `[0..15]` and
key material `[0]`:
`2239162ba4d341835a37375c445a3f8803eb34758ff69ee0b2aaead3941561b7`. -/
theorem blake3DeriveKey_vector :
    blake3DeriveKey (seqBytes 16) [0] =
      [ 0x22, 0x39, 0x16, 0x2b, 0xa4, 0xd3, 0x41, 0x83
      , 0x5a, 0x37, 0x37, 0x5c, 0x44, 0x5a, 0x3f, 0x88
      , 0x03, 0xeb, 0x34, 0x75, 0x8f, 0xf6, 0x9e, 0xe0
      , 0xb2, 0xaa, 0xea, 0xd3, 0x94, 0x15, 0x61, 0xb7 ] := by
  decide +kernel

/-- Domain separation for two-pass `blake3DeriveKey`: two distinct contexts derive distinct
32-byte keys for identical key material, and both differ from plain `blake3HashList`. -/
theorem blake3DeriveKey_domain_separation :
    let ctxTx : List UInt8 := "ixos 2026 net-session-tx".toByteArray.data.toList
    let ctxRx : List UInt8 := "ixos 2026 net-session-rx".toByteArray.data.toList
    let ikm   : List UInt8 := sampleKey
    blake3DeriveKey ctxTx ikm ≠ blake3DeriveKey ctxRx ikm ∧
    blake3DeriveKey ctxTx ikm ≠ blake3HashList ikm ∧
    blake3DeriveKey ctxRx ikm ≠ blake3HashList ikm ∧
    (blake3DeriveKey ctxTx ikm).length = 32 ∧
    (blake3DeriveKey ctxRx ikm).length = 32 := by
  decide +kernel

/-- `blake3DigestOfList []` matches the exact little-endian 64-bit `Digest` layout
(`memcpy(w, digest, 32)`) of `af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262`. -/
theorem blake3DigestOfList_empty_vector :
    blake3DigestOfList [] =
      { w0 := 0xa6a1f9f5b94913af
        w1 := 0x49c9dc36ea4d40a0
        w2 := 0xb712c1adc925cb9b
        w3 := 0x62321fe4ca939acc } := by
  decide +kernel

/-- `blake3DigestOfBytes ByteArray.empty` agrees identically with `blake3DigestOfList []`. -/
theorem blake3DigestOfBytes_empty_vector :
    blake3DigestOfBytes ByteArray.empty =
      { w0 := 0xa6a1f9f5b94913af
        w1 := 0x49c9dc36ea4d40a0
        w2 := 0xb712c1adc925cb9b
        w3 := 0x62321fe4ca939acc } := by
  decide +kernel

/-! ## 8. O(1)-Slab Incremental Streaming BLAKE3-256 (`Blake3Stream`, Zero `NatLib`) -/

private def b3RevAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => b3RevAcc (x :: acc) xs

private def b3ListRev {α : Type} (xs : List α) : List α :=
  b3RevAcc [] xs

/-- O(1)-slab incremental BLAKE3-256 streaming hasher (zero `NatLib`), buffering at most
1,024 bytes (`bufRev`) plus the `O(log N)` Merkle subtree stack (`stack`). -/
structure Blake3Stream where
  bufRev   : List UInt8
  bufLen   : UInt64
  chunkIdx : UInt64
  stack    : List CV
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Initial empty streaming BLAKE3-256 state. -/
def Blake3Stream.empty : Blake3Stream :=
  { bufRev := [], bufLen := 0, chunkIdx := 0, stack := [] }

private def blake3StreamUpdateGo (st : Blake3Stream) : List UInt8 → Blake3Stream
  | [] => st
  | b :: rest =>
    if u64Eq st.bufLen 1024 then
      let out := (chunkOutput (chunkState blake3IV st.chunkIdx 0) (b3ListRev st.bufRev)).1
      let cv := outputCV out
      let nextIdx := st.chunkIdx + 1
      let stack' := mergeStack blake3IV 0 nextIdx cv st.stack
      blake3StreamUpdateGo { bufRev := [b], bufLen := 1, chunkIdx := nextIdx, stack := stack' } rest
    else
      blake3StreamUpdateGo { st with bufRev := b :: st.bufRev, bufLen := st.bufLen + 1 } rest

private def blake3StreamUpdateBarrier (f : Fuel) (st : Blake3Stream) (bs : List UInt8) :
    Blake3Stream :=
  match f with
  | Fuel.stop => blake3StreamUpdateGo st bs
  | Fuel.more _ next => blake3StreamUpdateBarrier next (blake3StreamUpdateBarrier next st bs) bs

/-- Feed a byte list incrementally into a `Blake3Stream` (zero `NatLib`, out-of-line). -/
def blake3StreamUpdate (st : Blake3Stream) (bs : List UInt8) : Blake3Stream :=
  blake3StreamUpdateBarrier Fuel.stop st bs

/-- Feed a single `ByteArray` chunk into a `Blake3Stream` (zero `NatLib`). -/
def blake3StreamUpdateBytes (st : Blake3Stream) (ba : ByteArray) : Blake3Stream :=
  blake3StreamUpdate st ba.data.toList

/-- Feed a list of `ByteArray` chunks sequentially into a `Blake3Stream` without ever
flattening all chunks into one giant `List UInt8` (zero `NatLib`). -/
def blake3StreamUpdateChunks (st : Blake3Stream) : List ByteArray → Blake3Stream
  | [] => st
  | c :: rest => blake3StreamUpdateChunks (blake3StreamUpdateBytes st c) rest

private def blake3StreamFinalizeBarrier (f : Fuel) (st : Blake3Stream) : List UInt8 :=
  match f with
  | Fuel.stop =>
    let out := (chunkOutput (chunkState blake3IV st.chunkIdx 0) (b3ListRev st.bufRev)).1
    cvToBytes (outputRootCV (finalizeStack blake3IV 0 out st.stack))
  | Fuel.more _ next =>
    blake3StreamFinalizeBarrier next st

/-- Finalize a `Blake3Stream` into its exact 32-byte BLAKE3-256 digest (zero `NatLib`). -/
def blake3StreamFinalize (st : Blake3Stream) : List UInt8 :=
  blake3StreamFinalizeBarrier Fuel.stop st

/-- Hash a list of `ByteArray` chunks incrementally chunk-by-chunk (O(1) stream buffer,
zero `NatLib`), returning the exact 32-byte BLAKE3-256 digest. -/
def blake3HashChunks (chunks : List ByteArray) : List UInt8 :=
  blake3StreamFinalize (blake3StreamUpdateChunks Blake3Stream.empty chunks)

private theorem b3RevAcc_eq {α : Type} (acc xs : List α) :
    b3RevAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [b3RevAcc, ih, List.reverse_cons, List.append_assoc]

private theorem b3ListRev_eq {α : Type} (xs : List α) :
    b3ListRev xs = xs.reverse := by
  simp [b3ListRev, b3RevAcc_eq]

private theorem takeU32Le_append_of_le4 (a b : List UInt8) (h : 4 ≤ a.length) :
    let r := takeU32Le a
    takeU32Le (a ++ b) = (r.1, r.2.1, r.2.2 ++ b) := by
  match a, h with
  | b0 :: b1 :: b2 :: b3 :: rest, _ =>
    simp [takeU32Le, takeU32LeGo]

private theorem takeU32Le_len_le4 (a : List UInt8) (h : 4 ≤ a.length) :
    (takeU32Le a).2.2.length = a.length - 4 := by
  match a, h with
  | _ :: _ :: _ :: _ :: rest, _ =>
    simp [takeU32Le, takeU32LeGo]

private theorem takeU32Le_nil_of_le4 (a : List UInt8) (h : a.length ≤ 4) :
    (takeU32Le a).2.2 = [] := by
  match a, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl

private theorem takeU32Le_len_sub (a : List UInt8) :
    (takeU32Le a).2.2.length = a.length - 4 := by
  match a with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: rest => simp [takeU32Le, takeU32LeGo]

private theorem takeBlock64_len (a : List UInt8) :
    (takeBlock64 a).2.2.length = a.length - 64 := by
  unfold takeBlock64 takeBlock64Go
  dsimp only
  simp only [takeU32Le_len_sub]
  omega

private theorem takeBlock64_append_of_ge64 (a b : List UInt8) (h : 64 ≤ a.length) :
    let r := takeBlock64 a
    takeBlock64 (a ++ b) = (r.1, r.2.1, r.2.2 ++ b) := by
  have step : ∀ (xs : List UInt8), 4 ≤ xs.length →
      takeU32Le (xs ++ b) = ((takeU32Le xs).1, (takeU32Le xs).2.1, (takeU32Le xs).2.2 ++ b) :=
    fun xs hxs => takeU32Le_append_of_le4 xs b hxs
  unfold takeBlock64 takeBlock64Go
  dsimp only
  have h0  : 4 ≤ a.length := by omega
  rw [step a h0]
  have h1  : 4 ≤ (takeU32Le a).2.2.length := by rw [takeU32Le_len_sub]; omega
  rw [step _ h1]
  have h2  : 4 ≤ (takeU32Le (takeU32Le a).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h2]
  have h3  : 4 ≤ (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h3]
  have h4  : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h4]
  have h5  : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h5]
  have h6  : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h6]
  have h7  : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h7]
  have h8  : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h8]
  have h9  : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h9]
  have h10 : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h10]
  have h11 : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h11]
  have h12 : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h12]
  have h13 : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h13]
  have h14 : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h14]
  have h15 : 4 ≤ (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le (takeU32Le a).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2).2.2.length := by simp only [takeU32Le_len_sub]; omega
  rw [step _ h15]

private def fuelBlocks : Fuel → Nat
  | Fuel.stop => 1
  | Fuel.more _ next => fuelBlocks next + 1

private theorem takeChunkLoop_rest_nil_of_le (flags : UInt32) (idx : UInt64)
    (remAfter : Fuel) (cv : CV) (startFlag : UInt32) (bs : List UInt8)
    (hle : bs.length ≤ 64 * fuelBlocks remAfter) :
    (takeChunkLoop flags idx remAfter cv startFlag bs).2 = [] := by
  induction remAfter generalizing cv startFlag bs with
  | stop =>
    unfold takeChunkLoop
    have hlen : (takeBlock64 bs).2.2.length = 0 := by
      rw [takeBlock64_len]; simp [fuelBlocks] at hle; omega
    cases hrest : (takeBlock64 bs).2.2 with
    | nil => rfl
    | cons _ _ => rw [hrest] at hlen; simp at hlen
  | more _ next ih =>
    unfold takeChunkLoop
    cases hrest : (takeBlock64 bs).2.2 with
    | nil => rfl
    | cons b rest' =>
      have hlen : (b :: rest').length = bs.length - 64 := by
        rw [← hrest, takeBlock64_len]
      apply ih
      simp only [fuelBlocks] at hle
      omega

private theorem takeChunkLoop_append_full (flags : UInt32) (idx : UInt64)
    (remAfter : Fuel) (cv : CV) (startFlag : UInt32) (buf : List UInt8)
    (b : UInt8) (rest : List UInt8)
    (hbuf : buf.length = 64 * fuelBlocks remAfter) :
    takeChunkLoop flags idx remAfter cv startFlag (buf ++ (b :: rest)) =
      ((takeChunkLoop flags idx remAfter cv startFlag buf).1, b :: rest) := by
  induction remAfter generalizing cv startFlag buf with
  | stop =>
    simp only [fuelBlocks, Nat.mul_one] at hbuf
    have hblk := takeBlock64_append_of_ge64 buf (b :: rest) (by omega)
    have hrem0 : (takeBlock64 buf).2.2 = [] := by
      have hlen : (takeBlock64 buf).2.2.length = 0 := by rw [takeBlock64_len, hbuf]
      cases h : (takeBlock64 buf).2.2 with
      | nil => rfl
      | cons _ _ => rw [h] at hlen; simp at hlen
    unfold takeChunkLoop
    rw [hblk, hrem0]
    rfl
  | more _ next ih =>
    have hge64 : 64 ≤ buf.length := by simp only [fuelBlocks] at hbuf; omega
    have hblk := takeBlock64_append_of_ge64 buf (b :: rest) hge64
    have hremLen : (takeBlock64 buf).2.2.length = 64 * fuelBlocks next := by
      rw [takeBlock64_len, hbuf]; simp only [fuelBlocks]; omega
    have hremPos : 0 < (takeBlock64 buf).2.2.length := by
      rw [hremLen]
      cases next <;> simp [fuelBlocks] <;> omega
    cases hrem : (takeBlock64 buf).2.2 with
    | nil => rw [hrem] at hremPos; simp at hremPos
    | cons c rem' =>
      unfold takeChunkLoop
      rw [hblk, hrem]
      simp only [List.cons_append]
      exact ih _ 0 (c :: rem') (by rw [← hrem, hremLen])

private theorem chunkOutput_rest_nil_of_le (key : CV) (idx : UInt64) (flags : UInt32)
    (bs : List UInt8) (hle : bs.length ≤ 1024) :
    (chunkOutput (chunkState key idx flags) bs).2 = [] := by
  unfold chunkOutput chunkState
  simp only [u8Eq_true_iff, ↓reduceIte]
  exact takeChunkLoop_rest_nil_of_le flags idx fuel15 key flagChunkStart bs hle

private theorem chunkOutput_append_1024 (key : CV) (idx : UInt64) (flags : UInt32)
    (buf : List UInt8) (b : UInt8) (rest : List UInt8) (hbuf : buf.length = 1024) :
    chunkOutput (chunkState key idx flags) (buf ++ (b :: rest)) =
      ((chunkOutput (chunkState key idx flags) buf).1, b :: rest) := by
  unfold chunkOutput chunkState
  simp only [u8Eq_true_iff, ↓reduceIte]
  exact takeChunkLoop_append_full flags idx fuel15 key flagChunkStart buf b rest hbuf

private theorem u64Eq_true_iff_b3 (a b : UInt64) : u64Eq a b = true ↔ a = b := by
  unfold u64Eq
  constructor
  · intro h
    cases hx : (a ^^^ b).toNat with
    | zero =>
      have hz : a ^^^ b = 0 := UInt64.toNat_inj.mp hx
      have hbv : a.toBitVec ^^^ b.toBitVec = 0#64 := by
        simpa [UInt64.toBitVec_xor] using congrArg UInt64.toBitVec hz
      apply UInt64.toBitVec_inj.mp
      calc a.toBitVec
          = (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec := by
              rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        _ = 0#64 ^^^ b.toBitVec := by rw [hbv]
        _ = b.toBitVec := BitVec.zero_xor
    | succ _ => rw [hx] at h; cases h
  · rintro rfl
    have hz : (a ^^^ a).toNat = 0 := by
      have h0 : a ^^^ a = 0 := UInt64.toBitVec_inj.mp (by simp)
      rw [h0]; rfl
    rw [hz]

/-- Universal chunk-boundary invariance of `blake3StreamUpdate`: feeding `a` then `b` yields
the exact same streaming state as feeding `a ++ b` at once. -/
theorem blake3StreamUpdate_append (st : Blake3Stream) (a b : List UInt8) :
    blake3StreamUpdate (blake3StreamUpdate st a) b = blake3StreamUpdate st (a ++ b) := by
  simp only [blake3StreamUpdate, blake3StreamUpdateBarrier]
  induction a generalizing st with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, blake3StreamUpdateGo]
    split <;> exact ih _

private theorem blake3StreamUpdateChunks_eq (st : Blake3Stream) (chunks : List ByteArray) :
    blake3StreamUpdateChunks st chunks =
      blake3StreamUpdate st (chunks.flatMap fun c => c.data.toList) := by
  induction chunks generalizing st with
  | nil => rfl
  | cons c rest ih =>
    simp only [blake3StreamUpdateChunks, blake3StreamUpdateBytes, List.flatMap_cons]
    rw [ih, blake3StreamUpdate_append]

private theorem blake3Stream_finalize_eq_hashChunksGo (st : Blake3Stream)
    (tail fuel : List UInt8)
    (hLen : st.bufRev.length = st.bufLen.toNat)
    (hLe  : st.bufLen.toNat ≤ 1024)
    (hFuel : st.bufRev.length + tail.length ≤ fuel.length) :
    let st' := blake3StreamUpdateGo st tail
    finalizeStack blake3IV 0
      (chunkOutput (chunkState blake3IV st'.chunkIdx 0) (b3ListRev st'.bufRev)).1
      st'.stack =
    hashChunksGo blake3IV 0 st.chunkIdx st.stack (b3ListRev st.bufRev ++ tail) fuel := by
  induction tail generalizing st fuel with
  | nil =>
    simp only [blake3StreamUpdateGo, List.append_nil]
    have hBufLe : (b3ListRev st.bufRev).length ≤ 1024 := by
      rw [b3ListRev_eq, List.length_reverse, hLen]; exact hLe
    have hNil : (chunkOutput (chunkState blake3IV st.chunkIdx 0) (b3ListRev st.bufRev)).2 = [] :=
      chunkOutput_rest_nil_of_le blake3IV st.chunkIdx 0 (b3ListRev st.bufRev) hBufLe
    cases fuel with
    | nil => rfl
    | cons _ _ =>
      simp only [hashChunksGo, hNil]
  | cons b rest ih =>
    cases hEq1024 : u64Eq st.bufLen 1024 with
    | true =>
      have hBuf1024 : st.bufLen = 1024 := (u64Eq_true_iff_b3 st.bufLen 1024).mp hEq1024
      have hRevLen : (b3ListRev st.bufRev).length = 1024 := by
        rw [b3ListRev_eq, List.length_reverse, hLen, hBuf1024]; decide
      cases fuel with
      | nil =>
        have h1024 : st.bufLen.toNat = 1024 := by rw [hBuf1024]; decide
        simp only [List.length_nil] at hFuel
        omega
      | cons _ fuelRest =>
        have h1024 : st.bufLen.toNat = 1024 := by rw [hBuf1024]; decide
        simp only [blake3StreamUpdateGo, hEq1024, ↓reduceIte, hashChunksGo]
        rw [chunkOutput_append_1024 blake3IV st.chunkIdx 0 (b3ListRev st.bufRev) b rest hRevLen]
        dsimp only
        let out := (chunkOutput (chunkState blake3IV st.chunkIdx 0) (b3ListRev st.bufRev)).1
        let st1 : Blake3Stream :=
          { bufRev := [b], bufLen := 1, chunkIdx := st.chunkIdx + 1,
            stack := mergeStack blake3IV 0 (st.chunkIdx + 1) (outputCV out) st.stack }
        have hStep := ih st1 fuelRest rfl (by show (1 : UInt64).toNat ≤ 1024; decide)
          (by simp only [st1, List.length_cons, List.length_nil] at hFuel ⊢; omega)
        simpa [st1, out, b3ListRev_eq] using hStep
    | false =>
      have hNe1024 : st.bufLen ≠ 1024 := fun h => by
        rw [(u64Eq_true_iff_b3 st.bufLen 1024).mpr h] at hEq1024; cases hEq1024
      have hLt1024 : st.bufLen.toNat < 1024 := by
        have hne : st.bufLen.toNat ≠ 1024 := fun h =>
          hNe1024 (UInt64.toNat_inj.mp (by simpa using h))
        omega
      have hAdd1 : (st.bufLen + 1).toNat = st.bufLen.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
      simp only [blake3StreamUpdateGo, hEq1024, Bool.false_eq_true, ↓reduceIte]
      let st1 : Blake3Stream :=
        { st with bufRev := b :: st.bufRev, bufLen := st.bufLen + 1 }
      have hStep := ih st1 fuel
        (by simp [st1, hAdd1, hLen])
        (by simp [st1, hAdd1]; omega)
        (by simp only [st1, List.length_cons] at hFuel ⊢; omega)
      have hApp : b3ListRev (b :: st.bufRev) ++ rest = b3ListRev st.bufRev ++ (b :: rest) := by
        simp [b3ListRev_eq, List.reverse_cons, List.append_assoc]
      simpa [st1, hApp] using hStep

/-- **Universal Streaming BLAKE3 Equivalence (`blake3StreamFinalize_eq_blake3HashList`):**
for ALL byte lists `msg`, incremental O(1)-slab `blake3StreamUpdate` + `blake3StreamFinalize`
produces the exact same 32-byte digest as `blake3HashList msg`. -/
theorem blake3StreamFinalize_eq_blake3HashList (msg : List UInt8) :
    blake3StreamFinalize (blake3StreamUpdate Blake3Stream.empty msg) = blake3HashList msg := by
  unfold blake3StreamFinalize blake3StreamFinalizeBarrier blake3StreamUpdate
    blake3StreamUpdateBarrier blake3HashList blake3HashCVWith
  have h := blake3Stream_finalize_eq_hashChunksGo Blake3Stream.empty msg msg rfl (by decide)
    (by simp [Blake3Stream.empty])
  simpa [Blake3Stream.empty, b3ListRev_eq] using congrArg (fun out => cvToBytes (outputRootCV out)) h

/-- **Universal Chunked BLAKE3 Equivalence (`blake3HashChunks_eq_blake3HashList`):**
hashing `chunks : List ByteArray` incrementally via `blake3HashChunks` produces the exact
same 32-byte digest as hashing the concatenated byte stream with `blake3HashList`. -/
theorem blake3HashChunks_eq_blake3HashList (chunks : List ByteArray) :
    blake3HashChunks chunks = blake3HashList (chunks.flatMap fun c => c.data.toList) := by
  unfold blake3HashChunks
  rw [blake3StreamUpdateChunks_eq, blake3StreamFinalize_eq_blake3HashList]

end IxOS.NetBlake3
