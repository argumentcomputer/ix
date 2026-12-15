/-!
# Certified BLAKE3 Cryptographic Hash, Keyed MAC, KDF & XOF (`IxMP.Hash.Blake3`)

Pure-Lean specification-exact implementation of BLAKE3 (v1.0 specification):

- **Compression primitive**: 8-word `CV8`, 16-word `Words16`, quarter-round `g`, message schedule
  permutation `permute`, 7-round `compressWords` / `compress`, and `first8Words`.
- **Chunk & binary Merkle tree**: `chunkOutput` (1024-byte chunks = up to 16 × 64-byte blocks),
  `parentOutput` / `parentCV`, trailing-zero stack merge `mergeStack`, and `blake3RootOutput`.
- **Extendable-output & operating modes**: arbitrary-length XOF `blake3Xof`, standard 32-byte
  `blake3Hash`, 32-byte keyed MAC `blake3KeyedHash`, and domain-separated KDF `blake3DeriveKey`.
-/

set_option autoImplicit false

namespace IxMP.Hash.Blake3

/-! ## Constants & Domain Separation Flags -/

/-- Standard BLAKE3 output digest length in bytes. -/
def outLen : Nat := 32

/-- Standard BLAKE3 key length in bytes. -/
def keyLen : Nat := 32

/-- BLAKE3 compression block length in bytes. -/
def blockLen : Nat := 64

/-- BLAKE3 leaf chunk length in bytes (`16 × 64`). -/
def chunkLen : Nat := 1024

/-- Domain flag set on the first block of every chunk. -/
def flagChunkStart : UInt32 := 1

/-- Domain flag set on the final block of every chunk. -/
def flagChunkEnd : UInt32 := 2

/-- Domain flag set on every internal binary Merkle tree parent node. -/
def flagParent : UInt32 := 4

/-- Domain flag set on the final root output compression. -/
def flagRoot : UInt32 := 8

/-- Domain flag identifying keyed-hash (MAC) mode. -/
def flagKeyedHash : UInt32 := 16

/-- Domain flag identifying the context-hashing phase of `derive_key` mode. -/
def flagDeriveKeyContext : UInt32 := 32

/-- Domain flag identifying the key-material-hashing phase of `derive_key` mode. -/
def flagDeriveKeyMaterial : UInt32 := 64

/-- Flat 8-word (`256`-bit) BLAKE3 chaining value / key representation. -/
structure CV8 where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Flat 16-word (`512`-bit) BLAKE3 message block / compression state representation. -/
structure Words16 where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- BLAKE3 initialization vector (`⌊frac(√pᵢ) · 2³²⌋` for the first 8 primes). -/
def blake3IV : CV8 :=
  ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
   0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩

/-- BLAKE3 16-entry message word permutation schedule. -/
def msgPermutation : Array Nat :=
  #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-- Convert a `CV8` to an 8-element `Array UInt32`. -/
def CV8.toArray (cv : CV8) : Array UInt32 :=
  #[cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7]

/-- Convert a `Words16` to a 16-element `Array UInt32`. -/
def Words16.toArray (w : Words16) : Array UInt32 :=
  #[w.w0, w.w1, w.w2, w.w3, w.w4, w.w5, w.w6, w.w7,
    w.w8, w.w9, w.w10, w.w11, w.w12, w.w13, w.w14, w.w15]

/-- Truncate a 16-word compression output to its first 8 words (`CV8`). -/
@[inline] def Words16.first8 (w : Words16) : CV8 :=
  ⟨w.w0, w.w1, w.w2, w.w3, w.w4, w.w5, w.w6, w.w7⟩

/-- First 8 words of a 16-word compression output as an `Array UInt32`. -/
def first8Words (w : Words16) : Array UInt32 :=
  w.first8.toArray

/-! ## Little-Endian Byte Helpers -/

/-- Read byte `i` from `bs`, returning `0` if out of bounds. -/
@[inline] def getByteD (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs.data[i]'h else 0

/-- Decode 4 little-endian bytes at offset `off` into a `UInt32`. -/
@[inline] def readLE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  (getByteD bs off).toUInt32 |||
  ((getByteD bs (off + 1)).toUInt32 <<< 8) |||
  ((getByteD bs (off + 2)).toUInt32 <<< 16) |||
  ((getByteD bs (off + 3)).toUInt32 <<< 24)

/-- Append 4 little-endian bytes of `w` onto `out`. -/
@[inline] def pushLE32 (out : ByteArray) (w : UInt32) : ByteArray :=
  let out := out.push w.toUInt8
  let out := out.push (w >>> 8).toUInt8
  let out := out.push (w >>> 16).toUInt8
  out.push (w >>> 24).toUInt8

/-- Loop appending `rem` little-endian `UInt32` words from `ws` starting at index `i`. -/
def wordsToBytesLELoop (ws : Array UInt32) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out =>
    let w := if h : i < ws.size then ws[i]'h else 0
    wordsToBytesLELoop ws rem (i + 1) (pushLE32 out w)

/-- Serialize an array of `UInt32` words in little-endian byte order. -/
def wordsToBytesLE (ws : Array UInt32) : ByteArray :=
  wordsToBytesLELoop ws ws.size 0 (ByteArray.emptyWithCapacity (ws.size * 4))

/-- Decode a 32-byte little-endian key into an 8-word `CV8`. -/
def bytes32ToCV8 (key32 : ByteArray) : CV8 :=
  ⟨readLE32 key32 0, readLE32 key32 4, readLE32 key32 8, readLE32 key32 12,
   readLE32 key32 16, readLE32 key32 20, readLE32 key32 24, readLE32 key32 28⟩

/-- Pack 4 little-endian bytes into a `UInt32`. -/
@[inline] def packLE32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- Read byte `k` within a `len`-byte block slice starting at `off` (zero-padded beyond `len`). -/
@[inline] def blockByteU8 (msg : ByteArray) (off len k : Nat) : UInt8 :=
  if k < len then getByteD msg (off + k) else 0

/-- Decode little-endian word `wIdx` (`0 ≤ wIdx < 16`) from a `len`-byte block at `off`. -/
@[inline] def readBlockWord (msg : ByteArray) (off len wIdx : Nat) : UInt32 :=
  let k := wIdx * 4
  packLE32
    (blockByteU8 msg off len k)
    (blockByteU8 msg off len (k + 1))
    (blockByteU8 msg off len (k + 2))
    (blockByteU8 msg off len (k + 3))

/-- Decode a `len`-byte (`≤ 64`) block at offset `off` into 16 little-endian words (zero-padded). -/
def readBlockWords (msg : ByteArray) (off len : Nat) : Words16 :=
  ⟨readBlockWord msg off len 0, readBlockWord msg off len 1,
   readBlockWord msg off len 2, readBlockWord msg off len 3,
   readBlockWord msg off len 4, readBlockWord msg off len 5,
   readBlockWord msg off len 6, readBlockWord msg off len 7,
   readBlockWord msg off len 8, readBlockWord msg off len 9,
   readBlockWord msg off len 10, readBlockWord msg off len 11,
   readBlockWord msg off len 12, readBlockWord msg off len 13,
   readBlockWord msg off len 14, readBlockWord msg off len 15⟩

/-- Index word `idx` (`0 ≤ idx < 16`) of a `Words16`. -/
@[inline] def getWord16 (w : Words16) (idx : Nat) : UInt32 :=
  match idx with
  | 0 => w.w0 | 1 => w.w1 | 2 => w.w2 | 3 => w.w3
  | 4 => w.w4 | 5 => w.w5 | 6 => w.w6 | 7 => w.w7
  | 8 => w.w8 | 9 => w.w9 | 10 => w.w10 | 11 => w.w11
  | 12 => w.w12 | 13 => w.w13 | 14 => w.w14 | _ => w.w15

/-- Extract byte `j` (`0 ≤ j < 64`) from the little-endian encoding of `w : Words16`. -/
@[inline] def words16Byte (w : Words16) (j : Nat) : UInt8 :=
  ((getWord16 w (j / 4)) >>> UInt32.ofNat ((j % 4) * 8)).toUInt8

/-! ## BLAKE3 7-Round Compression Function -/

/-- 32-bit right rotation by `n` bits (`0 < n < 32`). -/
@[inline] def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- BLAKE3 quarter-round mixing function `G`. -/
@[inline] def g (a b c d mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b + mx
  let d := rotr32 (d ^^^ a) 16
  let c := c + d
  let b := rotr32 (b ^^^ c) 12
  let a := a + b + my
  let d := rotr32 (d ^^^ a) 8
  let c := c + d
  let b := rotr32 (b ^^^ c) 7
  (a, b, c, d)

/-- Single BLAKE3 round (4 column `G` calls followed by 4 diagonal `G` calls). -/
def round (st m : Words16) : Words16 :=
  let (s0, s4, s8, s12) := g st.w0 st.w4 st.w8 st.w12 m.w0 m.w1
  let (s1, s5, s9, s13) := g st.w1 st.w5 st.w9 st.w13 m.w2 m.w3
  let (s2, s6, s10, s14) := g st.w2 st.w6 st.w10 st.w14 m.w4 m.w5
  let (s3, s7, s11, s15) := g st.w3 st.w7 st.w11 st.w15 m.w6 m.w7
  let (s0, s5, s10, s15) := g s0 s5 s10 s15 m.w8 m.w9
  let (s1, s6, s11, s12) := g s1 s6 s11 s12 m.w10 m.w11
  let (s2, s7, s8, s13) := g s2 s7 s8 s13 m.w12 m.w13
  let (s3, s4, s9, s14) := g s3 s4 s9 s14 m.w14 m.w15
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩

/-- Apply `msgPermutation` (`[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]`) to a 16-word block. -/
@[inline] def permute (m : Words16) : Words16 :=
  ⟨m.w2, m.w6, m.w3, m.w10, m.w7, m.w0, m.w4, m.w13,
   m.w1, m.w11, m.w12, m.w5, m.w9, m.w14, m.w15, m.w8⟩

/-- Full 7-round BLAKE3 compression returning 16 `UInt32` output words (`Words16`). -/
def compressWords (cv : CV8) (m : Words16) (ctr : UInt64) (blen flags : UInt32) : Words16 :=
  let st : Words16 :=
    ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7,
     blake3IV.w0, blake3IV.w1, blake3IV.w2, blake3IV.w3,
     ctr.toUInt32, (ctr >>> 32).toUInt32, blen, flags⟩
  let st := round st m; let m := permute m
  let st := round st m; let m := permute m
  let st := round st m; let m := permute m
  let st := round st m; let m := permute m
  let st := round st m; let m := permute m
  let st := round st m; let m := permute m
  let st := round st m
  ⟨st.w0 ^^^ st.w8, st.w1 ^^^ st.w9, st.w2 ^^^ st.w10, st.w3 ^^^ st.w11,
   st.w4 ^^^ st.w12, st.w5 ^^^ st.w13, st.w6 ^^^ st.w14, st.w7 ^^^ st.w15,
   st.w8 ^^^ cv.w0, st.w9 ^^^ cv.w1, st.w10 ^^^ cv.w2, st.w11 ^^^ cv.w3,
   st.w12 ^^^ cv.w4, st.w13 ^^^ cv.w5, st.w14 ^^^ cv.w6, st.w15 ^^^ cv.w7⟩

/-- Full 7-round BLAKE3 compression returning a 16-element `Array UInt32`. -/
def compress (cv : CV8) (m : Words16) (ctr : UInt64) (blen flags : UInt32) : Array UInt32 :=
  (compressWords cv m ctr blen flags).toArray

/-! ## Output Node, XOF Stream, Chunk State & Binary Merkle Tree -/

/-- Unfinalized BLAKE3 chunk or parent output node (supports chaining or arbitrary-length XOF). -/
structure Output where
  inputCV : CV8
  blockWords : Words16
  counter : UInt64
  blockLen : UInt32
  flags : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Compute the 8-word non-root chaining value of an `Output` node. -/
@[inline] def Output.chainingValue (o : Output) : CV8 :=
  (compressWords o.inputCV o.blockWords o.counter o.blockLen o.flags).first8

/-- Compute 64-byte root XOF output block `outBlockCtr` (with `flagRoot` set). -/
@[inline] def Output.rootBlock (o : Output) (outBlockCtr : UInt64) : Words16 :=
  compressWords o.inputCV o.blockWords outBlockCtr o.blockLen (o.flags ||| flagRoot)

/-- Compute the first 8 words of root output block 0 (used to derive context keys). -/
@[inline] def Output.rootCV (o : Output) : CV8 :=
  (o.rootBlock 0).first8

/-- Append `rem` bytes of a 64-byte root output block starting at byte index `j`. -/
def rootOutputChunk (blk : Words16) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, j, out =>
    rootOutputChunk blk rem (j + 1) (out.push (words16Byte blk j))

/-- Emit `rem` 64-byte XOF blocks (truncated to `totalLen` bytes total). -/
def rootOutputBlocks (o : Output) (totalLen : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, blkIdx, out =>
    let off := blkIdx * 64
    let chunk := min 64 (totalLen - off)
    let blk := o.rootBlock (UInt64.ofNat blkIdx)
    let out' := rootOutputChunk blk chunk 0 out
    rootOutputBlocks o totalLen rem (blkIdx + 1) out'

/-- Extract `n` bytes of extendable output (XOF) from the root `Output` node. -/
def Output.rootOutputBytes (o : Output) (n : Nat) : ByteArray :=
  let numBlocks := (n + 63) / 64
  rootOutputBlocks o n numBlocks 0 (ByteArray.emptyWithCapacity n)

/-- Build the `Output` node for an internal binary Merkle tree parent combining two child CVs. -/
def parentOutput (leftCV rightCV keyWords : CV8) (baseFlags : UInt32) : Output :=
  { inputCV := keyWords
    blockWords :=
      ⟨leftCV.w0, leftCV.w1, leftCV.w2, leftCV.w3,
       leftCV.w4, leftCV.w5, leftCV.w6, leftCV.w7,
       rightCV.w0, rightCV.w1, rightCV.w2, rightCV.w3,
       rightCV.w4, rightCV.w5, rightCV.w6, rightCV.w7⟩
    counter := 0
    blockLen := 64
    flags := baseFlags ||| flagParent }

/-- Compute the 8-word chaining value of an internal binary Merkle tree parent node. -/
@[inline] def parentCV (leftCV rightCV keyWords : CV8) (baseFlags : UInt32) : CV8 :=
  (parentOutput leftCV rightCV keyWords baseFlags).chainingValue

/-- Compress `rem` full 64-byte prefix blocks of a chunk starting at block index `blkIdx`. -/
def chunkCompressBlocks (msg : ByteArray) (chunkOff : Nat) (chunkCtr : UInt64)
    (baseFlags : UInt32) : Nat → Nat → CV8 → CV8
  | 0, _, cv => cv
  | rem + 1, blkIdx, cv =>
    let blkFlags := if blkIdx == 0 then baseFlags ||| flagChunkStart else baseFlags
    let m := readBlockWords msg (chunkOff + blkIdx * 64) 64
    let cv' := (compressWords cv m chunkCtr 64 blkFlags).first8
    chunkCompressBlocks msg chunkOff chunkCtr baseFlags rem (blkIdx + 1) cv'

/-- Compute the `Output` node for a chunk of `cLen` (`≤ 1024`) bytes at `chunkOff`. -/
def chunkOutput (keyWords : CV8) (msg : ByteArray) (chunkOff cLen : Nat)
    (chunkCtr : UInt64) (baseFlags : UInt32) : Output :=
  let numBlocks := if cLen == 0 then 1 else (cLen + 63) / 64
  let prefixBlocks := numBlocks - 1
  let cv := chunkCompressBlocks msg chunkOff chunkCtr baseFlags prefixBlocks 0 keyWords
  let lastOff := chunkOff + prefixBlocks * 64
  let lastLen := cLen - prefixBlocks * 64
  let m := readBlockWords msg lastOff lastLen
  let lastFlags :=
    if prefixBlocks == 0 then baseFlags ||| flagChunkStart ||| flagChunkEnd
    else baseFlags ||| flagChunkEnd
  { inputCV := cv
    blockWords := m
    counter := chunkCtr
    blockLen := UInt32.ofNat lastLen
    flags := lastFlags }

/-- Push a completed chunk CV onto the binary Merkle stack, merging while `totalChunks` is even. -/
def mergeStack (keyWords : CV8) (baseFlags : UInt32) : List CV8 → CV8 → Nat → List CV8
  | leftCV :: rest, newCV, totalChunks =>
    if totalChunks % 2 == 0 then
      let merged := parentCV leftCV newCV keyWords baseFlags
      mergeStack keyWords baseFlags rest merged (totalChunks / 2)
    else
      newCV :: leftCV :: rest
  | [], newCV, _ => [newCV]

/-- Process `rem` full 1024-byte prefix chunks starting at `chunkIdx`, maintaining the CV stack. -/
def processPrefixChunks (keyWords : CV8) (baseFlags : UInt32) (msg : ByteArray) :
    Nat → Nat → List CV8 → List CV8
  | 0, _, stack => stack
  | rem + 1, chunkIdx, stack =>
    let cv := (chunkOutput keyWords msg (chunkIdx * 1024) 1024
      (UInt64.ofNat chunkIdx) baseFlags).chainingValue
    let stack' := mergeStack keyWords baseFlags stack cv (chunkIdx + 1)
    processPrefixChunks keyWords baseFlags msg rem (chunkIdx + 1) stack'

/-- Fold all remaining left-subtree CVs on the Merkle stack into the final root `Output` node. -/
def finalizeStack (keyWords : CV8) (baseFlags : UInt32) : List CV8 → Output → Output
  | [], out => out
  | leftCV :: rest, out =>
    finalizeStack keyWords baseFlags rest
      (parentOutput leftCV out.chainingValue keyWords baseFlags)

/-- Compute the final root `Output` node of `msg` under `(keyWords, baseFlags)`. -/
def blake3RootOutput (keyWords : CV8) (baseFlags : UInt32) (msg : ByteArray) : Output :=
  let numChunks := if msg.size == 0 then 1 else (msg.size + 1023) / 1024
  let prefixChunks := numChunks - 1
  let stack := processPrefixChunks keyWords baseFlags msg prefixChunks 0 []
  let lastOff := prefixChunks * 1024
  let lastLen := msg.size - lastOff
  let lastOut := chunkOutput keyWords msg lastOff lastLen
    (UInt64.ofNat prefixChunks) baseFlags
  finalizeStack keyWords baseFlags stack lastOut

/-! ## Public BLAKE3 API (`hash`, `xof`, `keyedHash`, `deriveKey`) -/

/-- Standard BLAKE3 extendable-output function returning `n` bytes. -/
def blake3Xof (msg : ByteArray) (n : Nat) : ByteArray :=
  (blake3RootOutput blake3IV 0 msg).rootOutputBytes n

/-- Standard BLAKE3 32-byte cryptographic hash. -/
def blake3Hash (msg : ByteArray) : ByteArray :=
  blake3Xof msg 32

/-- BLAKE3 32-byte keyed hash (MAC) using a 32-byte secret key `key32`. -/
def blake3KeyedHash (key32 msg : ByteArray) : ByteArray :=
  (blake3RootOutput (bytes32ToCV8 key32) flagKeyedHash msg).rootOutputBytes 32

/-- BLAKE3 keyed-hash extendable-output function returning `n` bytes. -/
def blake3KeyedXof (key32 msg : ByteArray) (n : Nat) : ByteArray :=
  (blake3RootOutput (bytes32ToCV8 key32) flagKeyedHash msg).rootOutputBytes n

/-- BLAKE3 key derivation extendable-output function returning `n` bytes. -/
def blake3DeriveKeyXof (context : String) (keyMaterial : ByteArray) (n : Nat) : ByteArray :=
  let ctxCV := (blake3RootOutput blake3IV flagDeriveKeyContext context.toUTF8).rootCV
  (blake3RootOutput ctxCV flagDeriveKeyMaterial keyMaterial).rootOutputBytes n

/-- BLAKE3 32-byte domain-separated key derivation function (`derive_key`). -/
def blake3DeriveKey (context : String) (keyMaterial : ByteArray) : ByteArray :=
  blake3DeriveKeyXof context keyMaterial 32

/-- Extract the first `k` bytes of `bs` transparently (zero `@[extern]` copySlice). -/
def takeBytesLoop (bs : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out => takeBytesLoop bs rem (i + 1) (out.push (getByteD bs i))

/-- Return the `k`-byte prefix of `bs` (for `k ≤ bs.size`). -/
def takeBytes (bs : ByteArray) (k : Nat) : ByteArray :=
  takeBytesLoop bs k 0 (ByteArray.emptyWithCapacity k)

end IxMP.Hash.Blake3
