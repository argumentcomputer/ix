/-! EP1 `ep1-blake3-struct`: the BLAKE3 compression function as CertiFRI writes
it (a 16-field `UInt32` state record, `quarter` returning a 4-tuple, structural
`rounds 7`, `UInt32` add/xor/shift/or; no arrays), iterated `n` times over one
fixed block.

`Digest`, `Block`, `State`, `iv`, `quarter`, `round`, `permute`, `rounds` and
`compress` are copied from CertiFRI `9ae7dc7` (`CertiFriP3/Digest.lean`,
`CertiFriP3/Blake3.lean`), with the namespace changed from `CertiFri.P3` to
`Ep1Blake3Struct` and the unused flag constants left out. IxCC may not import
CertiFRI, so this is a self-contained copy. `block0`, `chain`, `fold`, `entry`
and `main` are the benchmark wrapper; see `VARIANT.md`. -/

namespace Ep1Blake3Struct

/-- A digest of 32 bytes, as eight little-endian 32-bit words. -/
structure Digest where
  /-- Bytes 0 to 3. -/
  w0 : UInt32
  /-- Bytes 4 to 7. -/
  w1 : UInt32
  /-- Bytes 8 to 11. -/
  w2 : UInt32
  /-- Bytes 12 to 15. -/
  w3 : UInt32
  /-- Bytes 16 to 19. -/
  w4 : UInt32
  /-- Bytes 20 to 23. -/
  w5 : UInt32
  /-- Bytes 24 to 27. -/
  w6 : UInt32
  /-- Bytes 28 to 31. -/
  w7 : UInt32
  deriving DecidableEq, Inhabited

namespace Blake3

/-- A message block of 64 bytes, as 16 little-endian 32-bit words: `mK` is
bytes `4 * K` to `4 * K + 3`. -/
structure Block where
  m0 : UInt32
  m1 : UInt32
  m2 : UInt32
  m3 : UInt32
  m4 : UInt32
  m5 : UInt32
  m6 : UInt32
  m7 : UInt32
  m8 : UInt32
  m9 : UInt32
  m10 : UInt32
  m11 : UInt32
  m12 : UInt32
  m13 : UInt32
  m14 : UInt32
  m15 : UInt32
  deriving Inhabited, DecidableEq

/-- The 16 words of state of the compression function, `v0` to `v15`. -/
structure State where
  v0 : UInt32
  v1 : UInt32
  v2 : UInt32
  v3 : UInt32
  v4 : UInt32
  v5 : UInt32
  v6 : UInt32
  v7 : UInt32
  v8 : UInt32
  v9 : UInt32
  v10 : UInt32
  v11 : UInt32
  v12 : UInt32
  v13 : UInt32
  v14 : UInt32
  v15 : UInt32
  deriving DecidableEq

/-- The initialization vector, which is the key of the plain mode. -/
def iv : Digest :=
  ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩

/-- The quarter round: mixes two message words into four words of state. The
rotations are to the right by 16, 12, 8 and 7 bits. -/
@[inline] def quarter (a b c d x y : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b + x
  let d := d ^^^ a
  let d := (d >>> 16) ||| (d <<< 16)
  let c := c + d
  let b := b ^^^ c
  let b := (b >>> 12) ||| (b <<< 20)
  let a := a + b + y
  let d := d ^^^ a
  let d := (d >>> 8) ||| (d <<< 24)
  let c := c + d
  let b := b ^^^ c
  let b := (b >>> 7) ||| (b <<< 25)
  (a, b, c, d)

/-- One round: the quarter round on the four columns of the state, then on its
four diagonals. -/
def round (s : State) (m : Block) : State :=
  let (v0, v4, v8, v12) := quarter s.v0 s.v4 s.v8 s.v12 m.m0 m.m1
  let (v1, v5, v9, v13) := quarter s.v1 s.v5 s.v9 s.v13 m.m2 m.m3
  let (v2, v6, v10, v14) := quarter s.v2 s.v6 s.v10 s.v14 m.m4 m.m5
  let (v3, v7, v11, v15) := quarter s.v3 s.v7 s.v11 s.v15 m.m6 m.m7
  let (v0, v5, v10, v15) := quarter v0 v5 v10 v15 m.m8 m.m9
  let (v1, v6, v11, v12) := quarter v1 v6 v11 v12 m.m10 m.m11
  let (v2, v7, v8, v13) := quarter v2 v7 v8 v13 m.m12 m.m13
  let (v3, v4, v9, v14) := quarter v3 v4 v9 v14 m.m14 m.m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-- The permutation of the message words between two rounds: word `i` of the
result is word `2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8` of the
block, for `i = 0, …, 15`. -/
def permute (m : Block) : Block :=
  ⟨m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13, m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15,
    m.m8⟩

/-- `count` rounds, permuting the message words after each. -/
def rounds : (count : Nat) → State → Block → State
  | 0, s, _ => s
  | count + 1, s, m => rounds count (round s m) (permute m)

/-- The compression function, truncated to its first eight words of output:
the next chaining value, or the digest when `flags` has `flagRoot`.

`cv` is the chaining value so far, `m` the block, `counter` the index of the
chunk (zero for a parent node), `blockLen` the number of bytes of the block
before padding, and `flags` the flags of the block. -/
def compress (cv : Digest) (m : Block) (counter : UInt64) (blockLen flags : UInt32) : Digest :=
  let s := rounds 7
    ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7, iv.w0, iv.w1, iv.w2, iv.w3,
      counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags⟩ m
  ⟨s.v0 ^^^ s.v8, s.v1 ^^^ s.v9, s.v2 ^^^ s.v10, s.v3 ^^^ s.v11, s.v4 ^^^ s.v12, s.v5 ^^^ s.v13,
    s.v6 ^^^ s.v14, s.v7 ^^^ s.v15⟩

end Blake3

/-! ## Benchmark wrapper -/

open Blake3

/-- The fixed block: the 64 bytes `0, 1, …, 63` (the official test-vector pattern
`i % 251` at length 64), as little-endian words. -/
def block0 : Block :=
  ⟨0x03020100, 0x07060504, 0x0B0A0908, 0x0F0E0D0C, 0x13121110, 0x17161514, 0x1B1A1918,
    0x1F1E1D1C, 0x23222120, 0x27262524, 0x2B2A2928, 0x2F2E2D2C, 0x33323130, 0x37363534,
    0x3B3A3938, 0x3F3E3D3C⟩

/-- `n` compressions of `block0`, chaining the output into the next `cv`, with
the counter starting at `counter` and stepping by one. The flags are
`CHUNK_START | CHUNK_END | ROOT` (11), so `chain 1 0 iv` is the 32-byte BLAKE3
digest of `block0`'s 64 bytes. -/
def chain : Nat → UInt64 → Digest → Digest
  | 0, _, cv => cv
  | n + 1, counter, cv => chain n (counter + 1) (compress cv block0 counter 64 11)

/-- The XOR of the eight words of a digest. -/
def fold (d : Digest) : UInt32 :=
  d.w0 ^^^ d.w1 ^^^ d.w2 ^^^ d.w3 ^^^ d.w4 ^^^ d.w5 ^^^ d.w6 ^^^ d.w7

end Ep1Blake3Struct

/-- The pure benchmark entry: the XOR of the eight words of the chaining value
after `n` compressions (below `2^32`). -/
def entry (n : Nat) : Nat :=
  (Ep1Blake3Struct.fold (Ep1Blake3Struct.chain n 0 Ep1Blake3Struct.Blake3.iv)).toNat

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: ep1-blake3-struct N"; pure 1
