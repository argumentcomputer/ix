/-
  Zero-allocation pure-Lean `B2M16` (`BLAKE2b-512` 16 KiB Merkle) fast path
  (`Ix.Address.B2M16Fast`), proved extensionally equal to `Cryptix.B2M16.root`
  using only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

  - Unboxed 16 × `UInt64` local-variable `compressFast` (zero `State`, `Block`,
    `sigmaBlock`, or 4-tuple heap allocations per 128 B block).
  - Unrolled `chainBlocksFast` keeping `h0..h7` in unboxed `UInt64` parameters
    across all 128 blocks of a 16 KiB leaf chunk.
  - Zero-copy slice reading (`word64Slice` / `rootSliceFast`) eliminating
    `ByteArray.extract` copies, throwaway `E9 08` outboards, and per-call
    `leafSalt` / `nodeSalt` / `personal` `ByteArray` allocations.
-/

module

public import IxCK.Address.Core
public import Cryptix.B2M16

set_option autoImplicit false

public section

namespace Ix.Address.B2M16Fast

open Cryptix.CertiBlake2b
open Cryptix.B2M16

/-! ## Precomputed RFC 7693 `B2M16` Parameter Constants -/

private abbrev iv0 : UInt64 := 0x6a09e667f3bcc908
private abbrev iv1 : UInt64 := 0xbb67ae8584caa73b
private abbrev iv2 : UInt64 := 0x3c6ef372fe94f82b
private abbrev iv3 : UInt64 := 0xa54ff53a5f1d36f1
private abbrev iv4 : UInt64 := 0x510e527fade682d1
private abbrev iv5 : UInt64 := 0x9b05688c2b3e6c1f
private abbrev iv6 : UInt64 := 0x1f83d9abfb41bd6b
private abbrev iv7 : UInt64 := 0x5be0cd19137e2179

/-- `iv.w0 ^^^ 0x01010040` (`outLen = 64, keyLen = 0, fanout = 1, depth = 1`). -/
private abbrev h0Init512 : UInt64 := 0x6a09e667f2bdc948

/-- `iv.w6 ^^^ word64 DomainTag.ixB2mLeaf.personal 0` (`"ix/b2m/l"`). -/
private abbrev h6Leaf : UInt64 := iv6 ^^^ 0x6c2f6d32622f7869
/-- `iv.w7 ^^^ word64 DomainTag.ixB2mLeaf.personal 8` (`"eaf/v1\0\0"`). -/
private abbrev h7Leaf : UInt64 := iv7 ^^^ 0x000031762f666165

/-- `iv.w6 ^^^ word64 DomainTag.ixB2mNode.personal 0` (`"ix/b2m/n"`). -/
private abbrev h6Node : UInt64 := iv6 ^^^ 0x6e2f6d32622f7869
/-- `iv.w7 ^^^ word64 DomainTag.ixB2mNode.personal 8` (`"ode/v1\0\0"`). -/
private abbrev h7Node : UInt64 := iv7 ^^^ 0x000031762f65646f

/-! ## Zero-Copy Slice Word Reader -/

@[inline] private def byteSlice (bytes : ByteArray) (base effLen i : Nat)
    (hBound : base + effLen ≤ bytes.size) : UInt8 :=
  if h : i < effLen then bytes[base + i]'(by omega) else 0

/-- Branchless 8-byte little-endian `UInt64` load at `bytes[p .. p + 8)` when
the full 8 bytes are guaranteed in-bounds (full 128-byte blocks). -/
@[inline] private def word64SliceFull (bytes : ByteArray) (p : Nat)
    (hp : p + 8 ≤ bytes.size) : UInt64 :=
  (bytes[p]'(by omega)).toUInt64
    ||| ((bytes[p + 1]'(by omega)).toUInt64 <<< 8)
    ||| ((bytes[p + 2]'(by omega)).toUInt64 <<< 16)
    ||| ((bytes[p + 3]'(by omega)).toUInt64 <<< 24)
    ||| ((bytes[p + 4]'(by omega)).toUInt64 <<< 32)
    ||| ((bytes[p + 5]'(by omega)).toUInt64 <<< 40)
    ||| ((bytes[p + 6]'(by omega)).toUInt64 <<< 48)
    ||| ((bytes[p + 7]'(by omega)).toUInt64 <<< 56)

/-- Read an 8-byte little-endian `UInt64` at offset `i` inside `bytes[base .. base + effLen)`,
with zero-padding past `effLen`. Single fast-path bounds check lets `clang -O3` fuse the
8 byte loads into a single unaligned 64-bit `movq`. -/
@[inline] private def word64Slice (bytes : ByteArray) (base effLen i : Nat)
    (hBound : base + effLen ≤ bytes.size) : UInt64 :=
  if h : i + 8 ≤ effLen then
    word64SliceFull bytes (base + i) (by omega)
  else
    (byteSlice bytes base effLen i hBound).toUInt64
      ||| ((byteSlice bytes base effLen (i + 1) hBound).toUInt64 <<< 8)
      ||| ((byteSlice bytes base effLen (i + 2) hBound).toUInt64 <<< 16)
      ||| ((byteSlice bytes base effLen (i + 3) hBound).toUInt64 <<< 24)
      ||| ((byteSlice bytes base effLen (i + 4) hBound).toUInt64 <<< 32)
      ||| ((byteSlice bytes base effLen (i + 5) hBound).toUInt64 <<< 40)
      ||| ((byteSlice bytes base effLen (i + 6) hBound).toUInt64 <<< 48)
      ||| ((byteSlice bytes base effLen (i + 7) hBound).toUInt64 <<< 56)

/-! ## Zero-Allocation Unboxed `BLAKE2b-512` Compression -/

/-- Single unboxed BLAKE2b round matching `roundCol` + `roundDiag` on permuted words `p0..p15`.
Compiled as a pure register-only function when inlined into `compressFastK`. -/
@[inline] private def roundUnboxed {α : Type}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : UInt64)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
         UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → α) :
    α :=
  -- Column step
  let v0 := v0 + v4 + p0;  let v12 := rotR64 (v12 ^^^ v0) 32; let v8  := v8  + v12; let v4 := rotR64 (v4 ^^^ v8)  24
  let v0 := v0 + v4 + p1;  let v12 := rotR64 (v12 ^^^ v0) 16; let v8  := v8  + v12; let v4 := rotR64 (v4 ^^^ v8)  63
  let v1 := v1 + v5 + p2;  let v13 := rotR64 (v13 ^^^ v1) 32; let v9  := v9  + v13; let v5 := rotR64 (v5 ^^^ v9)  24
  let v1 := v1 + v5 + p3;  let v13 := rotR64 (v13 ^^^ v1) 16; let v9  := v9  + v13; let v5 := rotR64 (v5 ^^^ v9)  63
  let v2 := v2 + v6 + p4;  let v14 := rotR64 (v14 ^^^ v2) 32; let v10 := v10 + v14; let v6 := rotR64 (v6 ^^^ v10) 24
  let v2 := v2 + v6 + p5;  let v14 := rotR64 (v14 ^^^ v2) 16; let v10 := v10 + v14; let v6 := rotR64 (v6 ^^^ v10) 63
  let v3 := v3 + v7 + p6;  let v15 := rotR64 (v15 ^^^ v3) 32; let v11 := v11 + v15; let v7 := rotR64 (v7 ^^^ v11) 24
  let v3 := v3 + v7 + p7;  let v15 := rotR64 (v15 ^^^ v3) 16; let v11 := v11 + v15; let v7 := rotR64 (v7 ^^^ v11) 63
  -- Diagonal step
  let v0 := v0 + v5 + p8;  let v15 := rotR64 (v15 ^^^ v0) 32; let v10 := v10 + v15; let v5 := rotR64 (v5 ^^^ v10) 24
  let v0 := v0 + v5 + p9;  let v15 := rotR64 (v15 ^^^ v0) 16; let v10 := v10 + v15; let v5 := rotR64 (v5 ^^^ v10) 63
  let v1 := v1 + v6 + p10; let v12 := rotR64 (v12 ^^^ v1) 32; let v11 := v11 + v12; let v6 := rotR64 (v6 ^^^ v11) 24
  let v1 := v1 + v6 + p11; let v12 := rotR64 (v12 ^^^ v1) 16; let v11 := v11 + v12; let v6 := rotR64 (v6 ^^^ v11) 63
  let v2 := v2 + v7 + p12; let v13 := rotR64 (v13 ^^^ v2) 32; let v8  := v8  + v13; let v7 := rotR64 (v7 ^^^ v8)  24
  let v2 := v2 + v7 + p13; let v13 := rotR64 (v13 ^^^ v2) 16; let v8  := v8  + v13; let v7 := rotR64 (v7 ^^^ v8)  63
  let v3 := v3 + v4 + p14; let v14 := rotR64 (v14 ^^^ v3) 32; let v9  := v9  + v14; let v4 := rotR64 (v4 ^^^ v9)  24
  let v3 := v3 + v4 + p15; let v14 := rotR64 (v14 ^^^ v3) 16; let v9  := v9  + v14; let v4 := rotR64 (v4 ^^^ v9)  63
  k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

/-- Continuation-passing zero-allocation RFC 7693 `BLAKE2b-512` compression
keeping all 8 output words `h0..h7` in unboxed `UInt64` registers across loops. -/
@[inline] private def compressFastK {α : Type}
    (h0 h1 h2 h3 h4 h5 h6 h7
     m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
     tLo tHi : UInt64) (isLast : Bool)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → α) : α :=
  let f0 : UInt64 := if isLast then 0xffffffffffffffff else 0
  let v0 := h0; let v1 := h1; let v2 := h2; let v3 := h3
  let v4 := h4; let v5 := h5; let v6 := h6; let v7 := h7
  let v8 := iv0; let v9 := iv1; let v10 := iv2; let v11 := iv3
  let v12 := iv4 ^^^ tLo; let v13 := iv5 ^^^ tHi; let v14 := iv6 ^^^ f0; let v15 := iv7
  -- Round 0 (SIGMA[0])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 1 (SIGMA[1])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m14 m10 m4 m8 m9 m15 m13 m6 m1 m12 m0 m2 m11 m7 m5 m3 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 2 (SIGMA[2])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m11 m8 m12 m0 m5 m2 m15 m13 m10 m14 m3 m6 m7 m1 m9 m4 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 3 (SIGMA[3])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m7 m9 m3 m1 m13 m12 m11 m14 m2 m6 m5 m10 m4 m0 m15 m8 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 4 (SIGMA[4])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m9 m0 m5 m7 m2 m4 m10 m15 m14 m1 m11 m12 m6 m8 m3 m13 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 5 (SIGMA[5])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m2 m12 m6 m10 m0 m11 m8 m3 m4 m13 m7 m5 m15 m14 m1 m9 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 6 (SIGMA[6])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m12 m5 m1 m15 m14 m13 m4 m10 m0 m7 m6 m3 m9 m2 m8 m11 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 7 (SIGMA[7])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m13 m11 m7 m14 m12 m1 m3 m9 m5 m0 m15 m4 m8 m6 m2 m10 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 8 (SIGMA[8])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m6 m15 m14 m9 m11 m3 m0 m8 m12 m2 m13 m7 m1 m4 m10 m5 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 9 (SIGMA[9])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m10 m2 m8 m4 m7 m6 m1 m5 m15 m11 m9 m14 m3 m12 m13 m0 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 10 (SIGMA[0])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 11 (SIGMA[1])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m14 m10 m4 m8 m9 m15 m13 m6 m1 m12 m0 m2 m11 m7 m5 m3 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  k (h0 ^^^ v0 ^^^ v8)  (h1 ^^^ v1 ^^^ v9)  (h2 ^^^ v2 ^^^ v10) (h3 ^^^ v3 ^^^ v11)
    (h4 ^^^ v4 ^^^ v12) (h5 ^^^ v5 ^^^ v13) (h6 ^^^ v6 ^^^ v14) (h7 ^^^ v7 ^^^ v15)

/-- Zero-allocation RFC 7693 `BLAKE2b-512` compression function operating entirely
on unboxed `UInt64` registers (allocating only the returned `Digest64`). -/
def compressFast
    (h0 h1 h2 h3 h4 h5 h6 h7
     m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
     tLo tHi : UInt64) (isLast : Bool) : Digest64 :=
  compressFastK h0 h1 h2 h3 h4 h5 h6 h7
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 tLo tHi isLast Digest64.mk

/-- Compress one 128-byte final/partial block directly from `bytes[base .. base + effLen)` at
relative byte offset `off`, taking unboxed `h0..h7` registers. -/
@[inline] private def compressSliceBlockUnboxed
    (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) (bytes : ByteArray) (base effLen off : Nat)
    (hBound : base + effLen ≤ bytes.size) (tLo tHi : UInt64) (isLast : Bool) : Digest64 :=
  compressFast h0 h1 h2 h3 h4 h5 h6 h7
    (word64Slice bytes base effLen off hBound)
    (word64Slice bytes base effLen (off + 8) hBound)
    (word64Slice bytes base effLen (off + 16) hBound)
    (word64Slice bytes base effLen (off + 24) hBound)
    (word64Slice bytes base effLen (off + 32) hBound)
    (word64Slice bytes base effLen (off + 40) hBound)
    (word64Slice bytes base effLen (off + 48) hBound)
    (word64Slice bytes base effLen (off + 56) hBound)
    (word64Slice bytes base effLen (off + 64) hBound)
    (word64Slice bytes base effLen (off + 72) hBound)
    (word64Slice bytes base effLen (off + 80) hBound)
    (word64Slice bytes base effLen (off + 88) hBound)
    (word64Slice bytes base effLen (off + 96) hBound)
    (word64Slice bytes base effLen (off + 104) hBound)
    (word64Slice bytes base effLen (off + 112) hBound)
    (word64Slice bytes base effLen (off + 120) hBound)
    tLo tHi isLast

/-- Fully unboxed tail-recursive loop chaining `n` full 128-byte blocks (via
branchless `word64SliceFull`) and finalizing the trailing block, keeping
`h0..h7`, `tLo`, `tHi`, and `off` in unboxed registers with zero heap
allocations per block. -/
private def chainAndFinalizeLeaf (bytes : ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size)
    (h0 h1 h2 h3 h4 h5 h6 h7 tLo tHi : UInt64) (off : Nat) :
    (n : Nat) → off + 128 * n ≤ effLen → Digest64
  | 0, _ =>
    let finalLen := effLen - off
    let tLoF := tLo + finalLen.toUInt64
    let tHiF := if tLoF < tLo then tHi + 1 else tHi
    compressSliceBlockUnboxed h0 h1 h2 h3 h4 h5 h6 h7 bytes base effLen off hBound tLoF tHiF true
  | n + 1, hOff =>
    let tLo' := tLo + 128
    let tHi' := if tLo' < tLo then tHi + 1 else tHi
    let p := base + off
    compressFastK h0 h1 h2 h3 h4 h5 h6 h7
      (word64SliceFull bytes p (by omega))
      (word64SliceFull bytes (p + 8) (by omega))
      (word64SliceFull bytes (p + 16) (by omega))
      (word64SliceFull bytes (p + 24) (by omega))
      (word64SliceFull bytes (p + 32) (by omega))
      (word64SliceFull bytes (p + 40) (by omega))
      (word64SliceFull bytes (p + 48) (by omega))
      (word64SliceFull bytes (p + 56) (by omega))
      (word64SliceFull bytes (p + 64) (by omega))
      (word64SliceFull bytes (p + 72) (by omega))
      (word64SliceFull bytes (p + 80) (by omega))
      (word64SliceFull bytes (p + 88) (by omega))
      (word64SliceFull bytes (p + 96) (by omega))
      (word64SliceFull bytes (p + 104) (by omega))
      (word64SliceFull bytes (p + 112) (by omega))
      (word64SliceFull bytes (p + 120) (by omega))
      tLo' tHi' false fun h0' h1' h2' h3' h4' h5' h6' h7' =>
    chainAndFinalizeLeaf bytes base effLen hBound
      h0' h1' h2' h3' h4' h5' h6' h7' tLo' tHi' (off + 128) n (by omega)

/-- Hash one `B2M16` leaf chunk directly from `bytes[base .. base + effLen)` with zero
chunk extraction, zero salt/personal `ByteArray` allocation, and fully unboxed chaining. -/
private def hashLeafSliceFast (bytes : ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size) (idx : UInt64) (isRoot : Bool) : Digest64 :=
  let p5 : UInt64 := effLen.toUInt32.toUInt64 ||| ((if isRoot then (1 : UInt64) else 0) <<< 32)
  let h4 := iv4 ^^^ idx
  let h5 := iv5 ^^^ p5
  if effLen = 0 then
    compressFast h0Init512 iv1 iv2 iv3 h4 h5 h6Leaf h7Leaf
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 true
  else if effLen ≤ 128 then
    compressSliceBlockUnboxed h0Init512 iv1 iv2 iv3 h4 h5 h6Leaf h7Leaf
      bytes base effLen 0 hBound effLen.toUInt64 0 true
  else
    let numFull := (effLen - 1) / 128
    chainAndFinalizeLeaf bytes base effLen hBound
      h0Init512 iv1 iv2 iv3 h4 h5 h6Leaf h7Leaf 0 0 0 numFull (by omega)

/-- Hash one `B2M16` internal node `(left, right)` in a single unboxed compression. -/
@[inline] private def hashNodeFast (left right : Digest64) (isRoot : Bool) : Digest64 :=
  let p4 : UInt64 := if isRoot then 1 else 0
  compressFast h0Init512 iv1 iv2 iv3 (iv4 ^^^ p4) iv5 h6Node h7Node
    left.w0 left.w1 left.w2 left.w3 left.w4 left.w5 left.w6 left.w7
    right.w0 right.w1 right.w2 right.w3 right.w4 right.w5 right.w6 right.w7
    128 0 true

/-- Compute ONLY the `Digest64` root of a `B2M16` subtree directly over `bytes[base .. base + len)`
without allocating any `E9 08` outboard or extracting chunks. -/
private def rootSubtreeSliceFast (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) (startChunk count : Nat) (isRoot : Bool) :
    Nat → Digest64
  | 0 => Digest64.zero
  | fuel + 1 =>
    if count ≤ 1 then
      let start := startChunk * chunkSize
      let clen := chunkLen len startChunk
      if h : start + clen ≤ len then
        hashLeafSliceFast bytes (base + start) clen (by omega) startChunk.toUInt64 isRoot
      else
        hashLeafSliceFast bytes base 0 (by omega) startChunk.toUInt64 isRoot
    else
      let split := leftSplit count
      let leftCv := rootSubtreeSliceFast bytes base len hBound startChunk split false fuel
      let rightCv := rootSubtreeSliceFast bytes base len hBound (startChunk + split) (count - split) false fuel
      hashNodeFast leftCv rightCv isRoot

/-- Direct 64-byte serialization of `Digest64` without building a `List UInt64`. -/
@[inline] def digestToBytesFast (d : Digest64) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 64
  let b := pushWord64 b d.w0
  let b := pushWord64 b d.w1
  let b := pushWord64 b d.w2
  let b := pushWord64 b d.w3
  let b := pushWord64 b d.w4
  let b := pushWord64 b d.w5
  let b := pushWord64 b d.w6
  pushWord64 b d.w7

/-- Zero-allocation `B2M16` root digest for slice `bytes[base .. base + len)`. -/
def rootSliceFast (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) : Digest64 :=
  if len ≤ chunkSize then
    hashLeafSliceFast bytes base len hBound 0 true
  else
    let n := chunkCount len
    rootSubtreeSliceFast bytes base len hBound 0 n true (n + 1)

/-- Zero-allocation `B2M16` content address for `bytes[base .. base + len)`. -/
@[inline] def b2m16SliceFast (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) : Address :=
  ⟨digestToBytesFast (rootSliceFast bytes base len hBound)⟩

/-- Zero-allocation `B2M16` content address for whole `ByteArray` `bytes`. -/
def b2m16PureFast (bytes : ByteArray) : Address :=
  b2m16SliceFast bytes 0 bytes.size (by omega)

/-! ## Soundness Proofs (Standard Axioms Only) -/

private theorem roundUnboxed_eq {α : Type} (s : State) (pm : Block)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
         UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → α) :
    roundUnboxed s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
                 s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15
                 pm.m0 pm.m1 pm.m2 pm.m3 pm.m4 pm.m5 pm.m6 pm.m7
                 pm.m8 pm.m9 pm.m10 pm.m11 pm.m12 pm.m13 pm.m14 pm.m15 k =
      let s' := roundDiag (roundCol s pm) pm
      k s'.v0 s'.v1 s'.v2 s'.v3 s'.v4 s'.v5 s'.v6 s'.v7
        s'.v8 s'.v9 s'.v10 s'.v11 s'.v12 s'.v13 s'.v14 s'.v15 := rfl

private theorem compressFastK_eq {α : Type} (h : Digest64) (m : Block) (tLo tHi : UInt64)
    (isLast : Bool)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → α) :
    compressFastK h.w0 h.w1 h.w2 h.w3 h.w4 h.w5 h.w6 h.w7
      m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
      m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15 tLo tHi isLast k =
      let d := compress h m tLo tHi isLast
      k d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 := by
  unfold compressFastK
  refine Eq.trans (roundUnboxed_eq (initCompressState h tLo tHi isLast) (sigmaBlock 0 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 0 (initCompressState h tLo tHi isLast) m) (sigmaBlock 1 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) (sigmaBlock 2 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) (sigmaBlock 3 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) (sigmaBlock 4 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) (sigmaBlock 5 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) (sigmaBlock 6 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) (sigmaBlock 7 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 7 (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) m) (sigmaBlock 8 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 8 (round 7 (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) m) m) (sigmaBlock 9 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 9 (round 8 (round 7 (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) m) m) m) (sigmaBlock 10 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 10 (round 9 (round 8 (round 7 (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) m) m) m) m) (sigmaBlock 11 m) _) ?_
  dsimp only
  rfl

theorem compressFast_eq (h : Digest64) (m : Block) (tLo tHi : UInt64) (isLast : Bool) :
    compressFast h.w0 h.w1 h.w2 h.w3 h.w4 h.w5 h.w6 h.w7
      m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
      m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15 tLo tHi isLast =
      compress h m tLo tHi isLast := by
  unfold compressFast
  exact compressFastK_eq h m tLo tHi isLast Digest64.mk

private theorem byteSlice_eq_byteOrZero_extract (bytes : ByteArray) (base effLen i : Nat)
    (hBound : base + effLen ≤ bytes.size) :
    byteSlice bytes base effLen i hBound = byteOrZero (bytes.extract base (base + effLen)) i := by
  unfold byteSlice byteOrZero
  have hsize : (bytes.extract base (base + effLen)).size = effLen := by
    rw [ByteArray.size_extract]; omega
  by_cases hi : i < effLen
  · have hi' : i < (bytes.extract base (base + effLen)).size := by omega
    simp only [hi, hi', ↓reduceDIte]
    rw [ByteArray.getElem_extract]
  · have hi' : ¬ i < (bytes.extract base (base + effLen)).size := by omega
    simp only [hi, hi', ↓reduceDIte]

private theorem word64SliceFull_eq_word64_extract (bytes : ByteArray) (base effLen i : Nat)
    (hBound : base + effLen ≤ bytes.size) (h8 : i + 8 ≤ effLen) :
    word64SliceFull bytes (base + i) (by omega) = word64 (bytes.extract base (base + effLen)) i := by
  unfold word64SliceFull word64
  have hbyte : ∀ (k : Nat) (hk : k < 8),
      bytes[base + i + k]'(by omega) = byteOrZero (bytes.extract base (base + effLen)) (i + k) := by
    intro k hk
    rw [← byteSlice_eq_byteOrZero_extract bytes base effLen (i + k) hBound]
    unfold byteSlice
    have hlt : i + k < effLen := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1; omega
  have h0 : bytes[base + i]'(by omega) = byteOrZero (bytes.extract base (base + effLen)) i := by
    simpa using hbyte 0 (by omega)
  rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

private theorem word64Slice_eq_word64_extract (bytes : ByteArray) (base effLen i : Nat)
    (hBound : base + effLen ≤ bytes.size) :
    word64Slice bytes base effLen i hBound = word64 (bytes.extract base (base + effLen)) i := by
  unfold word64Slice
  split
  · next h8 => exact word64SliceFull_eq_word64_extract bytes base effLen i hBound h8
  · unfold word64
    simp only [byteSlice_eq_byteOrZero_extract bytes base effLen _ hBound]

private theorem compressSliceBlockUnboxed_eq (h : Digest64) (bytes : ByteArray)
    (base effLen off : Nat) (hBound : base + effLen ≤ bytes.size)
    (tLo tHi : UInt64) (isLast : Bool) :
    compressSliceBlockUnboxed h.w0 h.w1 h.w2 h.w3 h.w4 h.w5 h.w6 h.w7
        bytes base effLen off hBound tLo tHi isLast =
      compress h (bytesBlock (bytes.extract base (base + effLen)) off) tLo tHi isLast := by
  unfold compressSliceBlockUnboxed
  let m : Block := bytesBlock (bytes.extract base (base + effLen)) off
  have hm := compressFast_eq h m tLo tHi isLast
  dsimp only [m, bytesBlock] at hm
  simp only [word64Slice_eq_word64_extract bytes base effLen _ hBound]
  exact hm

private theorem chainAndFinalizeLeaf_eq (bytes : ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size) :
    ∀ (n : Nat) (h : Digest64) (tLo tHi : UInt64) (startIdx : Nat)
      (hOff : 128 * startIdx + 128 * n ≤ effLen),
      chainAndFinalizeLeaf bytes base effLen hBound
          h.w0 h.w1 h.w2 h.w3 h.w4 h.w5 h.w6 h.w7 tLo tHi (128 * startIdx) n hOff =
        let (hPre, tLoPre, tHiPre) :=
          chainBlocks h (fun i => bytesBlock (bytes.extract base (base + effLen)) (128 * i))
            tLo tHi startIdx n
        let (tLoF, tHiF) := addCounter tLoPre tHiPre (effLen - 128 * (startIdx + n)).toUInt64
        compress hPre (bytesBlock (bytes.extract base (base + effLen)) (128 * (startIdx + n)))
          tLoF tHiF true
  | 0, h, tLo, tHi, startIdx, _ => by
    unfold chainAndFinalizeLeaf chainBlocks addCounter
    simp only [Nat.add_zero]
    exact compressSliceBlockUnboxed_eq h bytes base effLen (128 * startIdx) hBound _ _ true
  | n + 1, h, tLo, tHi, startIdx, hOff => by
    unfold chainAndFinalizeLeaf chainBlocks addCounter
    dsimp only
    let tLo' := tLo + 128
    let tHi' := if tLo' < tLo then tHi + 1 else tHi
    let m : Block := bytesBlock (bytes.extract base (base + effLen)) (128 * startIdx)
    have hw : ∀ (k : Nat) (hk : k + 8 ≤ 128),
        word64SliceFull bytes (base + 128 * startIdx + k) (by omega) =
          word64 (bytes.extract base (base + effLen)) (128 * startIdx + k) := by
      intro k hk
      have hidx : base + 128 * startIdx + k = base + (128 * startIdx + k) := by omega
      have h1 := word64SliceFull_eq_word64_extract bytes base effLen (128 * startIdx + k) hBound (by omega)
      simpa [hidx] using h1
    have hw0 : word64SliceFull bytes (base + 128 * startIdx) (by omega) =
        word64 (bytes.extract base (base + effLen)) (128 * startIdx) := by
      simpa using hw 0 (by omega)
    rw [hw0, hw 8 (by omega), hw 16 (by omega), hw 24 (by omega),
      hw 32 (by omega), hw 40 (by omega), hw 48 (by omega), hw 56 (by omega),
      hw 64 (by omega), hw 72 (by omega), hw 80 (by omega), hw 88 (by omega),
      hw 96 (by omega), hw 104 (by omega), hw 112 (by omega), hw 120 (by omega)]
    have hk := compressFastK_eq h m tLo' tHi' false
      (fun h0' h1' h2' h3' h4' h5' h6' h7' =>
        chainAndFinalizeLeaf bytes base effLen hBound
          h0' h1' h2' h3' h4' h5' h6' h7' tLo' tHi' (128 * startIdx + 128) n (by omega))
    refine Eq.trans hk ?_
    have hNextOff : 128 * startIdx + 128 = 128 * (startIdx + 1) := by omega
    have hNextSum : startIdx + (n + 1) = (startIdx + 1) + n := by omega
    have hCongr : ∀ (o1 o2 : Nat) (h1 : o1 + 128 * n ≤ effLen) (h2 : o2 + 128 * n ≤ effLen),
        o1 = o2 →
        ∀ a0 a1 a2 a3 a4 a5 a6 a7,
        chainAndFinalizeLeaf bytes base effLen hBound a0 a1 a2 a3 a4 a5 a6 a7 tLo' tHi' o1 n h1 =
        chainAndFinalizeLeaf bytes base effLen hBound a0 a1 a2 a3 a4 a5 a6 a7 tLo' tHi' o2 n h2 := by
      rintro o1 _ h1 h2 rfl a0 a1 a2 a3 a4 a5 a6 a7; rfl
    refine Eq.trans (hCongr (128 * startIdx + 128) (128 * (startIdx + 1)) _ (by omega) hNextOff _ _ _ _ _ _ _ _) ?_
    have hih := chainAndFinalizeLeaf_eq bytes base effLen hBound n
      (compress h m tLo' tHi' false) tLo' tHi' (startIdx + 1) (by omega)
    dsimp only [m] at hih
    simpa only [hNextSum, addCounter, tLo', tHi'] using hih

private theorem u64_reassemble (w : UInt64) :
    w.toUInt8.toUInt64
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth]
  have hi64 : i < 64 := hi
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
      BitVec.getLsbD_eq_getElem, hi64]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i - 8 < 8 by omega, show i < 24 by omega, show i < 32 by omega,
        show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
        show 8 + (i - 8) = i by omega, show i - 8 < 64 by omega, hi64,
        BitVec.getLsbD_eq_getElem]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega,
          show i < 56 by omega, show 16 + (i - 16) = i by omega, hi64,
          BitVec.getLsbD_eq_getElem]
      · by_cases h4 : i < 32
        · simp [h1, h2, h3, h4, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show i - 24 < 8 by omega, show i < 40 by omega, show i < 48 by omega,
            show i < 56 by omega, show 24 + (i - 24) = i by omega, hi64,
            BitVec.getLsbD_eq_getElem]
        · by_cases h5 : i < 40
          · simp [h1, h2, h3, h4, h5, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show ¬ (i - 24 < 8) by omega, show i - 32 < 8 by omega, show i < 48 by omega,
              show i < 56 by omega, show 32 + (i - 32) = i by omega, hi64,
              BitVec.getLsbD_eq_getElem]
          · by_cases h6 : i < 48
            · simp [h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                show ¬ (i - 32 < 8) by omega, show i - 40 < 8 by omega, show i < 56 by omega,
                show 40 + (i - 40) = i by omega, hi64, BitVec.getLsbD_eq_getElem]
            · by_cases h7 : i < 56
              · simp [h1, h2, h3, h4, h5, h6, h7, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega, hi64,
                  BitVec.getLsbD_eq_getElem]
              · simp [h1, h2, h3, h4, h5, h6, h7, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show ¬ (i - 48 < 8) by omega, show i - 56 < 8 by omega,
                  show 56 + (i - 56) = i by omega, hi64, BitVec.getLsbD_eq_getElem]

private theorem u32_pair_reassemble (a b : UInt32) :
    a.toUInt8.toUInt64
      ||| ((a >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((a >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((a >>> 24).toUInt8.toUInt64 <<< 24)
      ||| (b.toUInt8.toUInt64 <<< 32)
      ||| ((b >>> 8).toUInt8.toUInt64 <<< 40)
      ||| ((b >>> 16).toUInt8.toUInt64 <<< 48)
      ||| ((b >>> 24).toUInt8.toUInt64 <<< 56) = a.toUInt64 ||| (b.toUInt64 <<< 32) := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_toUInt64, UInt32.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth]
  have hi64 : i < 64 := hi
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i - 8 < 8 by omega, show i < 24 by omega, show i < 32 by omega,
        show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
        show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega,
          show i < 56 by omega, show 16 + (i - 16) = i by omega]
      · by_cases h4 : i < 32
        · simp [h1, h2, h3, h4, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show i - 24 < 8 by omega, show i < 40 by omega, show i < 48 by omega,
            show i < 56 by omega, show 24 + (i - 24) = i by omega]
        · have haFalse : a.toBitVec.getLsbD i = false := by
            rw [BitVec.getLsbD]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toBitVec.isLt
              (Nat.pow_le_pow_right (by omega) (by omega)))
          by_cases h5 : i < 40
          · simp [h1, h2, h3, h4, h5, haFalse, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show ¬ (i - 24 < 8) by omega, show i - 32 < 8 by omega, show i - 32 < 32 by omega,
              show i < 48 by omega, show i < 56 by omega]
          · by_cases h6 : i < 48
            · simp [h1, h2, h3, h4, h5, h6, haFalse, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                show ¬ (i - 32 < 8) by omega, show i - 32 < 32 by omega,
                show i - 40 < 8 by omega, show i < 56 by omega, show 8 + (i - 40) = i - 32 by omega]
            · by_cases h7 : i < 56
              · simp [h1, h2, h3, h4, h5, h6, h7, haFalse, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show i - 32 < 32 by omega,
                  show ¬ (i - 40 < 8) by omega, show i - 48 < 8 by omega,
                  show 16 + (i - 48) = i - 32 by omega]
              · simp [h1, h2, h3, h4, h5, h6, h7, haFalse, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show i - 32 < 32 by omega,
                  show ¬ (i - 40 < 8) by omega, show ¬ (i - 48 < 8) by omega,
                  show i - 56 < 8 by omega, show 24 + (i - 56) = i - 32 by omega]

private theorem byteOrZero_push (bs : ByteArray) (b : UInt8) (i : Nat) :
    byteOrZero (bs.push b) i =
      if i < bs.size then byteOrZero bs i
      else if i = bs.size then b else 0 := by
  unfold byteOrZero
  by_cases hlt : i < bs.size
  · have hlt' : i < (bs.push b).size := by rw [ByteArray.size_push]; omega
    simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]
    change (bs.data.push b)[i]'hlt' = bs.data[i]'hlt
    exact Array.getElem_push_lt hlt
  · by_cases heq : i = bs.size
    · subst heq
      have hlt' : bs.size < (bs.push b).size := by rw [ByteArray.size_push]; omega
      simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]
      change (bs.data.push b)[bs.size]'hlt' = b
      exact Array.getElem_push_eq
    · have hge : ¬ i < (bs.push b).size := by rw [ByteArray.size_push]; omega
      simp only [hlt, heq, hge, ↓reduceDIte, ↓reduceIte]

private theorem size_emptyWithCapacity_16 : (ByteArray.emptyWithCapacity 16).size = 0 := rfl

private theorem word64_leafSalt_0 (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    word64 (leafSalt idx len isRoot) 0 = idx := by
  have h : ∀ (idx : UInt64) (len b : UInt32),
      word64 (pushWord32 (pushWord32 (pushWord64 (ByteArray.emptyWithCapacity 16) idx) len) b) 0 = idx := by
    intro idx len b
    unfold word64 pushWord32 pushWord64
    simp only [byteOrZero_push, ByteArray.size_push, size_emptyWithCapacity_16, Nat.reduceAdd,
      Nat.reduceLT, ↓reduceIte]
    exact u64_reassemble idx
  unfold leafSalt
  exact h idx len (if isRoot then 1 else 0)

private theorem word64_leafSalt_8 (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    word64 (leafSalt idx len isRoot) 8 =
      len.toUInt64 ||| ((if isRoot then (1 : UInt64) else 0) <<< 32) := by
  have h : ∀ (idx : UInt64) (len b : UInt32),
      word64 (pushWord32 (pushWord32 (pushWord64 (ByteArray.emptyWithCapacity 16) idx) len) b) 8 =
        len.toUInt64 ||| (b.toUInt64 <<< 32) := by
    intro idx len b
    unfold word64 pushWord32 pushWord64
    simp only [byteOrZero_push, ByteArray.size_push, size_emptyWithCapacity_16, Nat.reduceAdd,
      Nat.reduceLT, ↓reduceIte]
    exact u32_pair_reassemble len b
  unfold leafSalt
  rw [h]
  cases isRoot <;> rfl

private theorem word64_nodeSalt_0 (isRoot : Bool) :
    word64 (nodeSalt isRoot) 0 = if isRoot then 1 else 0 := by
  cases isRoot <;> rfl

private theorem word64_nodeSalt_8 (isRoot : Bool) :
    word64 (nodeSalt isRoot) 8 = 0 := by
  cases isRoot <;> rfl

private theorem leafInit_eq (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    (⟨h0Init512, iv1, iv2, iv3, iv4 ^^^ idx,
      iv5 ^^^ (len.toUInt64 ||| ((if isRoot then (1 : UInt64) else 0) <<< 32)),
      h6Leaf, h7Leaf⟩ : Digest64) =
      initState512 (leafSalt idx len isRoot) DomainTag.ixB2mLeaf.personal := by
  unfold initState512 initState
  rw [word64_leafSalt_0, word64_leafSalt_8]
  rfl

private theorem nodeInit_eq (isRoot : Bool) :
    (⟨h0Init512, iv1, iv2, iv3, iv4 ^^^ (if isRoot then 1 else 0), iv5, h6Node, h7Node⟩ : Digest64) =
      initState512 (nodeSalt isRoot) DomainTag.ixB2mNode.personal := by
  unfold initState512 initState
  rw [word64_nodeSalt_0, word64_nodeSalt_8]
  cases isRoot <;> rfl

private theorem hashLeafSliceFast_eq (bytes : ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size) (idx : UInt64) (isRoot : Bool) :
    hashLeafSliceFast bytes base effLen hBound idx isRoot =
      hashLeaf (bytes.extract base (base + effLen)) idx isRoot := by
  have hsize : (bytes.extract base (base + effLen)).size = effLen := by
    rw [ByteArray.size_extract]; omega
  unfold hashLeafSliceFast hashLeaf hashWithSaltPersonal hashWithInit hashBlocksFrom
  rw [hsize]
  dsimp only
  generalize hInit : (⟨h0Init512, iv1, iv2, iv3, iv4 ^^^ idx,
      iv5 ^^^ (effLen.toUInt32.toUInt64 ||| ((if isRoot = true then (1 : UInt64) else 0) <<< 32)),
      h6Leaf, h7Leaf⟩ : Digest64) = h0
  have hInitEq : h0 = initState512 (leafSalt idx effLen.toUInt32 isRoot) DomainTag.ixB2mLeaf.personal :=
    hInit ▸ leafInit_eq idx effLen.toUInt32 isRoot
  rw [← hInitEq]
  split
  · have h0w : h0.w0 = h0Init512 ∧ h0.w1 = iv1 ∧ h0.w2 = iv2 ∧ h0.w3 = iv3 ∧
        h0.w4 = (iv4 ^^^ idx) ∧
        h0.w5 = (iv5 ^^^ (effLen.toUInt32.toUInt64 ||| ((if isRoot = true then (1 : UInt64) else 0) <<< 32))) ∧
        h0.w6 = h6Leaf ∧ h0.w7 = h7Leaf := by
      rw [← hInit]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← h0w.1, ← h0w.2.1, ← h0w.2.2.1, ← h0w.2.2.2.1, ← h0w.2.2.2.2.1, ← h0w.2.2.2.2.2.1,
      ← h0w.2.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.2]
    have hz := compressFast_eq h0 Block.zero 0 0 true
    dsimp only [Block.zero] at hz
    exact hz
  · next hne =>
    have h0w : h0.w0 = h0Init512 ∧ h0.w1 = iv1 ∧ h0.w2 = iv2 ∧ h0.w3 = iv3 ∧
        h0.w4 = (iv4 ^^^ idx) ∧
        h0.w5 = (iv5 ^^^ (effLen.toUInt32.toUInt64 ||| ((if isRoot = true then (1 : UInt64) else 0) <<< 32))) ∧
        h0.w6 = h6Leaf ∧ h0.w7 = h7Leaf := by
      rw [← hInit]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    split
    · next hle128 =>
      have hdiv0 : (effLen - 1) / 128 = 0 := by omega
      rw [hdiv0]
      unfold chainBlocks addCounter
      simp only [Nat.mul_zero, Nat.sub_zero, UInt64.zero_add]
      have hNotLt : ¬ (effLen.toUInt64 < (0 : UInt64)) := by
        intro hlt
        exact absurd hlt (by simp [UInt64.lt_iff_toNat_lt])
      simp only [hNotLt, ↓reduceIte]
      rw [← h0w.1, ← h0w.2.1, ← h0w.2.2.1, ← h0w.2.2.2.1, ← h0w.2.2.2.2.1, ← h0w.2.2.2.2.2.1,
        ← h0w.2.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.2]
      exact compressSliceBlockUnboxed_eq h0 bytes base effLen 0 hBound effLen.toUInt64 0 true
    · rw [← h0w.1, ← h0w.2.1, ← h0w.2.2.1, ← h0w.2.2.2.1, ← h0w.2.2.2.2.1, ← h0w.2.2.2.2.2.1,
        ← h0w.2.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.2]
      have hcf := chainAndFinalizeLeaf_eq bytes base effLen hBound ((effLen - 1) / 128) h0 0 0 0 (by omega)
      simpa only [Nat.mul_zero, Nat.zero_add] using hcf

private theorem hashNodeFast_eq (left right : Digest64) (isRoot : Bool) :
    hashNodeFast left right isRoot = hashNode left right isRoot := by
  unfold hashNodeFast hashNode hashPair64WithSaltPersonal hashPair64WithInit
  dsimp only
  generalize hInit : (⟨h0Init512, iv1, iv2, iv3,
      iv4 ^^^ (if isRoot = true then 1 else 0), iv5, h6Node, h7Node⟩ : Digest64) = h0
  have hInitEq : h0 = initState512 (nodeSalt isRoot) DomainTag.ixB2mNode.personal :=
    hInit ▸ nodeInit_eq isRoot
  rw [← hInitEq]
  have h0w : h0.w0 = h0Init512 ∧ h0.w1 = iv1 ∧ h0.w2 = iv2 ∧ h0.w3 = iv3 ∧
      h0.w4 = (iv4 ^^^ (if isRoot = true then 1 else 0)) ∧ h0.w5 = iv5 ∧
      h0.w6 = h6Node ∧ h0.w7 = h7Node := by
    rw [← hInit]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← h0w.1, ← h0w.2.1, ← h0w.2.2.1, ← h0w.2.2.2.1, ← h0w.2.2.2.2.1, ← h0w.2.2.2.2.2.1,
    ← h0w.2.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.2]
  exact compressFast_eq h0 (pair64Block left right) 128 0 true

private theorem extract_extract (bytes : ByteArray) (base len start clen : Nat)
    (hBound : base + len ≤ bytes.size) (hSub : start + clen ≤ len) :
    (bytes.extract base (base + len)).extract start (start + clen) =
      bytes.extract (base + start) (base + start + clen) := by
  apply ByteArray.ext
  apply Array.ext
  · change ((bytes.extract base (base + len)).extract start (start + clen)).size =
      (bytes.extract (base + start) (base + start + clen)).size
    rw [ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
    omega
  · intro i hi1 hi2
    have h1 : i < ((bytes.extract base (base + len)).extract start (start + clen)).size := hi1
    have h2 : i < (bytes.extract (base + start) (base + start + clen)).size := hi2
    change ((bytes.extract base (base + len)).extract start (start + clen))[i]'h1 =
      (bytes.extract (base + start) (base + start + clen))[i]'h2
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract, ByteArray.getElem_extract]
    congr 1; omega

private theorem rootSubtreeSliceFast_eq (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) :
    ∀ (fuel startChunk count : Nat) (isRoot : Bool) (ob : ByteArray),
      (startChunk * chunkSize < len ∨ (len = 0 ∧ startChunk = 0)) →
      startChunk + count ≤ chunkCount len →
      rootSubtreeSliceFast bytes base len hBound startChunk count isRoot fuel =
        (hashSubtree (bytes.extract base (base + len)) startChunk count isRoot ob fuel).1
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, startChunk, count, isRoot, ob, hsc, hcc => by
    unfold rootSubtreeSliceFast hashSubtree
    have hsize : (bytes.extract base (base + len)).size = len := by
      rw [ByteArray.size_extract]; omega
    split
    · have hSub : startChunk * chunkSize + chunkLen len startChunk ≤ len := by
        unfold chunkLen
        split
        · rcases hsc with h | ⟨_, h0⟩
          · omega
          · subst h0; simp
        · dsimp only
          split
          · omega
          · split <;> omega
      simp only [hSub, ↓reduceDIte, hsize, hashLeafSliceFast_eq]
      rw [extract_extract bytes base len (startChunk * chunkSize) (chunkLen len startChunk) hBound hSub]
    · rename_i hgt1
      have hgt : 2 ≤ count := by omega
      have hlenPos : 0 < len := by
        by_cases h0 : len = 0
        · subst h0; simp [chunkCount] at hcc; omega
        · omega
      have hsplitPos : 0 < leftSplit count := by
        unfold leftSplit
        have h1 : ¬ count ≤ 1 := by omega
        simp only [h1, ↓reduceIte]
        have haux : ∀ f p, 0 < p → 0 < largestPow2LtAux f p count := by
          intro f
          induction f with
          | zero => intro p hp; exact hp
          | succ f ih =>
            intro p hp
            unfold largestPow2LtAux
            split
            · exact ih (p * 2) (by omega)
            · exact hp
        exact haux 64 1 (by omega)
      have hsplitLt : leftSplit count < count := by
        unfold leftSplit
        have h1 : ¬ count ≤ 1 := by omega
        simp only [h1, ↓reduceIte]
        have haux : ∀ f p, p < count → largestPow2LtAux f p count < count := by
          intro f
          induction f with
          | zero => intro p hp; exact hp
          | succ f ih =>
            intro p hp
            unfold largestPow2LtAux
            split
            · rename_i hlt; exact ih (p * 2) hlt
            · exact hp
        exact haux 64 1 (by omega)
      have hRightStart : (startChunk + leftSplit count) * chunkSize < len := by
        have hltCC : startChunk + leftSplit count < chunkCount len := by omega
        unfold chunkCount at hltCC
        have hne : len ≠ 0 := by omega
        simp only [hne, ↓reduceIte, chunkSize] at hltCC ⊢
        omega
      dsimp only
      let ob0 := ob ++ ByteArray.mk (Array.replicate nodePairSize 0)
      have hL := rootSubtreeSliceFast_eq bytes base len hBound fuel startChunk (leftSplit count) false ob0 hsc (by omega)
      have hR := rootSubtreeSliceFast_eq bytes base len hBound fuel (startChunk + leftSplit count) (count - leftSplit count) false
        (hashSubtree (bytes.extract base (base + len)) startChunk (leftSplit count) false ob0 fuel).2
        (Or.inl hRightStart) (by omega)
      rw [hL, hR, hashNodeFast_eq]

theorem rootSliceFast_eq (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) :
    rootSliceFast bytes base len hBound = root (bytes.extract base (base + len)) := by
  have hsize : (bytes.extract base (base + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  unfold rootSliceFast root hashAndOutboard
  rw [hsize]
  split
  · rename_i hle
    have hcc : chunkCount len = 1 := by
      unfold chunkCount
      simp only [chunkSize] at hle ⊢
      split <;> omega
    rw [hcc]
    unfold hashSubtree
    simp only [Nat.le_refl, ↓reduceIte, Nat.zero_mul, hsize]
    have hclen : chunkLen len 0 = len := by
      unfold chunkLen
      by_cases h0 : len = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        by_cases hge : chunkSize ≤ len
        · have heq : len = chunkSize := by omega
          simp [heq]
        · have hpos : 0 < len := by omega
          simp [hge, hpos]
    rw [hclen, Nat.zero_add, hashLeafSliceFast_eq]
    have hext : (bytes.extract base (base + len)).extract 0 len = bytes.extract base (base + len) := by
      have h1 := extract_extract bytes base len 0 len hBound (by omega)
      simpa using h1
    rw [hext]
    rfl
  · rename_i hgt
    exact rootSubtreeSliceFast_eq bytes base len hBound (chunkCount len + 1) 0 (chunkCount len) true _
      (by left; simp [chunkSize]; omega) (by simp)

theorem digestToBytesFast_eq (d : Digest64) :
    digestToBytesFast d = d.toBytes := by
  unfold digestToBytesFast Digest64.toBytes
  rfl

theorem b2m16SliceFast_eq (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) :
    b2m16SliceFast bytes base len hBound = ⟨(root (bytes.extract base (base + len))).toBytes⟩ := by
  unfold b2m16SliceFast
  rw [digestToBytesFast_eq, rootSliceFast_eq]

theorem b2m16PureFast_eq (bytes : ByteArray) :
    b2m16PureFast bytes = ⟨(root bytes).toBytes⟩ := by
  unfold b2m16PureFast
  rw [b2m16SliceFast_eq]
  simp only [Nat.zero_add]
  have hext : bytes.extract 0 bytes.size = bytes := by
    apply ByteArray.ext
    apply Array.ext
    · change (bytes.extract 0 bytes.size).size = bytes.size
      rw [ByteArray.size_extract]; simp
    · intro i hi1 hi2
      have h1 : i < (bytes.extract 0 bytes.size).size := hi1
      change (bytes.extract 0 bytes.size)[i]'h1 = bytes[i]'hi2
      rw [ByteArray.getElem_extract]
      simp
  rw [hext]

end Ix.Address.B2M16Fast
