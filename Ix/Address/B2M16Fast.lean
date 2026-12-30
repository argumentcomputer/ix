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
import all IxCK.Address.Core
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

/-! ## Unboxed `USize` + `ByteArray.uget` Slice Word Readers -/

private theorem usize_size_ge : 4294967296 ≤ USize.size := by
  cases System.Platform.numBits_eq with
  | inl h => simp [USize.size, h]
  | inr h => simp [USize.size, h]

private theorem usize_size_le_u64 : USize.size ≤ UInt64.size := by
  cases System.Platform.numBits_eq with
  | inl h => simp [USize.size, UInt64.size, h]
  | inr h => simp [USize.size, UInt64.size, h]

/-- Tagged-scalar upper bound for the unboxed `USize` fast path (`2^62` on 64-bit,
`2^30` on 32-bit): guarantees the entry guard compiles to a single scalar
comparison without touching GMP bignums (`USize.size = 2^64`). -/
private def maxFastEnd : Nat := USize.size / 4

private theorem maxFastEnd_lt_usize : maxFastEnd < USize.size := by
  have := usize_size_ge
  unfold maxFastEnd
  omega

private theorem usize_ext {a b : USize} (h : a.toNat = b.toNat) : a = b :=
  USize.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem usize_toNat_ofNat_lt {n : Nat} (h : n < USize.size) :
    n.toUSize.toNat = n := by
  change (OfNat.ofNat n : USize).toNat = n
  rw [USize.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

private theorem usize_lit_toNat (k : Nat) (hk : k < 256) :
    (OfNat.ofNat k : USize).toNat = k := by
  have hsz := usize_size_ge
  rw [USize.toNat_ofNat]
  exact Nat.mod_eq_of_lt (show k < USize.size by omega)

private theorem usize_toNat_add_lt {a b : USize} (h : a.toNat + b.toNat < USize.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt h]

private theorem usize_add_lit_toNat {p : USize} (k : Nat) (hk : k < 256)
    (h : p.toNat + k < USize.size) :
    (p + OfNat.ofNat k).toNat = p.toNat + k := by
  have hkt := usize_lit_toNat k hk
  rw [USize.toNat_add, hkt, Nat.mod_eq_of_lt h]

private theorem usize_toNat_sub_le {a b : USize} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  USize.toNat_sub_of_le a b (USize.le_iff_toNat_le.mpr h)

private theorem usize_toNat_shiftRight_7 (a : USize) :
    (a >>> 7).toNat = a.toNat / 128 := by
  rw [USize.toNat_shiftRight]
  have h7 : (7 : USize).toNat = 7 := usize_lit_toNat 7 (by omega)
  have hmod : 7 % System.Platform.numBits = 7 := by
    cases System.Platform.numBits_eq <;> simp_all
  rw [h7, hmod, Nat.shiftRight_eq_div_pow]

/-- Branchless unboxed `USize` 8-byte little-endian `UInt64` load at `bytes[p .. p + 8)`
using `ByteArray.uget`. Emits 8 consecutive `uint8_t` loads with zero `lean_is_scalar`
or `lean_nat_add` checks so `clang -O3` fuses them into a single unaligned `movq`. -/
@[inline] private def word64SliceFullU (bytes : @& ByteArray) (p : USize)
    (hp : p.toNat + 8 ≤ bytes.size) (hU : p.toNat + 7 < USize.size) : UInt64 :=
  (bytes.uget p (by omega)).toUInt64
    ||| ((bytes.uget (p + 1) (by rw [usize_add_lit_toNat 1 (by omega) (by omega)]; omega)).toUInt64 <<< 8)
    ||| ((bytes.uget (p + 2) (by rw [usize_add_lit_toNat 2 (by omega) (by omega)]; omega)).toUInt64 <<< 16)
    ||| ((bytes.uget (p + 3) (by rw [usize_add_lit_toNat 3 (by omega) (by omega)]; omega)).toUInt64 <<< 24)
    ||| ((bytes.uget (p + 4) (by rw [usize_add_lit_toNat 4 (by omega) (by omega)]; omega)).toUInt64 <<< 32)
    ||| ((bytes.uget (p + 5) (by rw [usize_add_lit_toNat 5 (by omega) (by omega)]; omega)).toUInt64 <<< 40)
    ||| ((bytes.uget (p + 6) (by rw [usize_add_lit_toNat 6 (by omega) (by omega)]; omega)).toUInt64 <<< 48)
    ||| ((bytes.uget (p + 7) (by rw [usize_add_lit_toNat 7 (by omega) (by omega)]; omega)).toUInt64 <<< 56)

/-- Unboxed `USize` reader for the single partial trailing word (`1 ≤ rem ≤ 7` bytes).
Kept `@[noinline]` so `compressSliceBlockU` stays compact in L1i. -/
@[noinline] private def word64SliceTailU (bytes : @& ByteArray) (p rem : USize)
    (hp : p.toNat + rem.toNat ≤ bytes.size) (hU : p.toNat + rem.toNat < USize.size)
    (h1 : 0 < rem.toNat) (h7 : rem.toNat < 8) : UInt64 :=
  let b0 := (bytes.uget p (by omega)).toUInt64
  let b1 :=
    if h : (1 : USize) < rem then
      have hlt : 1 < rem.toNat := by
        have := USize.lt_iff_toNat_lt.mp h; rw [usize_lit_toNat 1 (by omega)] at this; exact this
      (bytes.uget (p + 1) (by rw [usize_add_lit_toNat 1 (by omega) (by omega)]; omega)).toUInt64 <<< 8
    else 0
  let b2 :=
    if h : (2 : USize) < rem then
      have hlt : 2 < rem.toNat := by
        have := USize.lt_iff_toNat_lt.mp h; rw [usize_lit_toNat 2 (by omega)] at this; exact this
      (bytes.uget (p + 2) (by rw [usize_add_lit_toNat 2 (by omega) (by omega)]; omega)).toUInt64 <<< 16
    else 0
  let b3 :=
    if h : (3 : USize) < rem then
      have hlt : 3 < rem.toNat := by
        have := USize.lt_iff_toNat_lt.mp h; rw [usize_lit_toNat 3 (by omega)] at this; exact this
      (bytes.uget (p + 3) (by rw [usize_add_lit_toNat 3 (by omega) (by omega)]; omega)).toUInt64 <<< 24
    else 0
  let b4 :=
    if h : (4 : USize) < rem then
      have hlt : 4 < rem.toNat := by
        have := USize.lt_iff_toNat_lt.mp h; rw [usize_lit_toNat 4 (by omega)] at this; exact this
      (bytes.uget (p + 4) (by rw [usize_add_lit_toNat 4 (by omega) (by omega)]; omega)).toUInt64 <<< 32
    else 0
  let b5 :=
    if h : (5 : USize) < rem then
      have hlt : 5 < rem.toNat := by
        have := USize.lt_iff_toNat_lt.mp h; rw [usize_lit_toNat 5 (by omega)] at this; exact this
      (bytes.uget (p + 5) (by rw [usize_add_lit_toNat 5 (by omega) (by omega)]; omega)).toUInt64 <<< 40
    else 0
  let b6 :=
    if h : (6 : USize) < rem then
      have hlt : 6 < rem.toNat := by
        have := USize.lt_iff_toNat_lt.mp h; rw [usize_lit_toNat 6 (by omega)] at this; exact this
      (bytes.uget (p + 6) (by rw [usize_add_lit_toNat 6 (by omega) (by omega)]; omega)).toUInt64 <<< 48
    else 0
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6

/-- Unboxed `USize` 8-byte word reader at offset `k` within `bytes[p .. p + rem)`,
returning `0` immediately when `rem ≤ k`, a fused 8-byte `word64SliceFullU` load
when `k + 8 ≤ rem`, and `word64SliceTailU` on the at-most-one partial tail word. -/
@[inline] private def word64SliceRemU (bytes : @& ByteArray) (p rem k : USize)
    (hp : p.toNat + rem.toNat ≤ bytes.size) (hU : p.toNat + rem.toNat < USize.size) : UInt64 :=
  if hlt : k < rem then
    have hkLt : k.toNat < rem.toNat := USize.lt_iff_toNat_lt.mp hlt
    let pk : USize := p + k
    have hpk : pk.toNat = p.toNat + k.toNat := usize_toNat_add_lt (by omega)
    let left : USize := rem - k
    have hleft : left.toNat = rem.toNat - k.toNat := usize_toNat_sub_le (by omega)
    if h8 : (8 : USize) ≤ left then
      have h8le : 8 ≤ left.toNat := by
        have := USize.le_iff_toNat_le.mp h8; rw [usize_lit_toNat 8 (by omega)] at this; exact this
      word64SliceFullU bytes pk (by omega) (by omega)
    else
      have hlt8 : left.toNat < 8 := by
        have := mt USize.le_iff_toNat_le.mpr h8; rw [usize_lit_toNat 8 (by omega)] at this; omega
      word64SliceTailU bytes pk left (by omega) (by omega) (by omega) hlt8
  else 0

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

/-- Unboxed `USize` compression of one final/partial 128-byte block from
`bytes[p .. p + rem)`. Kept `@[noinline]` so `chainAndFinalizeLeafU` and
`hashLeafSliceFast` stay compact in L1i and tail-call into `compressFast`. -/
@[noinline] private def compressSliceBlockU
    (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) (bytes : @& ByteArray) (p rem : USize)
    (hp : p.toNat + rem.toNat ≤ bytes.size) (hU : p.toNat + rem.toNat < USize.size)
    (tLo tHi : UInt64) (isLast : Bool) : Digest64 :=
  compressFast h0 h1 h2 h3 h4 h5 h6 h7
    (word64SliceRemU bytes p rem 0 hp hU)
    (word64SliceRemU bytes p rem 8 hp hU)
    (word64SliceRemU bytes p rem 16 hp hU)
    (word64SliceRemU bytes p rem 24 hp hU)
    (word64SliceRemU bytes p rem 32 hp hU)
    (word64SliceRemU bytes p rem 40 hp hU)
    (word64SliceRemU bytes p rem 48 hp hU)
    (word64SliceRemU bytes p rem 56 hp hU)
    (word64SliceRemU bytes p rem 64 hp hU)
    (word64SliceRemU bytes p rem 72 hp hU)
    (word64SliceRemU bytes p rem 80 hp hU)
    (word64SliceRemU bytes p rem 88 hp hU)
    (word64SliceRemU bytes p rem 96 hp hU)
    (word64SliceRemU bytes p rem 104 hp hU)
    (word64SliceRemU bytes p rem 112 hp hU)
    (word64SliceRemU bytes p rem 120 hp hU)
    tLo tHi isLast

/-- Fully unboxed `USize` + `UInt64` tail-recursive loop chaining `n` full
128-byte blocks via `word64SliceFullU` (`ByteArray.uget`) and finalizing the
trailing block via `compressSliceBlockU`. Zero `Nat` indices, zero `lean_is_scalar`
checks, zero `lean_nat_add` fallbacks, and zero `tHi` carry branches (`tHi = 0`). -/
private def chainAndFinalizeLeafU (bytes : @& ByteArray) (endU : USize)
    (hEnd : endU.toNat ≤ bytes.size) (hEndU : endU.toNat < USize.size)
    (h0 h1 h2 h3 h4 h5 h6 h7 tLo : UInt64) (p n : USize)
    (hBound : p.toNat + 128 * n.toNat ≤ endU.toNat)
    (hTLo : tLo.toNat + (endU.toNat - p.toNat) < UInt64.size) : Digest64 :=
  if hn : n = 0 then
    let rem : USize := endU - p
    have hrem : rem.toNat = endU.toNat - p.toNat := usize_toNat_sub_le (by omega)
    let tLoF := tLo + rem.toUInt64
    compressSliceBlockU h0 h1 h2 h3 h4 h5 h6 h7 bytes p rem
      (by omega) (by omega) tLoF 0 true
  else
    have hnPos : 0 < n.toNat :=
      match Nat.eq_zero_or_pos n.toNat with
      | .inl h0 => absurd (usize_ext (by rw [h0, usize_lit_toNat 0 (by omega)])) hn
      | .inr hpos => hpos
    have h128 : p.toNat + 128 ≤ endU.toNat := by omega
    let tLo' := tLo + 128
    have htLo' : tLo'.toNat = tLo.toNat + 128 := by
      have h128t : (128 : UInt64).toNat = 128 := by decide
      rw [UInt64.toNat_add, h128t]
      exact Nat.mod_eq_of_lt (show tLo.toNat + 128 < UInt64.size by omega)
    compressFastK h0 h1 h2 h3 h4 h5 h6 h7
      (word64SliceFullU bytes p (by omega) (by omega))
      (word64SliceFullU bytes (p + 8)
        (by rw [usize_add_lit_toNat 8 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 8 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 16)
        (by rw [usize_add_lit_toNat 16 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 16 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 24)
        (by rw [usize_add_lit_toNat 24 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 24 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 32)
        (by rw [usize_add_lit_toNat 32 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 32 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 40)
        (by rw [usize_add_lit_toNat 40 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 40 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 48)
        (by rw [usize_add_lit_toNat 48 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 48 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 56)
        (by rw [usize_add_lit_toNat 56 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 56 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 64)
        (by rw [usize_add_lit_toNat 64 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 64 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 72)
        (by rw [usize_add_lit_toNat 72 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 72 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 80)
        (by rw [usize_add_lit_toNat 80 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 80 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 88)
        (by rw [usize_add_lit_toNat 88 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 88 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 96)
        (by rw [usize_add_lit_toNat 96 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 96 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 104)
        (by rw [usize_add_lit_toNat 104 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 104 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 112)
        (by rw [usize_add_lit_toNat 112 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 112 (by omega) (by omega)]; omega))
      (word64SliceFullU bytes (p + 120)
        (by rw [usize_add_lit_toNat 120 (by omega) (by omega)]; omega)
        (by rw [usize_add_lit_toNat 120 (by omega) (by omega)]; omega))
      tLo' 0 false fun h0' h1' h2' h3' h4' h5' h6' h7' =>
    have hp' : (p + 128).toNat = p.toNat + 128 :=
      usize_add_lit_toNat 128 (by omega) (by omega)
    have hn' : (n - 1).toNat = n.toNat - 1 := by
      have h1t : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by omega)
      rw [usize_toNat_sub_le (by omega), h1t]
    chainAndFinalizeLeafU bytes endU hEnd hEndU
      h0' h1' h2' h3' h4' h5' h6' h7' tLo' (p + 128) (n - 1)
      (by omega) (by omega)
termination_by n.toNat
decreasing_by omega

/-- Cold `Nat`-indexed fallback for slices with `base + effLen ≥ maxFastEnd`
(unreachable on 64-bit platforms where `maxFastEnd = 2^62`). -/
@[noinline] private def hashLeafSliceSlow (bytes : @& ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size) (h4 h5 : UInt64) : Digest64 :=
  if effLen ≤ 128 then
    compressSliceBlockUnboxed h0Init512 iv1 iv2 iv3 h4 h5 h6Leaf h7Leaf
      bytes base effLen 0 hBound effLen.toUInt64 0 true
  else
    let numFull := (effLen - 1) / 128
    chainAndFinalizeLeaf bytes base effLen hBound
      h0Init512 iv1 iv2 iv3 h4 h5 h6Leaf h7Leaf 0 0 0 numFull (by omega)

/-- Hash one `B2M16` leaf chunk directly from `bytes[base .. base + effLen)` with zero
chunk extraction, zero salt/personal `ByteArray` allocation, and fully unboxed `USize`
block chaining. -/
private def hashLeafSliceFast (bytes : @& ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size) (idx : UInt64) (isRoot : Bool) : Digest64 :=
  let p5 : UInt64 := effLen.toUInt32.toUInt64 ||| ((if isRoot then (1 : UInt64) else 0) <<< 32)
  let h4 := iv4 ^^^ idx
  let h5 := iv5 ^^^ p5
  if h0 : effLen = 0 then
    compressFast h0Init512 iv1 iv2 iv3 h4 h5 h6Leaf h7Leaf
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 true
  else if hU : base + effLen < maxFastEnd then
    have hEndLt : base + effLen < USize.size := Nat.lt_trans hU maxFastEnd_lt_usize
    have hU64 : effLen < UInt64.size := Nat.lt_of_lt_of_le (by omega) usize_size_le_u64
    let baseU : USize := base.toUSize
    let lenU : USize := effLen.toUSize
    have hbaseU : baseU.toNat = base := usize_toNat_ofNat_lt (by omega)
    have hlenU : lenU.toNat = effLen := usize_toNat_ofNat_lt (by omega)
    if h128 : lenU ≤ 128 then
      compressSliceBlockU h0Init512 iv1 iv2 iv3 h4 h5 h6Leaf h7Leaf
        bytes baseU lenU (by omega) (by omega) lenU.toUInt64 0 true
    else
      have hgt128 : 128 < effLen := by
        have := mt USize.le_iff_toNat_le.mpr h128
        rw [usize_lit_toNat 128 (by omega)] at this; omega
      let endU : USize := baseU + lenU
      have hendU : endU.toNat = base + effLen := by
        rw [usize_toNat_add_lt (by omega), hbaseU, hlenU]
      let numFullU : USize := (lenU - 1) >>> 7
      have hnumU : numFullU.toNat = (effLen - 1) / 128 := by
        have h1t : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by omega)
        rw [usize_toNat_shiftRight_7, usize_toNat_sub_le (by omega), hlenU, h1t]
      chainAndFinalizeLeafU bytes endU (by omega) (by omega)
        h0Init512 iv1 iv2 iv3 h4 h5 h6Leaf h7Leaf 0 baseU numFullU
        (by omega) (by change 0 + (endU.toNat - baseU.toNat) < UInt64.size; omega)
  else
    hashLeafSliceSlow bytes base effLen hBound h4 h5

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

/-- Zero-allocation comparison of a `Digest64` against a 64-byte `ByteArray`
via 8 unboxed `USize` `UInt64` word loads (`ByteArray.uget`, zero `ByteArray.push` / allocation). -/
@[inline] private def digestEqBytes64 (d : @& Digest64) (h : @& ByteArray)
    (hsz : h.size = 64) : Bool :=
  have hUSz : 64 < USize.size := Nat.lt_of_lt_of_le (by decide) usize_size_ge
  d.w0 == word64SliceFullU h 0 (by rw [usize_lit_toNat 0 (by omega)]; omega)
    (by rw [usize_lit_toNat 0 (by omega)]; omega) &&
  d.w1 == word64SliceFullU h 8 (by rw [usize_lit_toNat 8 (by omega)]; omega)
    (by rw [usize_lit_toNat 8 (by omega)]; omega) &&
  d.w2 == word64SliceFullU h 16 (by rw [usize_lit_toNat 16 (by omega)]; omega)
    (by rw [usize_lit_toNat 16 (by omega)]; omega) &&
  d.w3 == word64SliceFullU h 24 (by rw [usize_lit_toNat 24 (by omega)]; omega)
    (by rw [usize_lit_toNat 24 (by omega)]; omega) &&
  d.w4 == word64SliceFullU h 32 (by rw [usize_lit_toNat 32 (by omega)]; omega)
    (by rw [usize_lit_toNat 32 (by omega)]; omega) &&
  d.w5 == word64SliceFullU h 40 (by rw [usize_lit_toNat 40 (by omega)]; omega)
    (by rw [usize_lit_toNat 40 (by omega)]; omega) &&
  d.w6 == word64SliceFullU h 48 (by rw [usize_lit_toNat 48 (by omega)]; omega)
    (by rw [usize_lit_toNat 48 (by omega)]; omega) &&
  d.w7 == word64SliceFullU h 56 (by rw [usize_lit_toNat 56 (by omega)]; omega)
    (by rw [usize_lit_toNat 56 (by omega)]; omega)

/-- Zero-allocation comparison of a `Digest64` against an `Address` via 8 unboxed
`UInt64` comparisons (zero `digestToBytesFast` / 64× `ByteArray.push`). -/
@[inline] def digestEqAddr (d : @& Digest64) (expected : @& Address) : Bool :=
  if h64 : expected.hash.size == 64 then
    digestEqBytes64 d expected.hash (eq_of_beq h64)
  else false

/-- Zero-allocation `B2M16` slice hash check against `expected`: hashes
`backing[base .. base + len)` via `rootSliceFast` and compares its 8 unboxed
`UInt64` words directly against `expected.hash` without allocating a 64-byte
`ByteArray`. -/
@[inline] def b2m16SliceEqAddr (backing : @& ByteArray) (base len : Nat)
    (expected : @& Address) : Bool :=
  if h64 : expected.hash.size == 64 then
    let d :=
      if hBound : base + len ≤ backing.size then
        rootSliceFast backing base len hBound
      else if hBase : base ≤ backing.size then
        rootSliceFast backing base (backing.size - base) (by omega)
      else
        rootSliceFast backing 0 0 (by omega)
    digestEqBytes64 d expected.hash (eq_of_beq h64)
  else false

/-- Zero-allocation `B2M16` whole-`ByteArray` hash check against `expected`. -/
@[inline] def b2m16EqAddr (bytes : @& ByteArray) (expected : @& Address) : Bool :=
  if h64 : expected.hash.size == 64 then
    digestEqBytes64 (rootSliceFast bytes 0 bytes.size (by omega)) expected.hash (eq_of_beq h64)
  else false

/-- Zero-allocation `B2M16` Merkle leaf hash (`0x00 || a.hash`, 65 bytes):
packs the 9 message words directly from `a.hash`'s 8 `UInt64` words in registers
via unboxed `USize` `ByteArray.uget` loads and executes a single unboxed
`BLAKE2b-512` compression. -/
def hashLeafAddrFast (a : @& Address) : Digest64 :=
  if h64 : a.hash.size == 64 then
    let h := a.hash
    have hsz : h.size = 64 := eq_of_beq h64
    have hUSz : 64 < USize.size := Nat.lt_of_lt_of_le (by decide) usize_size_ge
    let w0 := word64SliceFullU h 0 (by rw [usize_lit_toNat 0 (by omega)]; omega)
      (by rw [usize_lit_toNat 0 (by omega)]; omega)
    let w1 := word64SliceFullU h 8 (by rw [usize_lit_toNat 8 (by omega)]; omega)
      (by rw [usize_lit_toNat 8 (by omega)]; omega)
    let w2 := word64SliceFullU h 16 (by rw [usize_lit_toNat 16 (by omega)]; omega)
      (by rw [usize_lit_toNat 16 (by omega)]; omega)
    let w3 := word64SliceFullU h 24 (by rw [usize_lit_toNat 24 (by omega)]; omega)
      (by rw [usize_lit_toNat 24 (by omega)]; omega)
    let w4 := word64SliceFullU h 32 (by rw [usize_lit_toNat 32 (by omega)]; omega)
      (by rw [usize_lit_toNat 32 (by omega)]; omega)
    let w5 := word64SliceFullU h 40 (by rw [usize_lit_toNat 40 (by omega)]; omega)
      (by rw [usize_lit_toNat 40 (by omega)]; omega)
    let w6 := word64SliceFullU h 48 (by rw [usize_lit_toNat 48 (by omega)]; omega)
      (by rw [usize_lit_toNat 48 (by omega)]; omega)
    let w7 := word64SliceFullU h 56 (by rw [usize_lit_toNat 56 (by omega)]; omega)
      (by rw [usize_lit_toNat 56 (by omega)]; omega)
    let p5 : UInt64 := (65 : UInt64) ||| ((1 : UInt64) <<< 32)
    compressFast h0Init512 iv1 iv2 iv3 iv4 (iv5 ^^^ p5) h6Leaf h7Leaf
      (w0 <<< 8)
      ((w0 >>> 56) ||| (w1 <<< 8))
      ((w1 >>> 56) ||| (w2 <<< 8))
      ((w2 >>> 56) ||| (w3 <<< 8))
      ((w3 >>> 56) ||| (w4 <<< 8))
      ((w4 >>> 56) ||| (w5 <<< 8))
      ((w5 >>> 56) ||| (w6 <<< 8))
      ((w6 >>> 56) ||| (w7 <<< 8))
      (w7 >>> 56)
      0 0 0 0 0 0 0
      65 0 true
  else
    let buf := ByteArray.mk #[0] ++ a.hash
    rootSliceFast buf 0 buf.size (by omega)

/-- Zero-allocation `B2M16` Merkle internal node hash (`0x01 || l || r`, 129 bytes):
chains two unboxed `BLAKE2b-512` compressions directly from `l.w0..w7` and `r.w0..w7`
kept entirely in `UInt64` registers (zero `ByteArray` concatenation or allocation). -/
def hashNodeDigestFast (l r : @& Digest64) : Digest64 :=
  let p5 : UInt64 := (129 : UInt64) ||| ((1 : UInt64) <<< 32)
  compressFastK h0Init512 iv1 iv2 iv3 iv4 (iv5 ^^^ p5) h6Leaf h7Leaf
    ((1 : UInt64) ||| (l.w0 <<< 8))
    ((l.w0 >>> 56) ||| (l.w1 <<< 8))
    ((l.w1 >>> 56) ||| (l.w2 <<< 8))
    ((l.w2 >>> 56) ||| (l.w3 <<< 8))
    ((l.w3 >>> 56) ||| (l.w4 <<< 8))
    ((l.w4 >>> 56) ||| (l.w5 <<< 8))
    ((l.w5 >>> 56) ||| (l.w6 <<< 8))
    ((l.w6 >>> 56) ||| (l.w7 <<< 8))
    ((l.w7 >>> 56) ||| (r.w0 <<< 8))
    ((r.w0 >>> 56) ||| (r.w1 <<< 8))
    ((r.w1 >>> 56) ||| (r.w2 <<< 8))
    ((r.w2 >>> 56) ||| (r.w3 <<< 8))
    ((r.w3 >>> 56) ||| (r.w4 <<< 8))
    ((r.w4 >>> 56) ||| (r.w5 <<< 8))
    ((r.w5 >>> 56) ||| (r.w6 <<< 8))
    ((r.w6 >>> 56) ||| (r.w7 <<< 8))
    128 0 false fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  compressFast h0 h1 h2 h3 h4 h5 h6 h7
    (r.w7 >>> 56) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    129 0 true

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

private theorem byteArray_uget_eq (bytes : ByteArray) (i : USize) (h : i.toNat < bytes.size) :
    bytes.uget i h = bytes[i.toNat]'h := rfl

private theorem byteArray_uget_add_lit (bytes : ByteArray) (p : USize) (k : Nat)
    (hk : k < 256) (hp : p.toNat + k < bytes.size) (hU : p.toNat + k < USize.size)
    (h : (p + OfNat.ofNat k).toNat < bytes.size) :
    bytes.uget (p + OfNat.ofNat k) h = bytes[p.toNat + k]'hp := by
  rw [byteArray_uget_eq]
  have heq : (p + OfNat.ofNat k).toNat = p.toNat + k := usize_add_lit_toNat k hk hU
  congr 1

private theorem word64SliceFullU_eq (bytes : ByteArray) (p : USize)
    (hp : p.toNat + 8 ≤ bytes.size) (hU : p.toNat + 7 < USize.size) :
    word64SliceFullU bytes p hp hU = word64SliceFull bytes p.toNat hp := by
  unfold word64SliceFullU word64SliceFull
  rw [byteArray_uget_eq,
    byteArray_uget_add_lit bytes p 1 (by omega) (by omega) (by omega),
    byteArray_uget_add_lit bytes p 2 (by omega) (by omega) (by omega),
    byteArray_uget_add_lit bytes p 3 (by omega) (by omega) (by omega),
    byteArray_uget_add_lit bytes p 4 (by omega) (by omega) (by omega),
    byteArray_uget_add_lit bytes p 5 (by omega) (by omega) (by omega),
    byteArray_uget_add_lit bytes p 6 (by omega) (by omega) (by omega),
    byteArray_uget_add_lit bytes p 7 (by omega) (by omega) (by omega)]

private theorem word64SliceFullU_lit_eq (bytes : ByteArray) (k : Nat) (hk : k < 256)
    (hp : (OfNat.ofNat k : USize).toNat + 8 ≤ bytes.size)
    (hU : (OfNat.ofNat k : USize).toNat + 7 < USize.size)
    (hp' : k + 8 ≤ bytes.size) :
    word64SliceFullU bytes (OfNat.ofNat k) hp hU = word64SliceFull bytes k hp' := by
  rw [word64SliceFullU_eq]
  have heq := usize_lit_toNat k hk
  congr 1

private theorem u64_zero_u8_shl (s : UInt64) : ((0 : UInt8).toUInt64 <<< s) = 0 := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi; simp

private theorem word64SliceTailU_eq (bytes : ByteArray) (base effLen off : Nat)
    (hBound : base + effLen ≤ bytes.size) (p rem : USize)
    (hp : p.toNat + rem.toNat ≤ bytes.size) (hU : p.toNat + rem.toNat < USize.size)
    (h1 : 0 < rem.toNat) (h7 : rem.toNat < 8)
    (hpEq : p.toNat = base + off) (hremEq : rem.toNat = effLen - off) :
    word64SliceTailU bytes p rem hp hU h1 h7 = word64Slice bytes base effLen off hBound := by
  unfold word64SliceTailU word64Slice
  have hNot8 : ¬ off + 8 ≤ effLen := by omega
  simp only [hNot8, ↓reduceDIte]
  have hb : ∀ (j : Nat) (hj : j < 7) (s : UInt64),
      (if h : (OfNat.ofNat j : USize) < rem then
         (bytes.uget (p + OfNat.ofNat j) (by
           have := USize.lt_iff_toNat_lt.mp h
           rw [usize_lit_toNat j (by omega)] at this
           rw [usize_add_lit_toNat j (by omega) (by omega)]; omega)).toUInt64 <<< s
       else 0) =
      (byteSlice bytes base effLen (off + j) hBound).toUInt64 <<< s := by
    intro j hj s
    unfold byteSlice
    have hjt := usize_lit_toNat j (by omega)
    by_cases hlt : off + j < effLen
    · have hltU : (OfNat.ofNat j : USize) < rem := USize.lt_iff_toNat_lt.mpr (by rw [hjt]; omega)
      simp only [hltU, hlt, ↓reduceDIte]
      rw [byteArray_uget_add_lit bytes p j (by omega) (by omega) (by omega)]
      have hidx : p.toNat + j = base + (off + j) := by omega
      simp only [hidx]
    · have hltU : ¬ (OfNat.ofNat j : USize) < rem := fun h =>
        hlt (by have := USize.lt_iff_toNat_lt.mp h; rw [hjt] at this; omega)
      simp only [hltU, hlt, ↓reduceDIte]
      exact (u64_zero_u8_shl s).symm
  have hb0 : (bytes.uget p (by omega)).toUInt64 =
      (byteSlice bytes base effLen off hBound).toUInt64 := by
    unfold byteSlice
    have hlt : off < effLen := by omega
    simp only [hlt, ↓reduceDIte]
    rw [byteArray_uget_eq]
    congr 2
  have hb7 : (byteSlice bytes base effLen (off + 7) hBound).toUInt64 <<< 56 = 0 := by
    unfold byteSlice
    have hlt : ¬ off + 7 < effLen := by omega
    simp only [hlt, ↓reduceDIte]
    exact u64_zero_u8_shl 56
  rw [hb0, hb7, UInt64.or_zero,
    hb 1 (by omega) 8, hb 2 (by omega) 16, hb 3 (by omega) 24,
    hb 4 (by omega) 32, hb 5 (by omega) 40, hb 6 (by omega) 48]

private theorem word64SliceRemU_eq (bytes : ByteArray) (base effLen off : Nat)
    (hBound : base + effLen ≤ bytes.size) (p rem k : USize)
    (hp : p.toNat + rem.toNat ≤ bytes.size) (hU : p.toNat + rem.toNat < USize.size)
    (hpEq : p.toNat = base + off) (hremEq : rem.toNat = effLen - off) :
    word64SliceRemU bytes p rem k hp hU = word64Slice bytes base effLen (off + k.toNat) hBound := by
  unfold word64SliceRemU
  by_cases hlt : k < rem
  · simp only [hlt, ↓reduceDIte]
    have hkLt : k.toNat < rem.toNat := USize.lt_iff_toNat_lt.mp hlt
    have hpk : (p + k).toNat = base + (off + k.toNat) := by
      rw [usize_toNat_add_lt (by omega)]; omega
    have hleft : (rem - k).toNat = effLen - (off + k.toNat) := by
      rw [usize_toNat_sub_le (by omega)]; omega
    by_cases h8 : (8 : USize) ≤ rem - k
    · simp only [h8, ↓reduceDIte]
      have h8le : 8 ≤ (rem - k).toNat := by
        have := USize.le_iff_toNat_le.mp h8; rw [usize_lit_toNat 8 (by omega)] at this; exact this
      have h8eff : off + k.toNat + 8 ≤ effLen := by omega
      rw [word64SliceFullU_eq]
      unfold word64Slice
      simp only [h8eff, ↓reduceDIte]
      congr 1
    · simp only [h8, ↓reduceDIte]
      exact word64SliceTailU_eq bytes base effLen (off + k.toNat) hBound (p + k) (rem - k)
        _ _ _ _ hpk hleft
  · simp only [hlt, ↓reduceDIte]
    have hge : rem.toNat ≤ k.toNat := by
      have := mt USize.lt_iff_toNat_lt.mpr hlt; omega
    unfold word64Slice
    have hNot8 : ¬ off + k.toNat + 8 ≤ effLen := by omega
    simp only [hNot8, ↓reduceDIte]
    have hbz : ∀ j : Nat, byteSlice bytes base effLen (off + k.toNat + j) hBound = 0 := by
      intro j; unfold byteSlice
      have hnj : ¬ off + k.toNat + j < effLen := by omega
      simp only [hnj, ↓reduceDIte]
    have hbz0 : byteSlice bytes base effLen (off + k.toNat) hBound = 0 := by
      simpa using hbz 0
    rw [hbz0, hbz 1, hbz 2, hbz 3, hbz 4, hbz 5, hbz 6, hbz 7]
    simp only [u64_zero_u8_shl, UInt64.or_zero]
    rfl

private theorem compressSliceBlockU_eq_unboxed (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
    (bytes : ByteArray) (base effLen off : Nat) (hBound : base + effLen ≤ bytes.size)
    (p rem : USize) (hp : p.toNat + rem.toNat ≤ bytes.size)
    (hU : p.toNat + rem.toNat < USize.size)
    (hpEq : p.toNat = base + off) (hremEq : rem.toNat = effLen - off)
    (tLo tHi : UInt64) (isLast : Bool) :
    compressSliceBlockU h0 h1 h2 h3 h4 h5 h6 h7 bytes p rem hp hU tLo tHi isLast =
      compressSliceBlockUnboxed h0 h1 h2 h3 h4 h5 h6 h7 bytes base effLen off hBound tLo tHi isLast := by
  unfold compressSliceBlockU compressSliceBlockUnboxed
  have hw : ∀ (k : Nat) (hk : k < 256),
      word64SliceRemU bytes p rem (OfNat.ofNat k) hp hU =
        word64Slice bytes base effLen (off + k) hBound := by
    intro k hk
    rw [word64SliceRemU_eq bytes base effLen off hBound p rem (OfNat.ofNat k) hp hU hpEq hremEq,
      usize_lit_toNat k hk]
  have hw0 : word64SliceRemU bytes p rem 0 hp hU = word64Slice bytes base effLen off hBound := by
    simpa using hw 0 (by omega)
  rw [hw0, hw 8 (by omega), hw 16 (by omega), hw 24 (by omega),
    hw 32 (by omega), hw 40 (by omega), hw 48 (by omega), hw 56 (by omega),
    hw 64 (by omega), hw 72 (by omega), hw 80 (by omega), hw 88 (by omega),
    hw 96 (by omega), hw 104 (by omega), hw 112 (by omega), hw 120 (by omega)]

private theorem u64_add_not_lt {a b : UInt64} (h : a.toNat + b.toNat < UInt64.size) :
    ¬ (a + b < a) := by
  intro hlt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt h] at hlt
  omega

private theorem usize_toUInt64_toNat (x : USize) : x.toUInt64.toNat = x.toNat := by
  have hle := usize_size_le_u64
  have hlt : x.toNat < UInt64.size := Nat.lt_of_lt_of_le (USize.toNat_lt_size x) hle
  rw [USize.toNat_toUInt64]

private theorem usize_toUInt64_eq_toNat_toUInt64 (x : USize) :
    x.toUInt64 = x.toNat.toUInt64 := by
  apply u64_ext
  rw [usize_toUInt64_toNat]
  have hle := usize_size_le_u64
  have hlt : x.toNat < UInt64.size := Nat.lt_of_lt_of_le (USize.toNat_lt_size x) hle
  change x.toNat = (OfNat.ofNat x.toNat : UInt64).toNat
  rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem chainAndFinalizeLeafU_eq (bytes : ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size) (endU : USize)
    (hEnd : endU.toNat ≤ bytes.size) (hEndU : endU.toNat < USize.size)
    (hEndEq : endU.toNat = base + effLen) :
    ∀ (k : Nat) (h0 h1 h2 h3 h4 h5 h6 h7 tLo : UInt64) (p n : USize) (off : Nat),
      n.toNat = k → p.toNat = base + off →
      ∀ (hOffU : p.toNat + 128 * n.toNat ≤ endU.toNat)
        (hOffN : off + 128 * k ≤ effLen)
        (hTLo : tLo.toNat + (endU.toNat - p.toNat) < UInt64.size),
      chainAndFinalizeLeafU bytes endU hEnd hEndU
          h0 h1 h2 h3 h4 h5 h6 h7 tLo p n hOffU hTLo =
        chainAndFinalizeLeaf bytes base effLen hBound
          h0 h1 h2 h3 h4 h5 h6 h7 tLo 0 off k hOffN
  | 0, h0, h1, h2, h3, h4, h5, h6, h7, tLo, p, n, off, hnk, hpEq, hOffU, hOffN, hTLo => by
    have hn0 : n = 0 := usize_ext (by rw [hnk, usize_lit_toNat 0 (by omega)])
    rw [chainAndFinalizeLeafU]
    simp only [hn0, ↓reduceDIte]
    unfold chainAndFinalizeLeaf
    dsimp only
    have hremEq : (endU - p).toNat = effLen - off := by
      rw [usize_toNat_sub_le (by omega)]; omega
    have hremU64 : (endU - p).toUInt64 = (effLen - off).toUInt64 := by
      rw [usize_toUInt64_eq_toNat_toUInt64, hremEq]
    have hNoCarry : ¬ (tLo + (effLen - off).toUInt64 < tLo) := by
      apply u64_add_not_lt
      have hle : (effLen - off).toUInt64.toNat = effLen - off := by
        rw [← hremU64, usize_toUInt64_toNat, hremEq]
      omega
    simp only [hremU64, hNoCarry, ↓reduceIte]
    exact compressSliceBlockU_eq_unboxed h0 h1 h2 h3 h4 h5 h6 h7 bytes base effLen off hBound
      p (endU - p) _ _ hpEq hremEq (tLo + (effLen - off).toUInt64) 0 true
  | k + 1, h0, h1, h2, h3, h4, h5, h6, h7, tLo, p, n, off, hnk, hpEq, hOffU, hOffN, hTLo => by
    have hnNe : n ≠ 0 := fun h => by
      have : n.toNat = 0 := by rw [h]; exact usize_lit_toNat 0 (by omega)
      omega
    rw [chainAndFinalizeLeafU]
    simp only [hnNe, ↓reduceDIte]
    unfold chainAndFinalizeLeaf
    dsimp only
    have h128t : (128 : UInt64).toNat = 128 := by decide
    have hNoCarry : ¬ (tLo + 128 < tLo) := u64_add_not_lt (by omega)
    simp only [hNoCarry, ↓reduceIte]
    have hw : ∀ (j : Nat) (hj : j ≤ 120)
        (hp1 : (p + OfNat.ofNat j).toNat + 8 ≤ bytes.size)
        (hU1 : (p + OfNat.ofNat j).toNat + 7 < USize.size),
        word64SliceFullU bytes (p + OfNat.ofNat j) hp1 hU1 =
          word64SliceFull bytes (base + off + j) (by omega) := by
      intro j hj hp1 hU1
      rw [word64SliceFullU_eq]
      have heq : (p + OfNat.ofNat j).toNat = base + off + j := by
        rw [usize_add_lit_toNat j (by omega) (by omega)]; omega
      congr 1
    have hw0 : word64SliceFullU bytes p (by omega) (by omega) =
        word64SliceFull bytes (base + off) (by omega) := by
      rw [word64SliceFullU_eq]; congr 1
    rw [hw0, hw 8 (by omega), hw 16 (by omega), hw 24 (by omega),
      hw 32 (by omega), hw 40 (by omega), hw 48 (by omega), hw 56 (by omega),
      hw 64 (by omega), hw 72 (by omega), hw 80 (by omega), hw 88 (by omega),
      hw 96 (by omega), hw 104 (by omega), hw 112 (by omega), hw 120 (by omega)]
    congr 1
    funext h0' h1' h2' h3' h4' h5' h6' h7'
    have hp' : (p + 128).toNat = base + (off + 128) := by
      rw [usize_add_lit_toNat 128 (by omega) (by omega)]; omega
    have hn' : (n - 1).toNat = k := by
      have h1t : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by omega)
      rw [usize_toNat_sub_le (by omega), h1t]; omega
    exact chainAndFinalizeLeafU_eq bytes base effLen hBound endU hEnd hEndU hEndEq
      k h0' h1' h2' h3' h4' h5' h6' h7' (tLo + 128) (p + 128) (n - 1) (off + 128)
      hn' hp' (by omega) (by omega) (by
        have htLo' : (tLo + 128).toNat = tLo.toNat + 128 := by
          rw [UInt64.toNat_add, h128t]
          exact Nat.mod_eq_of_lt (show tLo.toNat + 128 < UInt64.size by omega)
        omega)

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
    · next hU =>
      have hEndLt : base + effLen < USize.size := Nat.lt_trans hU maxFastEnd_lt_usize
      have hbaseU : base.toUSize.toNat = base := usize_toNat_ofNat_lt (by omega)
      have hlenU : effLen.toUSize.toNat = effLen := usize_toNat_ofNat_lt (by omega)
      have h128t := usize_lit_toNat 128 (by omega)
      split
      · next h128 =>
        have hle128 : effLen ≤ 128 := by
          have := USize.le_iff_toNat_le.mp h128; rw [usize_lit_toNat 128 (by omega)] at this; omega
        have hdiv0 : (effLen - 1) / 128 = 0 := by omega
        rw [hdiv0]
        unfold chainBlocks addCounter
        simp only [Nat.mul_zero, Nat.sub_zero, UInt64.zero_add]
        have hNotLt : ¬ (effLen.toUInt64 < (0 : UInt64)) := by
          intro hlt; exact absurd hlt (by simp [UInt64.lt_iff_toNat_lt])
        simp only [hNotLt, ↓reduceIte]
        have hlenU64 : effLen.toUSize.toUInt64 = effLen.toUInt64 := by
          rw [usize_toUInt64_eq_toNat_toUInt64, hlenU]
        rw [hlenU64, ← h0w.1, ← h0w.2.1, ← h0w.2.2.1, ← h0w.2.2.2.1, ← h0w.2.2.2.2.1,
          ← h0w.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.2]
        rw [compressSliceBlockU_eq_unboxed _ _ _ _ _ _ _ _ bytes base effLen 0 hBound
          base.toUSize effLen.toUSize _ _ (by omega) (by omega)]
        exact compressSliceBlockUnboxed_eq h0 bytes base effLen 0 hBound effLen.toUInt64 0 true
      · next hgt128U =>
        have hgt128 : 128 < effLen := by
          have := mt USize.le_iff_toNat_le.mpr hgt128U
          rw [usize_lit_toNat 128 (by omega)] at this; omega
        rw [← h0w.1, ← h0w.2.1, ← h0w.2.2.1, ← h0w.2.2.2.1, ← h0w.2.2.2.2.1,
          ← h0w.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.2]
        have hendU : (base.toUSize + effLen.toUSize).toNat = base + effLen := by
          rw [usize_toNat_add_lt (by omega), hbaseU, hlenU]
        have hnumU : ((effLen.toUSize - 1) >>> 7).toNat = (effLen - 1) / 128 := by
          have h1t : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by omega)
          rw [usize_toNat_shiftRight_7, usize_toNat_sub_le (by omega), hlenU, h1t]
        rw [chainAndFinalizeLeafU_eq bytes base effLen hBound (base.toUSize + effLen.toUSize)
          _ _ hendU ((effLen - 1) / 128) _ _ _ _ _ _ _ _ 0 base.toUSize ((effLen.toUSize - 1) >>> 7) 0
          hnumU (by omega) _ (by omega)]
        have hcf := chainAndFinalizeLeaf_eq bytes base effLen hBound ((effLen - 1) / 128) h0 0 0 0 (by omega)
        simpa only [Nat.mul_zero, Nat.zero_add] using hcf
    · unfold hashLeafSliceSlow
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

/-! ## Zero-Allocation Digest Equality & Merkle Proofs -/

private theorem size_emptyWithCapacity_64 : (ByteArray.emptyWithCapacity 64).size = 0 := rfl

private theorem size_pushWord64 (b : ByteArray) (w : UInt64) :
    (pushWord64 b w).size = b.size + 8 := by
  unfold pushWord64
  simp only [ByteArray.size_push]

private theorem byteOrZero_pushWord64 (b : ByteArray) (w : UInt64) (i : Nat) :
    byteOrZero (pushWord64 b w) i =
      if i < b.size then byteOrZero b i
      else if i = b.size then w.toUInt8
      else if i = b.size + 1 then (w >>> 8).toUInt8
      else if i = b.size + 2 then (w >>> 16).toUInt8
      else if i = b.size + 3 then (w >>> 24).toUInt8
      else if i = b.size + 4 then (w >>> 32).toUInt8
      else if i = b.size + 5 then (w >>> 40).toUInt8
      else if i = b.size + 6 then (w >>> 48).toUInt8
      else if i = b.size + 7 then (w >>> 56).toUInt8
      else 0 := by
  unfold pushWord64
  simp only [byteOrZero_push, ByteArray.size_push, Nat.add_assoc]
  by_cases hlt : i < b.size
  · simp only [hlt, show i < b.size + 1 by omega, show i < b.size + 2 by omega,
      show i < b.size + 3 by omega, show i < b.size + 4 by omega,
      show i < b.size + 5 by omega, show i < b.size + 6 by omega,
      show i < b.size + 7 by omega, ↓reduceIte]
  · by_cases h0 : i = b.size
    · subst h0
      simp only [hlt, show b.size < b.size + 1 by omega, show b.size < b.size + 2 by omega,
        show b.size < b.size + 3 by omega, show b.size < b.size + 4 by omega,
        show b.size < b.size + 5 by omega, show b.size < b.size + 6 by omega,
        show b.size < b.size + 7 by omega, ↓reduceIte]
    · by_cases h1 : i = b.size + 1
      · subst h1
        simp only [hlt, h0, show ¬ b.size + 1 < b.size + 1 by omega,
          show b.size + 1 < b.size + 2 by omega, show b.size + 1 < b.size + 3 by omega,
          show b.size + 1 < b.size + 4 by omega, show b.size + 1 < b.size + 5 by omega,
          show b.size + 1 < b.size + 6 by omega, show b.size + 1 < b.size + 7 by omega,
          ↓reduceIte]
      · by_cases h2 : i = b.size + 2
        · subst h2
          simp only [hlt, h0, h1, show ¬ b.size + 2 < b.size + 2 by omega,
            show b.size + 2 < b.size + 3 by omega, show b.size + 2 < b.size + 4 by omega,
            show b.size + 2 < b.size + 5 by omega, show b.size + 2 < b.size + 6 by omega,
            show b.size + 2 < b.size + 7 by omega, ↓reduceIte]
        · by_cases h3 : i = b.size + 3
          · subst h3
            simp only [hlt, h0, h1, h2, show ¬ b.size + 3 < b.size + 3 by omega,
              show b.size + 3 < b.size + 4 by omega, show b.size + 3 < b.size + 5 by omega,
              show b.size + 3 < b.size + 6 by omega, show b.size + 3 < b.size + 7 by omega,
              ↓reduceIte]
          · by_cases h4 : i = b.size + 4
            · subst h4
              simp only [hlt, h0, h1, h2, h3, show ¬ b.size + 4 < b.size + 4 by omega,
                show b.size + 4 < b.size + 5 by omega, show b.size + 4 < b.size + 6 by omega,
                show b.size + 4 < b.size + 7 by omega, ↓reduceIte]
            · by_cases h5 : i = b.size + 5
              · subst h5
                simp only [hlt, h0, h1, h2, h3, h4, show ¬ b.size + 5 < b.size + 5 by omega,
                  show b.size + 5 < b.size + 6 by omega, show b.size + 5 < b.size + 7 by omega,
                  ↓reduceIte]
              · by_cases h6 : i = b.size + 6
                · subst h6
                  simp only [hlt, h0, h1, h2, h3, h4, h5, show ¬ b.size + 6 < b.size + 6 by omega,
                    show b.size + 6 < b.size + 7 by omega, ↓reduceIte]
                · by_cases h7 : i = b.size + 7
                  · subst h7
                    simp only [hlt, h0, h1, h2, h3, h4, h5, h6,
                      show ¬ b.size + 7 < b.size + 7 by omega, ↓reduceIte]
                  · simp only [hlt, h0, h1, h2, h3, h4, h5, h6, h7,
                      show ¬ i < b.size + 7 by omega, ↓reduceIte]

private theorem digest_toBytes_size (d : Digest64) : d.toBytes.size = 64 := by
  rw [← digestToBytesFast_eq]
  unfold digestToBytesFast
  simp only [size_pushWord64, size_emptyWithCapacity_64]

private theorem byteOrZero_eq_getElem (b : ByteArray) (i : Nat) (hi : i < b.size) :
    byteOrZero b i = b[i]'hi := by
  unfold byteOrZero; simp only [hi, ↓reduceDIte]

private theorem word64SliceFull_eq_word64 (b : ByteArray) (p : Nat) (hp : p + 8 ≤ b.size) :
    word64SliceFull b p hp = word64 b p := by
  unfold word64SliceFull word64
  rw [← byteOrZero_eq_getElem b p (by omega),
    ← byteOrZero_eq_getElem b (p + 1) (by omega),
    ← byteOrZero_eq_getElem b (p + 2) (by omega),
    ← byteOrZero_eq_getElem b (p + 3) (by omega),
    ← byteOrZero_eq_getElem b (p + 4) (by omega),
    ← byteOrZero_eq_getElem b (p + 5) (by omega),
    ← byteOrZero_eq_getElem b (p + 6) (by omega),
    ← byteOrZero_eq_getElem b (p + 7) (by omega)]

private theorem u8_getLsbD_ge8 (b : UInt8) (k : Nat) (hk : 8 ≤ k) :
    b.toBitVec.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toBitVec.isLt
    (Nat.pow_le_pow_right (by omega) hk))

private theorem u64_getLsbD_ge64 (w : UInt64) (k : Nat) (hk : 64 ≤ k) :
    w.toBitVec.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toBitVec.isLt
    (Nat.pow_le_pow_right (by omega) hk))

private theorem word64_byte_extract (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w := b0.toUInt64
      ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)
      ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48)
      ||| (b7.toUInt64 <<< 56)
    w.toUInt8 = b0 ∧ (w >>> 8).toUInt8 = b1 ∧ (w >>> 16).toUInt8 = b2 ∧
    (w >>> 24).toUInt8 = b3 ∧ (w >>> 32).toUInt8 = b4 ∧ (w >>> 40).toUInt8 = b5 ∧
    (w >>> 48).toUInt8 = b6 ∧ (w >>> 56).toUInt8 = b7 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.eq_of_toBitVec_eq; ext i hi; simp
  · apply UInt8.eq_of_toBitVec_eq; ext i hi
    simp [show 8 + i < 16 by omega, show 8 + i < 24 by omega, show 8 + i < 32 by omega,
      show 8 + i < 40 by omega, show 8 + i < 48 by omega, show 8 + i < 56 by omega,
      show 8 + i < 64 by omega, show ¬ (8 + i < 8) by omega, hi, BitVec.getLsbD_eq_getElem]
  · apply UInt8.eq_of_toBitVec_eq; ext i hi
    simp [show 16 + i < 24 by omega, show 16 + i < 32 by omega,
      show 16 + i < 40 by omega, show 16 + i < 48 by omega, show 16 + i < 56 by omega,
      show 16 + i < 64 by omega, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega,
      show 16 + i - 8 = 8 + i by omega, u8_getLsbD_ge8 b0 (16 + i) (by omega),
      hi, BitVec.getLsbD_eq_getElem]
  · apply UInt8.eq_of_toBitVec_eq; ext i hi
    simp [show 24 + i < 32 by omega, show 24 + i < 40 by omega, show 24 + i < 48 by omega,
      show 24 + i < 56 by omega, show 24 + i < 64 by omega,
      show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega,
      show 24 + i - 8 = 16 + i by omega, show 24 + i - 16 = 8 + i by omega,
      u8_getLsbD_ge8 b0 (24 + i) (by omega), u8_getLsbD_ge8 b1 (16 + i) (by omega),
      hi, BitVec.getLsbD_eq_getElem]
  · apply UInt8.eq_of_toBitVec_eq; ext i hi
    simp [show 32 + i < 40 by omega, show 32 + i < 48 by omega,
      show 32 + i < 56 by omega, show 32 + i < 64 by omega,
      show ¬ (32 + i < 8) by omega, show ¬ (32 + i < 16) by omega, show ¬ (32 + i < 24) by omega,
      show ¬ (32 + i < 32) by omega,
      show 32 + i - 8 = 24 + i by omega, show 32 + i - 16 = 16 + i by omega,
      show 32 + i - 24 = 8 + i by omega,
      u8_getLsbD_ge8 b0 (32 + i) (by omega), u8_getLsbD_ge8 b1 (24 + i) (by omega),
      u8_getLsbD_ge8 b2 (16 + i) (by omega), hi, BitVec.getLsbD_eq_getElem]
  · apply UInt8.eq_of_toBitVec_eq; ext i hi
    simp [show 40 + i < 48 by omega, show 40 + i < 56 by omega, show 40 + i < 64 by omega,
      show ¬ (40 + i < 8) by omega, show ¬ (40 + i < 16) by omega, show ¬ (40 + i < 24) by omega,
      show ¬ (40 + i < 32) by omega, show ¬ (40 + i < 40) by omega,
      show 40 + i - 8 = 32 + i by omega, show 40 + i - 16 = 24 + i by omega,
      show 40 + i - 24 = 16 + i by omega, show 40 + i - 32 = 8 + i by omega,
      u8_getLsbD_ge8 b0 (40 + i) (by omega), u8_getLsbD_ge8 b1 (32 + i) (by omega),
      u8_getLsbD_ge8 b2 (24 + i) (by omega), u8_getLsbD_ge8 b3 (16 + i) (by omega),
      hi, BitVec.getLsbD_eq_getElem]
  · apply UInt8.eq_of_toBitVec_eq; ext i hi
    simp [show 48 + i < 56 by omega, show 48 + i < 64 by omega,
      show ¬ (48 + i < 8) by omega, show ¬ (48 + i < 16) by omega, show ¬ (48 + i < 24) by omega,
      show ¬ (48 + i < 32) by omega, show ¬ (48 + i < 40) by omega, show ¬ (48 + i < 48) by omega,
      show 48 + i - 8 = 40 + i by omega, show 48 + i - 16 = 32 + i by omega,
      show 48 + i - 24 = 24 + i by omega, show 48 + i - 32 = 16 + i by omega,
      show 48 + i - 40 = 8 + i by omega,
      u8_getLsbD_ge8 b0 (48 + i) (by omega), u8_getLsbD_ge8 b1 (40 + i) (by omega),
      u8_getLsbD_ge8 b2 (32 + i) (by omega), u8_getLsbD_ge8 b3 (24 + i) (by omega),
      u8_getLsbD_ge8 b4 (16 + i) (by omega), hi, BitVec.getLsbD_eq_getElem]
  · apply UInt8.eq_of_toBitVec_eq; ext i hi
    simp [show 56 + i < 64 by omega,
      show ¬ (56 + i < 8) by omega, show ¬ (56 + i < 16) by omega, show ¬ (56 + i < 24) by omega,
      show ¬ (56 + i < 32) by omega, show ¬ (56 + i < 40) by omega, show ¬ (56 + i < 48) by omega,
      show ¬ (56 + i < 56) by omega,
      show 56 + i - 8 = 48 + i by omega, show 56 + i - 16 = 40 + i by omega,
      show 56 + i - 24 = 32 + i by omega, show 56 + i - 32 = 24 + i by omega,
      show 56 + i - 40 = 16 + i by omega, show 56 + i - 48 = 8 + i by omega,
      u8_getLsbD_ge8 b0 (56 + i) (by omega), u8_getLsbD_ge8 b1 (48 + i) (by omega),
      u8_getLsbD_ge8 b2 (40 + i) (by omega), u8_getLsbD_ge8 b3 (32 + i) (by omega),
      u8_getLsbD_ge8 b4 (24 + i) (by omega), u8_getLsbD_ge8 b5 (16 + i) (by omega),
      hi, BitVec.getLsbD_eq_getElem]

private theorem byteOrZero_digest_toBytes (d : Digest64) (i : Nat) :
    byteOrZero d.toBytes i =
      if i < 64 then
        let w := if i < 8 then d.w0 else if i < 16 then d.w1 else if i < 24 then d.w2
          else if i < 32 then d.w3 else if i < 40 then d.w4 else if i < 48 then d.w5
          else if i < 56 then d.w6 else d.w7
        let r := i % 8
        if r = 0 then w.toUInt8 else if r = 1 then (w >>> 8).toUInt8
        else if r = 2 then (w >>> 16).toUInt8 else if r = 3 then (w >>> 24).toUInt8
        else if r = 4 then (w >>> 32).toUInt8 else if r = 5 then (w >>> 40).toUInt8
        else if r = 6 then (w >>> 48).toUInt8 else (w >>> 56).toUInt8
      else 0 := by
  rw [← digestToBytesFast_eq]
  unfold digestToBytesFast
  simp only [byteOrZero_pushWord64, size_pushWord64, size_emptyWithCapacity_64]
  by_cases hi64 : i < 64
  · simp only [hi64, ↓reduceIte]
    have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
        i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
    have hr : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
        i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;>
      rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
      (have : i = 8 * (i / 8) + i % 8 := by omega
       rw [hq, hr] at this; subst this; simp)
  · simp only [hi64, show ¬ i < 56 by omega, show ¬ i = 56 by omega, show ¬ i = 57 by omega,
      show ¬ i = 58 by omega, show ¬ i = 59 by omega, show ¬ i = 60 by omega,
      show ¬ i = 61 by omega, show ¬ i = 62 by omega, show ¬ i = 63 by omega,
      Nat.reduceAdd, ↓reduceIte]

private theorem word64_digest_toBytes (d : Digest64) :
    word64 d.toBytes 0 = d.w0 ∧ word64 d.toBytes 8 = d.w1 ∧
    word64 d.toBytes 16 = d.w2 ∧ word64 d.toBytes 24 = d.w3 ∧
    word64 d.toBytes 32 = d.w4 ∧ word64 d.toBytes 40 = d.w5 ∧
    word64 d.toBytes 48 = d.w6 ∧ word64 d.toBytes 56 = d.w7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold word64
     simp only [byteOrZero_digest_toBytes, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
       Nat.reduceEqDiff, ↓reduceIte]
     exact u64_reassemble _)

private theorem word64SliceFull_extract_byte (h : ByteArray) (p : Nat) (hp : p + 8 ≤ h.size)
    (w : UInt64) (hw : w = word64SliceFull h p hp) (r : Nat) (hr : r < 8) :
    h[p + r]'(by omega) =
      if r = 0 then w.toUInt8 else if r = 1 then (w >>> 8).toUInt8
      else if r = 2 then (w >>> 16).toUInt8 else if r = 3 then (w >>> 24).toUInt8
      else if r = 4 then (w >>> 32).toUInt8 else if r = 5 then (w >>> 40).toUInt8
      else if r = 6 then (w >>> 48).toUInt8 else (w >>> 56).toUInt8 := by
  have he := word64_byte_extract
    (h[p]'(by omega)) (h[p + 1]'(by omega)) (h[p + 2]'(by omega)) (h[p + 3]'(by omega))
    (h[p + 4]'(by omega)) (h[p + 5]'(by omega)) (h[p + 6]'(by omega)) (h[p + 7]'(by omega))
  have hw' : w = (h[p]'(by omega)).toUInt64
      ||| ((h[p + 1]'(by omega)).toUInt64 <<< 8)
      ||| ((h[p + 2]'(by omega)).toUInt64 <<< 16)
      ||| ((h[p + 3]'(by omega)).toUInt64 <<< 24)
      ||| ((h[p + 4]'(by omega)).toUInt64 <<< 32)
      ||| ((h[p + 5]'(by omega)).toUInt64 <<< 40)
      ||| ((h[p + 6]'(by omega)).toUInt64 <<< 48)
      ||| ((h[p + 7]'(by omega)).toUInt64 <<< 56) := hw
  rw [← hw'] at he
  have hrC : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he.1.symm
  · exact he.2.1.symm
  · exact he.2.2.1.symm
  · exact he.2.2.2.1.symm
  · exact he.2.2.2.2.1.symm
  · exact he.2.2.2.2.2.1.symm
  · exact he.2.2.2.2.2.2.1.symm
  · exact he.2.2.2.2.2.2.2.symm

private theorem byteArray_ext_of_size_and_byteOrZero (a b : ByteArray)
    (hsz : a.size = b.size) (hget : ∀ i < a.size, byteOrZero a i = byteOrZero b i) : a = b := by
  apply ByteArray.ext; apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have := hget i hi1
    unfold byteOrZero at this
    have hi1' : i < a.size := hi1
    have hi2' : i < b.size := hi2
    simp only [hi1', hi2', ↓reduceDIte] at this
    exact this

private theorem digestEqBytes64_iff (d : Digest64) (h : ByteArray) (hsz : h.size = 64) :
    digestEqBytes64 d h hsz = true ↔ h = d.toBytes := by
  have hdef : digestEqBytes64 d h hsz =
      (d.w0 == word64SliceFull h 0 (by omega) &&
       d.w1 == word64SliceFull h 8 (by omega) &&
       d.w2 == word64SliceFull h 16 (by omega) &&
       d.w3 == word64SliceFull h 24 (by omega) &&
       d.w4 == word64SliceFull h 32 (by omega) &&
       d.w5 == word64SliceFull h 40 (by omega) &&
       d.w6 == word64SliceFull h 48 (by omega) &&
       d.w7 == word64SliceFull h 56 (by omega)) := by
    unfold digestEqBytes64
    dsimp only
    rw [word64SliceFullU_lit_eq h 0 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq h 8 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq h 16 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq h 24 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq h 32 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq h 40 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq h 48 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq h 56 (by omega) _ _ (by omega)]
  rw [hdef]
  constructor
  · intro heq
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨⟨⟨⟨⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hw6⟩, hw7⟩
    apply byteArray_ext_of_size_and_byteOrZero h d.toBytes (by rw [hsz, digest_toBytes_size])
    intro i hi1
    rw [byteOrZero_eq_getElem h i hi1, byteOrZero_digest_toBytes]
    have hi64 : i < 64 := by omega
    simp only [hi64, ↓reduceIte]
    by_cases c0 : i < 8
    · have he := word64SliceFull_extract_byte h 0 (by omega) d.w0 hw0 i c0
      simp only [c0, ↓reduceIte, show i % 8 = i by omega]
      simpa using he
    · by_cases c1 : i < 16
      · have he := word64SliceFull_extract_byte h 8 (by omega) d.w1 hw1 (i - 8) (by omega)
        simp only [c0, c1, ↓reduceIte, show i % 8 = i - 8 by omega]
        simpa [show 8 + (i - 8) = i by omega] using he
      · by_cases c2 : i < 24
        · have he := word64SliceFull_extract_byte h 16 (by omega) d.w2 hw2 (i - 16) (by omega)
          simp only [c0, c1, c2, ↓reduceIte, show i % 8 = i - 16 by omega]
          simpa [show 16 + (i - 16) = i by omega] using he
        · by_cases c3 : i < 32
          · have he := word64SliceFull_extract_byte h 24 (by omega) d.w3 hw3 (i - 24) (by omega)
            simp only [c0, c1, c2, c3, ↓reduceIte, show i % 8 = i - 24 by omega]
            simpa [show 24 + (i - 24) = i by omega] using he
          · by_cases c4 : i < 40
            · have he := word64SliceFull_extract_byte h 32 (by omega) d.w4 hw4 (i - 32) (by omega)
              simp only [c0, c1, c2, c3, c4, ↓reduceIte, show i % 8 = i - 32 by omega]
              simpa [show 32 + (i - 32) = i by omega] using he
            · by_cases c5 : i < 48
              · have he := word64SliceFull_extract_byte h 40 (by omega) d.w5 hw5 (i - 40) (by omega)
                simp only [c0, c1, c2, c3, c4, c5, ↓reduceIte, show i % 8 = i - 40 by omega]
                simpa [show 40 + (i - 40) = i by omega] using he
              · by_cases c6 : i < 56
                · have he := word64SliceFull_extract_byte h 48 (by omega) d.w6 hw6 (i - 48) (by omega)
                  simp only [c0, c1, c2, c3, c4, c5, c6, ↓reduceIte, show i % 8 = i - 48 by omega]
                  simpa [show 48 + (i - 48) = i by omega] using he
                · have he := word64SliceFull_extract_byte h 56 (by omega) d.w7 hw7 (i - 56) (by omega)
                  simp only [c0, c1, c2, c3, c4, c5, c6, ↓reduceIte, show i % 8 = i - 56 by omega]
                  simpa [show 56 + (i - 56) = i by omega] using he
  · intro heq; subst heq
    have hw := word64_digest_toBytes d
    rw [word64SliceFull_eq_word64, word64SliceFull_eq_word64, word64SliceFull_eq_word64,
      word64SliceFull_eq_word64, word64SliceFull_eq_word64, word64SliceFull_eq_word64,
      word64SliceFull_eq_word64, word64SliceFull_eq_word64,
      hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2]
    simp

private theorem address_beq_eq_true_iff (a b : Address) : (a == b) = true ↔ a = b := by
  cases a with | mk ha =>
  cases b with | mk hb =>
  simp only [BEq.beq, instBEqAddress.beq, Address.mk.injEq]
  exact beq_iff_eq (a := ha) (b := hb)

theorem digestEqAddr_eq_true (d : Digest64) (expected : Address) :
    digestEqAddr d expected = true ↔ expected = ⟨d.toBytes⟩ := by
  unfold digestEqAddr
  by_cases h64 : (expected.hash.size == 64) = true
  · simp only [h64, ↓reduceDIte]
    rw [digestEqBytes64_iff d expected.hash (eq_of_beq h64)]
    cases expected; simp
  · simp only [h64, ↓reduceDIte, Bool.false_eq_true, false_iff]
    intro heq; subst heq
    exact h64 (by simp [digest_toBytes_size])

theorem digestEqAddr_eq (d : Digest64) (expected : Address) :
    digestEqAddr d expected = (⟨d.toBytes⟩ == expected) := by
  apply Bool.eq_iff_iff.mpr
  rw [digestEqAddr_eq_true, address_beq_eq_true_iff]
  exact eq_comm

private theorem extract_clamp (backing : ByteArray) (base len : Nat) :
    backing.extract base (base + len) =
      if base + len ≤ backing.size then backing.extract base (base + len)
      else if base ≤ backing.size then backing.extract base (base + (backing.size - base))
      else backing.extract 0 0 := by
  split
  · rfl
  · split
    · apply ByteArray.ext; apply Array.ext
      · change (backing.extract base (base + len)).size =
          (backing.extract base (base + (backing.size - base))).size
        rw [ByteArray.size_extract, ByteArray.size_extract]; omega
      · intro i hi1 hi2
        have h1 : i < (backing.extract base (base + len)).size := hi1
        have h2 : i < (backing.extract base (base + (backing.size - base))).size := hi2
        change (backing.extract base (base + len))[i]'h1 =
          (backing.extract base (base + (backing.size - base)))[i]'h2
        rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
    · apply ByteArray.ext; apply Array.ext
      · change (backing.extract base (base + len)).size = (backing.extract 0 0).size
        rw [ByteArray.size_extract, ByteArray.size_extract]; omega
      · intro i hi1 _
        have h1 : i < (backing.extract base (base + len)).size := hi1
        rw [ByteArray.size_extract] at h1; omega

theorem b2m16SliceEqAddr_eq_true (backing : ByteArray) (base len : Nat) (expected : Address) :
    b2m16SliceEqAddr backing base len expected = true ↔
      expected = ⟨(root (backing.extract base (base + len))).toBytes⟩ := by
  unfold b2m16SliceEqAddr
  by_cases h64 : (expected.hash.size == 64) = true
  · simp only [h64, ↓reduceDIte]
    have hd : (if hBound : base + len ≤ backing.size then
        rootSliceFast backing base len hBound
      else if hBase : base ≤ backing.size then
        rootSliceFast backing base (backing.size - base) (by omega)
      else
        rootSliceFast backing 0 0 (by omega)) = root (backing.extract base (base + len)) := by
      split
      · rw [rootSliceFast_eq]
      · next hnb =>
        split
        · next hb =>
          rw [rootSliceFast_eq]; congr 1
          have hc := extract_clamp backing base len
          simp only [hnb, hb, ↓reduceIte] at hc
          exact hc.symm
        · next hb =>
          rw [rootSliceFast_eq]; congr 1
          have hc := extract_clamp backing base len
          simp only [hnb, hb, ↓reduceIte] at hc
          exact hc.symm
    rw [hd, digestEqBytes64_iff _ expected.hash (eq_of_beq h64)]
    cases expected; simp
  · simp only [h64, ↓reduceDIte, Bool.false_eq_true, false_iff]
    intro heq; subst heq
    exact h64 (by simp [digest_toBytes_size])

theorem b2m16SliceEqAddr_eq (backing : ByteArray) (base len : Nat) (expected : Address) :
    b2m16SliceEqAddr backing base len expected =
      (⟨(root (backing.extract base (base + len))).toBytes⟩ == expected) := by
  apply Bool.eq_iff_iff.mpr
  rw [b2m16SliceEqAddr_eq_true, address_beq_eq_true_iff]
  exact eq_comm

theorem b2m16EqAddr_eq_true (bytes : ByteArray) (expected : Address) :
    b2m16EqAddr bytes expected = true ↔ expected = ⟨(root bytes).toBytes⟩ := by
  unfold b2m16EqAddr
  have hr : rootSliceFast bytes 0 bytes.size (by omega) = root bytes := by
    rw [rootSliceFast_eq]
    congr 1
    apply ByteArray.ext; apply Array.ext
    · change (bytes.extract 0 (0 + bytes.size)).size = bytes.size
      rw [ByteArray.size_extract]; omega
    · intro i hi1 hi2
      have h1 : i < (bytes.extract 0 (0 + bytes.size)).size := hi1
      change (bytes.extract 0 (0 + bytes.size))[i]'h1 = bytes[i]'hi2
      rw [ByteArray.getElem_extract]; simp
  rw [hr]
  by_cases h64 : (expected.hash.size == 64) = true
  · simp only [h64, ↓reduceDIte, digestEqBytes64_iff _ expected.hash (eq_of_beq h64)]
    cases expected; simp
  · simp only [h64, ↓reduceDIte, Bool.false_eq_true, false_iff]
    intro heq; subst heq
    exact h64 (by simp [digest_toBytes_size])

theorem b2m16EqAddr_eq (bytes : ByteArray) (expected : Address) :
    b2m16EqAddr bytes expected = (⟨(root bytes).toBytes⟩ == expected) := by
  apply Bool.eq_iff_iff.mpr
  rw [b2m16EqAddr_eq_true, address_beq_eq_true_iff]
  exact eq_comm

theorem digestZero_toBytes :
    digestToBytesFast Digest64.zero = ByteArray.mk (Array.replicate 64 0) := by
  rw [digestToBytesFast_eq]
  apply ByteArray.ext; apply Array.ext
  · change Digest64.zero.toBytes.size = (ByteArray.mk (Array.replicate 64 0)).size
    rw [digest_toBytes_size]; rfl
  · intro i hi1 hi2
    have h1 : i < Digest64.zero.toBytes.size := hi1
    change Digest64.zero.toBytes[i]'h1 = (Array.replicate 64 (0 : UInt8))[i]'hi2
    rw [← byteOrZero_eq_getElem Digest64.zero.toBytes i h1, byteOrZero_digest_toBytes,
      Array.getElem_replicate]
    have hi64 : i < 64 := by rw [digest_toBytes_size] at h1; exact h1
    simp [hi64, Digest64.zero]

private theorem u64_shift1_bytes (b0 : UInt8) (w : UInt64) :
    b0.toUInt64
      ||| (w.toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 56) = b0.toUInt64 ||| (w <<< 8) := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth]
  have hi64 : i < 64 := hi
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i - 8 < 8 by omega, show i < 24 by omega, show i < 32 by omega,
        show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
        show i - 8 < 64 by omega, BitVec.getLsbD_eq_getElem]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega,
          show i < 56 by omega, show 8 + (i - 16) = i - 8 by omega, show i - 8 < 64 by omega,
          BitVec.getLsbD_eq_getElem]
      · by_cases h4 : i < 32
        · simp [h1, h2, h3, h4, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show i - 24 < 8 by omega, show i < 40 by omega, show i < 48 by omega,
            show i < 56 by omega, show 16 + (i - 24) = i - 8 by omega, show i - 8 < 64 by omega,
            BitVec.getLsbD_eq_getElem]
        · by_cases h5 : i < 40
          · simp [h1, h2, h3, h4, h5, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show ¬ (i - 24 < 8) by omega, show i - 32 < 8 by omega, show i < 48 by omega,
              show i < 56 by omega, show 24 + (i - 32) = i - 8 by omega, show i - 8 < 64 by omega,
              BitVec.getLsbD_eq_getElem]
          · by_cases h6 : i < 48
            · simp [h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                show ¬ (i - 32 < 8) by omega, show i - 40 < 8 by omega, show i < 56 by omega,
                show 32 + (i - 40) = i - 8 by omega, show i - 8 < 64 by omega,
                BitVec.getLsbD_eq_getElem]
            · by_cases h7 : i < 56
              · simp [h1, h2, h3, h4, h5, h6, h7, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show i - 48 < 8 by omega, show 40 + (i - 48) = i - 8 by omega,
                  show i - 8 < 64 by omega, BitVec.getLsbD_eq_getElem]
              · simp [h1, h2, h3, h4, h5, h6, h7, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show ¬ (i - 48 < 8) by omega, show i - 56 < 8 by omega,
                  show 48 + (i - 56) = i - 8 by omega, show i - 8 < 64 by omega,
                  BitVec.getLsbD_eq_getElem]

private theorem u64_shr56_u8 (w : UInt64) : (w >>> 56).toUInt8.toUInt64 = w >>> 56 := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi
  simp only [UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show 56 + i < 64 by omega, BitVec.getLsbD_eq_getElem]
  · simp [h8, u64_getLsbD_ge64 w (56 + i) (by omega)]

private theorem u64_shift1_from_bytes (b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt8) :
    b0.toUInt64
      ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)
      ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48)
      ||| (b7.toUInt64 <<< 56) =
      b0.toUInt64 ||| ((b1.toUInt64 ||| (b2.toUInt64 <<< 8) ||| (b3.toUInt64 <<< 16)
        ||| (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 32) ||| (b6.toUInt64 <<< 40)
        ||| (b7.toUInt64 <<< 48) ||| (b8.toUInt64 <<< 56)) <<< 8) := by
  have he := word64_byte_extract b1 b2 b3 b4 b5 b6 b7 b8
  dsimp only at he
  let w := b1.toUInt64 ||| (b2.toUInt64 <<< 8) ||| (b3.toUInt64 <<< 16)
    ||| (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 32) ||| (b6.toUInt64 <<< 40)
    ||| (b7.toUInt64 <<< 48) ||| (b8.toUInt64 <<< 56)
  rw [← u64_shift1_bytes b0 w]
  change _ = b0.toUInt64 ||| (w.toUInt8.toUInt64 <<< 8) ||| ((w >>> 8).toUInt8.toUInt64 <<< 16)
    ||| ((w >>> 16).toUInt8.toUInt64 <<< 24) ||| ((w >>> 24).toUInt8.toUInt64 <<< 32)
    ||| ((w >>> 32).toUInt8.toUInt64 <<< 40) ||| ((w >>> 40).toUInt8.toUInt64 <<< 48)
    ||| ((w >>> 48).toUInt8.toUInt64 <<< 56)
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1]

private theorem u64_last_byte (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    b7.toUInt64 =
      (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16)
        ||| (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40)
        ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) >>> 56 := by
  have h7 := (word64_byte_extract b0 b1 b2 b3 b4 b5 b6 b7).2.2.2.2.2.2.2
  exact (congrArg UInt8.toUInt64 h7).symm.trans (u64_shr56_u8 _)

private theorem byteOrZero_append (a b : ByteArray) (i : Nat) :
    byteOrZero (a ++ b) i =
      if i < a.size then byteOrZero a i else byteOrZero b (i - a.size) := by
  unfold byteOrZero
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  by_cases ha : i < a.size
  · have hab : i < (a ++ b).size := by omega
    simp only [ha, hab, ↓reduceDIte, ↓reduceIte]
    exact ByteArray.getElem_append_left ha
  · by_cases hb : i - a.size < b.size
    · have hab : i < (a ++ b).size := by omega
      simp only [ha, hb, hab, ↓reduceDIte, ↓reduceIte]
      have hge : a.size ≤ i := by omega
      exact ByteArray.getElem_append_right hge
    · have hab : ¬ i < (a ++ b).size := by omega
      simp only [ha, hb, hab, ↓reduceDIte, ↓reduceIte]

private theorem byteOrZero_mk1 (x : UInt8) (i : Nat) :
    byteOrZero (ByteArray.mk #[x]) i = if i = 0 then x else 0 := by
  unfold byteOrZero
  by_cases h0 : i = 0
  · subst h0; rfl
  · have hge : ¬ i < (ByteArray.mk #[x]).size := by
      change ¬ i < 1; omega
    simp [h0, hge]

private theorem root_of_le_chunkSize (buf : ByteArray) (hle : buf.size ≤ chunkSize) :
    root buf = hashLeaf buf 0 true := by
  have h1 := rootSliceFast_eq buf 0 buf.size (by omega)
  have hext : buf.extract 0 (0 + buf.size) = buf := by
    apply ByteArray.ext; apply Array.ext
    · change (buf.extract 0 (0 + buf.size)).size = buf.size; rw [ByteArray.size_extract]; omega
    · intro i hi1 hi2
      have h1' : i < (buf.extract 0 (0 + buf.size)).size := hi1
      change (buf.extract 0 (0 + buf.size))[i]'h1' = buf[i]'hi2
      rw [ByteArray.getElem_extract]; simp
  rw [hext] at h1
  rw [← h1]
  unfold rootSliceFast
  simp only [hle, ↓reduceIte, hashLeafSliceFast_eq, hext]

theorem hashLeafAddrFast_eq (a : Address) :
    hashLeafAddrFast a = root (ByteArray.mk #[0] ++ a.hash) := by
  unfold hashLeafAddrFast
  split
  · next h64 =>
    have hsz : a.hash.size = 64 := eq_of_beq h64
    let buf := ByteArray.mk #[0] ++ a.hash
    have hbufSz : buf.size = 65 := by
      change (ByteArray.mk #[0] ++ a.hash).size = 65
      rw [ByteArray.size_append]; change 1 + a.hash.size = 65; omega
    rw [root_of_le_chunkSize buf (by rw [hbufSz]; decide)]
    unfold hashLeaf hashWithSaltPersonal hashWithInit hashBlocksFrom
    rw [hbufSz]
    have hdiv : (65 - 1) / 128 = 0 := by decide
    simp only [Nat.reduceEqDiff, ↓reduceIte, hdiv, chainBlocks, addCounter,
      Nat.mul_zero, Nat.sub_zero, UInt64.zero_add]
    have hNotLt : ¬ ((65 : Nat).toUInt64 < (0 : UInt64)) := by decide
    simp only [hNotLt, ↓reduceIte]
    have h65 : (65 : Nat).toUInt64 = (65 : UInt64) := rfl
    rw [h65]
    have hInit : (⟨h0Init512, iv1, iv2, iv3, iv4,
        iv5 ^^^ ((65 : UInt64) ||| ((1 : UInt64) <<< 32)), h6Leaf, h7Leaf⟩ : Digest64) =
        initState512 (leafSalt 0 (65 : Nat).toUInt32 true) DomainTag.ixB2mLeaf.personal := by
      have h1 := leafInit_eq 0 (65 : Nat).toUInt32 true
      simpa using h1
    rw [← hInit]
    have hStep := compressFast_eq
      ⟨h0Init512, iv1, iv2, iv3, iv4,
        iv5 ^^^ ((65 : UInt64) ||| ((1 : UInt64) <<< 32)), h6Leaf, h7Leaf⟩
      (bytesBlock buf 0) 65 0 true
    have hbBuf : ∀ i, byteOrZero buf i =
        if i = 0 then 0 else if hlt : i - 1 < 64 then a.hash[i - 1]'(by omega) else 0 := by
      intro i
      change byteOrZero (ByteArray.mk #[0] ++ a.hash) i = _
      rw [byteOrZero_append, byteOrZero_mk1]
      change (if i < 1 then (if i = 0 then 0 else 0) else byteOrZero a.hash (i - 1)) = _
      by_cases h0 : i = 0
      · subst h0; simp
      · have hge : ¬ i < 1 := by omega
        simp only [h0, hge, ↓reduceIte]
        unfold byteOrZero
        by_cases hlt : i - 1 < 64
        · have hlt' : i - 1 < a.hash.size := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ i - 1 < a.hash.size := by omega
          simp [hlt, hlt']
    have hw0 : word64 buf 0 = word64SliceFull a.hash 0 (by omega) <<< 8 := by
      unfold word64 word64SliceFull; simp only [hbBuf]
      simpa using u64_shift1_from_bytes 0
        (a.hash[0]'(by omega)) (a.hash[1]'(by omega)) (a.hash[2]'(by omega)) (a.hash[3]'(by omega))
        (a.hash[4]'(by omega)) (a.hash[5]'(by omega)) (a.hash[6]'(by omega)) (a.hash[7]'(by omega))
    have hwMid : ∀ (k : Nat) (hk : 1 ≤ k) (hk7 : k ≤ 7),
        word64 buf (8 * k) =
          (word64SliceFull a.hash (8 * (k - 1)) (by omega) >>> 56) |||
            (word64SliceFull a.hash (8 * k) (by omega) <<< 8) := by
      intro k hk hk7
      unfold word64 word64SliceFull; simp only [hbBuf]
      have hb0 := u64_last_byte
        (a.hash[8 * (k - 1)]'(by omega)) (a.hash[8 * (k - 1) + 1]'(by omega))
        (a.hash[8 * (k - 1) + 2]'(by omega)) (a.hash[8 * (k - 1) + 3]'(by omega))
        (a.hash[8 * (k - 1) + 4]'(by omega)) (a.hash[8 * (k - 1) + 5]'(by omega))
        (a.hash[8 * (k - 1) + 6]'(by omega)) (a.hash[8 * (k - 1) + 7]'(by omega))
      have hsh := u64_shift1_from_bytes (a.hash[8 * (k - 1) + 7]'(by omega))
        (a.hash[8 * k]'(by omega)) (a.hash[8 * k + 1]'(by omega))
        (a.hash[8 * k + 2]'(by omega)) (a.hash[8 * k + 3]'(by omega))
        (a.hash[8 * k + 4]'(by omega)) (a.hash[8 * k + 5]'(by omega))
        (a.hash[8 * k + 6]'(by omega)) (a.hash[8 * k + 7]'(by omega))
      have hne : 8 * k ≠ 0 ∧ 8 * k + 1 ≠ 0 ∧ 8 * k + 2 ≠ 0 ∧ 8 * k + 3 ≠ 0 ∧
          8 * k + 4 ≠ 0 ∧ 8 * k + 5 ≠ 0 ∧ 8 * k + 6 ≠ 0 ∧ 8 * k + 7 ≠ 0 := by omega
      have hlt : 8 * k - 1 < 64 ∧ 8 * k + 1 - 1 < 64 ∧ 8 * k + 2 - 1 < 64 ∧ 8 * k + 3 - 1 < 64 ∧
          8 * k + 4 - 1 < 64 ∧ 8 * k + 5 - 1 < 64 ∧ 8 * k + 6 - 1 < 64 ∧ 8 * k + 7 - 1 < 64 := by omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2.1,
        hlt.2.2.2.2.1, hlt.2.2.2.2.2.1, hlt.2.2.2.2.2.2.1, hlt.2.2.2.2.2.2.2,
        ↓reduceIte, ↓reduceDIte]
      have hidx : 8 * k - 1 = 8 * (k - 1) + 7 := by omega
      simp only [hidx, Nat.add_sub_cancel, show 8 * k + 2 - 1 = 8 * k + 1 by omega,
        show 8 * k + 3 - 1 = 8 * k + 2 by omega, show 8 * k + 4 - 1 = 8 * k + 3 by omega,
        show 8 * k + 5 - 1 = 8 * k + 4 by omega, show 8 * k + 6 - 1 = 8 * k + 5 by omega,
        show 8 * k + 7 - 1 = 8 * k + 6 by omega]
      rw [hsh, ← hb0]
    have hw8 : word64 buf 64 = word64SliceFull a.hash 56 (by omega) >>> 56 := by
      unfold word64 word64SliceFull; simp only [hbBuf]
      simpa using u64_last_byte
        (a.hash[56]'(by omega)) (a.hash[57]'(by omega)) (a.hash[58]'(by omega)) (a.hash[59]'(by omega))
        (a.hash[60]'(by omega)) (a.hash[61]'(by omega)) (a.hash[62]'(by omega)) (a.hash[63]'(by omega))
    have hwZero : ∀ off, 72 ≤ off → word64 buf off = 0 := by
      intro off hoff; unfold word64; simp only [hbBuf]
      simp [show off ≠ 0 by omega, show ¬ (off - 1 < 64) by omega,
        show ¬ (off < 64) by omega, show ¬ (off + 1 < 64) by omega,
        show ¬ (off + 2 < 64) by omega, show ¬ (off + 3 < 64) by omega,
        show ¬ (off + 4 < 64) by omega, show ¬ (off + 5 < 64) by omega,
        show ¬ (off + 6 < 64) by omega]
    have hBlock : bytesBlock buf 0 =
        { m0 := word64SliceFull a.hash 0 (by omega) <<< 8,
          m1 := (word64SliceFull a.hash 0 (by omega) >>> 56) ||| (word64SliceFull a.hash 8 (by omega) <<< 8),
          m2 := (word64SliceFull a.hash 8 (by omega) >>> 56) ||| (word64SliceFull a.hash 16 (by omega) <<< 8),
          m3 := (word64SliceFull a.hash 16 (by omega) >>> 56) ||| (word64SliceFull a.hash 24 (by omega) <<< 8),
          m4 := (word64SliceFull a.hash 24 (by omega) >>> 56) ||| (word64SliceFull a.hash 32 (by omega) <<< 8),
          m5 := (word64SliceFull a.hash 32 (by omega) >>> 56) ||| (word64SliceFull a.hash 40 (by omega) <<< 8),
          m6 := (word64SliceFull a.hash 40 (by omega) >>> 56) ||| (word64SliceFull a.hash 48 (by omega) <<< 8),
          m7 := (word64SliceFull a.hash 48 (by omega) >>> 56) ||| (word64SliceFull a.hash 56 (by omega) <<< 8),
          m8 := word64SliceFull a.hash 56 (by omega) >>> 56,
          m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 } := by
      unfold bytesBlock
      simp only [Nat.zero_add, hw0, hw8,
        show word64 buf 8 = _ from hwMid 1 (by omega) (by omega),
        show word64 buf 16 = _ from hwMid 2 (by omega) (by omega),
        show word64 buf 24 = _ from hwMid 3 (by omega) (by omega),
        show word64 buf 32 = _ from hwMid 4 (by omega) (by omega),
        show word64 buf 40 = _ from hwMid 5 (by omega) (by omega),
        show word64 buf 48 = _ from hwMid 6 (by omega) (by omega),
        show word64 buf 56 = _ from hwMid 7 (by omega) (by omega),
        hwZero 72 (by omega), hwZero 80 (by omega), hwZero 88 (by omega),
        hwZero 96 (by omega), hwZero 104 (by omega), hwZero 112 (by omega), hwZero 120 (by omega)]
    rw [hBlock] at hStep
    dsimp only at hStep ⊢
    rw [word64SliceFullU_lit_eq a.hash 0 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq a.hash 8 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq a.hash 16 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq a.hash 24 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq a.hash 32 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq a.hash 40 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq a.hash 48 (by omega) _ _ (by omega),
      word64SliceFullU_lit_eq a.hash 56 (by omega) _ _ (by omega)]
    exact hStep.trans (congrArg (fun blk => compress
      ⟨h0Init512, iv1, iv2, iv3, iv4, iv5 ^^^ ((65 : UInt64) ||| ((1 : UInt64) <<< 32)), h6Leaf, h7Leaf⟩
      blk 65 0 true) hBlock.symm)
  · rw [rootSliceFast_eq]
    congr 1
    apply ByteArray.ext; apply Array.ext
    · change ((ByteArray.mk #[0] ++ a.hash).extract 0 (0 + (ByteArray.mk #[0] ++ a.hash).size)).size =
        (ByteArray.mk #[0] ++ a.hash).size
      rw [ByteArray.size_extract]; omega
    · intro i hi1 hi2
      have h1 : i < ((ByteArray.mk #[0] ++ a.hash).extract 0 (0 + (ByteArray.mk #[0] ++ a.hash).size)).size := hi1
      change ((ByteArray.mk #[0] ++ a.hash).extract 0 (0 + (ByteArray.mk #[0] ++ a.hash).size))[i]'h1 =
        (ByteArray.mk #[0] ++ a.hash)[i]'hi2
      rw [ByteArray.getElem_extract]; simp

theorem hashNodeDigestFast_eq (l r : Digest64) :
    hashNodeDigestFast l r = root (ByteArray.mk #[1] ++ digestToBytesFast l ++ digestToBytesFast r) := by
  rw [digestToBytesFast_eq, digestToBytesFast_eq]
  let buf := ByteArray.mk #[1] ++ l.toBytes ++ r.toBytes
  have hbufSz : buf.size = 129 := by
    change (ByteArray.mk #[1] ++ l.toBytes ++ r.toBytes).size = 129
    rw [ByteArray.size_append, ByteArray.size_append, digest_toBytes_size, digest_toBytes_size]
    rfl
  rw [root_of_le_chunkSize buf (by rw [hbufSz]; decide)]
  unfold hashLeaf hashWithSaltPersonal hashWithInit hashBlocksFrom
  rw [hbufSz]
  have hdiv : (129 - 1) / 128 = 1 := by decide
  simp only [Nat.reduceEqDiff, ↓reduceIte, hdiv, chainBlocks, addCounter,
    Nat.mul_zero, Nat.mul_one, UInt64.zero_add, show 129 - 128 = 1 by decide]
  have hNotLt1 : ¬ ((128 : UInt64) < (0 : UInt64)) := by decide
  have hNotLt2 : ¬ ((128 : UInt64) + (1 : Nat).toUInt64 < (128 : UInt64)) := by decide
  simp only [hNotLt1, hNotLt2, ↓reduceIte]
  have h129 : (128 : UInt64) + (1 : Nat).toUInt64 = (129 : UInt64) := by decide
  rw [h129]
  have hInit : (⟨h0Init512, iv1, iv2, iv3, iv4,
      iv5 ^^^ ((129 : UInt64) ||| ((1 : UInt64) <<< 32)), h6Leaf, h7Leaf⟩ : Digest64) =
      initState512 (leafSalt 0 (129 : Nat).toUInt32 true) DomainTag.ixB2mLeaf.personal := by
    have h1 := leafInit_eq 0 (129 : Nat).toUInt32 true
    simpa using h1
  rw [← hInit]
  have hbBuf : ∀ i, byteOrZero buf i =
      if i = 0 then 1
      else if i < 65 then byteOrZero l.toBytes (i - 1)
      else byteOrZero r.toBytes (i - 65) := by
    intro i
    change byteOrZero (ByteArray.mk #[1] ++ l.toBytes ++ r.toBytes) i = _
    rw [byteOrZero_append, ByteArray.size_append, digest_toBytes_size]
    change (if i < 1 + 64 then byteOrZero (ByteArray.mk #[1] ++ l.toBytes) i
      else byteOrZero r.toBytes (i - (1 + 64))) = _
    by_cases h0 : i = 0
    · subst h0
      simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
      rw [byteOrZero_append, byteOrZero_mk1]
      rfl
    · by_cases hl : i < 65
      · simp only [h0, hl, Nat.reduceAdd, ↓reduceIte]
        rw [byteOrZero_append]
        change (if i < 1 then _ else byteOrZero l.toBytes (i - 1)) = _
        have hge : ¬ i < 1 := by omega
        simp only [hge, ↓reduceIte]
      · simp only [h0, hl, Nat.reduceAdd, ↓reduceIte]
  have hBlock0 : bytesBlock buf 0 =
      { m0 := (1 : UInt64) ||| (l.w0 <<< 8),
        m1 := (l.w0 >>> 56) ||| (l.w1 <<< 8),
        m2 := (l.w1 >>> 56) ||| (l.w2 <<< 8),
        m3 := (l.w2 >>> 56) ||| (l.w3 <<< 8),
        m4 := (l.w3 >>> 56) ||| (l.w4 <<< 8),
        m5 := (l.w4 >>> 56) ||| (l.w5 <<< 8),
        m6 := (l.w5 >>> 56) ||| (l.w6 <<< 8),
        m7 := (l.w6 >>> 56) ||| (l.w7 <<< 8),
        m8 := (l.w7 >>> 56) ||| (r.w0 <<< 8),
        m9 := (r.w0 >>> 56) ||| (r.w1 <<< 8),
        m10 := (r.w1 >>> 56) ||| (r.w2 <<< 8),
        m11 := (r.w2 >>> 56) ||| (r.w3 <<< 8),
        m12 := (r.w3 >>> 56) ||| (r.w4 <<< 8),
        m13 := (r.w4 >>> 56) ||| (r.w5 <<< 8),
        m14 := (r.w5 >>> 56) ||| (r.w6 <<< 8),
        m15 := (r.w6 >>> 56) ||| (r.w7 <<< 8) } := by
    unfold bytesBlock word64
    simp only [hbBuf, byteOrZero_digest_toBytes, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceMod, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
    simp only [u64_shift1_bytes]
    simp only [u64_shr56_u8]
    rfl
  have hBlock1 : bytesBlock buf 128 =
      { m0 := r.w7 >>> 56, m1 := 0, m2 := 0, m3 := 0, m4 := 0, m5 := 0, m6 := 0, m7 := 0,
        m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 } := by
    unfold bytesBlock word64
    simp only [hbBuf, byteOrZero_digest_toBytes, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceMod, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, u64_shr56_u8]
    have h0 : ((0 : UInt8).toUInt64) = 0 := rfl
    have hsh : ∀ k : UInt64, ((0 : UInt64) <<< k) = 0 := fun k => by
      apply UInt64.eq_of_toBitVec_eq; ext i hi; simp
    simp only [h0, hsh, UInt64.or_zero]
  unfold hashNodeDigestFast
  have hK := compressFastK_eq
    ⟨h0Init512, iv1, iv2, iv3, iv4, iv5 ^^^ ((129 : UInt64) ||| ((1 : UInt64) <<< 32)), h6Leaf, h7Leaf⟩
    (bytesBlock buf 0) 128 0 false
    (fun h0 h1 h2 h3 h4 h5 h6 h7 =>
      compressFast h0 h1 h2 h3 h4 h5 h6 h7
        (r.w7 >>> 56) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 129 0 true)
  rw [hBlock0] at hK
  dsimp only at hK
  rw [hK, ← hBlock0]
  have hFinal := compressFast_eq
    (compress ⟨h0Init512, iv1, iv2, iv3, iv4,
      iv5 ^^^ ((129 : UInt64) ||| ((1 : UInt64) <<< 32)), h6Leaf, h7Leaf⟩
      (bytesBlock buf 0) 128 0 false)
    (bytesBlock buf 128) 129 0 true
  rw [hBlock1] at hFinal
  dsimp only at hFinal
  rw [hFinal, ← hBlock1]

end Ix.Address.B2M16Fast
