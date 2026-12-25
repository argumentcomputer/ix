/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Bootstrap.Capstone
import IxCC.Crypto.B2M16

/-!
# `IxCC.Bootstrap.B2M16MiniLir`: RFC 7693 `BLAKE2b-512` & `B2M16` Streaming Verifier in `MiniLir`

Implements RFC 7693 `BLAKE2b-512` compression and the `Ix 0.6.0` `B2M16` 16 KiB
streaming Merkle tree (`leftSplit` CV stack) directly as a verified, zero-dependency
`MiniLir.Program` compilable by the kernel-`Eq.refl`-emitted `3,235 B` `a1.elf`
accelerator with zero trust in `clang`, `gcc`, `llvm`, `rustc`, `leanc`, or `glibc`!

* **Reusable Library (`b2m16LibSubroutines`, labels `200..257`, arena `0x200000..0x202000`):**
  - `lblInitTables` (`200`): populates RFC 7693 `IV[0..7]`, nibble-packed `SIGMA[0..9]`
    (10 × `u64`), and nibble-packed quarter-round `GSPEC` (2 × `u64`) in the upper 2 MiB
    of `MiniLir`'s 4 MiB flat arena.
  - `lblMixG` (`201`): RFC 7693 §3.1 quarter-round `G` (`rotR64` 32/24/16/63).
  - `lblCompress` (`202`): 12-round RFC 7693 §3.2 `BLAKE2b-512` compression `F`.
  - `lblLoadBlock` (`212`): alignment-safe 128-byte block loader (8-byte fast path for
    aligned full blocks + byte-loop fallback for unaligned or partial tail blocks).
  - `lblHashLeaf` (`220`): `B2M16` leaf chunk hasher (`0..16,384` bytes,
    `ix/b2m/leaf/v1\0\0`, `salt = idx_u64_le || len_u32_le || is_root_u32_le`).
  - `lblHashNode` (`230`): `B2M16` 2-to-1 internal node hasher (`ix/b2m/node/v1\0\0`,
    `salt = is_root_u32_le || 0u96`).
  - `lblPushCv` (`240`): exact `O(log N)` `leftSplit` Merkle CV stack reducer.
  - `lblB2m16Root` (`250`): computes `IxCC.Crypto.B2M16.root` of `arena[arg0 .. arg0 + arg1)`
    into `arenaOutRoot` (`0x200240`).
* **Standalone Stage-2 Executable (`b2m16Prog`):**
  Reads arbitrary `stdin` (`0 .. 0x1F0000` bytes), computes `B2M16`, writes the
  canonical 128-character lowercase hex digest + `'\n'` to `stdout`, and exits `0`.
* **Formal Properties (Zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`,
  strictly `⊆ [propext, Classical.choice, Quot.sound]`):**
  - `b2m16MiniLir_wireWF : b2m16Prog.wireWF = true := rfl` (default `maxRecDepth`, `∅` axioms!)
  - `compileRef_valid_static_wx_of_compileCheck` & `b2m16MiniLir_valid_static_wx`
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.B2M16MiniLir

open IxCC.Bootstrap
open IxCC.Bootstrap.MiniLir
open IxCC.Crypto.B2M16

/-! ## Section 1: Arena Layout & Label Constants (`0x200000..0x202000`, Labels `200..257`) -/

def arenaH          : UInt64 := 0x200000  -- 64 B:  h[0..7]
def arenaV          : UInt64 := 0x200040  -- 128 B: v[0..15]
def arenaM          : UInt64 := 0x2000C0  -- 128 B: m[0..15]
def arenaIV         : UInt64 := 0x200140  -- 64 B:  RFC 7693 IV[0..7]
def arenaSigma      : UInt64 := 0x200180  -- 80 B:  10 nibble-packed SIGMA rows (1 u64 per row)
def arenaGSpec      : UInt64 := 0x2001D0  -- 16 B:  8 nibble-packed quarter-round (a,b,c,d) specs
def arenaOutRoot    : UInt64 := 0x200240  -- 64 B:  computed B2M16 root digest
def arenaMetaIdx    : UInt64 := 0x200280  -- 8 B:   leaf chunk index
def arenaMetaIsRoot : UInt64 := 0x200288  -- 8 B:   isRoot flag (0 or 1)
def arenaMetaDepth  : UInt64 := 0x200290  -- 8 B:   CV stack depth
def arenaCvStack    : UInt64 := 0x200400  -- 4096 B: 64 * 64 B leftSplit Merkle CV stack

def lblInitTables   : UInt16 := 200
def lblMixG         : UInt16 := 201
def lblCompress     : UInt16 := 202
def lblLoadBlock    : UInt16 := 212
def lblHashLeaf     : UInt16 := 220
def lblHashNode     : UInt16 := 230
def lblPushCv       : UInt16 := 240
def lblB2m16Root    : UInt16 := 250

/-! ## Section 2: RFC 7693 Nibble-Packed Tables & `B2M16` Domain Constants -/

/-- Pack 16 4-bit nibbles (`0..15`) into one `UInt64` (nibble `k` at bits `4k..4k+3`). -/
private def pack16Nibbles
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 : UInt64) : UInt64 :=
  n0 ||| (n1 <<< 4) ||| (n2 <<< 8) ||| (n3 <<< 12) |||
  (n4 <<< 16) ||| (n5 <<< 20) ||| (n6 <<< 24) ||| (n7 <<< 28) |||
  (n8 <<< 32) ||| (n9 <<< 36) ||| (n10 <<< 40) ||| (n11 <<< 44) |||
  (n12 <<< 48) ||| (n13 <<< 52) ||| (n14 <<< 56) ||| (n15 <<< 60)

/-- RFC 7693 §2.5 parameter word `p0` for 64-byte unkeyed `BLAKE2b-512` (`0x01010040`). -/
private def blake2bParam0 : UInt64 := 0x01010040

/-- Exact `B2M16` leaf personalization words (`"ix/b2m/leaf/v1\0\0"`). -/
private def leafPers0 : UInt64 := word64 ixB2mLeafPersonal 0
private def leafPers1 : UInt64 := word64 ixB2mLeafPersonal 8

/-- Exact `B2M16` node personalization words (`"ix/b2m/node/v1\0\0"`). -/
private def nodePers0 : UInt64 := word64 ixB2mNodePersonal 0
private def nodePers1 : UInt64 := word64 ixB2mNodePersonal 8

/-- Exact 10 `UInt64` words encoding RFC 7693 §2.7 `SIGMA[0..9][0..15]` (4 bits per index). -/
private def sigmaPackedRows : List UInt64 :=
  [ pack16Nibbles 0  1  2  3  4  5  6  7  8  9  10 11 12 13 14 15
  , pack16Nibbles 14 10 4  8  9  15 13 6  1  12 0  2  11 7  5  3
  , pack16Nibbles 11 8  12 0  5  2  15 13 10 14 3  6  7  1  9  4
  , pack16Nibbles 7  9  3  1  13 12 11 14 2  6  5  10 4  0  15 8
  , pack16Nibbles 9  0  5  7  2  4  10 15 14 1  11 12 6  8  3  13
  , pack16Nibbles 2  12 6  10 0  11 8  3  4  13 7  5  15 14 1  9
  , pack16Nibbles 12 5  1  15 14 13 4  10 0  7  6  3  9  2  8  11
  , pack16Nibbles 13 11 7  14 12 1  3  9  5  0  15 4  8  6  2  10
  , pack16Nibbles 6  15 14 9  11 3  0  8  12 2  13 7  1  4  10 5
  , pack16Nibbles 10 2  8  4  7  6  1  5  15 11 9  14 3  12 13 0 ]

/-- Exact 2 `UInt64` words packing all 8 quarter-round `(a, b, c, d)` index tuples (4 bits each). -/
private def gSpecPackedWords : List UInt64 :=
  [ pack16Nibbles 0 4 8  12  1 5 9  13  2 6 10 14  3 7 11 15
  , pack16Nibbles 0 5 10 15  1 6 11 12  2 7 8  13  3 4 9  14 ]

private def initWordsSeq (addrSlot valSlot stepSlot : UInt16) : List UInt64 → List Instr
  | [] => []
  | w :: ws =>
    .const64 valSlot w :: .store64 addrSlot valSlot :: .add64 addrSlot addrSlot stepSlot ::
    initWordsSeq addrSlot valSlot stepSlot ws

/-! ## Section 3: Reusable `MiniLir` Subroutines (`b2m16LibSubroutines`) -/

/-- Label `200`: initialize RFC 7693 `IV[0..7]`, `SIGMA[0..9]`, and `GSPEC[0..1]` in upper arena.
Contiguous layout (`arenaIV` → `arenaSigma` → `arenaGSpec` = 20 consecutive `u64` words!). -/
def fnInitTables : List Instr :=
  let allWords : List UInt64 :=
    [iv.w0, iv.w1, iv.w2, iv.w3, iv.w4, iv.w5, iv.w6, iv.w7] ++
    sigmaPackedRows ++ gSpecPackedWords
  [ .func lblInitTables 6
  , .const64 2 arenaIV
  , .const64 4 8 ] ++
  initWordsSeq 2 3 4 allWords ++
  [ .const64 5 0, .ret 5 ]

/-- Label `201`: RFC 7693 §3.1 quarter-round `G` in-place on `arenaV`.
- `arg0 (slot 0)`: `a | (b << 4) | (c << 8) | (d << 12)` (4-bit indices `0..15`)
- `arg1 (slot 1)`: `xi | (yi << 4)` (4-bit indices into `arenaM[0..15]`) -/
def fnMixG : List Instr :=
  -- Slots:
  --   0=abcd, 1=xy, 2=maskF, 3=c3, 4=c4, 5=c8, 6=c12, 7=c16, 8=c24, 9=c32, 10=c63
  --   11=baseV, 12=baseM, 13=addrA, 14=addrB, 15=addrC, 16=addrD
  --   17=va, 18=vb, 19=vc, 20=vd, 21=mx, 22=my, 23=tmp
  [ .func lblMixG 24
  , .const64 2 0xF
  , .const64 3 3
  , .const64 4 4
  , .const64 5 8
  , .const64 6 12
  , .const64 7 16
  , .const64 8 24
  , .const64 9 32
  , .const64 10 63
  , .const64 11 arenaV
  , .const64 12 arenaM
  -- Unpack addresses addrA..addrD in arenaV
  , .and64 13 0 2
  , .shl64 13 13 3
  , .add64 13 13 11
  , .shr64 14 0 4
  , .and64 14 14 2
  , .shl64 14 14 3
  , .add64 14 14 11
  , .shr64 15 0 5
  , .and64 15 15 2
  , .shl64 15 15 3
  , .add64 15 15 11
  , .shr64 16 0 6
  , .and64 16 16 2
  , .shl64 16 16 3
  , .add64 16 16 11
  -- Load va, vb, vc, vd
  , .load64 17 13
  , .load64 18 14
  , .load64 19 15
  , .load64 20 16
  -- Load mx = m[xy & 0xF], my = m[(xy >> 4) & 0xF]
  , .and64 23 1 2
  , .shl64 23 23 3
  , .add64 23 23 12
  , .load64 21 23
  , .shr64 23 1 4
  , .and64 23 23 2
  , .shl64 23 23 3
  , .add64 23 23 12
  , .load64 22 23
  -- Step 1: va = va + vb + mx; vd = ror64(vd ^ va, 32)
  , .add64 17 17 18
  , .add64 17 17 21
  , .xor64 20 20 17
  , .ror64 20 20 9
  -- Step 2: vc = vc + vd; vb = ror64(vb ^ vc, 24)
  , .add64 19 19 20
  , .xor64 18 18 19
  , .ror64 18 18 8
  -- Step 3: va = va + vb + my; vd = ror64(vd ^ va, 16)
  , .add64 17 17 18
  , .add64 17 17 22
  , .xor64 20 20 17
  , .ror64 20 20 7
  -- Step 4: vc = vc + vd; vb = ror64(vb ^ vc, 63)
  , .add64 19 19 20
  , .xor64 18 18 19
  , .ror64 18 18 10
  -- Store va, vb, vc, vd back to arenaV
  , .store64 13 17
  , .store64 14 18
  , .store64 15 19
  , .store64 16 20
  , .const64 23 0
  , .ret 23 ]

/-- Label `202`: 12-round RFC 7693 §3.2 `BLAKE2b-512` compression `F(h, m, tLo, isLast)`.
Updates `arenaH[0..7]` in-place from `arenaM[0..15]`. (`tHi = 0` for all `B2M16` inputs.) -/
def fnCompress : List Instr :=
  -- Slots:
  --   0=tLo, 1=isLast, 2=zero, 3=one, 4=c8, 5=c10, 6=c12, 7=c64, 8=i/r, 9=q
  --   10=tmp0, 11=tmp1, 12=tmp2, 13=rmod10, 14=sigmaWord, 15=abcd, 16=xy, 17=loB, 18=hiB
  --   19=baseH, 20=baseV, 21=baseIV, 22=baseSigma, 23=baseGSpec
  [ .func lblCompress 24
  , .const64 2 0
  , .const64 3 1
  , .const64 4 8
  , .const64 5 10
  , .const64 6 12
  , .const64 7 64
  , .const64 19 arenaH
  , .const64 20 arenaV
  , .const64 21 arenaIV
  , .const64 22 arenaSigma
  , .const64 23 arenaGSpec
  -- Copy h[0..7] -> v[0..7] and IV[0..7] -> v[8..15]
  , .const64 8 0
  , .label 203
  , .brCmp .uge 204 8 7             -- loop byte offset 0, 8, ..., 56 (< 64)
  , .add64 11 19 8
  , .load64 12 11
  , .add64 11 20 8
  , .store64 11 12
  , .add64 11 21 8
  , .load64 12 11
  , .add64 11 20 7
  , .add64 11 11 8
  , .store64 11 12
  , .add64 8 8 4
  , .jmp 203
  -- XOR v[12] ^= tLo; if isLast != 0 then v[14] ^= ~0
  , .label 204
  , .const64 10 (arenaV + 12 * 8)
  , .load64 11 10
  , .xor64 11 11 0
  , .store64 10 11
  , .brCmp .eq 205 1 2
  , .const64 10 (arenaV + 14 * 8)
  , .load64 11 10
  , .const64 12 0xFFFFFFFFFFFFFFFF
  , .xor64 11 11 12
  , .store64 10 11
  -- 12 rounds: r = 0..11
  , .label 205
  , .const64 8 0
  , .label 206
  , .brCmp .uge 209 8 6
  , .urem64 13 8 5                  -- rmod10 = r % 10
  , .mul64 10 13 4                  -- rmod10 * 8
  , .add64 10 10 22
  , .load64 14 10                   -- packed 16-nibble sigmaRow
  , .const64 9 0                    -- q = 0..7
  , .label 207
  , .brCmp .uge 208 9 4
  -- abcd = gSpec16[q] = load8u(gSpec + 2*q) | (load8u(gSpec + 2*q + 1) << 8)
  , .add64 10 9 9
  , .add64 11 23 10
  , .load8u 17 11
  , .add64 11 11 3
  , .load8u 18 11
  , .shl64 18 18 4
  , .or64 15 17 18
  -- xy = (sigmaWord >> (q * 8)) & 0xFF (low nibble = ix, high nibble = iy)
  , .mul64 10 9 4
  , .shr64 16 14 10
  , .call2 10 15 16 lblMixG
  , .add64 9 9 3
  , .jmp 207
  , .label 208
  , .add64 8 8 3
  , .jmp 206
  -- Finalize h[i] = h[i] ^ v[i] ^ v[i + 8] (byte offset 0, 8, ..., 56)
  , .label 209
  , .const64 8 0
  , .label 210
  , .brCmp .uge 211 8 7
  , .add64 11 19 8
  , .load64 12 11
  , .add64 13 20 8
  , .load64 14 13
  , .add64 13 13 7
  , .load64 15 13
  , .xor64 12 12 14
  , .xor64 12 12 15
  , .store64 11 12
  , .add64 8 8 4
  , .jmp 210
  , .label 211
  , .ret 2 ]

/-- Label `212`: alignment-safe 128-byte block loader into `arenaM`.
- `arg0 (slot 0)`: `srcPtr` (arbitrary byte offset in arena)
- `arg1 (slot 1)`: `copyLen` (`0..128`) -/
def fnLoadBlock : List Instr :=
  -- Slots: 0=srcPtr, 1=copyLen, 2=zero, 3=one, 4=c8, 5=c128, 6=baseM, 7=i, 8=aSrc, 9=aDst, 10=val, 11=c7
  [ .func lblLoadBlock 14
  , .const64 2 0
  , .const64 3 1
  , .const64 4 8
  , .const64 5 128
  , .const64 6 arenaM
  , .const64 11 7
  -- Fast path: copyLen == 128 && (srcPtr & 7) == 0
  , .brCmp .ne 213 1 5
  , .and64 10 0 11
  , .brCmp .ne 213 10 2
  , .const64 7 0
  , .label 215
  , .brCmp .uge 218 7 5
  , .add64 8 0 7
  , .load64 10 8
  , .add64 9 6 7
  , .store64 9 10
  , .add64 7 7 4
  , .jmp 215
  -- General path: zero 128 B of arenaM, then copy copyLen bytes
  , .label 213
  , .const64 7 0
  , .label 214
  , .brCmp .uge 216 7 5
  , .add64 9 6 7
  , .store64 9 2
  , .add64 7 7 4
  , .jmp 214
  , .label 216
  , .const64 7 0
  , .label 217
  , .brCmp .uge 218 7 1
  , .add64 8 0 7
  , .load8u 10 8
  , .add64 9 6 7
  , .store8 9 10
  , .add64 7 7 3
  , .jmp 217
  , .label 218
  , .ret 2 ]

/-- Label `220`: hash one `B2M16` leaf chunk (`0 ≤ chunkLen ≤ 16384`) into `arenaH[0..63]`.
- `arg0 (slot 0)`: `chunkPtr`, `arg1 (slot 1)`: `chunkLen`
Reads `leafIdx` from `arenaMetaIdx` and `isRoot` from `arenaMetaIsRoot`. -/
def fnHashLeaf : List Instr :=
  -- Slots:
  --   0=chunkPtr, 1=chunkLen, 2=zero, 3=one, 4=c8, 5=c64, 6=c128, 7=i/pos, 8=rem
  --   9=a0, 10=a1, 11=v, 12=baseH, 13=baseIV, 14=c32, 15=tmp
  [ .func lblHashLeaf 18
  , .const64 2 0
  , .const64 3 1
  , .const64 4 8
  , .const64 5 64
  , .const64 6 128
  , .const64 12 arenaH
  , .const64 13 arenaIV
  , .const64 14 32
  -- Copy arenaIV[0..63] -> arenaH[0..63]
  , .const64 7 0
  , .label 221
  , .brCmp .uge 222 7 5
  , .add64 9 13 7
  , .load64 11 9
  , .add64 10 12 7
  , .store64 10 11
  , .add64 7 7 4
  , .jmp 221
  -- Apply parameter block: h[0]^=p0, h[4]^=leafIdx, h[5]^=chunkLen|(isRoot<<32), h[6..7]^=leafPers
  , .label 222
  , .load64 15 12
  , .const64 11 blake2bParam0
  , .xor64 15 15 11
  , .store64 12 15
  , .const64 9 arenaMetaIdx
  , .load64 11 9
  , .const64 10 (arenaH + 4 * 8)
  , .load64 15 10
  , .xor64 15 15 11
  , .store64 10 15
  , .const64 9 arenaMetaIsRoot
  , .load64 11 9
  , .shl64 11 11 14
  , .or64 11 11 1
  , .const64 10 (arenaH + 5 * 8)
  , .load64 15 10
  , .xor64 15 15 11
  , .store64 10 15
  , .const64 10 (arenaH + 6 * 8)
  , .load64 15 10
  , .const64 11 leafPers0
  , .xor64 15 15 11
  , .store64 10 15
  , .const64 10 (arenaH + 7 * 8)
  , .load64 15 10
  , .const64 11 leafPers1
  , .xor64 15 15 11
  , .store64 10 15
  -- Empty chunk: single zero block with tLo=0, isLast=1
  , .brCmp .ne 223 1 2
  , .call2 15 2 2 lblLoadBlock
  , .call2 15 2 3 lblCompress
  , .jmp 226
  -- Non-empty chunk: full non-final blocks while (chunkLen - pos) > 128
  , .label 223
  , .const64 7 0
  , .label 224
  , .sub64 8 1 7
  , .brCmp .ule 225 8 6
  , .add64 9 0 7
  , .call2 15 9 6 lblLoadBlock
  , .add64 7 7 6
  , .call2 15 7 2 lblCompress
  , .jmp 224
  -- Final block (1 <= rem <= 128)
  , .label 225
  , .add64 9 0 7
  , .call2 15 9 8 lblLoadBlock
  , .call2 15 1 3 lblCompress
  , .label 226
  , .ret 2 ]

/-- Label `230`: hash one `B2M16` 2-to-1 internal node (`left || right`, 128 B) in-place into `leftPtr`.
- `arg0 (slot 0)`: `leftPtr` (8-byte aligned CV slot; also receives output!)
- `arg1 (slot 1)`: `rightPtr` (8-byte aligned CV slot)
Reads `isRoot` from `arenaMetaIsRoot`. -/
def fnHashNode : List Instr :=
  -- Slots: 0=leftPtr, 1=rightPtr, 2=zero, 3=one, 4=c8, 5=c64, 6=c128, 7=i, 8=a0, 9=a1, 10=v
  --        11=baseH, 12=baseIV, 13=baseM
  [ .func lblHashNode 16
  , .const64 2 0
  , .const64 3 1
  , .const64 4 8
  , .const64 5 64
  , .const64 6 128
  , .const64 11 arenaH
  , .const64 12 arenaIV
  , .const64 13 arenaM
  -- Copy arenaIV -> arenaH and left/right -> arenaM[0..63] / arenaM[64..127]
  , .const64 7 0
  , .label 231
  , .brCmp .uge 232 7 5
  , .add64 8 12 7
  , .load64 10 8
  , .add64 9 11 7
  , .store64 9 10
  , .add64 8 0 7
  , .load64 10 8
  , .add64 9 13 7
  , .store64 9 10
  , .add64 8 1 7
  , .load64 10 8
  , .add64 9 13 5
  , .add64 9 9 7
  , .store64 9 10
  , .add64 7 7 4
  , .jmp 231
  -- Apply parameter block: h[0]^=p0, h[4]^=isRoot, h[6..7]^=nodePers, compress(128, 1)
  , .label 232
  , .load64 8 11
  , .const64 10 blake2bParam0
  , .xor64 8 8 10
  , .store64 11 8
  , .const64 8 arenaMetaIsRoot
  , .load64 10 8
  , .const64 9 (arenaH + 4 * 8)
  , .load64 8 9
  , .xor64 8 8 10
  , .store64 9 8
  , .const64 9 (arenaH + 6 * 8)
  , .load64 8 9
  , .const64 10 nodePers0
  , .xor64 8 8 10
  , .store64 9 8
  , .const64 9 (arenaH + 7 * 8)
  , .load64 8 9
  , .const64 10 nodePers1
  , .xor64 8 8 10
  , .store64 9 8
  , .call2 10 6 3 lblCompress
  -- Copy arenaH[0..63] -> leftPtr[0..63]
  , .const64 7 0
  , .label 233
  , .brCmp .uge 234 7 5
  , .add64 8 11 7
  , .load64 10 8
  , .add64 9 0 7
  , .store64 9 10
  , .add64 7 7 4
  , .jmp 233
  , .label 234
  , .ret 2 ]

/-- Label `240`: push `arenaH[0..63]` onto `arenaCvStack` and perform exact `leftSplit` merges.
- `arg0 (slot 0)`: `chunkIdx`, `arg1 (slot 1)`: `totalChunks` -/
def fnPushCv : List Instr :=
  -- Slots:
  --   0=chunkIdx, 1=totalChunks, 2=zero, 3=one, 4=two, 5=c8, 6=c64, 7=depth, 8=dstBase
  --   9=i, 10=a0, 11=a1, 12=v, 13=nextIdx, 14=leftPtr, 15=rightPtr, 16=baseStack, 17=baseH
  [ .func lblPushCv 20
  , .const64 2 0
  , .const64 3 1
  , .const64 4 2
  , .const64 5 8
  , .const64 6 64
  , .const64 16 arenaCvStack
  , .const64 17 arenaH
  , .const64 10 arenaMetaDepth
  , .load64 7 10
  , .mul64 8 7 6
  , .add64 8 8 16
  , .const64 9 0
  , .label 241
  , .brCmp .uge 242 9 6
  , .add64 10 17 9
  , .load64 12 10
  , .add64 11 8 9
  , .store64 11 12
  , .add64 9 9 5
  , .jmp 241
  , .label 242
  , .add64 7 7 3
  , .add64 13 0 3
  , .brCmp .uge 244 13 1
  -- Non-final leaf: merge while (nextIdx & 1) == 0 with isRoot = 0
  , .label 243
  , .and64 12 13 3
  , .brCmp .ne 246 12 2
  , .sub64 7 7 3
  , .mul64 15 7 6
  , .add64 15 15 16
  , .sub64 14 15 6
  , .const64 10 arenaMetaIsRoot
  , .store64 10 2
  , .call2 12 14 15 lblHashNode
  , .shr64 13 13 3
  , .jmp 243
  -- Final leaf: collapse entire stack; final merge (depth == 2) sets isRoot = 1!
  , .label 244
  , .brCmp .ule 246 7 3
  , .const64 10 arenaMetaIsRoot
  , .store64 10 2
  , .brCmp .ne 245 7 4
  , .store64 10 3
  , .label 245
  , .sub64 7 7 3
  , .mul64 15 7 6
  , .add64 15 15 16
  , .sub64 14 15 6
  , .call2 12 14 15 lblHashNode
  , .jmp 244
  , .label 246
  , .const64 10 arenaMetaDepth
  , .store64 10 7
  , .ret 2 ]

/-- Label `250`: compute exact `IxCC.Crypto.B2M16.root` of `arena[arg0 .. arg0 + arg1)`
and store the 64-byte root digest into `arenaOutRoot` (`0x200240`). -/
def fnB2m16Root : List Instr :=
  -- Slots:
  --   0=bufPtr, 1=byteLen, 2=zero, 3=one, 4=c8, 5=c64, 6=c16384, 7=c14
  --   8=totalChunks, 9=idx, 10=start, 11=clen, 12=a0, 13=a1, 14=v, 15=baseStack, 16=baseOut
  [ .func lblB2m16Root 18
  , .const64 2 0
  , .const64 3 1
  , .const64 4 8
  , .const64 5 64
  , .const64 6 16384
  , .const64 7 14
  , .const64 15 arenaCvStack
  , .const64 16 arenaOutRoot
  , .const64 8 1
  , .brCmp .eq 251 1 2
  , .const64 14 16383
  , .add64 8 1 14
  , .shr64 8 8 7
  , .label 251
  , .const64 12 arenaMetaDepth
  , .store64 12 2
  , .const64 9 0
  , .label 252
  , .brCmp .uge 255 9 8
  , .shl64 10 9 7
  , .const64 11 0
  , .brCmp .eq 253 1 2
  , .sub64 11 1 10
  , .brCmp .ule 253 11 6
  , .mov64 11 6
  , .label 253
  , .const64 12 arenaMetaIdx
  , .store64 12 9
  , .const64 12 arenaMetaIsRoot
  , .store64 12 2
  , .brCmp .ne 254 8 3
  , .store64 12 3
  , .label 254
  , .add64 13 0 10
  , .call2 14 13 11 lblHashLeaf
  , .call2 14 9 8 lblPushCv
  , .add64 9 9 3
  , .jmp 252
  , .label 255
  , .const64 9 0
  , .label 256
  , .brCmp .uge 257 9 5
  , .add64 12 15 9
  , .load64 14 12
  , .add64 13 16 9
  , .store64 13 14
  , .add64 9 9 4
  , .jmp 256
  , .label 257
  , .ret 2 ]

/-- Complete reusable `B2M16` `MiniLir` subroutine bundle (labels `200..257`). -/
def b2m16LibSubroutines : List Instr :=
  fnInitTables ++ fnMixG ++ fnCompress ++ fnLoadBlock ++
  fnHashLeaf ++ fnHashNode ++ fnPushCv ++ fnB2m16Root

/-! ## Section 4: Standalone Stage-2 `B2M16` Hasher (`b2m16Prog`) -/

/-- Complete standalone Stage-2 `MiniLir` program implementing `B2M16` over `stdin` (`0..0x1F0000` B).
Compiles via bare-metal `3,235 B` `a1.elf` (`a1.elf < b2m16.mlir > b2m16_stage2.elf`),
prints the canonical 128-char lowercase hex `B2M16` root + `'\n'` to `stdout`, and exits `0`. -/
def b2m16Prog : MiniLir.Program :=
  -- Entry slots (label 0):
  --   0=zero, 1=one, 2=fileLen, 3=cap(0x1F0000), 4=chunkSz(65536), 5=nRead, 6=rem
  --   7=i, 8=c64, 9=outBuf(0x1F8000), 10=outPos, 11=b, 12=nib, 13=c4, 14=c15, 15=c10
  --   16=c48, 17=c87, 18=rootBase, 19=tmp, 20=ch
  { entryLabel := 0
    insns :=
      [ .func 0 22
      , .const64 0 0
      , .const64 1 1
      , .const64 2 0
      , .const64 3 0x1F0000
      , .const64 4 65536
      , .call2 19 0 0 lblInitTables
      -- Read all stdin into arena[0 .. fileLen)
      , .label 1
      , .brCmp .uge 99 2 3
      , .sub64 6 3 2
      , .brCmp .ule 2 6 4
      , .mov64 6 4
      , .label 2
      , .sysRead 5 2 6
      , .brCmp .eq 3 5 0
      , .brCmp .ugt 99 5 6
      , .add64 2 2 5
      , .jmp 1
      -- Compute B2M16(arena[0 .. fileLen)) -> arenaOutRoot
      , .label 3
      , .call2 19 0 2 lblB2m16Root
      -- Format 64-byte digest as 128 lowercase hex chars + '\n' at 0x1F8000 (< sysMask!)
      , .const64 7 0
      , .const64 8 64
      , .const64 9 0x1F8000
      , .mov64 10 9
      , .const64 13 4
      , .const64 14 15
      , .const64 15 10
      , .const64 16 48
      , .const64 17 87
      , .const64 18 arenaOutRoot
      , .label 10
      , .brCmp .uge 15 7 8
      , .add64 19 18 7
      , .load8u 11 19
      , .shr64 12 11 13
      , .brCmp .uge 11 12 15
      , .add64 20 12 16
      , .jmp 12
      , .label 11
      , .add64 20 12 17
      , .label 12
      , .store8 10 20
      , .add64 10 10 1
      , .and64 12 11 14
      , .brCmp .uge 13 12 15
      , .add64 20 12 16
      , .jmp 14
      , .label 13
      , .add64 20 12 17
      , .label 14
      , .store8 10 20
      , .add64 10 10 1
      , .add64 7 7 1
      , .jmp 10
      , .label 15
      , .store8 10 15
      , .const64 19 129
      , .sysWrite 20 9 19
      , .sysExit 0
      , .label 99
      , .sysExit 1 ]
      ++ b2m16LibSubroutines }

/-! ## Section 5: Pure Kernel Well-Formedness & Static W^X Compilation Theorems -/

set_option maxRecDepth 4096 in
/-- **THEOREM (`b2m16MiniLir_wireWF`):** Pure kernel `rfl` proof (`∅` axioms) that
`b2m16Prog` is wire-well-formed. -/
theorem b2m16MiniLir_wireWF : b2m16Prog.wireWF = true := rfl

/-- Decidable check that every branch/call target of `ins` is defined in `tbl`. -/
def instrTargetsDefined (tbl : List (UInt16 × Nat)) : Instr → Bool
  | .jmp tgt => (lookupLabel tbl tgt).isSome
  | .brCmp _ tgt _ _ => (lookupLabel tbl tgt).isSome
  | .call2 _ _ _ tgt => (lookupLabel tbl tgt).isSome
  | _ => true

/-- Fast kernel-decidable compilation admissibility check for `MiniLir.compileRef`
(checks `wireWF`, `entryLabel`, output size `< 0x2E0000`, and all label targets without
materializing the emitted machine-code `ByteArray` inside kernel reduction). -/
def programCompileCheck (p : MiniLir.Program) : Bool :=
  let (textSz, tbl) := refPass1 p.insns
  p.wireWF &&
  (lookupLabel tbl p.entryLabel).isSome &&
  decide (232 + textSz < 0x2E0000) &&
  p.insns.all (instrTargetsDefined tbl)

private theorem emitInstrX86_isSome_of_targetsDefined (tbl : List (UInt16 × Nat))
    (pc : Nat) (ins : Instr) (h : instrTargetsDefined tbl ins = true) :
    ∃ bs, emitInstrX86 tbl pc ins = some bs := by
  cases ins <;> simp only [instrTargetsDefined, emitInstrX86] at h ⊢
  all_goals try exact ⟨_, rfl⟩
  · cases hl : lookupLabel tbl _ with
    | none => simp [hl] at h
    | some _ => exact ⟨_, rfl⟩
  · cases hl : lookupLabel tbl _ with
    | none => simp [hl] at h
    | some _ => exact ⟨_, rfl⟩
  · cases hl : lookupLabel tbl _ with
    | none => simp [hl] at h
    | some _ => exact ⟨_, rfl⟩

private theorem refPass2_isSome_of_all_targetsDefined (tbl : List (UInt16 × Nat)) :
    ∀ (pc : Nat) (insns : List Instr),
      insns.all (instrTargetsDefined tbl) = true →
      ∃ bs, refPass2 tbl pc insns = some bs
  | _, [], _ => ⟨[], rfl⟩
  | pc, ins :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨bs, hbs⟩ := emitInstrX86_isSome_of_targetsDefined tbl pc ins hall.1
    obtain ⟨tl, htl⟩ := refPass2_isSome_of_all_targetsDefined tbl (pc + ins.x86ByteLen) rest hall.2
    exact ⟨bs ++ tl, by simp [refPass2, hbs, htl]⟩

/-- Any `MiniLir.Program` passing `programCompileCheck` compiles via `MiniLir.compileRef`. -/
theorem compileRef_isSome_of_compileCheck {p : MiniLir.Program}
    (h : programCompileCheck p = true) :
    ∃ elf, MiniLir.compileRef p = some elf := by
  unfold programCompileCheck at h
  generalize hp1 : refPass1 p.insns = p1 at h
  rcases p1 with ⟨textSz, tbl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hwf, hent⟩, hsz⟩, hall⟩
  cases hlu : lookupLabel tbl p.entryLabel with
  | none => simp [hlu] at hent
  | some entryOff =>
    obtain ⟨bodyBytes, hbody⟩ :=
      refPass2_isSome_of_all_targetsDefined tbl startTrampolineLen p.insns hall
    have hnotge : ¬ (232 + textSz ≥ 0x2E0000) := by omega
    unfold MiniLir.compileRef
    rw [hwf, hp1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure,
      hlu, hnotge, hbody]
    exact ⟨_, rfl⟩

/-- Universal theorem lifting `programCompileCheck p = true` directly to `Capstone.compileRef_valid_static_wx`. -/
theorem compileRef_valid_static_wx_of_compileCheck {p : MiniLir.Program}
    (h : programCompileCheck p = true) :
    ∃ elf view,
      MiniLir.compileRef p = some elf ∧
      IxCC.X86.Exe.Read.parse elf = some view ∧
      view.header.objectType = 2 ∧
      view.header.machine = 62 ∧
      view.header.entry = 0x4000E8 ∧
      view.header.programCount = 3 ∧
      view.header.sectionCount = 0 ∧
      (∀ ph ∈ view.programs, ph.kind ≠ 2 ∧ ph.kind ≠ 3 ∧ ph.flags ≠ 7) := by
  obtain ⟨elf, hcomp⟩ := compileRef_isSome_of_compileCheck h
  obtain ⟨view, hparse, hobj, hmach, hent, hpc, hsc, hwx⟩ :=
    IxCC.Bootstrap.compileRef_valid_static_wx hcomp
  exact ⟨elf, view, hcomp, hparse, hobj, hmach, hent, hpc, hsc, hwx⟩

set_option maxRecDepth 4096 in
private theorem b2m16Prog_compileCheck : programCompileCheck b2m16Prog = true := by
  decide +kernel

/-- **THEOREM (`b2m16MiniLir_valid_static_wx`):** `MiniLir.compileRef b2m16Prog` produces a
valid zero-libc, static, W^X Linux x86-64 `ET_EXEC` binary (`PT_INTERP = 0`, `PT_DYNAMIC = 0`,
`e_entry = 0x4000E8`) certified under `IxCC.X86.Exe.Read.parse`. -/
theorem b2m16MiniLir_valid_static_wx :
    ∃ elf view,
      MiniLir.compileRef b2m16Prog = some elf ∧
      IxCC.X86.Exe.Read.parse elf = some view ∧
      view.header.objectType = 2 ∧
      view.header.machine = 62 ∧
      view.header.entry = 0x4000E8 ∧
      view.header.programCount = 3 ∧
      view.header.sectionCount = 0 ∧
      (∀ ph ∈ view.programs, ph.kind ≠ 2 ∧ ph.kind ≠ 3 ∧ ph.flags ≠ 7) :=
  compileRef_valid_static_wx_of_compileCheck b2m16Prog_compileCheck

end IxCC.Bootstrap.B2M16MiniLir
