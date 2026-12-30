import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Ixon.V3.Env
import IxCC.Crypto.B2M16

/-!
# Self-Hosted Compiler Wire Codec: Compact Authenticated Environment (`DecodedEnvOut`)

Lossless first-order binary codec between `StageIxonDecode` (`st0`) and `StageAutoHints` (`st1`).
Carries:
- Resolved root addresses (resolved in Stage 0 so the ~25 MiB §4/§5 metadata never crosses stages)
- Optional role binding (`0xE5`)
- Delta-encoded `(addrOff, dataOff, dataLen)` span tables for `blobs` and `consts`
  (strictly ascending by 64-byte `B2M16` address)
- One contiguous raw slice of the authenticated `.ixe` blobs+consts region, appended with a
  single `ByteArray.copySlice` on encode and referenced zero-copy on decode.

Also provides shared zero-allocation primitives used across Stages 0, 1, and 2:
- Register-only pure 64-byte `B2M16` (`b2m16Slice`, `b2m16SliceMatches`, `b2m16Bytes`,
  `b2m16LeafHashAt`, `b2m16NodeHash`, and mutual-block projection hashes
  `b2m16DPrjAddr`/`b2m16IPrjAddr`/`b2m16RPrjAddr`/`b2m16CPrjAddr`)
- Allocation-free 64-byte address comparison (`cmpAddr`, `cmpAddrAt`, `cmpBuf64`, `addrEqAt`, `buf64Eq`)
- Binary search over sorted `ObjSpan` tables (`findSpanIdx`)
- Fast 512-bit pin conversion (`addrOfNatFast`)
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.V3EnvCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Crypto.B2M16 (Digest64 Block iv compress pair64Block chunkCount leftSplit)

abbrev IxAddr := IxCC.Ixon.Address

/-! ## Allocation-Free 64-Byte Address Comparisons & Pin Conversion -/

private def cmpBytes64Aux (a b : ByteArray) (aOff bOff : Nat) : Nat → Nat → Ordering
  | 0, _ => .eq
  | rem + 1, i =>
    let x := a.get! (aOff + i)
    let y := b.get! (bOff + i)
    if x < y then .lt
    else if y < x then .gt
    else cmpBytes64Aux a b aOff bOff rem (i + 1)

/-- Allocation-free lexicographic comparison of two `Address`es (identical to `Address.cmpBytes`). -/
@[inline] def cmpAddr (a b : IxAddr) : Ordering :=
  cmpBytes64Aux a.hash b.hash 0 0 64 0

/-- Allocation-free lexicographic comparison of `buf[off .. off+64)` against `target`. -/
@[inline] def cmpAddrAt (buf : ByteArray) (off : Nat) (target : IxAddr) : Ordering :=
  cmpBytes64Aux buf target.hash off 0 64 0

/-- Allocation-free lexicographic comparison of two 64-byte spans inside `buf`. -/
@[inline] def cmpBuf64 (buf : ByteArray) (offA offB : Nat) : Ordering :=
  cmpBytes64Aux buf buf offA offB 64 0

private def eqBytes64Aux (a b : ByteArray) (aOff bOff : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if a.get! (aOff + i) != b.get! (bOff + i) then false
    else eqBytes64Aux a b aOff bOff rem (i + 1)

/-- Allocation-free equality check between `buf[off .. off+64)` and `target`. -/
@[inline] def addrEqAt (buf : ByteArray) (off : Nat) (target : IxAddr) : Bool :=
  eqBytes64Aux buf target.hash off 0 64 0

/-- Allocation-free equality check between two 64-byte spans inside `buf`. -/
@[inline] def buf64Eq (buf : ByteArray) (offA offB : Nat) : Bool :=
  eqBytes64Aux buf buf offA offB 64 0

@[inline] private def pushU64BE (acc : ByteArray) (w : UInt64) : ByteArray :=
  let acc := acc.push ((w >>> 56) &&& 0xFF).toUInt8
  let acc := acc.push ((w >>> 48) &&& 0xFF).toUInt8
  let acc := acc.push ((w >>> 40) &&& 0xFF).toUInt8
  let acc := acc.push ((w >>> 32) &&& 0xFF).toUInt8
  let acc := acc.push ((w >>> 24) &&& 0xFF).toUInt8
  let acc := acc.push ((w >>> 16) &&& 0xFF).toUInt8
  let acc := acc.push ((w >>> 8) &&& 0xFF).toUInt8
  acc.push (w &&& 0xFF).toUInt8

/-- Convert a 512-bit `Nat` pin to a 64-byte `Address` using only 7 divisions by `2^64`
instead of 64 bignum exponentiations (`Pinned.addrOfNat`). -/
def addrOfNatFast (n : Nat) : IxAddr :=
  let m64 : Nat := 18446744073709551616
  let w0 : UInt64 := UInt64.ofNat (n % m64)
  let q1 := n / m64
  let w1 : UInt64 := UInt64.ofNat (q1 % m64)
  let q2 := q1 / m64
  let w2 : UInt64 := UInt64.ofNat (q2 % m64)
  let q3 := q2 / m64
  let w3 : UInt64 := UInt64.ofNat (q3 % m64)
  let q4 := q3 / m64
  let w4 : UInt64 := UInt64.ofNat (q4 % m64)
  let q5 := q4 / m64
  let w5 : UInt64 := UInt64.ofNat (q5 % m64)
  let q6 := q5 / m64
  let w6 : UInt64 := UInt64.ofNat (q6 % m64)
  let w7 : UInt64 := UInt64.ofNat (q6 / m64)
  let b := ByteArray.emptyWithCapacity 64
  let b := pushU64BE (pushU64BE (pushU64BE (pushU64BE
             (pushU64BE (pushU64BE (pushU64BE (pushU64BE b w7) w6) w5) w4) w3) w2) w1) w0
  match IxCC.Ixon.Address.ofBytes? b with
  | some a => a
  | none => default

/-! ## Pure Zero-Copy Slice-Based 64-Byte `B2M16` (Bit-For-Bit Identical to `IxCC.Crypto.B2M16.root`) -/

@[inline] private def loadU64LEFull (buf : ByteArray) (off : Nat) : UInt64 :=
  (buf.get! off).toUInt64 |||
  ((buf.get! (off + 1)).toUInt64 <<< 8) |||
  ((buf.get! (off + 2)).toUInt64 <<< 16) |||
  ((buf.get! (off + 3)).toUInt64 <<< 24) |||
  ((buf.get! (off + 4)).toUInt64 <<< 32) |||
  ((buf.get! (off + 5)).toUInt64 <<< 40) |||
  ((buf.get! (off + 6)).toUInt64 <<< 48) |||
  ((buf.get! (off + 7)).toUInt64 <<< 56)

@[inline] private def loadU64LEPartial (buf : ByteArray) (off endOff : Nat) : UInt64 :=
  let b0 := if off < endOff then (buf.get! off).toUInt64 else 0
  let b1 := if off + 1 < endOff then (buf.get! (off + 1)).toUInt64 else 0
  let b2 := if off + 2 < endOff then (buf.get! (off + 2)).toUInt64 else 0
  let b3 := if off + 3 < endOff then (buf.get! (off + 3)).toUInt64 else 0
  let b4 := if off + 4 < endOff then (buf.get! (off + 4)).toUInt64 else 0
  let b5 := if off + 5 < endOff then (buf.get! (off + 5)).toUInt64 else 0
  let b6 := if off + 6 < endOff then (buf.get! (off + 6)).toUInt64 else 0
  let b7 := if off + 7 < endOff then (buf.get! (off + 7)).toUInt64 else 0
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
    (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

private def loadBlock128Full (buf : ByteArray) (off : Nat) : Block :=
  ⟨loadU64LEFull buf off,         loadU64LEFull buf (off + 8),
   loadU64LEFull buf (off + 16),  loadU64LEFull buf (off + 24),
   loadU64LEFull buf (off + 32),  loadU64LEFull buf (off + 40),
   loadU64LEFull buf (off + 48),  loadU64LEFull buf (off + 56),
   loadU64LEFull buf (off + 64),  loadU64LEFull buf (off + 72),
   loadU64LEFull buf (off + 80),  loadU64LEFull buf (off + 88),
   loadU64LEFull buf (off + 96),  loadU64LEFull buf (off + 104),
   loadU64LEFull buf (off + 112), loadU64LEFull buf (off + 120)⟩

private def loadBlock128Partial (buf : ByteArray) (off endOff : Nat) : Block :=
  ⟨loadU64LEPartial buf off endOff,         loadU64LEPartial buf (off + 8) endOff,
   loadU64LEPartial buf (off + 16) endOff,  loadU64LEPartial buf (off + 24) endOff,
   loadU64LEPartial buf (off + 32) endOff,  loadU64LEPartial buf (off + 40) endOff,
   loadU64LEPartial buf (off + 48) endOff,  loadU64LEPartial buf (off + 56) endOff,
   loadU64LEPartial buf (off + 64) endOff,  loadU64LEPartial buf (off + 72) endOff,
   loadU64LEPartial buf (off + 80) endOff,  loadU64LEPartial buf (off + 88) endOff,
   loadU64LEPartial buf (off + 96) endOff,  loadU64LEPartial buf (off + 104) endOff,
   loadU64LEPartial buf (off + 112) endOff, loadU64LEPartial buf (off + 120) endOff⟩

@[inline] private def b2m16LeafInit (idx : UInt64) (len : Nat) (isRoot : Bool) : Digest64 :=
  let p0 : UInt64 := 0x01010040
  let p5 : UInt64 := len.toUInt32.toUInt64 ||| ((if isRoot then (1 : UInt64) else 0) <<< 32)
  ⟨iv.w0 ^^^ p0, iv.w1, iv.w2, iv.w3,
   iv.w4 ^^^ idx, iv.w5 ^^^ p5,
   iv.w6 ^^^ 0x6c2f6d32622f7869, iv.w7 ^^^ 0x000031762f666165⟩

@[inline] private def b2m16NodeDigest (left right : Digest64) (isRoot : Bool) : Digest64 :=
  let p0 : UInt64 := 0x01010040
  let p4 : UInt64 := if isRoot then 1 else 0
  let h0 : Digest64 :=
    ⟨iv.w0 ^^^ p0, iv.w1, iv.w2, iv.w3,
     iv.w4 ^^^ p4, iv.w5,
     iv.w6 ^^^ 0x6e2f6d32622f7869, iv.w7 ^^^ 0x000031762f65646f⟩
  compress h0 (pair64Block left right) 128 0 true

private def b2m16LeafLoop (buf : ByteArray) : Nat → Digest64 → Nat → Nat → UInt64 → Digest64
  | 0, h, off, rem, tLo =>
    compress h (loadBlock128Partial buf off (off + rem)) (tLo + rem.toUInt64) 0 true
  | fuel + 1, h, off, rem, tLo =>
    if rem ≤ 128 then
      let blk :=
        if rem == 128 then loadBlock128Full buf off
        else loadBlock128Partial buf off (off + rem)
      compress h blk (tLo + rem.toUInt64) 0 true
    else
      let tLo' := tLo + 128
      let h' := compress h (loadBlock128Full buf off) tLo' 0 false
      b2m16LeafLoop buf fuel h' (off + 128) (rem - 128) tLo'

private def b2m16LeafSlice (buf : ByteArray) (start len : Nat) (idx : UInt64)
    (isRoot : Bool) : Digest64 :=
  let h0 := b2m16LeafInit idx len isRoot
  if len == 0 then compress h0 Block.zero 0 0 true
  else b2m16LeafLoop buf 130 h0 start len 0

private def b2m16SubtreeSlice (buf : ByteArray) (baseOff totalLen : Nat) :
    Nat → Nat → Nat → Bool → Digest64
  | 0, _, _, _ => Digest64.zero
  | fuel + 1, startChunk, count, isRoot =>
    if count ≤ 1 then
      let chunkOff := (startChunk.toUInt64 <<< 14).toNat
      let len :=
        if totalLen == 0 then 0
        else if chunkOff + 16384 ≤ totalLen then 16384
        else if chunkOff < totalLen then totalLen - chunkOff
        else 0
      b2m16LeafSlice buf (baseOff + chunkOff) len startChunk.toUInt64 isRoot
    else
      let split := leftSplit count
      let leftCv := b2m16SubtreeSlice buf baseOff totalLen fuel startChunk split false
      let rightCv := b2m16SubtreeSlice buf baseOff totalLen fuel (startChunk + split) (count - split) false
      b2m16NodeDigest leftCv rightCv isRoot

private def b2m16RootDigest (buf : ByteArray) (start len : Nat) : Digest64 :=
  let n := chunkCount len
  b2m16SubtreeSlice buf start len 64 0 n true

/-- Alpha-distinct from `WireBuf.wU64` (swapped parameter order `(w, b)` vs `(w, v)`) so Ixon
content-addressing never merges `digestToAddr`'s boxed 64-byte address builder with `WBuf`'s
packed `.w8` `wU64`. -/
@[inline] private def pushU64LETo (w : UInt64) (b : ByteArray) : ByteArray :=
  let b := b.push (w &&& 0xFF).toUInt8
  let b := b.push ((w >>> 8) &&& 0xFF).toUInt8
  let b := b.push ((w >>> 16) &&& 0xFF).toUInt8
  let b := b.push ((w >>> 24) &&& 0xFF).toUInt8
  let b := b.push ((w >>> 32) &&& 0xFF).toUInt8
  let b := b.push ((w >>> 40) &&& 0xFF).toUInt8
  let b := b.push ((w >>> 48) &&& 0xFF).toUInt8
  b.push ((w >>> 56) &&& 0xFF).toUInt8

private def digestToAddr (d : Digest64) : IxAddr :=
  let b := ByteArray.emptyWithCapacity 64
  let b := pushU64LETo d.w0 b
  let b := pushU64LETo d.w1 b
  let b := pushU64LETo d.w2 b
  let b := pushU64LETo d.w3 b
  let b := pushU64LETo d.w4 b
  let b := pushU64LETo d.w5 b
  let b := pushU64LETo d.w6 b
  let b := pushU64LETo d.w7 b
  match IxCC.Ixon.Address.ofBytes? b with
  | some a => a
  | none => default

private def digestMatchesBuf64 (d : Digest64) (buf : ByteArray) (off : Nat) : Bool :=
  loadU64LEFull buf off == d.w0 &&
  loadU64LEFull buf (off + 8) == d.w1 &&
  loadU64LEFull buf (off + 16) == d.w2 &&
  loadU64LEFull buf (off + 24) == d.w3 &&
  loadU64LEFull buf (off + 32) == d.w4 &&
  loadU64LEFull buf (off + 40) == d.w5 &&
  loadU64LEFull buf (off + 48) == d.w6 &&
  loadU64LEFull buf (off + 56) == d.w7

/-- Pure zero-copy 64-byte `B2M16` of `buf[start .. start + len)`. -/
def b2m16Slice (buf : ByteArray) (start len : Nat) : IxAddr :=
  digestToAddr (b2m16RootDigest buf start len)

/-- Zero-allocation check that `B2M16(buf[dataOff .. dataOff + dataLen)) == buf[addrOff .. addrOff + 64)`. -/
def b2m16SliceMatches (buf : ByteArray) (dataOff dataLen addrOff : Nat) : Bool :=
  digestMatchesBuf64 (b2m16RootDigest buf dataOff dataLen) buf addrOff

/-- Pure 64-byte `B2M16` of an entire `ByteArray`. -/
def b2m16Bytes (bs : ByteArray) : IxAddr :=
  b2m16Slice bs 0 bs.size

/-- Zero-allocation `.ixe` Merkle leaf hash `B2M16(0x00 || buf[addrOff .. addrOff + 64))`
(matches `IxCC.Ixon.Merkle.leafHashBy IxCC.Ixon.Address.b2m16Pure`). -/
def b2m16LeafHashAt (buf : ByteArray) (addrOff : Nat) : IxAddr :=
  let w0 := loadU64LEFull buf addrOff
  let w1 := loadU64LEFull buf (addrOff + 8)
  let w2 := loadU64LEFull buf (addrOff + 16)
  let w3 := loadU64LEFull buf (addrOff + 24)
  let w4 := loadU64LEFull buf (addrOff + 32)
  let w5 := loadU64LEFull buf (addrOff + 40)
  let w6 := loadU64LEFull buf (addrOff + 48)
  let w7 := loadU64LEFull buf (addrOff + 56)
  let blk : Block :=
    ⟨w0 <<< 8,
     (w0 >>> 56) ||| (w1 <<< 8),
     (w1 >>> 56) ||| (w2 <<< 8),
     (w2 >>> 56) ||| (w3 <<< 8),
     (w3 >>> 56) ||| (w4 <<< 8),
     (w4 >>> 56) ||| (w5 <<< 8),
     (w5 >>> 56) ||| (w6 <<< 8),
     (w6 >>> 56) ||| (w7 <<< 8),
     w7 >>> 56, 0, 0, 0, 0, 0, 0, 0⟩
  digestToAddr (compress (b2m16LeafInit 0 65 true) blk 65 0 true)

/-- Zero-allocation `.ixe` Merkle node hash `B2M16(0x01 || left[64] || right[64])`
(matches `IxCC.Ixon.Merkle.nodeHashBy IxCC.Ixon.Address.b2m16Pure`). -/
def b2m16NodeHash (left right : IxAddr) : IxAddr :=
  let l0 := loadU64LEFull left.hash 0
  let l1 := loadU64LEFull left.hash 8
  let l2 := loadU64LEFull left.hash 16
  let l3 := loadU64LEFull left.hash 24
  let l4 := loadU64LEFull left.hash 32
  let l5 := loadU64LEFull left.hash 40
  let l6 := loadU64LEFull left.hash 48
  let l7 := loadU64LEFull left.hash 56
  let r0 := loadU64LEFull right.hash 0
  let r1 := loadU64LEFull right.hash 8
  let r2 := loadU64LEFull right.hash 16
  let r3 := loadU64LEFull right.hash 24
  let r4 := loadU64LEFull right.hash 32
  let r5 := loadU64LEFull right.hash 40
  let r6 := loadU64LEFull right.hash 48
  let r7 := loadU64LEFull right.hash 56
  let blk0 : Block :=
    ⟨(1 : UInt64) ||| (l0 <<< 8),
     (l0 >>> 56) ||| (l1 <<< 8),
     (l1 >>> 56) ||| (l2 <<< 8),
     (l2 >>> 56) ||| (l3 <<< 8),
     (l3 >>> 56) ||| (l4 <<< 8),
     (l4 >>> 56) ||| (l5 <<< 8),
     (l5 >>> 56) ||| (l6 <<< 8),
     (l6 >>> 56) ||| (l7 <<< 8),
     (l7 >>> 56) ||| (r0 <<< 8),
     (r0 >>> 56) ||| (r1 <<< 8),
     (r1 >>> 56) ||| (r2 <<< 8),
     (r2 >>> 56) ||| (r3 <<< 8),
     (r3 >>> 56) ||| (r4 <<< 8),
     (r4 >>> 56) ||| (r5 <<< 8),
     (r5 >>> 56) ||| (r6 <<< 8),
     (r6 >>> 56) ||| (r7 <<< 8)⟩
  let h1 := compress (b2m16LeafInit 0 129 true) blk0 128 0 false
  let blk1 : Block := ⟨r7 >>> 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  digestToAddr (compress h1 blk1 129 0 true)

/-- Write TagN (`f = 0`, flag 0) for a `UInt64` into a `ByteArray`. -/
def pushTagN0 (w : ByteArray) (v : UInt64) : ByteArray :=
  if v < 128 then w.push v.toUInt8
  else if v < 16512 then
    let d := v - 128
    (w.push ((128 : UInt64) + (d >>> 8)).toUInt8).push (d &&& 0xFF).toUInt8
  else if v < 82048 then
    let d := v - 16512
    ((w.push 192).push (d &&& 0xFF).toUInt8).push ((d >>> 8) &&& 0xFF).toUInt8
  else if v < 16859264 then
    let d := v - 82048
    (((w.push 193).push (d &&& 0xFF).toUInt8).push ((d >>> 8) &&& 0xFF).toUInt8).push
      ((d >>> 16) &&& 0xFF).toUInt8
  else if v < 4311826560 then
    let d := v - 16859264
    ((((w.push 194).push (d &&& 0xFF).toUInt8).push ((d >>> 8) &&& 0xFF).toUInt8).push
      ((d >>> 16) &&& 0xFF).toUInt8).push ((d >>> 24) &&& 0xFF).toUInt8
  else
    let d := v - 4311826560
    let w := w.push 195
    let w := w.push (d &&& 0xFF).toUInt8
    let w := w.push ((d >>> 8) &&& 0xFF).toUInt8
    let w := w.push ((d >>> 16) &&& 0xFF).toUInt8
    let w := w.push ((d >>> 24) &&& 0xFF).toUInt8
    let w := w.push ((d >>> 32) &&& 0xFF).toUInt8
    let w := w.push ((d >>> 40) &&& 0xFF).toUInt8
    let w := w.push ((d >>> 48) &&& 0xFF).toUInt8
    w.push ((d >>> 56) &&& 0xFF).toUInt8

private def pushAddr64 (w : ByteArray) (a : IxAddr) : ByteArray :=
  let rec go (h : ByteArray) : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc => go h rem (i + 1) (acc.push (h.get! i))
  go a.hash 64 0 w

private def projAddr1 (hdrByte : UInt8) (block : IxAddr) (idx : UInt64) : IxAddr :=
  let w := ByteArray.emptyWithCapacity 80
  let w := pushTagN0 (w.push hdrByte) idx
  let w := pushAddr64 w block
  let w := (((w.push 0).push 0).push 0).push 0
  b2m16Bytes w

/-- Fast pure `B2M16` mirror of `IxCC.Ixon.V3.defnProjAddr` (`0xD7`). -/
def b2m16DPrjAddr (block : IxAddr) (idx : UInt64) : IxAddr := projAddr1 0xD7 block idx

/-- Fast pure `B2M16` mirror of `IxCC.Ixon.V3.indcProjAddr` (`0xD6`). -/
def b2m16IPrjAddr (block : IxAddr) (idx : UInt64) : IxAddr := projAddr1 0xD6 block idx

/-- Fast pure `B2M16` mirror of `IxCC.Ixon.V3.recrProjAddr` (`0xD5`). -/
def b2m16RPrjAddr (block : IxAddr) (idx : UInt64) : IxAddr := projAddr1 0xD5 block idx

/-- Fast pure `B2M16` mirror of `IxCC.Ixon.V3.ctorProjAddr` (`0xD4`). -/
def b2m16CPrjAddr (block : IxAddr) (idx cidx : UInt64) : IxAddr :=
  let w := ByteArray.emptyWithCapacity 88
  let w := pushTagN0 (pushTagN0 (w.push 0xD4) idx) cidx
  let w := pushAddr64 w block
  let w := (((w.push 0).push 0).push 0).push 0
  b2m16Bytes w

/-! ## Compact Zero-Copy Environment Spans & Wire Codec -/

/-- One authenticated object span inside `rawData`:
- `rawData[addrOff .. addrOff + 64)` is the 64-byte `B2M16` address.
- `rawData[dataOff .. dataOff + dataLen)` are the authenticated object bytes. -/
structure ObjSpan where
  addrOff : Nat
  dataOff : Nat
  dataLen : Nat
  deriving Inhabited

/-- Extract the 64-byte `Address` of an `ObjSpan` from `rawData`. -/
def spanAddr (rawData : ByteArray) (sp : ObjSpan) : IxAddr :=
  match IxCC.Ixon.Address.ofBytes? (sliceBytes rawData sp.addrOff (sp.addrOff + 64)) with
  | some a => a
  | none => default

private def findSpanLoop (rawData : ByteArray) (spans : Array ObjSpan) (target : IxAddr) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := (lo + hi) / 2
      let sp := spans[mid]!
      match cmpAddrAt rawData sp.addrOff target with
      | .eq => some mid
      | .lt => findSpanLoop rawData spans target fuel (mid + 1) hi
      | .gt => findSpanLoop rawData spans target fuel lo mid

/-- O(log N) allocation-free binary search over a sorted `Array ObjSpan`. -/
def findSpanIdx (rawData : ByteArray) (spans : Array ObjSpan) (target : IxAddr) : Option Nat :=
  findSpanLoop rawData spans target 32 0 spans.size

structure DecodedEnvOut where
  cmd           : UInt8
  flags         : UInt8
  packTail      : ByteArray
  resolvedRoots : Array (IxAddr × Option String)
  binding       : Option IxCC.Ixon.V3.Binding
  blobs         : Array ObjSpan
  consts        : Array ObjSpan
  rawData       : ByteArray
  rawOff        : Nat
  rawLen        : Nat
  deriving Inhabited

private def pushZeroBytes : Nat → WBuf → WBuf
  | 0, w => w
  | n + 1, w => pushZeroBytes n (w.push 0)

def wAddr (w : WBuf) (a : IxAddr) : WBuf :=
  if a.hash.size == 64 then wAppend w a.hash
  else pushZeroBytes 64 w

def rAddr (b : ByteArray) (off : Nat) : RRes IxAddr :=
  if off + 64 > b.size then .err "v3env: truncated address"
  else match IxCC.Ixon.Address.ofBytes? (sliceBytes b off (off + 64)) with
    | some a => .ok a (off + 64)
    | none => .err "v3env: bad address bytes"

private def wOptString (w : WBuf) : Option String → WBuf
  | none => w.push 0
  | some s => wString (w.push 1) s

private def rOptString (b : ByteArray) (off : Nat) : RRes (Option String) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o1 => .ok none o1
  | .ok 1 o1 => match rString b o1 with
    | .err e => .err e | .ok s o2 => .ok (some s) o2
  | .ok _ _ => .err "invalid Option tag"

private def wBinding (w : WBuf) (bd : IxCC.Ixon.V3.Binding) : WBuf :=
  wBytes (wAddr w bd.address) bd.bytes

private def rBinding (b : ByteArray) (off : Nat) : RRes IxCC.Ixon.V3.Binding :=
  match rAddr b off with
  | .err e => .err e
  | .ok address o1 => match rBytes b o1 with
  | .err e => .err e
  | .ok bytes o2 => .ok { address, bytes } o2

private def wOptBinding (w : WBuf) : Option IxCC.Ixon.V3.Binding → WBuf
  | none => w.push 0
  | some bd => wBinding (w.push 1) bd

private def rOptBinding (b : ByteArray) (off : Nat) : RRes (Option IxCC.Ixon.V3.Binding) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o1 => .ok none o1
  | .ok 1 o1 => match rBinding b o1 with
    | .err e => .err e | .ok bd o2 => .ok (some bd) o2
  | .ok _ _ => .err "invalid Option tag"

private def wRootPairsLoop (arr : Array (IxAddr × Option String)) : Nat → Nat → WBuf → WBuf
  | 0, _, w => w
  | rem + 1, i, w =>
    let p := arr[i]!
    wRootPairsLoop arr rem (i + 1) (wOptString (wAddr w p.1) p.2)

private def rRootPairsLoop (b : ByteArray) (off : Nat) :
    Nat → Array (IxAddr × Option String) → RRes (Array (IxAddr × Option String))
  | 0, acc => .ok acc off
  | rem + 1, acc => match rAddr b off with
    | .err e => .err e | .ok a o1 => match rOptString b o1 with
    | .err e => .err e | .ok nm o2 => rRootPairsLoop b o2 rem (acc.push (a, nm))

private def wSpansLoop (spans : Array ObjSpan) : Nat → Nat → Nat → WBuf → WBuf
  | 0, _, _, w => w
  | rem + 1, i, prev, w =>
    let sp := spans[i]!
    let addrDelta := sp.addrOff - prev
    let hdrDelta := sp.dataOff - (sp.addrOff + 64)
    let w := wNat64 (wNat64 (wNat64 w addrDelta) hdrDelta) sp.dataLen
    wSpansLoop spans rem (i + 1) (sp.dataOff + sp.dataLen) w

/-- Delta-encode an array of strictly sequential `ObjSpan`s relative to `prev` (returns `WBuf`
directly with no `Prod.mk` wrapper). -/
def wSpans (w : WBuf) (prev : Nat) (spans : Array ObjSpan) : WBuf :=
  wSpansLoop spans spans.size 0 prev (wNat64 w spans.size)

private def rSpansLoop (b : ByteArray) (rawEnd : Nat) :
    Nat → Nat → Nat → Array ObjSpan → RRes (Array ObjSpan × Nat)
  | 0, cur, prev, acc => .ok (acc, prev) cur
  | rem + 1, cur, prev, acc =>
    match rNat64 b cur with
    | .err e => .err e
    | .ok addrDelta c1 => match rNat64 b c1 with
    | .err e => .err e
    | .ok hdrDelta c2 => match rNat64 b c2 with
    | .err e => .err e
    | .ok dataLen c3 =>
      let addrOff := prev + addrDelta
      let dataOff := addrOff + 64 + hdrDelta
      let nextPrev := dataOff + dataLen
      if nextPrev > rawEnd then .err "v3env: span exceeds raw payload"
      else rSpansLoop b rawEnd rem c3 nextPrev (acc.push { addrOff, dataOff, dataLen })

/-- Decode delta-encoded `ObjSpan`s (producing absolute offsets in `b`, bounded by `rawEnd`). -/
def rSpans (b : ByteArray) (off prev rawEnd : Nat) : RRes (Array ObjSpan × Nat) :=
  match rNat64 b off with
  | .err e => .err e
  | .ok n o1 => rSpansLoop b rawEnd n o1 prev (Array.mkEmpty n)

/-- Append `rawData[rawOff .. rawOff + rawLen)` to header `w` while keeping `w` statically
`.packed .w8` (`0x7F02`, 512 MiB max) even when `rawData` is the boxed `0x7F01` export parameter. -/
def appendRawSlice (w rawData : ByteArray) (rawOff rawLen : Nat) : ByteArray :=
  if rawLen == 0 then w
  else wAppendSlice w rawData rawOff rawLen

def encodeDecodedEnvOut (o : DecodedEnvOut) : ByteArray :=
  let w := wEmpty (o.rawLen + 262144)
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wRootPairsLoop o.resolvedRoots o.resolvedRoots.size 0 (wNat64 w o.resolvedRoots.size)
  let w := wOptBinding w o.binding
  let w := wNat64 w o.rawLen
  let w := wSpans w o.rawOff o.blobs
  let prev1 :=
    if o.blobs.isEmpty then o.rawOff
    else let last := o.blobs.back!; last.dataOff + last.dataLen
  let w := wSpans w prev1 o.consts
  appendRawSlice w o.rawData o.rawOff o.rawLen

def decodeDecodedEnvOut (b : ByteArray) : Except String DecodedEnvOut :=
  match rU8 b 0 with
  | .err e => .error e | .ok cmd o1 => match rU8 b o1 with
  | .err e => .error e | .ok flags o2 => match rBytes b o2 with
  | .err e => .error e | .ok packTail o3 => match rNat64 b o3 with
  | .err e => .error e | .ok nRoots o3b => match rRootPairsLoop b o3b nRoots (Array.mkEmpty nRoots) with
  | .err e => .error e | .ok resolvedRoots o4 => match rOptBinding b o4 with
  | .err e => .error e | .ok binding o5 => match rNat64 b o5 with
  | .err e => .error e | .ok rawLen o6 =>
    if rawLen > b.size then .error "v3env: rawLen exceeds buffer"
    else
      let rawBase := b.size - rawLen
      match rSpans b o6 rawBase b.size with
      | .err e => .error e | .ok (blobs, prev1) o7 => match rSpans b o7 prev1 b.size with
      | .err e => .error e | .ok (consts, _) o8 =>
        if o8 != rawBase then
          .error s!"v3env: raw payload offset mismatch (expected {rawBase}, got {o8})"
        else
          .ok { cmd, flags, packTail, resolvedRoots, binding
                blobs, consts, rawData := b, rawOff := rawBase, rawLen }

end IxCC.Bootstrap.SelfHost.V3EnvCodec
