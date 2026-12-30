module

public import Ix.Ixon
public import Ix.KernelCheck.WholeFast
public import Ix.Cli.CheckLeanTargets
import Ix.KernelCheck.FastCanonical
import all Init.Util

/-! # Single-Pass Verified `.ixe` Loader (`Ix.KernelCheck.FastLoad`)

Fuses the `.ixe` deserialization/serde-gate pass (`Ixon.deEnvVerifiedLazyIO`),
the constant validation/skeleton pass (`CheckLeanCmd.validateAndSketchChunk`),
and the `B2M16` proof-carrying cache construction (`WholeFast.VerifiedConst` /
`VerifiedBlob`) into **ONE parallel pass** over §1 (blobs) and §2 (constants)
without modifying `Ix/Ixon.lean`.

Additionally supports **overlapped §4/§5 name verification** (`loadVerifiedSplit`)
for CLI whole-artifact checks (`workers > 1`): §4/§5 framing is skipped in ~10ms
so §6/§7/Merkle/EOF verify immediately and certified whole-artifact checking
(`WholeFast.certifyFastIO`) starts immediately while §4 (`topologicalSortNames`)
and §5 (`verifyAllNamedSpans`) finish concurrently in a background task that is
joined fail-closed before any verdict or output is emitted. -/

public section

namespace Ix.KernelCheck.FastLoad

open Ixon Ix.Kernel.Admission Ix.Kernel.Reader
open Benchmarks.Kernel.CheckIxeStep
open Ix.KernelCheck.WholeFast

-- Lean v4.37.1 requires a closed `Nonempty` witness for `unsafe Runtime.markPersistent`.
local instance {α : Type} : Nonempty (α → BaseIO α) := ⟨pure⟩

private def skipBytes (n : Nat) : GetM Nat := do
  let st ← get
  if st.bytes.size - st.idx < n then
    throw s!"skipBytes: need {n} bytes, have {st.bytes.size - st.idx}"
  set { st with idx := st.idx + n }
  pure st.idx

private def liftExcept {α : Type} : Except String α → GetM α
  | .ok a => pure a
  | .error e => throw e

private def reserCheck (label : String) (start : Nat) (frag : ByteArray) : GetM Unit := do
  let st ← get
  let spanLen := st.idx - start
  if frag.size != spanLen then
    throw s!"serde gate ({label}): writer produced {frag.size} bytes for the {spanLen}-byte span at offset {start}"
  if !Ixon.fragMatchesAt st.bytes start frag then
    throw s!"serde gate ({label}): writer bytes differ from input in span {start}..{st.idx}"

private def checkSpan (label : String) (bytes : ByteArray) (start endIdx : Nat)
    (frag : ByteArray) : Except String Unit := do
  let spanLen := endIdx - start
  if frag.size != spanLen then
    throw s!"serde gate ({label}): writer produced {frag.size} bytes for the {spanLen}-byte span at offset {start}"
  if !Ixon.fragMatchesAt bytes start frag then
    throw s!"serde gate ({label}): writer bytes differ from input in span {start}..{endIdx}"

/-- Zero-allocation byte check for `putTagN 0 0 value` starting at `idx`, returning
`some nextIdx` iff `bytes[idx..nextIdx)` matches `runPut (putTagN 0 0 value)`. -/
@[inline] private def tag0MatchesAt (bytes : ByteArray) (idx : Nat) (value : UInt64) : Option Nat :=
  let v := value.toNat
  if v < 128 then
    if h : idx < bytes.size then
      if bytes.get idx h == v.toUInt8 then some (idx + 1) else none
    else none
  else if v < 16512 then
    if h : idx + 1 < bytes.size then
      let d := v - 128
      if bytes.get idx (by omega) == (128 + (d >>> 8)).toUInt8 &&
         bytes.get (idx + 1) h == (d &&& 0xFF).toUInt8 then
        some (idx + 2)
      else none
    else none
  else if v < 82048 then
    if h : idx + 2 < bytes.size then
      let d := v - 16512
      if bytes.get idx (by omega) == 192 &&
         bytes.get (idx + 1) (by omega) == (d &&& 0xFF).toUInt8 &&
         bytes.get (idx + 2) h == ((d >>> 8) &&& 0xFF).toUInt8 then
        some (idx + 3)
      else none
    else none
  else if v < 16859264 then
    if h : idx + 3 < bytes.size then
      let d := v - 82048
      if bytes.get idx (by omega) == 193 &&
         bytes.get (idx + 1) (by omega) == (d &&& 0xFF).toUInt8 &&
         bytes.get (idx + 2) (by omega) == ((d >>> 8) &&& 0xFF).toUInt8 &&
         bytes.get (idx + 3) h == ((d >>> 16) &&& 0xFF).toUInt8 then
        some (idx + 4)
      else none
    else none
  else if v < 4311826560 then
    if h : idx + 4 < bytes.size then
      let d := v - 16859264
      if bytes.get idx (by omega) == 194 &&
         bytes.get (idx + 1) (by omega) == (d &&& 0xFF).toUInt8 &&
         bytes.get (idx + 2) (by omega) == ((d >>> 8) &&& 0xFF).toUInt8 &&
         bytes.get (idx + 3) (by omega) == ((d >>> 16) &&& 0xFF).toUInt8 &&
         bytes.get (idx + 4) h == ((d >>> 24) &&& 0xFF).toUInt8 then
        some (idx + 5)
      else none
    else none
  else
    none

/-- Direct zero-allocation TagN(f=0) reader matching `Ixon.getTagN 0` exactly. -/
@[inline] private def readTag0Fast (bytes : ByteArray) (idx : Nat) : Except String (UInt64 × Nat) :=
  if h0 : idx < bytes.size then
    let b := (bytes.get idx h0).toNat
    if b < 128 then
      .ok (b.toUInt64, idx + 1)
    else if b < 192 then
      if h1 : idx + 1 < bytes.size then
        let lo := (bytes.get (idx + 1) h1).toNat
        .ok ((128 + ((b - 128) <<< 8) + lo).toUInt64, idx + 2)
      else .error "getU8: unexpected EOF"
    else
      let c := b - 192
      let readLE (n : Nat) (base : Nat) : Except String (UInt64 × Nat) :=
        if idx + 1 + n ≤ bytes.size then
          Id.run do
            let mut acc : Nat := 0
            let mut shift : Nat := 0
            for j in [0:n] do
              acc := acc + (bytes.get! (idx + 1 + j)).toNat <<< shift
              shift := shift + 8
            let v := base + acc
            if n == 8 && v ≥ 2 ^ 64 then
              return .error "TagN value exceeds UInt64"
            return .ok (v.toUInt64, idx + 1 + n)
        else .error "getU64TrimmedLE: unexpected EOF"
      if c == 0 then readLE 2 16512
      else if c == 1 then readLE 3 82048
      else if c == 2 then readLE 4 16859264
      else if c == 3 then readLE 8 4311826560
      else .error s!"getTagNWide: invalid wide code {c}"
  else .error "getU8: unexpected EOF"

/-- Fast streaming TagN(f=0) reader returning `(val, nextIdx)` with `nextIdx = 0`
on EOF, invalid code, or 8-byte wide value (which falls back to full `GetM`/`PutM`).
Because a valid TagN consumes at least 1 byte, `nextIdx ≥ 1` unambiguously indicates success. -/
@[inline] private def readTag0Stream (bytes : ByteArray) (idx eEnd : Nat) : UInt64 × Nat :=
  if idx < eEnd then
    let b := (bytes.get! idx).toNat
    if b < 128 then
      (b.toUInt64, idx + 1)
    else if b < 192 then
      if idx + 1 < eEnd then
        let lo := (bytes.get! (idx + 1)).toNat
        ((128 + ((b - 128) <<< 8) + lo).toUInt64, idx + 2)
      else (0, 0)
    else if b == 192 then
      if idx + 3 ≤ eEnd then
        let v := 16512 + (bytes.get! (idx + 1)).toNat + ((bytes.get! (idx + 2)).toNat <<< 8)
        (v.toUInt64, idx + 3)
      else (0, 0)
    else if b == 193 then
      if idx + 4 ≤ eEnd then
        let v := 82048 + (bytes.get! (idx + 1)).toNat
          + ((bytes.get! (idx + 2)).toNat <<< 8)
          + ((bytes.get! (idx + 3)).toNat <<< 16)
        (v.toUInt64, idx + 4)
      else (0, 0)
    else if b == 194 then
      if idx + 5 ≤ eEnd then
        let v := 16859264 + (bytes.get! (idx + 1)).toNat
          + ((bytes.get! (idx + 2)).toNat <<< 8)
          + ((bytes.get! (idx + 3)).toNat <<< 16)
          + ((bytes.get! (idx + 4)).toNat <<< 24)
        (v.toUInt64, idx + 5)
      else (0, 0)
    else (0, 0)
  else (0, 0)

/-- Zero-allocation canonical TagN(f=0) skipper returning `nextIdx` (`0` = fallback). -/
@[inline] private def skipTag0Stream (bytes : ByteArray) (idx eEnd : Nat) : Nat :=
  if idx < eEnd then
    let b := (bytes.get! idx).toNat
    if b < 128 then idx + 1
    else if b < 192 then if idx + 1 < eEnd then idx + 2 else 0
    else if b == 192 then if idx + 3 ≤ eEnd then idx + 3 else 0
    else if b == 193 then if idx + 4 ≤ eEnd then idx + 4 else 0
    else if b == 194 then if idx + 5 ≤ eEnd then idx + 5 else 0
    else 0
  else 0

/-- O(log n) zero-filled `ByteArray` builder without boxed `Array UInt8`. -/
private def mkZeroBytes (n : Nat) : ByteArray := Id.run do
  if n == 0 then return ByteArray.empty
  let mut b := ByteArray.emptyWithCapacity n
  let initLen := Nat.min n 64
  for _ in [:initLen] do b := b.push 0
  for _ in [:32] do
    if b.size * 2 ≤ n then b := b ++ b
    else break
  if b.size < n then
    b := b ++ b.extract 0 (n - b.size)
  return b

/-- Compare 64 bytes at `backing[off..off+64)` against 64-byte `addr.hash`. -/
private def cmpBackingAddr (backing : ByteArray) (off : Nat) (addr : Address) : Ordering :=
  let h := addr.hash
  let rec go (i : Nat) : Ordering :=
    if _ : i < 64 then
      let b1 := backing.get! (off + i)
      let b2 := h.get! i
      if b1 < b2 then .lt
      else if b1 > b2 then .gt
      else go (i + 1)
    else .eq
  termination_by 64 - i
  go 0

/-- Binary search for 64-byte `backing[parentOff..parentOff+64)` inside a single
first-byte bucket of indices sorted ascending by `nameRev[idx]`. Returns
`nameRev.size` if absent. -/
private def findParentIdxInBucket (backing : ByteArray) (parentOff : Nat)
    (nameRev : Array Address) (bucket : Array Nat) : Nat :=
  let rec go (lo hi : Nat) : Nat :=
    if _ : lo < hi then
      let mid := lo + (hi - lo) / 2
      let idx := bucket[mid]!
      match cmpBackingAddr backing parentOff nameRev[idx]! with
      | .lt => go lo mid
      | .gt => go (mid + 1) hi
      | .eq => idx
    else nameRev.size
  termination_by hi - lo
  go 0 bucket.size

private theorem usize_le_of_lt {a b : USize} (h : a < b) : a ≤ b :=
  USize.le_iff_toNat_le.mpr (Nat.le_of_lt (USize.lt_iff_toNat_lt.mp h))

private theorem usize_add_lt_of_sub {cur eEnd d : USize}
    (hLe : cur ≤ eEnd) (hd : d < eEnd - cur) : (cur + d).toNat < eEnd.toNat := by
  have h1 := USize.le_iff_toNat_le.mp hLe
  have h2 := USize.lt_iff_toNat_lt.mp hd
  rw [USize.toNat_sub_of_le eEnd cur hLe] at h2
  have hEndLt : eEnd.toNat < USize.size := eEnd.toBitVec.isLt
  have hlt : cur.toNat + d.toNat < USize.size := by omega
  rw [USize.toNat_add, Nat.mod_eq_of_lt hlt]
  omega

private theorem usize_add_lt_of_le_sub {cur eEnd : USize} {k d : Nat}
    (hLe : cur ≤ eEnd) (hk : USize.ofNat k ≤ eEnd - cur) (hdk : d < k) (hk32 : k < 4294967296) :
    (cur + USize.ofNat d).toNat < eEnd.toNat := by
  have h1 := USize.le_iff_toNat_le.mp hLe
  have h2 := USize.le_iff_toNat_le.mp hk
  rw [USize.toNat_sub_of_le eEnd cur hLe, USize.toNat_ofNat_of_lt_32 hk32] at h2
  have hd : (USize.ofNat d).toNat = d := USize.toNat_ofNat_of_lt_32 (by omega)
  have hEndLt : eEnd.toNat < USize.size := eEnd.toBitVec.isLt
  have hlt : cur.toNat + (USize.ofNat d).toNat < USize.size := by omega
  rw [USize.toNat_add, Nat.mod_eq_of_lt hlt, hd]
  omega

private theorem usize_add_small_lt {off : USize} {sz d : Nat}
    (h : off.toNat + d < sz) (hsz : sz ≤ USize.size) : (off + USize.ofNat d).toNat < sz := by
  have hEq : USize.size = 2 ^ System.Platform.numBits := rfl
  have hd : (USize.ofNat d).toNat = d := USize.toNat_ofNat_of_lt (by omega)
  rw [USize.toNat_add, hd, Nat.mod_eq_of_lt (by omega)]
  exact h

private theorem usize_add_le_of_le {off : USize} {d k sz : Nat}
    (h : off.toNat + d + k ≤ sz) (hsz : sz ≤ USize.size) (hd : d < 4294967296) (hk : 0 < k := by decide) :
    (off + OfNat.ofNat d).toNat + k ≤ sz := by
  have h1 : (OfNat.ofNat d : USize).toNat = d := USize.toNat_ofNat_of_lt_32 hd
  have hEq : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem usize_lit_add_le {d k sz : Nat}
    (h : d + k ≤ sz) (hd : d < 4294967296) : (OfNat.ofNat d : USize).toNat + k ≤ sz := by
  have h1 : (OfNat.ofNat d : USize).toNat = d := USize.toNat_ofNat_of_lt_32 hd
  omega

private theorem usize_sub_1_lt {x n : USize} {sz : Nat}
    (hPos : (0 : USize) < x) (hlt : x < n) (hLo : n.toNat ≤ sz) : (x - 1).toNat < sz := by
  have h0 : (0 : USize).toNat = 0 := USize.toNat_ofNat_of_lt_32 (by decide)
  have h1 : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)
  have hPos' : 0 < x.toNat := by have := USize.lt_iff_toNat_lt.mp hPos; omega
  have hlt' : x.toNat < n.toNat := USize.lt_iff_toNat_lt.mp hlt
  have hle : (1 : USize) ≤ x := USize.le_iff_toNat_le.mpr (by omega)
  rw [USize.toNat_sub_of_le x 1 hle, h1]; omega

private theorem usize_add_1_toNat {x n : USize} (hlt : x < n) : (x + 1).toNat = x.toNat + 1 := by
  have h1 : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)
  have hlt' : x.toNat < n.toNat := USize.lt_iff_toNat_lt.mp hlt
  have hn : n.toNat < 2 ^ System.Platform.numBits := n.toBitVec.isLt
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]

/-- Unboxed 64-bit little-endian load from `bytes[off .. off + 8)` using `USize` `uget`. -/
@[inline] private def loadU64LEU (bytes : ByteArray) (off : USize)
    (h : off.toNat + 8 ≤ bytes.size) (hsz : bytes.size ≤ USize.size) : UInt64 :=
  (bytes.uget off (by omega)).toUInt64
    ||| ((bytes.uget (off + 1) (usize_add_small_lt (d := 1) (by omega) hsz)).toUInt64 <<< 8)
    ||| ((bytes.uget (off + 2) (usize_add_small_lt (d := 2) (by omega) hsz)).toUInt64 <<< 16)
    ||| ((bytes.uget (off + 3) (usize_add_small_lt (d := 3) (by omega) hsz)).toUInt64 <<< 24)
    ||| ((bytes.uget (off + 4) (usize_add_small_lt (d := 4) (by omega) hsz)).toUInt64 <<< 32)
    ||| ((bytes.uget (off + 5) (usize_add_small_lt (d := 5) (by omega) hsz)).toUInt64 <<< 40)
    ||| ((bytes.uget (off + 6) (usize_add_small_lt (d := 6) (by omega) hsz)).toUInt64 <<< 48)
    ||| ((bytes.uget (off + 7) (usize_add_small_lt (d := 7) (by omega) hsz)).toUInt64 <<< 56)

/-- Straight-line 8×`UInt64` equality check of `backing[off .. off + 64)` against `addr.hash`. -/
@[inline] private def eqBackingAddr64U (backing : ByteArray) (off : USize)
    (hOff : off.toNat + 64 ≤ backing.size) (hBsz : backing.size ≤ USize.size) (addr : Address) : Bool :=
  let h := addr.hash
  if h2 : h.size = 64 then
    have h64 : h.size ≤ USize.size := by rw [h2]; exact Nat.le_trans (by decide : 64 ≤ 2 ^ 32) USize.le_size
    loadU64LEU backing off (by omega) hBsz == loadU64LEU h 0 (usize_lit_add_le (d := 0) (by omega) (by decide)) h64 &&
    loadU64LEU backing (off + 8) (usize_add_le_of_le (d := 8) (by omega) hBsz (by decide)) hBsz ==
      loadU64LEU h 8 (usize_lit_add_le (d := 8) (by omega) (by decide)) h64 &&
    loadU64LEU backing (off + 16) (usize_add_le_of_le (d := 16) (by omega) hBsz (by decide)) hBsz ==
      loadU64LEU h 16 (usize_lit_add_le (d := 16) (by omega) (by decide)) h64 &&
    loadU64LEU backing (off + 24) (usize_add_le_of_le (d := 24) (by omega) hBsz (by decide)) hBsz ==
      loadU64LEU h 24 (usize_lit_add_le (d := 24) (by omega) (by decide)) h64 &&
    loadU64LEU backing (off + 32) (usize_add_le_of_le (d := 32) (by omega) hBsz (by decide)) hBsz ==
      loadU64LEU h 32 (usize_lit_add_le (d := 32) (by omega) (by decide)) h64 &&
    loadU64LEU backing (off + 40) (usize_add_le_of_le (d := 40) (by omega) hBsz (by decide)) hBsz ==
      loadU64LEU h 40 (usize_lit_add_le (d := 40) (by omega) (by decide)) h64 &&
    loadU64LEU backing (off + 48) (usize_add_le_of_le (d := 48) (by omega) hBsz (by decide)) hBsz ==
      loadU64LEU h 48 (usize_lit_add_le (d := 48) (by omega) (by decide)) h64 &&
    loadU64LEU backing (off + 56) (usize_add_le_of_le (d := 56) (by omega) hBsz (by decide)) hBsz ==
      loadU64LEU h 56 (usize_lit_add_le (d := 56) (by omega) (by decide)) h64
  else false

@[inline] private def eqBackingAddr64 (backing : ByteArray) (off : Nat) (addr : Address) : Bool :=
  let offU := off.toUSize
  if h : offU.toNat = off ∧ off + 64 ≤ backing.size ∧ backing.size ≤ USize.size then
    eqBackingAddr64U backing offU (by omega) h.2.2 addr
  else false

/-- Zero-allocation check for `runPut (Serialize.put addr; putTagN 0 0 len)` against
`bytes[start..endIdx)`, falling back to `checkSpan` on any mismatch for exact errors. -/
@[inline] private def checkAddrTag0Span (label : String) (bytes : ByteArray)
    (start endIdx : Nat) (addr : Address) (len : UInt64) : Except String Unit :=
  if eqBackingAddr64 bytes start addr then
    match tag0MatchesAt bytes (start + 64) len with
    | some nextIdx =>
      if nextIdx == endIdx then pure ()
      else
        checkSpan label bytes start endIdx <| runPut do
          Serialize.put addr
          putTagN 0 0 len
    | none =>
      checkSpan label bytes start endIdx <| runPut do
        Serialize.put addr
        putTagN 0 0 len
  else
    checkSpan label bytes start endIdx <| runPut do
      Serialize.put addr
      putTagN 0 0 len

/-- Zero-allocation 8×`UInt64` equality check of `Digest64` against `addr.hash`. -/
@[inline] private def eqDigestAddr64 (d : Cryptix.CertiBlake2b.Digest64) (addr : Address) : Bool :=
  let h := addr.hash
  if h2 : h.size = 64 then
    have h64 : h.size ≤ USize.size := by rw [h2]; exact Nat.le_trans (by decide : 64 ≤ 2 ^ 32) USize.le_size
    d.w0 == loadU64LEU h 0 (usize_lit_add_le (d := 0) (by omega) (by decide)) h64 &&
    d.w1 == loadU64LEU h 8 (usize_lit_add_le (d := 8) (by omega) (by decide)) h64 &&
    d.w2 == loadU64LEU h 16 (usize_lit_add_le (d := 16) (by omega) (by decide)) h64 &&
    d.w3 == loadU64LEU h 24 (usize_lit_add_le (d := 24) (by omega) (by decide)) h64 &&
    d.w4 == loadU64LEU h 32 (usize_lit_add_le (d := 32) (by omega) (by decide)) h64 &&
    d.w5 == loadU64LEU h 40 (usize_lit_add_le (d := 40) (by omega) (by decide)) h64 &&
    d.w6 == loadU64LEU h 48 (usize_lit_add_le (d := 48) (by omega) (by decide)) h64 &&
    d.w7 == loadU64LEU h 56 (usize_lit_add_le (d := 56) (by omega) (by decide)) h64
  else false

private structure Tag0URes where
  val : UInt64
  next : USize

/-- Out-of-line cold path for multi-byte (`b ≥ 128`) `TagN(f=0)` reads, keeping
inlined inner loops compact and L1 instruction-cache resident. -/
@[noinline] private def readTag0SlowU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) : Tag0URes :=
  if h0 : cur < eEndU then
    let hLe : cur ≤ eEndU := usize_le_of_lt h0
    let b := (bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd)).toNat
    if b < 128 then ⟨b.toUInt64, cur + 1⟩
    else if b < 192 then
      if h1 : (1 : USize) < eEndU - cur then
        let lo := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_sub hLe h1) hEnd)).toNat
        ⟨(128 + ((b - 128) <<< 8) + lo).toUInt64, cur + 2⟩
      else ⟨0, 0⟩
    else if b == 192 then
      if h2 : (3 : USize) ≤ eEndU - cur then
        let b1 := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h2 (by decide) (by decide)) hEnd)).toNat
        let b2 := (bytes.uget (cur + 2) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h2 (by decide) (by decide)) hEnd)).toNat
        ⟨(16512 + b1 + (b2 <<< 8)).toUInt64, cur + 3⟩
      else ⟨0, 0⟩
    else if b == 193 then
      if h3 : (4 : USize) ≤ eEndU - cur then
        let b1 := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h3 (by decide) (by decide)) hEnd)).toNat
        let b2 := (bytes.uget (cur + 2) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h3 (by decide) (by decide)) hEnd)).toNat
        let b3 := (bytes.uget (cur + 3) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h3 (by decide) (by decide)) hEnd)).toNat
        ⟨(82048 + b1 + (b2 <<< 8) + (b3 <<< 16)).toUInt64, cur + 4⟩
      else ⟨0, 0⟩
    else if b == 194 then
      if h4 : (5 : USize) ≤ eEndU - cur then
        let b1 := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h4 (by decide) (by decide)) hEnd)).toNat
        let b2 := (bytes.uget (cur + 2) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h4 (by decide) (by decide)) hEnd)).toNat
        let b3 := (bytes.uget (cur + 3) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h4 (by decide) (by decide)) hEnd)).toNat
        let b4 := (bytes.uget (cur + 4) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h4 (by decide) (by decide)) hEnd)).toNat
        ⟨(16859264 + b1 + (b2 <<< 8) + (b3 <<< 16) + (b4 <<< 24)).toUInt64, cur + 5⟩
      else ⟨0, 0⟩
    else ⟨0, 0⟩
  else ⟨0, 0⟩

/-- Compact zero-allocation CPS `TagN(f=0)` reader over unboxed `USize` cursor (`bytes.uget`).
Inlines the 1-byte (`< 128`) and 2-byte (`< 192`) fast paths and delegates rare 3–5 byte
headers to `@[noinline] readTag0SlowU`. -/
@[inline] private def readTag0U {α : Type} (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (fail : α) (k : UInt64 → USize → α) : α :=
  if h0 : cur < eEndU then
    let b := bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd)
    if b < 128 then
      k b.toUInt64 (cur + 1)
    else if b < 192 then
      let hLe : cur ≤ eEndU := usize_le_of_lt h0
      if h1 : (1 : USize) < eEndU - cur then
        let lo := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_sub hLe h1) hEnd)).toUInt64
        k ((128 : UInt64) + (((b - 128).toUInt64) <<< 8) + lo) (cur + 2)
      else fail
    else
      let r := readTag0SlowU bytes cur eEndU hEnd
      if r.next == 0 then fail else k r.val r.next
  else fail

/-- Zero-allocation `TagN(f=0)` skipper over unboxed `USize` cursor (`0` = fallback). -/
@[inline] private def skipTag0U (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) : USize :=
  if h0 : cur < eEndU then
    let b := bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd)
    if b < 128 then cur + 1
    else if b < 192 then if (2 : USize) ≤ eEndU - cur then cur + 2 else 0
    else if b == 192 then if (3 : USize) ≤ eEndU - cur then cur + 3 else 0
    else if b == 193 then if (4 : USize) ≤ eEndU - cur then cur + 4 else 0
    else if b == 194 then if (5 : USize) ≤ eEndU - cur then cur + 5 else 0
    else 0
  else 0

/-- Out-of-line zero-allocation `nameIdx < nameCountU` validator for 3–5 byte `TagN(f=0)`
headers (`b ≥ 192`, which includes ~88% of Init+Std name indices!). Zero heap allocation
(returns unboxed `USize` directly, never allocates `Tag0URes`). -/
@[noinline] private def checkNameIdxSlowU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) : USize :=
  if h0 : cur < eEndU then
    let hLe : cur ≤ eEndU := usize_le_of_lt h0
    let b := bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd)
    if b == 192 then
      if h2 : (3 : USize) ≤ eEndU - cur then
        if (82048 : USize) ≤ nameCountU then cur + 3
        else
          let b1 := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h2 (by decide) (by decide)) hEnd)).toUSize
          let b2 := (bytes.uget (cur + 2) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h2 (by decide) (by decide)) hEnd)).toUSize
          let v : USize := (16512 : USize) + b1 + (b2 <<< 8)
          if v < nameCountU then cur + 3 else 0
      else 0
    else if b == 193 then
      if h3 : (4 : USize) ≤ eEndU - cur then
        let b1 := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h3 (by decide) (by decide)) hEnd)).toUSize
        let b2 := (bytes.uget (cur + 2) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h3 (by decide) (by decide)) hEnd)).toUSize
        let b3 := (bytes.uget (cur + 3) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h3 (by decide) (by decide)) hEnd)).toUSize
        let v : USize := (82048 : USize) + b1 + (b2 <<< 8) + (b3 <<< 16)
        if v < nameCountU then cur + 4 else 0
      else 0
    else if b == 194 then
      if h4 : (5 : USize) ≤ eEndU - cur then
        let b1 := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h4 (by decide) (by decide)) hEnd)).toUInt64
        let b2 := (bytes.uget (cur + 2) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h4 (by decide) (by decide)) hEnd)).toUInt64
        let b3 := (bytes.uget (cur + 3) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h4 (by decide) (by decide)) hEnd)).toUInt64
        let b4 := (bytes.uget (cur + 4) (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h4 (by decide) (by decide)) hEnd)).toUInt64
        let v : UInt64 := (16859264 : UInt64) + b1 + (b2 <<< 8) + (b3 <<< 16) + (b4 <<< 24)
        if v < nameCountU.toUInt64 then cur + 5 else 0
      else 0
    else 0
  else 0

/-- Compact zero-allocation `nameIdx < nameCountU` validator over unboxed `USize` cursor (`0` = fallback).
Fast-paths 1-byte (`< 128`), 2-byte (`< 192`), and 4-byte (`193`) inline when `nameCountU ≥ 16512`. -/
@[inline] private def checkNameIdxU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) : USize :=
  if h0 : cur < eEndU then
    let b := bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd)
    if b < 128 then
      if b.toUSize < nameCountU then cur + 1 else 0
    else if b < 192 then
      if (16512 : USize) ≤ nameCountU then
        if (2 : USize) ≤ eEndU - cur then cur + 2 else 0
      else
        let hLe : cur ≤ eEndU := usize_le_of_lt h0
        if h1 : (1 : USize) < eEndU - cur then
          let lo := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_sub hLe h1) hEnd)).toUSize
          let v : USize := (128 : USize) + ((b - 128).toUSize <<< 8) + lo
          if v < nameCountU then cur + 2 else 0
        else 0
    else
      checkNameIdxSlowU bytes cur eEndU hEnd nameCountU
  else 0

private def nextPow2 (n : Nat) : Nat :=
  let rec go (cap fuel : Nat) : Nat :=
    match fuel with
    | 0 => cap
    | fuel + 1 => if cap ≥ n then cap else go (cap <<< 1) fuel
  go 8 32

private def packBucketKeysLoop (nameRev : Array Address) (bkt : Array Nat)
    (k : Nat) (acc : Array Nat) : Array Nat :=
  if h : k < bkt.size then
    let idx := bkt[k]'h
    let ah := nameRev[idx]!.hash
    let key :=
      if h64 : ah.size = 64 then
        ((ah[1]'(by omega)).toNat <<< 48)
          ||| ((ah[2]'(by omega)).toNat <<< 40)
          ||| ((ah[3]'(by omega)).toNat <<< 32)
          ||| ((ah[4]'(by omega)).toNat <<< 24)
          ||| idx
      else idx
    packBucketKeysLoop nameRev bkt (k + 1) (acc.push key)
  else acc
termination_by bkt.size - k

private def scanTieEnd (keys : Array Nat) (pfx : Nat) (j : Nat) : Nat :=
  if h : j < keys.size then
    if (keys[j]'h) >>> 24 == pfx then scanTieEnd keys pfx (j + 1) else j
  else j
termination_by keys.size - j

private theorem scanTieEnd_ge (keys : Array Nat) (pfx : Nat) (j : Nat) :
    j ≤ scanTieEnd keys pfx j := by
  unfold scanTieEnd
  split
  · split
    · have ih := scanTieEnd_ge keys pfx (j + 1)
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by keys.size - j

private def unpackAndCheckTiesLoop (nameRev : Array Address) (keys : Array Nat)
    (k : Nat) (out : Array Nat) : Option (Array Nat) :=
  if h : k < keys.size then
    let key := keys[k]'h
    let pfx := key >>> 24
    let hi := scanTieEnd keys pfx (k + 1)
    if hi == k + 1 then
      unpackAndCheckTiesLoop nameRev keys (k + 1) (out.push (key &&& 0xFFFFFF))
    else
      -- Rare ≥2 entries sharing all 5 prefix bytes (40 bits): sort run by full 64B `addrLt`.
      let rec collectRun (j : Nat) (acc : Array Nat) : Array Nat :=
        if hj : j < hi then
          if hj2 : j < keys.size then
            collectRun (j + 1) (acc.push ((keys[j]'hj2) &&& 0xFFFFFF))
          else acc
        else acc
      termination_by hi - j
      let run := (collectRun k (Array.emptyWithCapacity (hi - k))).qsort
        fun a b => Ixon.addrLt nameRev[a]! nameRev[b]!
      let rec pushUnique (j : Nat) (acc : Array Nat) : Option (Array Nat) :=
        if hj : j < run.size then
          let idx := run[j]'hj
          if j > 0 && nameRev[run[j - 1]!]! == nameRev[idx]! then none
          else pushUnique (j + 1) (acc.push idx)
        else some acc
      termination_by run.size - j
      match pushUnique 0 out with
      | none => none
      | some out' =>
        have _ : k + 1 ≤ scanTieEnd keys ((keys[k]'h) >>> 24) (k + 1) := scanTieEnd_ge keys _ (k + 1)
        unpackAndCheckTiesLoop nameRev keys hi out'
  else some out
termination_by keys.size - k

private def insertTabSlot (tab : Array Nat) (mask slot entry : Nat) : Nat → Array Nat
  | 0 => tab
  | fuel + 1 =>
    if tab[slot]! == 0 then tab.set! slot entry
    else insertTabSlot tab mask ((slot + 1) &&& mask) entry fuel

private def buildBucketTabLoop (nameRev : Array Address) (sorted : Array Nat)
    (mask k : Nat) (tab : Array Nat) : Array Nat :=
  if h : k < sorted.size then
    let idx := sorted[k]'h
    let ah := nameRev[idx]!.hash
    let tab' :=
      if h64 : ah.size = 64 then
        let b1 := (ah[1]'(by omega)).toNat
        let b2 := (ah[2]'(by omega)).toNat
        let b3 := (ah[3]'(by omega)).toNat
        let b4 := (ah[4]'(by omega)).toNat
        let b5 := (ah[5]'(by omega)).toNat
        let b6 := (ah[6]'(by omega)).toNat
        let slot := (b1 ||| (b2 <<< 8)) &&& mask
        let tag32 := b3 ||| (b4 <<< 8) ||| (b5 <<< 16) ||| (b6 <<< 24)
        let entry := (tag32 <<< 24) ||| (idx + 1)
        insertTabSlot tab mask slot entry tab.size
      else tab
    buildBucketTabLoop nameRev sorted mask (k + 1) tab'
  else tab
termination_by sorted.size - k

/-- Sort one first-byte bucket using unboxed 56-bit `(b1..b4 <<< 24) ||| idx` keys
(zero pointer chasing during `qsort`), verify strict distinctness, and build an
L2-resident flat open-addressed hash table for O(1) parent lookups in Step 3. -/
private def sortAndIndexBucket (nameRev : Array Address) (bkt : Array Nat) :
    Option (Array Nat × Array Nat) :=
  let sortedOpt : Option (Array Nat) :=
    if bkt.size ≤ 1 then some bkt
    else
      let keys := (packBucketKeysLoop nameRev bkt 0 (Array.emptyWithCapacity bkt.size)).qsort (· < ·)
      unpackAndCheckTiesLoop nameRev keys 0 (Array.emptyWithCapacity bkt.size)
  match sortedOpt with
  | none => none
  | some sorted =>
    let cap := nextPow2 (sorted.size * 2)
    let tab := buildBucketTabLoop nameRev sorted (cap - 1) 0 (Array.replicate cap 0)
    some (sorted, tab)

/-- O(1) parent lookup inside a single first-byte bucket's flat 56-bit tagged open-addressed
hash table using unboxed `USize` probing (`tab.uget`) and straight-line 8×`UInt64`
`eqBackingAddr64U` verification on tag match. Returns `nameRev.size` if absent. -/
private def findParentInBucketTab (backing : ByteArray) (pOff : Nat)
    (nameRev : Array Address) (tab : Array Nat) : Nat :=
  let pOffU := pOff.toUSize
  let capU := tab.size.toUSize
  if hsz : pOffU.toNat = pOff ∧ pOff + 64 ≤ backing.size ∧ backing.size ≤ USize.size ∧
      capU.toNat = tab.size ∧ 0 < tab.size then
    have hBsz : backing.size ≤ USize.size := hsz.2.2.1
    have hOff64 : pOffU.toNat + 64 ≤ backing.size := by omega
    let maskU : USize := capU - 1
    let b1 := (backing.uget (pOffU + 1) (usize_add_small_lt (d := 1) (by omega) hBsz)).toUSize
    let b2 := (backing.uget (pOffU + 2) (usize_add_small_lt (d := 2) (by omega) hBsz)).toUSize
    let b3 := (backing.uget (pOffU + 3) (usize_add_small_lt (d := 3) (by omega) hBsz)).toUSize
    let b4 := (backing.uget (pOffU + 4) (usize_add_small_lt (d := 4) (by omega) hBsz)).toUSize
    let b5 := (backing.uget (pOffU + 5) (usize_add_small_lt (d := 5) (by omega) hBsz)).toUSize
    let b6 := (backing.uget (pOffU + 6) (usize_add_small_lt (d := 6) (by omega) hBsz)).toUSize
    let slot0 : USize := (b1 ||| (b2 <<< 8)) &&& maskU
    let wantTag : USize := b3 ||| (b4 <<< 8) ||| (b5 <<< 16) ||| (b6 <<< 24)
    let rec probe (slot : USize) : Nat → Nat
      | 0 => nameRev.size
      | fuel + 1 =>
        if hlt : slot < capU then
          let eU := (tab.uget slot (by have := USize.lt_iff_toNat_lt.mp hlt; omega)).toUSize
          if eU == 0 then nameRev.size
          else if (eU >>> 24) == wantTag then
            let idx := ((eU &&& 0xFFFFFF) - 1).toNat
            if eqBackingAddr64U backing pOffU hOff64 hBsz nameRev[idx]! then idx
            else probe ((slot + 1) &&& maskU) fuel
          else probe ((slot + 1) &&& maskU) fuel
        else nameRev.size
    probe slot0 tab.size
  else nameRev.size

@[inline] private def fusedHintU64 : Lean.ReducibilityHints → UInt64
  | .opaque => 0
  | .abbrev => 1
  | .regular n => n.toUInt64 + 2

@[inline] private def fusedOptHintU64 : Option Lean.ReducibilityHints → UInt64
  | none => 0
  | some .opaque => 1
  | some .abbrev => 2
  | some (.regular n) => n.toUInt64 + 3

private structure BlobEntrySpan where
  eStart : Nat
  addr : Address
  len : UInt64
  bodyStart : Nat
  eEnd : Nat
  deriving Inhabited

private structure ConstEntrySpan where
  eStart : Nat
  addr : Address
  len : UInt64
  bodyStart : Nat
  eEnd : Nat
  deriving Inhabited

private structure NamedEntrySpan where
  eStart : Nat
  nameIdx : UInt64
  constRank : UInt64
  hints : Option Lean.ReducibilityHints
  metaOff : Nat
  metaLen : Nat
  eEnd : Nat
  deriving Inhabited

/-- Deferred per-constant validation issue detected during the single §2 pass
after the raw `.ixe` wire-format gate passed, checked in `prepareInput` after
`checkEnvPreflight` and `admitBinding` to preserve exact error precedence. -/
inductive ConstIssue where
  | declined (resource : Ix.Kernel.Admission.Resource)
  | artifact (message : String)
  deriving Inhabited

/-- Proof-carrying literal-kind mask table in strictly ascending address order
(1 byte per constant in `vcMap`), computed for free during fused
`FastCanonical.deConstantFastFull` decoding. -/
structure VerifiedLitMasks (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) where
  addrs : Array Address
  masks : Array UInt8
  hSz : masks.size = addrs.size
  hSound : ∀ (i : Nat) (hi : i < masks.size) (vc : VerifiedConst limits),
    vcMap[addrs[i]'(hSz ▸ hi)]? = some vc →
    Ix.Kernel.Reader.literalKinds vc.const =
      ((masks[i]'hi &&& 1) != 0, (masks[i]'hi &&& 2) != 0)

def VerifiedLitMasks.empty (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) : VerifiedLitMasks limits vcMap where
  addrs := #[]
  masks := #[]
  hSz := rfl
  hSound := fun _ hi => nomatch hi

private def bytesLtLoopL (x y : @& ByteArray) (i n : Nat) : Bool :=
  if i < n then
    let xi := x[i]!
    let yi := y[i]!
    if xi < yi then true
    else if yi < xi then false
    else bytesLtLoopL x y (i + 1) n
  else
    x.size < y.size
termination_by n - i

@[inline] private def addrLtLocal (a b : @& Address) : Bool :=
  bytesLtLoopL a.hash b.hash 0 (min a.hash.size b.hash.size)

private theorem bytesLtLoopL_irrefl (x : ByteArray) :
    ∀ (k i : Nat), x.size - i = k → bytesLtLoopL x x i x.size = false := by
  intro k
  induction k with
  | zero =>
    intro i hk
    unfold bytesLtLoopL
    have hge : ¬ i < x.size := by omega
    simp [hge]
  | succ k ih =>
    intro i hk
    unfold bytesLtLoopL
    have hlt : i < x.size := by omega
    simp only [hlt, ↓reduceIte, UInt8.lt_irrefl]
    exact ih (i + 1) (by omega)

private theorem addrLtLocal_irrefl (a : Address) : addrLtLocal a a = false := by
  unfold addrLtLocal
  rw [Nat.min_self]
  exact bytesLtLoopL_irrefl a.hash a.hash.size 0 (by omega)

private theorem bytesLtLoopL_trans (x y z : ByteArray) :
    ∀ (k i : Nat), min x.size (min y.size z.size) - i = k →
      i ≤ x.size → i ≤ y.size → i ≤ z.size →
      bytesLtLoopL x y i (min x.size y.size) = true →
      bytesLtLoopL y z i (min y.size z.size) = true →
      bytesLtLoopL x z i (min x.size z.size) = true := by
  intro k
  induction k with
  | zero =>
    intro i hk hx hy hz hxy hyz
    have hmin : min x.size (min y.size z.size) ≤ i := by omega
    by_cases hix : i < x.size
    · by_cases hiy : i < y.size
      · have hiz : ¬ i < z.size := by omega
        unfold bytesLtLoopL at hyz
        have hnyz : ¬ i < min y.size z.size := by omega
        simp only [hnyz, ↓reduceIte, decide_eq_true_eq] at hyz
        omega
      · unfold bytesLtLoopL at hxy
        have hnxy : ¬ i < min x.size y.size := by omega
        simp only [hnxy, ↓reduceIte, decide_eq_true_eq] at hxy
        omega
    · unfold bytesLtLoopL at hxy
      have hnxy : ¬ i < min x.size y.size := by omega
      simp only [hnxy, ↓reduceIte, decide_eq_true_eq] at hxy
      have hiy : i < y.size := by omega
      by_cases hiz : i < z.size
      · unfold bytesLtLoopL
        have hnxz : ¬ i < min x.size z.size := by omega
        simp only [hnxz, ↓reduceIte, decide_eq_true_eq]; omega
      · unfold bytesLtLoopL at hyz
        have hnyz : ¬ i < min y.size z.size := by omega
        simp only [hnyz, ↓reduceIte, decide_eq_true_eq] at hyz
        omega
  | succ k ih =>
    intro i hk hx hy hz hxy hyz
    have hltXY : i < min x.size y.size := by omega
    have hltYZ : i < min y.size z.size := by omega
    have hltXZ : i < min x.size z.size := by omega
    unfold bytesLtLoopL at hxy hyz ⊢
    simp only [hltXY, ↓reduceIte] at hxy
    simp only [hltYZ, ↓reduceIte] at hyz
    simp only [hltXZ, ↓reduceIte]
    by_cases h1 : x[i]! < y[i]!
    · by_cases h2 : y[i]! < z[i]!
      · have h13 : x[i]! < z[i]! := UInt8.lt_trans h1 h2
        simp only [h13, ↓reduceIte]
      · simp only [h2, ↓reduceIte] at hyz
        by_cases h2r : z[i]! < y[i]!
        · simp only [h2r, ↓reduceIte] at hyz; cases hyz
        · have heq : y[i]! = z[i]! := UInt8.le_antisymm (UInt8.not_lt.mp h2r) (UInt8.not_lt.mp h2)
          rw [← heq]; simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte] at hxy
      by_cases h1r : y[i]! < x[i]!
      · simp only [h1r, ↓reduceIte] at hxy; cases hxy
      · simp only [h1r, ↓reduceIte] at hxy
        have heq1 : x[i]! = y[i]! := UInt8.le_antisymm (UInt8.not_lt.mp h1r) (UInt8.not_lt.mp h1)
        by_cases h2 : y[i]! < z[i]!
        · rw [heq1]; simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte] at hyz
          by_cases h2r : z[i]! < y[i]!
          · simp only [h2r, ↓reduceIte] at hyz; cases hyz
          · simp only [h2r, ↓reduceIte] at hyz
            have heq2 : y[i]! = z[i]! := UInt8.le_antisymm (UInt8.not_lt.mp h2r) (UInt8.not_lt.mp h2)
            rw [heq1, ← heq2]
            simp only [UInt8.lt_irrefl, ↓reduceIte]
            exact ih (i + 1) (by omega) (by omega) (by omega) (by omega) hxy hyz

private theorem addrLtLocal_trans {a b c : Address}
    (hab : addrLtLocal a b = true) (hbc : addrLtLocal b c = true) :
    addrLtLocal a c = true :=
  bytesLtLoopL_trans a.hash b.hash c.hash
    (min a.hash.size (min b.hash.size c.hash.size)) 0 (by omega)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hab hbc

private theorem addrLtLocal_ne {a b : Address} (h : addrLtLocal a b = true) : a ≠ b := by
  intro heq; subst heq; rw [addrLtLocal_irrefl] at h; cases h

private theorem admissionHash_eq_of_b2m16EqAddr (bytes : ByteArray) (expected : Address)
    (h : Ix.Address.B2M16Fast.b2m16EqAddr bytes expected = true) :
    expected = Address.admissionHash bytes := by
  have h1 := (Ix.Address.B2M16Fast.b2m16EqAddr_eq_true bytes expected).mp h
  have h2 : Address.admissionHash bytes = ⟨(Ix.Address.B2M16.root bytes).toBytes⟩ := by
    rw [Address.admissionHash_eq, Address.b2m16Pure_eq_fast]
    exact Ix.Address.B2M16Fast.b2m16PureFast_eq bytes
  exact h1.trans h2.symm

private theorem pair_litMask_roundtrip (p : Bool × Bool) :
    p = ((((if p.1 then (1 : UInt8) else 0) ||| (if p.2 then 2 else 0)) &&& 1) != 0,
         (((if p.1 then (1 : UInt8) else 0) ||| (if p.2 then 2 else 0)) &&& 2) != 0) := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

private structure VcsAcc (limits : Limits) where
  vcs : Array (VerifiedConst limits)
  litMasks : Array UInt8
  hSz : litMasks.size = vcs.size
  hLit : ∀ (i : Nat) (hi : i < vcs.size),
    Ix.Kernel.Reader.literalKinds (vcs[i]'hi).const =
      ((litMasks[i]'(hSz ▸ hi) &&& 1) != 0, (litMasks[i]'(hSz ▸ hi) &&& 2) != 0)

private def VcsAcc.empty (limits : Limits) (cap : Nat) : VcsAcc limits where
  vcs := Array.emptyWithCapacity cap
  litMasks := Array.emptyWithCapacity cap
  hSz := by simp
  hLit := fun _ hi => by simp at hi

@[inline] private def VcsAcc.push {limits : Limits} (acc : VcsAcc limits)
    (vc : VerifiedConst limits) (mask : UInt8)
    (hMask : Ix.Kernel.Reader.literalKinds vc.const = ((mask &&& 1) != 0, (mask &&& 2) != 0)) :
    VcsAcc limits where
  vcs := acc.vcs.push vc
  litMasks := acc.litMasks.push mask
  hSz := by simp [acc.hSz]
  hLit := fun i hi => by
    by_cases hlt : i < acc.vcs.size
    · simp only [Array.getElem_push_lt hlt, Array.getElem_push_lt (acc.hSz ▸ hlt)]
      exact acc.hLit i hlt
    · have heq : i = acc.vcs.size := by simp at hi; omega
      subst heq
      have h1 : (acc.litMasks.push mask)[acc.vcs.size]'(by simp [acc.hSz]) = mask := by
        simp only [← acc.hSz, Array.getElem_push_eq]
      simp only [Array.getElem_push_eq, h1]
      exact hMask

private structure VcBuildAcc (limits : Limits) where
  vcMap : Std.HashMap Address (VerifiedConst limits)
  addrs : Array Address
  masks : Array UInt8
  lastAddr : Option Address
  hSz : masks.size = addrs.size
  hAsc : ∀ (j : Nat) (hj : j < addrs.size),
    match lastAddr with
    | none => False
    | some la => addrs[j]'hj = la ∨ addrLtLocal (addrs[j]'hj) la = true
  hSound : ∀ (i : Nat) (hi : i < masks.size) (vc : VerifiedConst limits),
    vcMap[addrs[i]'(hSz ▸ hi)]? = some vc →
    Ix.Kernel.Reader.literalKinds vc.const =
      ((masks[i]'hi &&& 1) != 0, (masks[i]'hi &&& 2) != 0)

private def VcBuildAcc.empty (limits : Limits) (cap : Nat) : VcBuildAcc limits where
  vcMap := Std.HashMap.emptyWithCapacity cap
  addrs := Array.emptyWithCapacity cap
  masks := Array.emptyWithCapacity cap
  lastAddr := none
  hSz := by simp
  hAsc := fun _ hj => by simp at hj
  hSound := fun _ hi => by simp at hi

@[inline] private def VcBuildAcc.push {limits : Limits} (acc : VcBuildAcc limits)
    (vc : VerifiedConst limits) (mask : UInt8)
    (hMask : Ix.Kernel.Reader.literalKinds vc.const = ((mask &&& 1) != 0, (mask &&& 2) != 0)) :
    VcBuildAcc limits :=
  let m' := acc.vcMap.insert vc.addr vc
  match hLast : acc.lastAddr with
  | none =>
    if hEmp : acc.addrs.size = 0 then
      { vcMap := m'
        addrs := acc.addrs.push vc.addr
        masks := acc.masks.push mask
        lastAddr := some vc.addr
        hSz := by simp [acc.hSz]
        hAsc := fun j hj => by
          have hj0 : j = 0 := by simp [hEmp] at hj; omega
          subst hj0
          have h0 : (acc.addrs.push vc.addr)[0]'hj = vc.addr := by
            simp only [← hEmp, Array.getElem_push_eq]
          exact Or.inl h0
        hSound := fun i hi vc' hget => by
          have hi0 : i = 0 := by simp [acc.hSz, hEmp] at hi; omega
          subst hi0
          have ha0 : (acc.addrs.push vc.addr)[0]'(by simp [hEmp]) = vc.addr := by
            simp only [← hEmp, Array.getElem_push_eq]
          have hm0 : (acc.masks.push mask)[0]'hi = mask := by
            have hme : acc.masks.size = 0 := by rw [acc.hSz, hEmp]
            simp only [← hme, Array.getElem_push_eq]
          rw [ha0] at hget
          have hself : m'[vc.addr]? = some vc := Std.HashMap.getElem?_insert_self
          rw [hself] at hget; cases hget; rw [hm0]; exact hMask }
    else
      { vcMap := m', addrs := #[], masks := #[], lastAddr := none, hSz := rfl
        hAsc := fun _ hj => by simp at hj
        hSound := fun _ hi => by simp at hi }
  | some prev =>
    if hlt : addrLtLocal prev vc.addr = true then
      { vcMap := m'
        addrs := acc.addrs.push vc.addr
        masks := acc.masks.push mask
        lastAddr := some vc.addr
        hSz := by simp [acc.hSz]
        hAsc := fun j hj => by
          by_cases hltJ : j < acc.addrs.size
          · rw [Array.getElem_push_lt hltJ]
            have ha := acc.hAsc j hltJ; rw [hLast] at ha
            rcases ha with heq | hltP
            · exact Or.inr (heq ▸ hlt)
            · exact Or.inr (addrLtLocal_trans hltP hlt)
          · have hjeq : j = acc.addrs.size := by simp at hj; omega
            subst hjeq; rw [Array.getElem_push_eq]; exact Or.inl rfl
        hSound := fun i hi vc' hget => by
          by_cases hltI : i < acc.masks.size
          · have hltA : i < acc.addrs.size := acc.hSz ▸ hltI
            simp only [Array.getElem_push_lt hltA] at hget
            simp only [Array.getElem_push_lt hltI]
            have ha := acc.hAsc i hltA; rw [hLast] at ha
            have hltCur : addrLtLocal (acc.addrs[i]'hltA) vc.addr = true := by
              rcases ha with heq | hltP
              · exact heq ▸ hlt
              · exact addrLtLocal_trans hltP hlt
            have hne : vc.addr ≠ acc.addrs[i]'hltA := Ne.symm (addrLtLocal_ne hltCur)
            have hneB : (vc.addr == acc.addrs[i]'hltA) = false := beq_false_of_ne hne
            have hEqGet : m'[acc.addrs[i]'hltA]? = acc.vcMap[acc.addrs[i]'hltA]? := by
              simp only [m', Std.HashMap.getElem?_insert, hneB, Bool.false_eq_true, ↓reduceIte]
            rw [hEqGet] at hget
            exact acc.hSound i hltI vc' hget
          · have hieq : i = acc.masks.size := by simp at hi; omega
            subst hieq
            have haE : (acc.addrs.push vc.addr)[acc.masks.size]'(by simp [acc.hSz]) = vc.addr := by
              simp only [acc.hSz, Array.getElem_push_eq]
            rw [haE] at hget
            have hself : m'[vc.addr]? = some vc := Std.HashMap.getElem?_insert_self
            rw [hself] at hget; cases hget
            rw [Array.getElem_push_eq]; exact hMask }
    else
      { vcMap := m', addrs := #[], masks := #[], lastAddr := none, hSz := rfl
        hAsc := fun _ hj => by simp at hj
        hSound := fun _ hi => by simp at hi }

private def insertVcsAccLoop {limits : Limits} (va : VcsAcc limits) (i : Nat)
    (acc : VcBuildAcc limits) : VcBuildAcc limits :=
  if h : i < va.vcs.size then
    insertVcsAccLoop va (i + 1) (acc.push (va.vcs[i]'h) (va.litMasks[i]'(va.hSz ▸ h)) (va.hLit i h))
  else acc
termination_by va.vcs.size - i

private structure ConstChunkOut (limits : Limits) where
  consts : Array (Address × LazyConstant)
  skels : Array (Address × Ixon.Constant × (Bool × Bool) × Bool)
  vcAcc : VcsAcc limits
  hasTier : Bool
  issue : Option ConstIssue

private def buildVcAndLitMasks {limits : Limits} (chunks : Array (ConstChunkOut limits))
    (cap : Nat) : VcBuildAcc limits :=
  chunks.foldl (fun acc ch => insertVcsAccLoop ch.vcAcc 0 acc) (VcBuildAcc.empty limits cap)

/-- Output of the fused Header + §1 + §2 + §3 single-pass load. -/
structure FastPrefix (limits : Limits) where
  env : Ixon.Env
  constOrder : Array Address
  store : RecordStore
  litFlags : Array (Address × Bool × Bool)
  hasTier : Bool
  vcMap : Std.HashMap Address (VerifiedConst limits)
  vbMap : Std.HashMap Address VerifiedBlob
  litMasks : VerifiedLitMasks limits vcMap
  constIssue : Option ConstIssue
  storedRoot : Address
  merkleTask : Task Address
  backing : ByteArray
  s4Start : Nat
  s6Start? : Option (Except String Nat) := none

/-- Output of §4 (Names) + §5 (Named) parsing & verification. -/
structure FastMeta where
  names : Std.HashMap Address Ix.Name
  addrToName : Std.HashMap Address Ix.Name
  namedRows : Array NamedRow
  rowIdx : Std.HashMap Ix.Name Nat
  nameRev : NameReverseIndex

/-- Complete synchronous output of `loadVerifiedSync`. -/
structure FastLoaded (limits : Limits) where
  parts : LazyEnvParts
  store : RecordStore
  litFlags : Array (Address × Bool × Bool)
  hasTier : Bool
  vcMap : Std.HashMap Address (VerifiedConst limits)
  vbMap : Std.HashMap Address VerifiedBlob
  constIssue : Option ConstIssue

private def verifyBlobRange (backing : ByteArray) (blobEntries : Array BlobEntrySpan)
    (bound : Bool) (lo hi : Nat) :
    Except String (Array (Address × ByteArray × Option VerifiedBlob)) := do
  let mut out : Array (Address × ByteArray × Option VerifiedBlob) :=
    Array.emptyWithCapacity (hi - lo)
  for i in [lo:hi] do
    let e := blobEntries[i]!
    let bytes := backing.extract e.bodyStart e.eEnd
    let vb? : Option VerifiedBlob ←
      if bound then
        if ha : Ix.Address.B2M16Fast.b2m16EqAddr bytes e.addr then
          pure (some { addr := e.addr, bytes, hAuth := admissionHash_eq_of_b2m16EqAddr bytes e.addr ha })
        else
          throw s!"Env.get: blob bytes hash mismatch for {reprStr (toString e.addr)}"
      else
        if Address.blake3 bytes != e.addr then
          throw s!"Env.get: blob bytes hash mismatch for {reprStr (toString e.addr)}"
        pure none
    if i > 0 then
      let prev := blobEntries[i - 1]!.addr
      if !Ixon.addrLt prev e.addr then
        throw "Env.get: §1 blobs not in strictly ascending address order"
    checkAddrTag0Span "§1 blob" backing e.eStart e.bodyStart e.addr bytes.size.toUInt64
    if e.bodyStart + bytes.size != e.eEnd then
      let hdrLen := e.bodyStart - e.eStart
      throw s!"serde gate (§1 blob): writer produced {hdrLen + bytes.size} bytes for \
the {e.eEnd - e.eStart}-byte span at offset {e.eStart}"
    out := out.push (e.addr, bytes, vb?)
  return out

private def verifyConstRange (backing : ByteArray) (constEntries : Array ConstEntrySpan)
    (limits : Limits) (bound : Bool) (buildStore : Bool) (lo hi : Nat) :
    Except String (ConstChunkOut limits) := do
  let n := hi - lo
  let mut consts : Array (Address × LazyConstant) := Array.emptyWithCapacity n
  let mut skels : Array (Address × Ixon.Constant × (Bool × Bool) × Bool) :=
    if buildStore then Array.emptyWithCapacity n else #[]
  let mut vcAcc : VcsAcc limits := if bound then VcsAcc.empty limits n else VcsAcc.empty limits 0
  let mut hasTier : Bool := false
  let mut issue : Option ConstIssue := none
  for i in [lo:hi] do
    let e := constEntries[i]!
    let body := backing.extract e.bodyStart e.eEnd
    if i > 0 then
      let prev := constEntries[i - 1]!.addr
      if !Ixon.addrLt prev e.addr then
        throw "Env.get: §2 constants not in strictly ascending address order"
    if bound then
      -- Zero-allocation pure-Lean B2M16 hash check (reused by certified WholeFast!).
      if ha : Ix.Address.B2M16Fast.b2m16EqAddr body e.addr then
        let hAuth : e.addr = Address.admissionHash body :=
          admissionHash_eq_of_b2m16EqAddr body e.addr ha
        match Ix.KernelCheck.FastCanonical.deConstantFastFull limits body with
        | .ok d =>
          checkAddrTag0Span "§2 const" backing e.eStart e.bodyStart e.addr e.len
          if issue.isNone && !levelsWithin (e.addr, d.const) then
            issue := some (.artifact s!"artifact: limit: the record ({e.addr}) has a member with \
{levelCount d.const.info} universe parameters; the strict admission reads at most \
{maxRecordLevelParams}")
          vcAcc := vcAcc.push {
            addr := e.addr, raw := body, const := d.const
            hAuth, hScan := d.hScan, hDec := d.hDec, hExp := d.hExp
          } d.litMask d.hLitKinds
          consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
          let isTier := isTierInfo d.const.info
          if isTier then hasTier := true
          if buildStore then
            let lits := ((d.litMask &&& 1) != 0, (d.litMask &&& 2) != 0)
            skels := skels.push (e.addr, Benchmarks.Kernel.CheckIxeStream.skeleton d.const, lits, isTier)
        | .error _ =>
        if hsf : scanFails limits body == false then
          let hScan : scanFails limits body = false := eq_of_beq hsf
          if body.size ≤ limits.maxRecordBytes then
            match Ix.KernelCheck.FastCanonical.deConstantFast limits.maxRecordBytes limits.maxRecordUnivNodes body with
            | .ok ⟨constant, hd⟩ =>
              checkAddrTag0Span "§2 const" backing e.eStart e.bodyStart e.addr e.len
              if he : expandedFails limits constant == false then
                let hExp : expandedFails limits constant = false := eq_of_beq he
                if issue.isNone && !levelsWithin (e.addr, constant) then
                  issue := some (.artifact s!"artifact: limit: the record ({e.addr}) has a member with \
{levelCount constant.info} universe parameters; the strict admission reads at most \
{maxRecordLevelParams}")
                let lits := literalKinds constant
                let lm : UInt8 := (if lits.1 then 1 else 0) ||| (if lits.2 then 2 else 0)
                have hLm : literalKinds constant = ((lm &&& 1) != 0, (lm &&& 2) != 0) :=
                  pair_litMask_roundtrip lits
                vcAcc := vcAcc.push {
                  addr := e.addr, raw := body, const := constant
                  hAuth, hScan, hDec := hd, hExp
                } lm hLm
                consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
                let isTier := isTierInfo constant.info
                if isTier then hasTier := true
                if buildStore then
                  skels := skels.push (e.addr, Benchmarks.Kernel.CheckIxeStream.skeleton constant, lits, isTier)
              else
                if issue.isNone then issue := some (.declined .depth)
                consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
                let isTier := isTierInfo constant.info
                if isTier then hasTier := true
                if buildStore then
                  let lits := literalKinds constant
                  skels := skels.push (e.addr, Benchmarks.Kernel.CheckIxeStream.skeleton constant, lits, isTier)
            | .error _ =>
              -- Fallback to exact `deEnvVerifiedLazy` loader error priority,
              -- then record the exact `validateAndSketchChunk` issue if wire-valid.
              unless Depth.within limits.maxDepth body do
                throw (Ixon.depthLimitError limits.maxDepth e.addr)
              match Env.deConstantLoaded body with
              | .error err =>
                throw s!"Env.get: bad constant bytes for addr {reprStr (toString e.addr)}: {err}"
              | .ok constant =>
                let hdrFrag := runPut do
                  Serialize.put e.addr
                  putTagN 0 0 e.len
                checkSpan "§2 const" backing e.eStart e.bodyStart hdrFrag
                let reser := serConstant constant
                if reser.size != body.size then
                  throw s!"serde gate (§2 const): writer produced {hdrFrag.size + reser.size} bytes for \
the {e.eEnd - e.eStart}-byte span at offset {e.eStart}"
                if !ByteArray.beq reser body then
                  throw s!"serde gate (§2 const): writer bytes differ from input in span \
{e.eStart}..{e.eEnd}"
                if issue.isNone then
                  if Ixon.Bounded.univNodes constant.univs > limits.maxRecordUnivNodes then
                    issue := some (.declined .recordUnivNodes)
                  else if !Ixon.WireCheck.validConstant constant then
                    issue := some (.artifact s!"artifact: decode ({e.addr}): value outside the wire domain")
                  else if !constant.bindersCanonical then
                    issue := some (.artifact s!"artifact: decode ({e.addr}): level count or binder data not in canonical form")
                  else if !constant.modesCanonical then
                    issue := some (.artifact s!"artifact: decode ({e.addr}): a theorem with assertions")
                  else if expandedFails limits constant then
                    issue := some (.declined .depth)
                  else if !levelsWithin (e.addr, constant) then
                    issue := some (.artifact s!"artifact: limit: the record ({e.addr}) has a member with \
{levelCount constant.info} universe parameters; the strict admission reads at most \
{maxRecordLevelParams}")
                consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
                let isTier := isTierInfo constant.info
                if isTier then hasTier := true
                if buildStore then
                  let lits := literalKinds constant
                  skels := skels.push (e.addr, Benchmarks.Kernel.CheckIxeStream.skeleton constant, lits, isTier)
          else
            -- `body.size > limits.maxRecordBytes`: still run raw `.ixe` wire check first.
            unless Depth.within limits.maxDepth body do
              throw (Ixon.depthLimitError limits.maxDepth e.addr)
            match Env.deConstantLoaded body with
            | .error err =>
              throw s!"Env.get: bad constant bytes for addr {reprStr (toString e.addr)}: {err}"
            | .ok constant =>
              checkAddrTag0Span "§2 const" backing e.eStart e.bodyStart e.addr e.len
              let reser := serConstant constant
              if reser.size != body.size then
                throw s!"serde gate (§2 const): writer produced {(e.bodyStart - e.eStart) + reser.size} bytes for \
the {e.eEnd - e.eStart}-byte span at offset {e.eStart}"
              if !ByteArray.beq reser body then
                throw s!"serde gate (§2 const): writer bytes differ from input in span \
{e.eStart}..{e.eEnd}"
              if issue.isNone then issue := some (.declined .recordBytes)
              consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
              let isTier := isTierInfo constant.info
              if isTier then hasTier := true
              if buildStore then
                let lits := literalKinds constant
                skels := skels.push (e.addr, Benchmarks.Kernel.CheckIxeStream.skeleton constant, lits, isTier)
        else
          -- `scanFails limits body = true` implies `!Depth.within limits.maxDepth body`.
          throw (Ixon.depthLimitError limits.maxDepth e.addr)
      else
        throw s!"Env.get: const bytes hash mismatch for {reprStr (toString e.addr)}"
    else
      -- Unbound artifact: fast Rust B2M16 + wire serde gate + skeleton in one pass.
      if Address.blake3 body != e.addr then
        throw s!"Env.get: const bytes hash mismatch for {reprStr (toString e.addr)}"
      unless Depth.within limits.maxDepth body do
        throw (Ixon.depthLimitError limits.maxDepth e.addr)
      match Env.deConstantLoaded body with
      | .error err =>
        throw s!"Env.get: bad constant bytes for addr {reprStr (toString e.addr)}: {err}"
      | .ok constant =>
        checkAddrTag0Span "§2 const" backing e.eStart e.bodyStart e.addr e.len
        let reser := serConstant constant
        if reser.size != body.size then
          throw s!"serde gate (§2 const): writer produced {(e.bodyStart - e.eStart) + reser.size} bytes for \
the {e.eEnd - e.eStart}-byte span at offset {e.eStart}"
        if !ByteArray.beq reser body then
          throw s!"serde gate (§2 const): writer bytes differ from input in span \
{e.eStart}..{e.eEnd}"
        if issue.isNone && !levelsWithin (e.addr, constant) then
          issue := some (.artifact s!"artifact: limit: the record ({e.addr}) has a member with \
{levelCount constant.info} universe parameters; the strict admission reads at most \
{maxRecordLevelParams}")
        consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
        let isTier := isTierInfo constant.info
        if isTier then hasTier := true
        if buildStore then
          let lits := literalKinds constant
          skels := skels.push (e.addr, Benchmarks.Kernel.CheckIxeStream.skeleton constant, lits, isTier)
  return { consts, skels, vcAcc, hasTier, issue }

private structure HeaderSpans where
  env : Ixon.Env
  main : Option Address
  bound : Bool
  storedRoot : Address
  blobEntries : Array BlobEntrySpan
  constEntries : Array ConstEntrySpan
  constOrder : Array Address
  s3Idx : Nat

private def scanHeaderAndSpans : GetM HeaderSpans := do
  -- Header
  let hdrStart := (← get).idx
  let tag ← getTagN 4
  if tag.flag != Env.FLAG then
    throw s!"Env.get: expected flag 0x{Env.FLAG.toNat.toDigits 16}, got 0x{tag.flag.toNat.toDigits 16}"
  unless Env.supportedEnvelopeVersion tag.value do
    throw s!"Env.get: unsupported .ixe envelope version {tag.value} (expected 4 or 5)"
  let storedRoot : Address ← Serialize.get
  let mainTag ← getU8
  let main : Option Address ← match mainTag with
    | 0 => pure none
    | 1 => some <$> Serialize.get
    | x => throw s!"Env.get: invalid main tag {x} in bundle header — \
                    possibly a pre-bundle-format .ixe; recompile it"
  let numAssumptions := (← getTagN 0).value
  let mut assumptionArr : Array Address := #[]
  for _ in [:numAssumptions.toNat] do
    let addr : Address ← Serialize.get
    if let some prev := assumptionArr.back? then
      if !Ixon.addrLt prev addr then
        throw "Env.get: assumptions not strictly ascending"
    assumptionArr := assumptionArr.push addr
  let roleBinding ← Env.getBindingHeader tag.value
  reserCheck "header" hdrStart <| runPut do
    putTagN 4 Env.FLAG tag.value
    Serialize.put storedRoot
    match main with
    | none => putU8 0
    | some addr => do putU8 1; Serialize.put addr
    putTagN 0 0 assumptionArr.size.toUInt64
    for addr in assumptionArr do Serialize.put addr
    Env.putBindingHeader roleBinding

  let bound := roleBinding.isSome
  let env : Ixon.Env := {
    main
    roleBinding
    assumptions := assumptionArr.foldl (·.insert ·) {}
  }

  -- Section 1: Blobs (direct byte framing scan without per-entry GetM boxing)
  let s1Start := (← get).idx
  let numBlobs := (← getTagN 0).value
  reserCheck "§1 count" s1Start <| runPut (putTagN 0 0 numBlobs)
  let st1 ← get
  let bytes := st1.bytes
  let sz := bytes.size
  let mut cur := st1.idx
  let mut blobEntries : Array BlobEntrySpan := Array.emptyWithCapacity numBlobs.toNat
  for _ in [:numBlobs.toNat] do
    let eStart := cur
    if sz - cur < 64 then
      throw s!"getBytes: need 64 bytes, have {sz - cur}"
    let addr : Address := ⟨bytes.extract cur (cur + 64)⟩
    let (len, bodyStart) ← liftExcept (readTag0Fast bytes (cur + 64))
    let ln := len.toNat
    if sz - bodyStart < ln then
      throw s!"skipBytes: need {ln} bytes, have {sz - bodyStart}"
    let eEnd := bodyStart + ln
    cur := eEnd
    blobEntries := blobEntries.push { eStart, addr, len, bodyStart, eEnd }
  set { st1 with idx := cur }

  -- Section 2: Consts framing scan (done before spawning so §1 and §2 can overlap!)
  let s2Start := (← get).idx
  let numConsts := (← getTagN 0).value
  reserCheck "§2 count" s2Start <| runPut (putTagN 0 0 numConsts)
  let st2 ← get
  cur := st2.idx
  let mut constEntries : Array ConstEntrySpan := Array.emptyWithCapacity numConsts.toNat
  let mut constOrder : Array Address := Array.emptyWithCapacity numConsts.toNat
  for _ in [:numConsts.toNat] do
    let eStart := cur
    if sz - cur < 64 then
      throw s!"getBytes: need 64 bytes, have {sz - cur}"
    let addr : Address := ⟨bytes.extract cur (cur + 64)⟩
    let (len, bodyStart) ← liftExcept (readTag0Fast bytes (cur + 64))
    let ln := len.toNat
    if sz - bodyStart < ln then
      throw s!"skipBytes: need {ln} bytes, have {sz - bodyStart}"
    let eEnd := bodyStart + ln
    cur := eEnd
    constEntries := constEntries.push { eStart, addr, len, bodyStart, eEnd }
    constOrder := constOrder.push addr
  set { st2 with idx := cur }

  let s3Idx := cur
  pure { env, main, bound, storedRoot, blobEntries, constEntries, constOrder, s3Idx }

private def parseAnonHintsGetM (constOrder : Array Address) :
    GetM (Std.HashMap Address Lean.ReducibilityHints) := do
  let s3Start := (← get).idx
  let numHints := (← getTagN 0).value
  reserCheck "§3 count" s3Start <| runPut (putTagN 0 0 numHints)
  if numHints.toNat > constOrder.size then
    throw s!"Env.get: hint count {numHints} exceeds const count \
             {constOrder.size} — possibly a pre-compact-keys .ixe; \
             recompile it"
  let mut cursor : Nat := 0
  let mut anonHints : Std.HashMap Address Lean.ReducibilityHints :=
    Std.HashMap.emptyWithCapacity numHints.toNat
  for _ in [:numHints.toNat] do
    let eStart := (← get).idx
    let delta := (← getTagN 0).value
    if delta == 0 then
      throw "Env.get: zero hint index delta (§3 must be strictly \
             ascending) — possibly a pre-compact-keys .ixe; recompile it"
    let idx := cursor + delta.toNat - 1
    let addr ← match constOrder[idx]? with
      | some a => pure a
      | none =>
        throw s!"Env.get: hint index {idx} out of range ({constOrder.size} \
                 consts) — possibly a pre-compact-keys .ixe; recompile it"
    let hints ← getFusedHint
    anonHints := anonHints.insert addr hints
    cursor := idx + 1
    let stEnd ← get
    let fastOk :=
      match tag0MatchesAt stEnd.bytes eStart delta with
      | some p1 =>
        match tag0MatchesAt stEnd.bytes p1 (fusedHintU64 hints) with
        | some p2 => p2 == stEnd.idx
        | none => false
      | none => false
    if !fastOk then
      reserCheck "§3 hint" eStart <| runPut do
        putTagN 0 0 delta
        putFusedHint hints
  pure anonHints

/-- Direct zero-allocation §3 anon_hints parser (canonical TagN(0) verified by
`readTag0Stream`), falling back to `parseAnonHintsGetM` on any wide/invalid byte. -/
private def parseAnonHintsFast (bytes : ByteArray) (s3Idx : Nat)
    (constOrder : Array Address) :
    Except String (Std.HashMap Address Lean.ReducibilityHints × Nat) :=
  let tryFast : Option (Std.HashMap Address Lean.ReducibilityHints × Nat) := Id.run do
    let sz := bytes.size
    let (numHints64, cur0) := readTag0Stream bytes s3Idx sz
    if cur0 == 0 then return none
    let nHints := numHints64.toNat
    if nHints > constOrder.size then return none
    let mut cur := cur0
    let mut cursor : Nat := 0
    let mut anonHints : Std.HashMap Address Lean.ReducibilityHints :=
      Std.HashMap.emptyWithCapacity nHints
    for _ in [:nHints] do
      let (delta, c1) := readTag0Stream bytes cur sz
      if c1 == 0 || delta == 0 then return none
      let idx := cursor + delta.toNat - 1
      if hi : idx < constOrder.size then
        let addr := constOrder[idx]
        let (hVal, c2) := readTag0Stream bytes c1 sz
        if c2 == 0 then return none
        let hint : Lean.ReducibilityHints ←
          if hVal == 0 then pure .opaque
          else if hVal == 1 then pure .abbrev
          else if hVal - 2 ≤ (0xFFFFFFFF : UInt64) then pure (.regular (hVal - 2).toUInt32)
          else return none
        anonHints := anonHints.insert addr hint
        cursor := idx + 1
        cur := c2
      else return none
    return some (anonHints, cur)
  match tryFast with
  | some res => .ok res
  | none =>
    match (parseAnonHintsGetM constOrder).run { idx := s3Idx, bytes } with
    | .ok ah stAfter => .ok (ah, stAfter.idx)
    | .error e _ => .error e

private def skipNamesLoopU (bytes : ByteArray) (szU : USize)
    (hSz : szU.toNat ≤ bytes.size) (cur : USize) : Nat → USize
  | 0 => cur
  | k + 1 =>
    if hCur : cur < szU then
      let hLe : cur ≤ szU := usize_le_of_lt hCur
      if h65 : (65 : USize) ≤ szU - cur then
        let tag := bytes.uget (cur + 64)
          (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h65 (by decide) (by decide)) hSz)
        let c1 := cur + 65
        if tag == 0 then
          skipNamesLoopU bytes szU hSz c1 k
        else if tag == 1 || tag == 2 then
          if c1 < szU && (64 : USize) ≤ szU - c1 then
            let c2 := c1 + 64
            readTag0U bytes c2 szU hSz 0 fun len64 c3 =>
              let ln := len64.toNat
              if (szU - c3).toNat < ln then 0
              else skipNamesLoopU bytes szU hSz (c3 + ln.toUSize) k
          else 0
        else 0
      else 0
    else 0

private def skipNamedLoopU (bytes : ByteArray) (szU : USize)
    (hSz : szU.toNat ≤ bytes.size) (nNames constCount : Nat) (cur : USize) : Nat → USize
  | 0 => cur
  | k + 1 =>
    readTag0U bytes cur szU hSz 0 fun nameIdx c1 =>
      if nameIdx.toNat ≥ nNames then 0
      else readTag0U bytes c1 szU hSz 0 fun constRank c2 =>
        if constRank.toNat ≥ constCount then 0
        else readTag0U bytes c2 szU hSz 0 fun hintVal c3 =>
          if hintVal ≥ 3 && hintVal - 3 > (0xFFFFFFFF : UInt64) then 0
          else readTag0U bytes c3 szU hSz 0 fun metaLen64 c4 =>
            let ml := metaLen64.toNat
            if (szU - c4).toNat < ml then 0
            else skipNamedLoopU bytes szU hSz nNames constCount (c4 + ml.toUSize) k

/-- Exact error-reporting fallback for `skipNamesAndNamedFast`. -/
private def skipNamesAndNamedExact (bytes : ByteArray) (startIdx : Nat) (constCount : Nat) :
    Except String Nat := do
  let sz := bytes.size
  let (numNames, idx0) ← readTag0Fast bytes startIdx
  let mut idx := idx0
  let nNames := numNames.toNat
  for _ in [:nNames] do
    if sz - idx < 65 then throw "skipBytes: unexpected EOF in §4 name"
    idx := idx + 64
    let tag := bytes.get! idx
    idx := idx + 1
    match tag with
    | 0 => pure ()
    | 1 | 2 =>
      if sz - idx < 64 then throw "skipBytes: unexpected EOF in §4 parent"
      idx := idx + 64
      let (len, idx') := readTag0Stream bytes idx sz
      let (ln, nextIdx) ←
        if idx' != 0 then pure (len.toNat, idx')
        else do
          let (l, p) ← readTag0Fast bytes idx
          pure (l.toNat, p)
      if sz - nextIdx < ln then throw "skipBytes: unexpected EOF in §4 payload"
      idx := nextIdx + ln
    | t => throw s!"getNameComponent: invalid tag {t}"
  let (numNamed, idx5) ← readTag0Fast bytes idx
  idx := idx5
  for _ in [:numNamed.toNat] do
    let (nameIdx, idx1) ← do
      let (v, p) := readTag0Stream bytes idx sz
      if p != 0 then pure (v, p) else readTag0Fast bytes idx
    if nameIdx.toNat ≥ nNames then
      throw s!"Env.get: §5 name index {nameIdx} out of range \
               ({numNames} names) — possibly a pre-compact-keys .ixe; \
               recompile it"
    let (constRank, idx2) ← do
      let (v, p) := readTag0Stream bytes idx1 sz
      if p != 0 then pure (v, p) else readTag0Fast bytes idx1
    if constRank.toNat ≥ constCount then
      throw s!"Env.get: §5 constant index {constRank} out of range \
               ({constCount} consts) — possibly a pre-compact-keys .ixe; \
               recompile it"
    let (hintVal, idx3) ← do
      let (v, p) := readTag0Stream bytes idx2 sz
      if p != 0 then pure (v, p) else readTag0Fast bytes idx2
    if hintVal ≥ 3 && hintVal - 3 > (0xFFFFFFFF : UInt64) then
      throw s!"fused hint: Regular height {hintVal - 3} exceeds u32::MAX"
    let (metaLen, idx4) ← do
      let (v, p) := readTag0Stream bytes idx3 sz
      if p != 0 then pure (v, p) else readTag0Fast bytes idx3
    let ml := metaLen.toNat
    if sz - idx4 < ml then throw "skipBytes: unexpected EOF in §5 meta"
    idx := idx4 + ml
  return idx

/-- Direct zero-allocation tail-recursive `USize` §4+§5 framer matching
`skipNamesAndNamedGetM` exactly (falls back to `skipNamesAndNamedExact` on error
or 8-byte wide tags so exact diagnostics stay intact). -/
private def skipNamesAndNamedFast (bytes : ByteArray) (startIdx : Nat) (constCount : Nat) :
    Except String Nat :=
  let szU := bytes.size.toUSize
  let startU := startIdx.toUSize
  if hBounds : szU.toNat = bytes.size ∧ startU.toNat = startIdx then
    let hSz : szU.toNat ≤ bytes.size := Nat.le_of_eq hBounds.1
    let endU : USize :=
      readTag0U bytes startU szU hSz 0 fun numNames cur0 =>
        let nNames := numNames.toNat
        let c5 := skipNamesLoopU bytes szU hSz cur0 nNames
        if c5 == 0 then 0
        else readTag0U bytes c5 szU hSz 0 fun numNamed cur5 =>
          skipNamedLoopU bytes szU hSz nNames constCount cur5 numNamed.toNat
    if endU != 0 then .ok endU.toNat
    else skipNamesAndNamedExact bytes startIdx constCount
  else skipNamesAndNamedExact bytes startIdx constCount

private def parseHeaderAndPrefixIO (bytes : ByteArray) (limits : Limits)
    (workers : Nat) (persistTables : Bool) (phaseLog : Bool)
    (buildStore : Bool := true) (skipTail : Bool := false) :
    IO (Except String (FastPrefix limits)) := do
  let t0 ← IO.monoMsNow
  let hs ← match scanHeaderAndSpans.run { idx := 0, bytes } with
    | .error e _ => return .error e
    | .ok h _ => pure h
  let tScan ← IO.monoMsNow
  let maxTasks := Nat.max 1 workers
  let doPersist := persistTables && maxTasks > 1
  -- Mark shared span arrays & backing persistent single-threaded BEFORE spawning
  -- workers so workers never race on `e.addr` and can safely mark their own
  -- freshly-decoded `Ixon.Constant` / `ByteArray` chunks persistent in parallel!
  let (backing, blobEntries, constEntries, constOrder) ←
    if doPersist then do
      let b ← unsafe Runtime.markPersistent bytes
      let be ← unsafe Runtime.markPersistent hs.blobEntries
      let ce ← unsafe Runtime.markPersistent hs.constEntries
      let co ← unsafe Runtime.markPersistent hs.constOrder
      pure (b, be, ce, co)
    else
      pure (bytes, hs.blobEntries, hs.constEntries, hs.constOrder)
  let tMark0 ← IO.monoMsNow

  -- Start Merkle root task immediately while §1 and §2 workers run (inline on 1T)!
  let merkleTask :=
    if maxTasks == 1 then
      Task.pure ((Ix.Merkle.merkleRootCanonical constOrder).getD Ix.Merkle.zeroAddress)
    else
      Task.spawn fun _ =>
        (Ix.Merkle.merkleRootCanonical constOrder).getD Ix.Merkle.zeroAddress

  -- Unified §1 + §2 worker pool capped at `maxTasks` OS threads (never 2×
  -- oversubscribing blobs + consts!), while §3 (anon_hints) parses concurrently
  -- on the calling thread. Each worker drains §1 blob chunks first, then §2 const
  -- chunks; blob errors are checked before const errors for exact precedence.
  let parTasks : Option (Array (Task (Except IO.Error
      (Except String (Array (Nat × Array (Address × ByteArray × Option VerifiedBlob))) ×
       Except String (Array (Nat × ConstChunkOut limits)))))) ←
    if maxTasks == 1 || (blobEntries.size ≤ 256 && constEntries.size ≤ 256) then pure none
    else do
      let totalWork := blobEntries.size + constEntries.size
      let nW := Nat.min maxTasks (Nat.max 1 ((totalWork + 255) / 256))
      let blobCs := Nat.max 64 (Nat.min 128 ((blobEntries.size + nW * 8 - 1) / (nW * 8)))
      let constCs := Nat.max 32 (Nat.min 64 ((constEntries.size + nW * 16 - 1) / (nW * 16)))
      let nextBlobRef ← IO.mkRef 0
      let nextConstRef ← IO.mkRef 0
      let mut ts := Array.emptyWithCapacity nW
      for _ in [0:nW] do
        ts := ts.push (← IO.asTask (prio := .default) do
          let mut bAcc : Array (Nat × Array (Address × ByteArray × Option VerifiedBlob)) := #[]
          let mut bErr : Option String := none
          while bErr.isNone do
            let (lo, hi) ← nextBlobRef.modifyGet fun cur =>
              if cur ≥ blobEntries.size then ((blobEntries.size, blobEntries.size), blobEntries.size)
              else
                let hi := Nat.min blobEntries.size (cur + blobCs)
                ((cur, hi), hi)
            if lo ≥ hi then break
            match verifyBlobRange backing blobEntries hs.bound lo hi with
            | .error e => bErr := some e
            | .ok chunk =>
              let chunk ← if doPersist then unsafe Runtime.markPersistent chunk else pure chunk
              bAcc := bAcc.push (lo, chunk)
          if let some e := bErr then
            return (.error e, .ok #[])
          let mut cAcc : Array (Nat × ConstChunkOut limits) := #[]
          let mut cErr : Option String := none
          while cErr.isNone do
            let (lo, hi) ← nextConstRef.modifyGet fun cur =>
              if cur ≥ constEntries.size then ((constEntries.size, constEntries.size), constEntries.size)
              else
                let hi := Nat.min constEntries.size (cur + constCs)
                ((cur, hi), hi)
            if lo ≥ hi then break
            match verifyConstRange backing constEntries limits hs.bound buildStore lo hi with
            | .error e => cErr := some e
            | .ok chunk =>
              let chunk ← if doPersist then unsafe Runtime.markPersistent chunk else pure chunk
              cAcc := cAcc.push (lo, chunk)
          match cErr with
          | some e => return (.ok bAcc, .error e)
          | none => return (.ok bAcc, .ok cAcc))
      pure (some ts)

  -- Section 3: anon_hints (parsed right here while §1/§2 worker tasks execute!)
  let s3Res : Except String (Std.HashMap Address Lean.ReducibilityHints × Nat) :=
    parseAnonHintsFast backing hs.s3Idx constOrder
  -- In split mode (`skipTail = true`), overlap §4/§5 framing (`skipNamesAndNamedFast`)
  -- with the `parTasks` wait on the calling thread (`skip = 24ms → 0ms`), while still
  -- surfacing §1/§2/main/§3 errors first for exact error precedence!
  let s6Start? : Option (Except String Nat) :=
    if skipTail then
      match s3Res with
      | .ok (_, s4Start) => some (skipNamesAndNamedFast backing s4Start constOrder.size)
      | .error _ => none
    else none

  -- Join §1 and §2 BEFORE surfacing any §3 error to preserve exact error precedence!
  let (blobChunks, constChunks) ← match parTasks with
    | none =>
      let b ← match verifyBlobRange backing blobEntries hs.bound 0 blobEntries.size with
        | .error e => return .error e
        | .ok c => pure #[c]
      let c ← match verifyConstRange backing constEntries limits hs.bound buildStore 0 constEntries.size with
        | .error e => return .error e
        | .ok c => pure #[c]
      pure (b, c)
    | some tasks => do
      let mut results : Array (Except String (Array (Nat × Array (Address × ByteArray × Option VerifiedBlob))) ×
          Except String (Array (Nat × ConstChunkOut limits))) := Array.emptyWithCapacity tasks.size
      for t in tasks do
        results := results.push (← IO.ofExcept (← IO.wait t))
      let mut bPairs : Array (Nat × Array (Address × ByteArray × Option VerifiedBlob)) := #[]
      for (bRes, _) in results do
        match bRes with
        | .error e => return .error e
        | .ok arr =>
          for p in arr do bPairs := bPairs.push p
      let mut cPairs : Array (Nat × ConstChunkOut limits) := #[]
      for (_, cRes) in results do
        match cRes with
        | .error e => return .error e
        | .ok arr =>
          for p in arr do cPairs := cPairs.push p
      pure (((bPairs.qsort fun a b => a.1 < b.1).map (·.2)),
            ((cPairs.qsort fun a b => a.1 < b.1).map (·.2)))
  let tJoin ← IO.monoMsNow

  -- Build HashMaps concurrently across worker tasks when parallel!
  -- When `buildStore = false` (split mode), skip building the 104k-entry
  -- `store` / `litFlags` tables on the critical path; background `prepTask`
  -- builds `store` directly from already-persistent `vcMap`.
  let (blobs, vbMap, consts, store, litFlags, hasTier, vcBuilt, constIssue) ←
    if maxTasks == 1 then do
      let mut blobs : Std.HashMap Address ByteArray := Std.HashMap.emptyWithCapacity blobEntries.size
      let mut vbMap : Std.HashMap Address VerifiedBlob :=
        if hs.bound then Std.HashMap.emptyWithCapacity blobEntries.size else {}
      for chunk in blobChunks do
        for (addr, b, vb?) in chunk do
          blobs := blobs.insert addr b
          if let some vb := vb? then vbMap := vbMap.insert addr vb
      let mut consts : Std.HashMap Address LazyConstant := Std.HashMap.emptyWithCapacity constEntries.size
      let mut store : RecordStore := if buildStore then Std.HashMap.emptyWithCapacity constEntries.size else {}
      let mut litFlags : Array (Address × Bool × Bool) := #[]
      let mut hasTier := false
      let mut constIssue : Option ConstIssue := none
      for chunk in constChunks do
        if constIssue.isNone then constIssue := chunk.issue
        if chunk.hasTier then hasTier := true
        for (addr, lc) in chunk.consts do consts := consts.insert addr lc
        if buildStore then
          for (addr, skel, (nat, str), _) in chunk.skels do
            if nat || str then litFlags := litFlags.push (addr, nat, str)
            store := store.insert addr skel
      let vcBuilt : VcBuildAcc limits :=
        if hs.bound then buildVcAndLitMasks constChunks constEntries.size
        else VcBuildAcc.empty limits 0
      pure (blobs, vbMap, consts, store, litFlags, hasTier, vcBuilt, constIssue)
    else do
      let tBlobs ← IO.asTask (prio := .default) do
        let mut blobs : Std.HashMap Address ByteArray := Std.HashMap.emptyWithCapacity blobEntries.size
        for chunk in blobChunks do
          for (addr, b, _) in chunk do blobs := blobs.insert addr b
        if doPersist then unsafe Runtime.markPersistent blobs else pure blobs
      let tVb ← IO.asTask (prio := .default) do
        let mut vbMap : Std.HashMap Address VerifiedBlob :=
          if hs.bound then Std.HashMap.emptyWithCapacity blobEntries.size else {}
        if hs.bound then
          for chunk in blobChunks do
            for (_, _, vb?) in chunk do
              if let some vb := vb? then vbMap := vbMap.insert vb.addr vb
        if doPersist then unsafe Runtime.markPersistent vbMap else pure vbMap
      let tConsts ← IO.asTask (prio := .default) do
        let mut consts : Std.HashMap Address LazyConstant := Std.HashMap.emptyWithCapacity constEntries.size
        for chunk in constChunks do
          for (addr, lc) in chunk.consts do consts := consts.insert addr lc
        if doPersist then unsafe Runtime.markPersistent consts else pure consts
      let (vcBuilt, store, litFlags, hasTier, constIssue) ←
        if buildStore then do
          let tVc ← IO.asTask (prio := .default) do
            let acc :=
              if hs.bound then buildVcAndLitMasks constChunks constEntries.size
              else VcBuildAcc.empty limits 0
            if doPersist then unsafe Runtime.markPersistent acc else pure acc
          let mut store : RecordStore := Std.HashMap.emptyWithCapacity constEntries.size
          let mut litFlags : Array (Address × Bool × Bool) := #[]
          let mut hasTier := false
          let mut constIssue : Option ConstIssue := none
          for chunk in constChunks do
            if constIssue.isNone then constIssue := chunk.issue
            if chunk.hasTier then hasTier := true
            for (addr, skel, (nat, str), _) in chunk.skels do
              if nat || str then litFlags := litFlags.push (addr, nat, str)
              store := store.insert addr skel
          let (storeP, litFlagsP) ← if doPersist then do
              pure (← unsafe Runtime.markPersistent store, ← unsafe Runtime.markPersistent litFlags)
            else pure (store, litFlags)
          let vcBuilt ← IO.ofExcept (← IO.wait tVc)
          pure (vcBuilt, storeP, litFlagsP, hasTier, constIssue)
        else do
          let mut hasTier := false
          let mut constIssue : Option ConstIssue := none
          for chunk in constChunks do
            if constIssue.isNone then constIssue := chunk.issue
            if chunk.hasTier then hasTier := true
          let vcBuilt :=
            if hs.bound then buildVcAndLitMasks constChunks constEntries.size
            else VcBuildAcc.empty limits 0
          let vcBuiltP ← if doPersist then unsafe Runtime.markPersistent vcBuilt else pure vcBuilt
          pure (vcBuiltP, ({} : RecordStore), #[], hasTier, constIssue)
      let blobs ← IO.ofExcept (← IO.wait tBlobs)
      let vbMap ← IO.ofExcept (← IO.wait tVb)
      let consts ← IO.ofExcept (← IO.wait tConsts)
      pure (blobs, vbMap, consts, store, litFlags, hasTier, vcBuilt, constIssue)
  let tMaps ← IO.monoMsNow

  let hsEnv ← if doPersist then unsafe Runtime.markPersistent hs.env else pure hs.env
  let mut env := { hsEnv with blobs, consts }

  if let some m := hs.main then
    if !env.consts.contains m then
      return .error s!"Env.get: main {reprStr (toString m)} not present in consts"

  let (anonHints, s4Start) ← match s3Res with
    | .error e => return .error e
    | .ok p => pure p
  let anonHints ← if doPersist then unsafe Runtime.markPersistent anonHints else pure anonHints
  env := { env with anonHints }
  let litMasks : VerifiedLitMasks limits vcBuilt.vcMap :=
    { addrs := vcBuilt.addrs, masks := vcBuilt.masks, hSz := vcBuilt.hSz, hSound := vcBuilt.hSound }
  if phaseLog then
    IO.eprintln s!"[fast-load]   prefix detail: scan={tScan - t0}ms markSpans={tMark0 - tScan}ms parDecode={tJoin - tMark0}ms maps={tMaps - tJoin}ms"
  return .ok { env, constOrder, store, litFlags, hasTier, vcMap := vcBuilt.vcMap, vbMap, litMasks, constIssue,
               storedRoot := hs.storedRoot, merkleTask, backing, s4Start, s6Start? }

private def checkIdxVecLoop (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) : Nat → USize
  | 0 => cur
  | k + 1 =>
    let next := checkNameIdxU bytes cur eEndU hEnd nameCountU
    if next == 0 then 0 else checkIdxVecLoop bytes next eEndU hEnd nameCountU k

@[inline] private def checkIdxVecU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) : USize :=
  readTag0U bytes cur eEndU hEnd 0 fun len cur0 =>
    let n := len.toNat
    if (eEndU - cur0).toNat < n then 0
    else checkIdxVecLoop bytes cur0 eEndU hEnd nameCountU n

private def checkTag0VecLoop (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) : Nat → USize
  | 0 => cur
  | k + 1 =>
    let next := skipTag0U bytes cur eEndU hEnd
    if next == 0 then 0 else checkTag0VecLoop bytes next eEndU hEnd k

@[inline] private def checkTag0VecU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) : USize :=
  readTag0U bytes cur eEndU hEnd 0 fun len cur0 =>
    let n := len.toNat
    if (eEndU - cur0).toNat < n then 0
    else checkTag0VecLoop bytes cur0 eEndU hEnd n

private def checkMdataKvsLoop (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) : Nat → USize
  | 0 => cur
  | k + 1 =>
    let c1 := checkNameIdxU bytes cur eEndU hEnd nameCountU
    if c1 == 0 then 0
    else if h1 : c1 < eEndU then
      let dvTag := bytes.uget c1 (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h1) hEnd)
      let c2 := c1 + 1
      match dvTag with
      | 0 | 3 | 4 | 5 =>
        if (64 : USize) ≤ eEndU - c2 then
          checkMdataKvsLoop bytes (c2 + 64) eEndU hEnd nameCountU k
        else 0
      | 1 =>
        if h2 : c2 < eEndU then
          if bytes.uget c2 (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h2) hEnd) > 1 then 0
          else checkMdataKvsLoop bytes (c2 + 1) eEndU hEnd nameCountU k
        else 0
      | 2 =>
        let c3 := checkNameIdxU bytes c2 eEndU hEnd nameCountU
        if c3 == 0 then 0 else checkMdataKvsLoop bytes c3 eEndU hEnd nameCountU k
      | _ => 0
    else 0

private def checkMdataMapsLoop (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) : Nat → USize
  | 0 => cur
  | k + 1 =>
    readTag0U bytes cur eEndU hEnd 0 fun nKvs cur1 =>
      let nk := nKvs.toNat
      if (eEndU - cur1).toNat < nk * 2 then 0
      else
        let c2 := checkMdataKvsLoop bytes cur1 eEndU hEnd nameCountU nk
        if c2 == 0 then 0 else checkMdataMapsLoop bytes c2 eEndU hEnd nameCountU k

@[noinline] private def checkMdataStackU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) : USize :=
  readTag0U bytes cur eEndU hEnd 0 fun nMaps cur0 =>
    let nm := nMaps.toNat
    if (eEndU - cur0).toNat < nm then 0
    else checkMdataMapsLoop bytes cur0 eEndU hEnd nameCountU nm

/-- Compact zero-allocation CPS reader for one `ExprMetaArena` backward delta
(`i - 1 - d`) in unboxed `USize`. Inlines only the 1-byte (`< 128`) fast path
and delegates multi-byte deltas to `@[noinline] readTag0SlowU` so
`checkExprMetaArenaLoop` stays tiny and L1 instruction-cache resident. -/
@[inline] private def readDeltaU {α : Type} (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (iU : USize) (fail : α) (k : USize → USize → α) : α :=
  if h0 : cur < eEndU then
    let b := bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd)
    if b < 128 then
      let bu := b.toUSize
      if bu < iU then k (iU - 1 - bu) (cur + 1) else fail
    else if b < 192 then
      let hLe : cur ≤ eEndU := usize_le_of_lt h0
      if h1 : (1 : USize) < eEndU - cur then
        let lo := (bytes.uget (cur + 1) (Nat.lt_of_lt_of_le (usize_add_lt_of_sub hLe h1) hEnd)).toUSize
        let d : USize := (128 : USize) + ((b - 128).toUSize <<< 8) + lo
        if d < iU then k (iU - 1 - d) (cur + 2) else fail
      else fail
    else
      let r := readTag0SlowU bytes cur eEndU hEnd
      if r.next != 0 && r.val < iU.toUInt64 then
        k (iU - 1 - r.val.toUSize) r.next
      else fail
  else fail

private structure ArenaStreamRes where
  cur : USize
  lo : Array Nat

/-- Pure tail-recursive, L1-I-cache-compact, zero-allocation streaming validator
for `ExprMetaArena`: uses pre-sized high-water `lo : Array Nat` with inline
`lo.uset` / `lo.uget` (ZERO `lean_array_push`, ZERO `lean_array_get`, ZERO
`Nat` arithmetic in the inner loop across ~100M arena nodes!). -/
private def checkExprMetaArenaLoop (bytes : ByteArray) (eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU nU : USize)
    (cur iU : USize) (lo : Array Nat) (hLo : nU.toNat ≤ lo.size) : ArenaStreamRes :=
  if hi : iU < nU then
    if h0 : cur < eEndU then
      have hiNat : iU.toNat < nU.toNat := USize.lt_iff_toNat_lt.mp hi
      have hiLo : iU.toNat < lo.size := Nat.lt_of_lt_of_le hiNat hLo
      let tag := bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd)
      let c1 := cur + 1
      let kind := tag >>> 3
      let mask := tag &&& 7
      -- Fast dispatch ordered by frequency: kind 0 (leaf), kind 1 (app), kind 2..5 (lam/all), kind 7 (leaf+name), rest.
      if kind == 0 then
        if mask != 0 then ⟨0, lo⟩
        else
          let lo' := lo.uset iU iU.toNat hiLo
          checkExprMetaArenaLoop bytes eEndU hEnd nameCountU nU c1 (iU + 1) lo' (by simpa [lo'] using hLo)
      else if kind == 1 then
        if mask ≥ 4 then ⟨0, lo⟩
        else
          let stepA (f : USize) (cF : USize) : ArenaStreamRes :=
            let finish (a : USize) (cA : USize) : ArenaStreamRes :=
              let top1 : USize :=
                if mask &&& 2 != 0 then
                  if hPos : (0 : USize) < iU then
                    (lo.uget (iU - 1) (usize_sub_1_lt hPos hi hLo)).toUSize
                  else nU
                else if iU > 0 && a == iU - 1 then nU
                else iU
              if hTop1 : top1 < nU then
                let top0 : USize :=
                  if mask &&& 1 != 0 then
                    if hPos1 : (0 : USize) < top1 then
                      (lo.uget (top1 - 1) (usize_sub_1_lt hPos1 hTop1 hLo)).toUSize
                    else nU
                  else if top1 > 0 && f == top1 - 1 then nU
                  else top1
                if top0 < nU then
                  let lo' := lo.uset iU top0.toNat hiLo
                  checkExprMetaArenaLoop bytes eEndU hEnd nameCountU nU cA (iU + 1) lo' (by simpa [lo'] using hLo)
                else ⟨0, lo⟩
              else ⟨0, lo⟩
            if mask &&& 2 == 0 then readDeltaU bytes cF eEndU hEnd iU ⟨0, lo⟩ finish
            else finish 0 cF
          if mask &&& 1 == 0 then readDeltaU bytes c1 eEndU hEnd iU ⟨0, lo⟩ stepA
          else stepA 0 c1
      else if kind ≤ 5 then
        if mask ≥ 4 then ⟨0, lo⟩
        else
          let cN := checkNameIdxU bytes c1 eEndU hEnd nameCountU
          if cN == 0 then ⟨0, lo⟩
          else
            let stepB (t : USize) (cT : USize) : ArenaStreamRes :=
              let finish (b : USize) (cB : USize) : ArenaStreamRes :=
                let top1 : USize :=
                  if mask &&& 2 != 0 then
                    if hPos : (0 : USize) < iU then
                      (lo.uget (iU - 1) (usize_sub_1_lt hPos hi hLo)).toUSize
                    else nU
                  else if iU > 0 && b == iU - 1 then nU
                  else iU
                if hTop1 : top1 < nU then
                  let top0 : USize :=
                    if mask &&& 1 != 0 then
                      if hPos1 : (0 : USize) < top1 then
                        (lo.uget (top1 - 1) (usize_sub_1_lt hPos1 hTop1 hLo)).toUSize
                      else nU
                    else if top1 > 0 && t == top1 - 1 then nU
                    else top1
                  if top0 < nU then
                    let lo' := lo.uset iU top0.toNat hiLo
                    checkExprMetaArenaLoop bytes eEndU hEnd nameCountU nU cB (iU + 1) lo' (by simpa [lo'] using hLo)
                  else ⟨0, lo⟩
                else ⟨0, lo⟩
              if mask &&& 2 == 0 then readDeltaU bytes cT eEndU hEnd iU ⟨0, lo⟩ finish
              else finish 0 cT
            if mask &&& 1 == 0 then readDeltaU bytes cN eEndU hEnd iU ⟨0, lo⟩ stepB
            else stepB 0 cN
      else if kind == 7 then
        if mask != 0 then ⟨0, lo⟩
        else
          let cN := checkNameIdxU bytes c1 eEndU hEnd nameCountU
          if cN == 0 then ⟨0, lo⟩
          else
            let lo' := lo.uset iU iU.toNat hiLo
            checkExprMetaArenaLoop bytes eEndU hEnd nameCountU nU cN (iU + 1) lo' (by simpa [lo'] using hLo)
      else if kind == 6 then
        let cN := checkNameIdxU bytes c1 eEndU hEnd nameCountU
        if cN == 0 then ⟨0, lo⟩
        else
          let stepV (t : USize) (cT : USize) : ArenaStreamRes :=
            let stepB (v : USize) (cV : USize) : ArenaStreamRes :=
              let finish (b : USize) (cB : USize) : ArenaStreamRes :=
                let top2 : USize :=
                  if mask &&& 4 != 0 then
                    if hPos : (0 : USize) < iU then
                      (lo.uget (iU - 1) (usize_sub_1_lt hPos hi hLo)).toUSize
                    else nU
                  else if iU > 0 && b == iU - 1 then nU
                  else iU
                if hTop2 : top2 < nU then
                  let top1 : USize :=
                    if mask &&& 2 != 0 then
                      if hPos2 : (0 : USize) < top2 then
                        (lo.uget (top2 - 1) (usize_sub_1_lt hPos2 hTop2 hLo)).toUSize
                      else nU
                    else if top2 > 0 && v == top2 - 1 then nU
                    else top2
                  if hTop1 : top1 < nU then
                    let top0 : USize :=
                      if mask &&& 1 != 0 then
                        if hPos1 : (0 : USize) < top1 then
                          (lo.uget (top1 - 1) (usize_sub_1_lt hPos1 hTop1 hLo)).toUSize
                        else nU
                      else if top1 > 0 && t == top1 - 1 then nU
                      else top1
                    if top0 < nU then
                      let lo' := lo.uset iU top0.toNat hiLo
                      checkExprMetaArenaLoop bytes eEndU hEnd nameCountU nU cB (iU + 1) lo' (by simpa [lo'] using hLo)
                    else ⟨0, lo⟩
                  else ⟨0, lo⟩
                else ⟨0, lo⟩
              if mask &&& 4 == 0 then readDeltaU bytes cV eEndU hEnd iU ⟨0, lo⟩ finish
              else finish 0 cV
            if mask &&& 2 == 0 then readDeltaU bytes cT eEndU hEnd iU ⟨0, lo⟩ stepB
            else stepB 0 cT
          if mask &&& 1 == 0 then readDeltaU bytes cN eEndU hEnd iU ⟨0, lo⟩ stepV
          else stepV 0 cN
      else if kind == 8 then
        if mask ≥ 2 then ⟨0, lo⟩
        else
          let cN := checkNameIdxU bytes c1 eEndU hEnd nameCountU
          if cN == 0 then ⟨0, lo⟩
          else
            let finish (cv : USize) (cC : USize) : ArenaStreamRes :=
              let top0 : USize :=
                if mask &&& 1 != 0 then
                  if hPos : (0 : USize) < iU then
                    (lo.uget (iU - 1) (usize_sub_1_lt hPos hi hLo)).toUSize
                  else nU
                else if iU > 0 && cv == iU - 1 then nU
                else iU
              if top0 < nU then
                let lo' := lo.uset iU top0.toNat hiLo
                checkExprMetaArenaLoop bytes eEndU hEnd nameCountU nU cC (iU + 1) lo' (by simpa [lo'] using hLo)
              else ⟨0, lo⟩
            if mask &&& 1 == 0 then readDeltaU bytes cN eEndU hEnd iU ⟨0, lo⟩ finish
            else finish 0 cN
      else if kind == 9 then
        if mask ≥ 2 then ⟨0, lo⟩
        else
          let cM := checkMdataStackU bytes c1 eEndU hEnd nameCountU
          if cM == 0 then ⟨0, lo⟩
          else
            let finish (cv : USize) (cC : USize) : ArenaStreamRes :=
              let top0 : USize :=
                if mask &&& 1 != 0 then
                  if hPos : (0 : USize) < iU then
                    (lo.uget (iU - 1) (usize_sub_1_lt hPos hi hLo)).toUSize
                  else nU
                else if iU > 0 && cv == iU - 1 then nU
                else iU
              if top0 < nU then
                let lo' := lo.uset iU top0.toNat hiLo
                checkExprMetaArenaLoop bytes eEndU hEnd nameCountU nU cC (iU + 1) lo' (by simpa [lo'] using hLo)
              else ⟨0, lo⟩
            if mask &&& 1 == 0 then readDeltaU bytes cM eEndU hEnd iU ⟨0, lo⟩ finish
            else finish 0 cM
      else ⟨0, lo⟩
    else ⟨0, lo⟩
  else ⟨cur, lo⟩
termination_by nU.toNat - iU.toNat
decreasing_by
  all_goals
    have _ : iU.toNat < nU.toNat := USize.lt_iff_toNat_lt.mp hi
    have hadd : (iU + 1).toNat = iU.toNat + 1 := usize_add_1_toNat hi
    omega

@[inline] private def checkExprMetaArenaU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) (loBuf : Array Nat) : ArenaStreamRes :=
  readTag0U bytes cur eEndU hEnd ⟨0, loBuf⟩ fun len64 cur0 =>
    let n := len64.toNat
    if (eEndU - cur0).toNat < n then ⟨0, loBuf⟩
    else
      let nU := n.toUSize
      if hn : nU.toNat = n then
        if hSz : nU.toNat ≤ loBuf.size then
          checkExprMetaArenaLoop bytes eEndU hEnd nameCountU nU cur0 0 loBuf hSz
        else
          let cap := Nat.max (n * 2) 1024
          let loNew := Array.replicate cap 0
          checkExprMetaArenaLoop bytes eEndU hEnd nameCountU nU cur0 0 loNew
            (by rw [Array.size_replicate, hn]; exact Nat.le_trans (by omega : n ≤ n * 2) (Nat.le_max_left _ _))
      else ⟨0, loBuf⟩

/-- Zero-allocation canonical streaming validator for `Ixon.Univ` (TagN(f=2)) over `USize`. -/
private def checkUnivStreamU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (allowSucc : Bool) : Nat → USize
  | 0 => 0
  | fuel + 1 =>
    if h0 : cur < eEndU then
      let b := bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd)
      let flag := b >>> 6
      let p := b &&& 63
      let nextCur : USize :=
        if p < 32 then cur + 1
        else if p < 48 then if (2 : USize) ≤ eEndU - cur then cur + 2 else 0
        else if p == 48 then if (3 : USize) ≤ eEndU - cur then cur + 3 else 0
        else if p == 49 then if (4 : USize) ≤ eEndU - cur then cur + 4 else 0
        else if p == 50 then if (5 : USize) ≤ eEndU - cur then cur + 5 else 0
        else 0
      if nextCur == 0 then 0
      else if flag == 0 then
        if p == 0 then nextCur
        else if !allowSucc then 0
        else checkUnivStreamU bytes nextCur eEndU hEnd false fuel
      else if flag == 1 || flag == 2 then
        if p != 0 then 0
        else
          let c1 := checkUnivStreamU bytes nextCur eEndU hEnd true fuel
          if c1 == 0 then 0
          else checkUnivStreamU bytes c1 eEndU hEnd true fuel
      else nextCur
    else 0

private def checkUnivVecLoop (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) : Nat → USize
  | 0 => cur
  | k + 1 =>
    let next := checkUnivStreamU bytes cur eEndU hEnd true 256
    if next == 0 then 0 else checkUnivVecLoop bytes next eEndU hEnd k

private def checkPatchesLoop (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) : Nat → USize
  | 0 => cur
  | k + 1 =>
    let c1 := skipTag0U bytes cur eEndU hEnd
    if c1 == 0 then 0
    else
      let c2 := checkTag0VecU bytes c1 eEndU hEnd
      if c2 == 0 then 0 else checkPatchesLoop bytes c2 eEndU hEnd k

private def checkIdxVecsLoop (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) : Nat → USize
  | 0 => cur
  | k + 1 =>
    let next := checkIdxVecU bytes cur eEndU hEnd nameCountU
    if next == 0 then 0 else checkIdxVecsLoop bytes next eEndU hEnd nameCountU k

private def checkBoolBytesLoop (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) : Nat → USize
  | 0 => cur
  | k + 1 =>
    if h0 : cur < eEndU then
      if bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd) > 1 then 0
      else checkBoolBytesLoop bytes (cur + 1) eEndU hEnd k
    else 0

@[inline] private def checkMetaTrailingTablesU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) : USize :=
  readTag0U bytes cur eEndU hEnd 0 fun nSharing cS =>
    if nSharing != 0 then 0
    else readTag0U bytes cS eEndU hEnd 0 fun nRefs cR =>
      let nr := nRefs.toNat
      if nr > (eEndU - cR).toNat / 64 then 0
      else
        let cAfterRefs := cR + (nr * 64).toUSize
        readTag0U bytes cAfterRefs eEndU hEnd 0 fun nUnivs64 cU =>
          let nUnivs := nUnivs64.toNat
          if (eEndU - cU).toNat < nUnivs then 0
          else
            let cAfterUnivs := checkUnivVecLoop bytes cU eEndU hEnd nUnivs
            if cAfterUnivs == 0 then 0
            else readTag0U bytes cAfterUnivs eEndU hEnd 0 fun nPatches64 cP =>
              let nPatches := nPatches64.toNat
              if (eEndU - cP).toNat < nPatches * 2 then 0
              else checkPatchesLoop bytes cP eEndU hEnd nPatches

/-- Pure tail-recursive zero-allocation streaming validator for one `ConstantMeta` in
`bytes[cur..eEndU)` assuming `nameRev` is bijective (`fileNameIdx[nameRev[k]] == k`). -/
private def checkConstantMetaStreamU (bytes : ByteArray) (cur eEndU : USize)
    (hEnd : eEndU.toNat ≤ bytes.size) (nameCountU : USize) (loBuf : Array Nat) : ArenaStreamRes :=
  if h0 : cur < eEndU then
    let tag := bytes.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0) hEnd)
    let c0 := cur + 1
    let finishTrailing (cBody : USize) (lo : Array Nat) : ArenaStreamRes :=
      if cBody == 0 then ⟨0, lo⟩
      else ⟨checkMetaTrailingTablesU bytes cBody eEndU hEnd, lo⟩
    match tag with
    | 255 => finishTrailing c0 loBuf
    | 0 => -- defn: name, lvls, all, ctx, arena, typeRoot, valueRoot
      let c1 := checkNameIdxU bytes c0 eEndU hEnd nameCountU
      if c1 == 0 then ⟨0, loBuf⟩
      else
        let c2 := checkIdxVecU bytes c1 eEndU hEnd nameCountU
        if c2 == 0 then ⟨0, loBuf⟩
        else
          let c3 := checkIdxVecU bytes c2 eEndU hEnd nameCountU
          if c3 == 0 then ⟨0, loBuf⟩
          else
            let c4 := checkIdxVecU bytes c3 eEndU hEnd nameCountU
            if c4 == 0 then ⟨0, loBuf⟩
            else
              let rA := checkExprMetaArenaU bytes c4 eEndU hEnd nameCountU loBuf
              if rA.cur == 0 then rA
              else
                let c5 := skipTag0U bytes rA.cur eEndU hEnd
                if c5 == 0 then ⟨0, rA.lo⟩
                else finishTrailing (skipTag0U bytes c5 eEndU hEnd) rA.lo
    | 1 | 2 => -- axio / quot: name, lvls, arena, typeRoot
      let c1 := checkNameIdxU bytes c0 eEndU hEnd nameCountU
      if c1 == 0 then ⟨0, loBuf⟩
      else
        let c2 := checkIdxVecU bytes c1 eEndU hEnd nameCountU
        if c2 == 0 then ⟨0, loBuf⟩
        else
          let rA := checkExprMetaArenaU bytes c2 eEndU hEnd nameCountU loBuf
          if rA.cur == 0 then rA
          else finishTrailing (skipTag0U bytes rA.cur eEndU hEnd) rA.lo
    | 3 => -- indc: name, lvls, ctors, all, ctx, arena, typeRoot
      let c1 := checkNameIdxU bytes c0 eEndU hEnd nameCountU
      if c1 == 0 then ⟨0, loBuf⟩
      else
        let c2 := checkIdxVecU bytes c1 eEndU hEnd nameCountU
        if c2 == 0 then ⟨0, loBuf⟩
        else
          let c3 := checkIdxVecU bytes c2 eEndU hEnd nameCountU
          if c3 == 0 then ⟨0, loBuf⟩
          else
            let c4 := checkIdxVecU bytes c3 eEndU hEnd nameCountU
            if c4 == 0 then ⟨0, loBuf⟩
            else
              let c5 := checkIdxVecU bytes c4 eEndU hEnd nameCountU
              if c5 == 0 then ⟨0, loBuf⟩
              else
                let rA := checkExprMetaArenaU bytes c5 eEndU hEnd nameCountU loBuf
                if rA.cur == 0 then rA
                else finishTrailing (skipTag0U bytes rA.cur eEndU hEnd) rA.lo
    | 4 => -- ctor: name, lvls, induct, arena, typeRoot
      let c1 := checkNameIdxU bytes c0 eEndU hEnd nameCountU
      if c1 == 0 then ⟨0, loBuf⟩
      else
        let c2 := checkIdxVecU bytes c1 eEndU hEnd nameCountU
        if c2 == 0 then ⟨0, loBuf⟩
        else
          let c3 := checkNameIdxU bytes c2 eEndU hEnd nameCountU
          if c3 == 0 then ⟨0, loBuf⟩
          else
            let rA := checkExprMetaArenaU bytes c3 eEndU hEnd nameCountU loBuf
            if rA.cur == 0 then rA
            else finishTrailing (skipTag0U bytes rA.cur eEndU hEnd) rA.lo
    | 5 => -- recr: name, lvls, rules, all, ctx, arena, typeRoot, ruleRoots
      let c1 := checkNameIdxU bytes c0 eEndU hEnd nameCountU
      if c1 == 0 then ⟨0, loBuf⟩
      else
        let c2 := checkIdxVecU bytes c1 eEndU hEnd nameCountU
        if c2 == 0 then ⟨0, loBuf⟩
        else
          let c3 := checkIdxVecU bytes c2 eEndU hEnd nameCountU
          if c3 == 0 then ⟨0, loBuf⟩
          else
            let c4 := checkIdxVecU bytes c3 eEndU hEnd nameCountU
            if c4 == 0 then ⟨0, loBuf⟩
            else
              let c5 := checkIdxVecU bytes c4 eEndU hEnd nameCountU
              if c5 == 0 then ⟨0, loBuf⟩
              else
                let rA := checkExprMetaArenaU bytes c5 eEndU hEnd nameCountU loBuf
                if rA.cur == 0 then rA
                else
                  let c6 := skipTag0U bytes rA.cur eEndU hEnd
                  if c6 == 0 then ⟨0, rA.lo⟩
                  else finishTrailing (checkTag0VecU bytes c6 eEndU hEnd) rA.lo
    | 6 => -- muts: all (Vec IdxVec), auxLayout
      readTag0U bytes c0 eEndU hEnd ⟨0, loBuf⟩ fun nCls64 c1 =>
        let nCls := nCls64.toNat
        if (eEndU - c1).toNat < nCls then ⟨0, loBuf⟩
        else
          let c2 := checkIdxVecsLoop bytes c1 eEndU hEnd nameCountU nCls
          if c2 == 0 then ⟨0, loBuf⟩
          else if hAux : c2 < eEndU then
            let auxTag := bytes.uget c2 (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hAux) hEnd)
            let c3 := c2 + 1
            if auxTag == 0 then finishTrailing c3 loBuf
            else if auxTag == 1 then
              readTag0U bytes c3 eEndU hEnd ⟨0, loBuf⟩ fun nPerm64 cP =>
                let nPerm := nPerm64.toNat
                if (eEndU - cP).toNat < nPerm then ⟨0, loBuf⟩
                else
                  let c4 := checkTag0VecLoop bytes cP eEndU hEnd nPerm
                  if c4 == 0 then ⟨0, loBuf⟩
                  else
                    let c5 := checkTag0VecU bytes c4 eEndU hEnd
                    if c5 == 0 then ⟨0, loBuf⟩
                    else readTag0U bytes c5 eEndU hEnd ⟨0, loBuf⟩ fun nEvap64 cE =>
                      let nEvap := nEvap64.toNat
                      -- Writer normalizes empty `evaporated` with non-empty `perm` to zeros!
                      if (nEvap == 0 && nPerm != 0) || (eEndU - cE).toNat < nEvap then ⟨0, loBuf⟩
                      else finishTrailing (checkBoolBytesLoop bytes cE eEndU hEnd nEvap) loBuf
            else ⟨0, loBuf⟩
          else ⟨0, loBuf⟩
    | _ => ⟨0, loBuf⟩
  else ⟨0, loBuf⟩

/-- Zero-allocation streaming check of one §5 named span (`header + ConstantMeta + original`). -/
private def verifyNamedSpanStream (backing : ByteArray) (s : NamedEntrySpan)
    (nameCount : Nat) (loBuf : Array Nat) : Bool × Array Nat :=
  let hdrOk :=
    match tag0MatchesAt backing s.eStart s.nameIdx with
    | some p1 =>
      match tag0MatchesAt backing p1 s.constRank with
      | some p2 =>
        match tag0MatchesAt backing p2 (fusedOptHintU64 s.hints) with
        | some p3 =>
          match tag0MatchesAt backing p3 s.metaLen.toUInt64 with
          | some p4 => p4 == s.metaOff
          | none => false
        | none => false
      | none => false
    | none => false
  if !hdrOk then (false, loBuf)
  else
    let eEndU := s.eEnd.toUSize
    let metaOffU := s.metaOff.toUSize
    let nameCountU := nameCount.toUSize
    if hBounds : eEndU.toNat ≤ backing.size ∧ eEndU.toNat = s.eEnd ∧
        metaOffU.toNat = s.metaOff ∧ nameCountU.toNat = nameCount then
      let hEnd : eEndU.toNat ≤ backing.size := hBounds.1
      let r1 := checkConstantMetaStreamU backing metaOffU eEndU hEnd nameCountU loBuf
      if r1.cur == 0 then (false, r1.lo)
      else if hOrig : r1.cur < eEndU then
        let origTag := backing.uget r1.cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hOrig) hEnd)
        let cur1 := r1.cur + 1
        if origTag == 0 then
          (cur1 == eEndU, r1.lo)
        else if origTag == 1 then
          if (64 : USize) ≤ eEndU - cur1 then
            let r2 := checkConstantMetaStreamU backing (cur1 + 64) eEndU hEnd nameCountU r1.lo
            (r2.cur == eEndU, r2.lo)
          else (false, r1.lo)
        else (false, r1.lo)
      else (false, r1.lo)
    else (false, loBuf)

private def buildFileNameIdxOfRev (nameRev : NameReverseIndex) : NameIndex := Id.run do
  let mut idx : NameIndex := Std.HashMap.emptyWithCapacity nameRev.size
  for i in [0:nameRev.size] do
    idx := idx.insert nameRev[i]! i.toUInt64
  return idx

/-- Exact GetM + PutM round-trip fallback for §5 spans rejected by the streaming
fast path (e.g. non-empty `metaSharing`, 8-byte wide tags, or malformed bytes). -/
private def verifyNamedSpanFallback (backing : ByteArray) (s : NamedEntrySpan)
    (nameRev : NameReverseIndex) (fileNameIdx : NameIndex) : Except String Unit := do
  let parseOne : GetM (ConstantMeta × Option (Address × ConstantMeta)) := do
    let constMeta ← getConstantMetaIndexed nameRev
    let origTag ← getU8
    let original ← match origTag with
      | 0 => pure none
      | 1 => do
        let origAddr : Address ← Serialize.get
        let origMeta ← getConstantMetaIndexed nameRev
        pure (some (origAddr, origMeta))
      | x => throw s!"getEnv: Named.original: invalid tag {x}"
    pure (constMeta, original)
  let (constMeta, original) ← match parseOne.run { idx := s.metaOff, bytes := backing } with
    | .ok pair stAfter =>
      if stAfter.idx != s.eEnd then
        throw s!"Env.get: §5 metadata blob length mismatch (header says \
                 {s.metaLen}, parsed {stAfter.idx - s.metaOff}) — possibly a \
                 pre-normal-levels .ixe; recompile it"
      pure pair
    | .error err _ => throw err
  let blob := runPut do
    putConstantMetaIndexed constMeta fileNameIdx
    match original with
    | none => putU8 0
    | some (origAddr, origMeta) =>
      putU8 1
      Serialize.put origAddr
      putConstantMetaIndexed origMeta fileNameIdx
  let hdrOk :=
    match tag0MatchesAt backing s.eStart s.nameIdx with
    | some p1 =>
      match tag0MatchesAt backing p1 s.constRank with
      | some p2 =>
        match tag0MatchesAt backing p2 (fusedOptHintU64 s.hints) with
        | some p3 =>
          match tag0MatchesAt backing p3 blob.size.toUInt64 with
          | some p4 => p4 == s.metaOff
          | none => false
        | none => false
      | none => false
    | none => false
  if !hdrOk then
    let hdrFrag := runPut do
      putTagN 0 0 s.nameIdx
      putTagN 0 0 s.constRank
      putFusedOptHint s.hints
      putTagN 0 0 blob.size.toUInt64
    checkSpan "§5 named" backing s.eStart s.metaOff hdrFrag
  if blob.size != s.metaLen then
    let hdrLen := s.metaOff - s.eStart
    throw s!"serde gate (§5 named): writer produced {hdrLen + blob.size} bytes for \
the {s.eEnd - s.eStart}-byte span at offset {s.eStart}"
  if !Ixon.fragMatchesAt backing s.metaOff blob then
    throw s!"serde gate (§5 named): writer bytes differ from input in span \
{s.eStart}..{s.eEnd}"

private def verifyNamedRangeWith (backing : ByteArray) (namedSpans : Array NamedEntrySpan)
    (nameRev : NameReverseIndex) (fileNameIdx? : Option NameIndex) (lo hi : Nat) :
    Except String Unit := do
  let nameCount := nameRev.size
  let mut loBuf : Array Nat := Array.replicate 1024 0
  let mut lazyIdx : Option NameIndex := fileNameIdx?
  for i in [lo:hi] do
    let s := namedSpans[i]!
    let (ok, loNext) := verifyNamedSpanStream backing s nameCount loBuf
    loBuf := loNext
    if !ok then
      let fni := match lazyIdx with
        | some m => m
        | none =>
          let m := buildFileNameIdxOfRev nameRev
          m
      if lazyIdx.isNone then lazyIdx := some fni
      verifyNamedSpanFallback backing s nameRev fni

private def verifyAllNamedSpans (backing : ByteArray) (namedSpans : Array NamedEntrySpan)
    (nameRev : NameReverseIndex) (fileNameIdx? : Option NameIndex) (workers : Nat) :
    Except String Unit := do
  let maxTasks := Nat.max 1 workers
  if maxTasks == 1 || namedSpans.size ≤ 256 then
    verifyNamedRangeWith backing namedSpans nameRev fileNameIdx? 0 namedSpans.size
  else
    let namedChunkSize := Nat.max 256 ((namedSpans.size + maxTasks - 1) / maxTasks)
    let numNamedChunks := (namedSpans.size + namedChunkSize - 1) / namedChunkSize
    let namedTasks := (Array.range numNamedChunks).map fun c =>
      let lo := c * namedChunkSize
      let hi := Nat.min ((c + 1) * namedChunkSize) namedSpans.size
      Task.spawn fun _ => verifyNamedRangeWith backing namedSpans nameRev fileNameIdx? lo hi
    for task in namedTasks do
      match task.get with
      | .ok () => pure ()
      | .error err => throw err

private def parseNamesAndNamedPre (constOrder : Array Address) :
    GetM (FastMeta × Array NamedEntrySpan × NameIndex) := do
  -- Section 4: Names
  let s4Start := (← get).idx
  let numNames := (← getTagN 0).value
  reserCheck "§4 count" s4Start <| runPut (putTagN 0 0 numNames)
  let anonAddr := Ix.Name.mkAnon.getHash
  let mut names : Std.HashMap Address Ix.Name :=
    Std.HashMap.emptyWithCapacity numNames.toNat
  let mut nameRev : NameReverseIndex := Array.emptyWithCapacity numNames.toNat
  let lookupName (m : Std.HashMap Address Ix.Name) (a : Address) : Option Ix.Name :=
    match m.get? a with
    | some p => some p
    | none => if a == anonAddr then some Ix.Name.mkAnon else none
  for _ in [:numNames.toNat] do
    let eStart := (← get).idx
    let addr : Address ← Serialize.get
    let tag ← getU8
    let (name, fastOk) ← match tag with
      | 0 =>
        let stEnd ← get
        pure (Ix.Name.mkAnon, addr.hash.size == 64 && stEnd.idx == eStart + 65)
      | 1 => do
        let parentAddr : Address ← Serialize.get
        let parent ← match lookupName names parentAddr with
          | some p => pure p
          | none => throw s!"getNameComponent: missing parent address {reprStr (toString parentAddr)}"
        let len := (← getTagN 0).value
        let sBytes ← getBytes len.toNat
        let s ← match String.fromUTF8? sBytes with
          | some s => pure s
          | none => throw "getNameComponent: invalid UTF-8"
        let stEnd ← get
        let ok := addr.hash.size == 64 && parent.getHash == parentAddr &&
          s.utf8ByteSize == len.toNat &&
          match tag0MatchesAt stEnd.bytes (eStart + 129) len with
          | some p => p + len.toNat == stEnd.idx
          | none => false
        pure (Ix.Name.mkStr parent s, ok)
      | 2 => do
        let parentAddr : Address ← Serialize.get
        let parent ← match lookupName names parentAddr with
          | some p => pure p
          | none => throw s!"getNameComponent: missing parent address {reprStr (toString parentAddr)}"
        let len := (← getTagN 0).value
        let nBytes ← getBytes len.toNat
        let n := Nat.fromBytesLE nBytes.data
        let stEnd ← get
        let canonNat := (len.toNat == 1 && n == 0) || (len.toNat > 0 && nBytes.get! (len.toNat - 1) != 0)
        let ok := addr.hash.size == 64 && parent.getHash == parentAddr && canonNat &&
          match tag0MatchesAt stEnd.bytes (eStart + 129) len with
          | some p => p + len.toNat == stEnd.idx
          | none => false
        pure (Ix.Name.mkNat parent n, ok)
      | t => throw s!"getNameComponent: invalid tag {t}"
    nameRev := nameRev.push addr
    names := names.insert addr name
    if !fastOk then
      reserCheck "§4 name" eStart <| runPut do
        Serialize.put addr
        Env.putNameComponent name
  let (sortedNames, fileNameIdx) := Env.topologicalSortNames names
  if sortedNames.map (·.1) != nameRev then
    throw "serde gate (§4): name order differs from the writer's \
           topological sort of the same name set"

  -- Section 5: Named
  let s5Start := (← get).idx
  let numNamed := (← getTagN 0).value
  reserCheck "§5 count" s5Start <| runPut (putTagN 0 0 numNamed)
  let mut namedRows : Array NamedRow := Array.emptyWithCapacity numNamed.toNat
  let mut namedSpans : Array NamedEntrySpan := Array.emptyWithCapacity numNamed.toNat
  let mut rowIdx : Std.HashMap Ix.Name Nat := Std.HashMap.emptyWithCapacity numNamed.toNat
  let mut addrToName : Std.HashMap Address Ix.Name := Std.HashMap.emptyWithCapacity numNamed.toNat
  let mut prevName : Option Ix.Name := none
  for _ in [:numNamed.toNat] do
    let eStart := (← get).idx
    let nameIdx := (← getTagN 0).value
    let nameAddr ← match nameRev[nameIdx.toNat]? with
      | some a => pure (a : Address)
      | none =>
        throw s!"Env.get: §5 name index {nameIdx} out of range \
                 ({nameRev.size} names) — possibly a pre-compact-keys .ixe; \
                 recompile it"
    let constRank := (← getTagN 0).value
    let constAddr ← match constOrder[constRank.toNat]? with
      | some a => pure a
      | none =>
        throw s!"Env.get: §5 constant index {constRank} out of range \
                 ({constOrder.size} consts) — possibly a pre-compact-keys \
                 .ixe; recompile it"
    let hints ← getFusedOptHint
    let metaLen := (← getTagN 0).value.toNat
    let stBefore ← get
    if stBefore.bytes.size - stBefore.idx < metaLen then
      throw s!"Env.get: §5 metadata blob needs {metaLen} bytes, have \
               {stBefore.bytes.size - stBefore.idx} — possibly a \
               pre-compact-keys .ixe; recompile it"
    let metaOff := stBefore.idx
    let eEnd := metaOff + metaLen
    set { stBefore with idx := eEnd }
    let name ← match lookupName names nameAddr with
      | some name => pure name
      | none =>
        throw s!"getEnv: named entry references unknown name address {reprStr (toString nameAddr)}"
    if let some prev := prevName then
      if !Ixon.addrLt prev.getHash name.getHash then
        throw "serde gate (§5): named entries not in ascending name order"
    prevName := some name
    namedSpans := namedSpans.push { eStart, nameIdx, constRank, hints, metaOff, metaLen, eEnd }
    rowIdx := rowIdx.insert name namedRows.size
    namedRows := namedRows.push
      { name, nameIdx, constRank, addr := constAddr, hints, metaOff, metaLen }
    addrToName := addrToName.insert constAddr name
  pure ({ names, addrToName, namedRows, rowIdx, nameRev }, namedSpans, fileNameIdx)

private inductive ParsedNameComp where
  | anon
  | str (s : String)
  | num (n : Nat)
  deriving Inhabited

/-- Fast parallel §4 + §5 parser & verifier:
1. Linear §4 framing scan (zero parent-address allocations),
2. 256-bucket parallel radix sort of `nameRev` + duplicate check,
3. Parallel parent binary search + single-buffer B2M16 hash verification + UTF-8/Nat decode,
4. O(n) `nameArr` assembly + dense `visited` DFS verification of `Env.topologicalSortNames`,
5. Direct §5 scan indexing `nameArr[nameIdx]` directly (zero HashMap lookups),
6. Parallel zero-alloc streaming §5 validation (overlapped with optional HashMap construction).
Falls back cleanly to `parseNamesAndNamedPre` on any anomaly so exact error messages stay intact. -/
private structure ScanNamesRes where
  nameRev : Array Address
  addrOffs : Array Nat
  tags : ByteArray
  parentOffs : Array Nat
  payOffs : Array Nat
  payLens : Array Nat
  buckets : Array (Array Nat)
  s5Start : Nat

/-- Tail-recursive `USize` §4 framing scanner (zero `Id.run do` / `ForInStep`).
When `extractAddrs = false` (parallel mode), defers `backing.extract` to parallel
workers by recording `addrOffs`. -/
private def scanNamesLoop (backing : ByteArray) (szU : USize)
    (hSz : szU.toNat ≤ backing.size) (anonAddr : Address) (extractAddrs : Bool)
    (nNames i : Nat) (cur : USize)
    (nameRev : Array Address) (addrOffs : Array Nat) (tags : ByteArray)
    (parentOffs payOffs payLens : Array Nat) (buckets : Array (Array Nat)) :
    Option ScanNamesRes :=
  if i < nNames then
    if hCur : cur < szU then
      let hLe : cur ≤ szU := usize_le_of_lt hCur
      if h65 : (65 : USize) ≤ szU - cur then
        let b0 := (backing.uget cur (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hCur) hSz)).toNat
        let tag := backing.uget (cur + 64)
          (Nat.lt_of_lt_of_le (usize_add_lt_of_le_sub hLe h65 (by decide) (by decide)) hSz)
        let curNat := cur.toNat
        let c1 := cur + 65
        let tags' := tags.push tag
        let buckets' := buckets.modify b0 (·.push i)
        if tag == 0 then
          if i != 0 || !eqBackingAddr64 backing curNat anonAddr then none
          else
            let nameRev' := if extractAddrs then nameRev.push anonAddr else nameRev
            let addrOffs' := if extractAddrs then addrOffs else addrOffs.push curNat
            scanNamesLoop backing szU hSz anonAddr extractAddrs nNames (i + 1) c1
              nameRev' addrOffs' tags' (parentOffs.push 0) (payOffs.push 0) (payLens.push 0) buckets'
        else if tag == 1 || tag == 2 then
          if i == 0 then none
          else if hC1 : c1 < szU then
            if (64 : USize) ≤ szU - c1 then
              let pOff := c1.toNat
              let c2 := c1 + 64
              readTag0U backing c2 szU hSz none fun len64 pStartU =>
                let ln := len64.toNat
                if (szU - pStartU).toNat < ln then none
                else
                  let nameRev' :=
                    if extractAddrs then nameRev.push ⟨backing.extract curNat (curNat + 64)⟩
                    else nameRev
                  let addrOffs' := if extractAddrs then addrOffs else addrOffs.push curNat
                  scanNamesLoop backing szU hSz anonAddr extractAddrs nNames (i + 1) (pStartU + ln.toUSize)
                    nameRev' addrOffs' tags' (parentOffs.push pOff) (payOffs.push pStartU.toNat)
                    (payLens.push ln) buckets'
            else none
          else none
        else none
      else none
    else none
  else some { nameRev, addrOffs, tags, parentOffs, payOffs, payLens, buckets, s5Start := cur.toNat }
termination_by nNames - i

private def extractAddrRangeLoop (backing : ByteArray) (addrOffs : Array Nat)
    (i hi : Nat) (acc : Array Address) : Array Address :=
  if h : i < hi then
    let off := addrOffs[i]!
    extractAddrRangeLoop backing addrOffs (i + 1) hi (acc.push ⟨backing.extract off (off + 64)⟩)
  else acc
termination_by hi - i

/-- Tail-recursive Step 3 name verifier using O(1) per-bucket open-addressed hash table
(or binary-search fallback when `bucketTabs? = none`) and zero-allocation `rootSliceFast`
+ 8×`UInt64` `eqDigestAddr64` comparison. -/
private def verifyNameChunkLoop (backing : ByteArray) (nameRev : Array Address)
    (tags : ByteArray) (parentOffs payOffs payLens : Array Nat)
    (sortedBuckets : Array (Array Nat)) (bucketTabs? : Option (Array (Array Nat)))
    (hi i : Nat) (scratch : ByteArray) (out : Array (Nat × ParsedNameComp)) :
    Option (Array (Nat × ParsedNameComp)) :=
  if i < hi then
    if i == 0 then
      verifyNameChunkLoop backing nameRev tags parentOffs payOffs payLens sortedBuckets bucketTabs?
        hi (i + 1) scratch (out.push (0, .anon))
    else
      let pOff := parentOffs[i]!
      let b0 := (backing.get! pOff).toNat
      let pIdx := match bucketTabs? with
        | some tabs => findParentInBucketTab backing pOff nameRev tabs[b0]!
        | none => findParentIdxInBucket backing pOff nameRev sortedBuckets[b0]!
      if pIdx ≥ i then none
      else
        let tag := tags.get! i
        let payOff := payOffs[i]!
        let payLen := payLens[i]!
        let totalLen := 65 + payLen
        let (hashOk, scratch') :=
          if totalLen ≤ 256 then
            let s1 := scratch.set! 0 tag
            let s2 := ByteArray.copySlice backing pOff s1 1 64 false
            let s3 := if payLen > 0 then ByteArray.copySlice backing payOff s2 65 payLen false else s2
            if hle : 0 + totalLen ≤ s3.size then
              let d := Ix.Address.B2M16Fast.rootSliceFast s3 0 totalLen hle
              (eqDigestAddr64 d nameRev[i]!, s3)
            else (false, s3)
          else
            let hbuf := ByteArray.emptyWithCapacity totalLen
            let hbuf := hbuf.push tag
            let hbuf := ByteArray.copySlice backing pOff hbuf 1 64 false
            let hbuf := if payLen > 0 then ByteArray.copySlice backing payOff hbuf 65 payLen false else hbuf
            if hle : 0 + totalLen ≤ hbuf.size then
              let d := Ix.Address.B2M16Fast.rootSliceFast hbuf 0 totalLen hle
              (eqDigestAddr64 d nameRev[i]!, scratch)
            else (false, scratch)
        if !hashOk then none
        else if tag == 1 then
          let sBytes := backing.extract payOff (payOff + payLen)
          match String.fromUTF8? sBytes with
          | some s =>
            verifyNameChunkLoop backing nameRev tags parentOffs payOffs payLens sortedBuckets bucketTabs?
              hi (i + 1) scratch' (out.push (pIdx, .str s))
          | none => none
        else
          if payLen == 0 || (payLen > 1 && backing.get! (payOff + payLen - 1) == 0) then none
          else
            let n := if payLen == 1 then (backing.get! payOff).toNat
                     else Nat.fromBytesLE (backing.extract payOff (payOff + payLen)).data
            verifyNameChunkLoop backing nameRev tags parentOffs payOffs payLens sortedBuckets bucketTabs?
              hi (i + 1) scratch' (out.push (pIdx, .num n))
  else some out
termination_by hi - i

private def assembleChunkLoop (nameRev : Array Address) (ch : Array (Nat × ParsedNameComp))
    (k : Nat) (nameArr : Array Ix.Name) (parentIdxs : Array Nat) : Array Ix.Name × Array Nat :=
  if h : k < ch.size then
    let (pIdx, comp) := ch[k]'h
    let i := nameArr.size
    let name := match comp with
      | .anon => Ix.Name.mkAnon
      | .str s => .str nameArr[pIdx]! s nameRev[i]!
      | .num n => .num nameArr[pIdx]! n nameRev[i]!
    assembleChunkLoop nameRev ch (k + 1) (nameArr.push name) (parentIdxs.push pIdx)
  else (nameArr, parentIdxs)
termination_by ch.size - k

private def topoClimbLoop (parentIdxs : Array Nat) (visited : ByteArray)
    (u : Nat) (chain : Array Nat) : Nat → Option (Array Nat)
  | 0 => none
  | fuel + 1 =>
    if visited.get! u == 0 then
      let p := parentIdxs[u]!
      if p ≥ u then none
      else topoClimbLoop parentIdxs visited p (chain.push u) fuel
    else some chain

private def topoDrainLoop (chain : Array Nat) (emitCursor : Nat) (visited : ByteArray) :
    Option (Nat × ByteArray) :=
  if h : 0 < chain.size then
    let v := chain[chain.size - 1]'(by omega)
    if v != emitCursor then none
    else topoDrainLoop chain.pop (emitCursor + 1) (visited.set! v 1)
  else some (emitCursor, visited)
termination_by chain.size

private def topoBucketLoop (parentIdxs : Array Nat) (bkt : Array Nat) (nNames k emitCursor : Nat)
    (visited : ByteArray) (chain : Array Nat) : Option (Nat × ByteArray × Array Nat) :=
  if h : k < bkt.size then
    let startIdx := bkt[k]'h
    if visited.get! startIdx == 0 then
      match topoClimbLoop parentIdxs visited startIdx (chain.shrink 0) (nNames + 1) with
      | none => none
      | some chain1 =>
        match topoDrainLoop chain1 emitCursor visited with
        | none => none
        | some (emit', vis') =>
          topoBucketLoop parentIdxs bkt nNames (k + 1) emit' vis' (chain1.shrink 0)
    else topoBucketLoop parentIdxs bkt nNames (k + 1) emitCursor visited chain
  else some (emitCursor, visited, chain)
termination_by bkt.size - k

private def topoBucketsLoop (parentIdxs : Array Nat) (sortedBuckets : Array (Array Nat))
    (nNames b emitCursor : Nat) (visited : ByteArray) (chain : Array Nat) : Bool :=
  if h : b < sortedBuckets.size then
    match topoBucketLoop parentIdxs (sortedBuckets[b]'h) nNames 0 emitCursor visited chain with
    | none => false
    | some (emit', vis', chain') =>
      topoBucketsLoop parentIdxs sortedBuckets nNames (b + 1) emit' vis' chain'
  else emitCursor == nNames
termination_by sortedBuckets.size - b

private def scanS5Loop (backing : ByteArray) (szU : USize) (hSz : szU.toNat ≤ backing.size)
    (constOrder : Array Address) (nameArr : Array Ix.Name) (nameRev : Array Address)
    (nNames nNamed i : Nat) (cur : USize) (hasPrev : Bool) (prevHash : Address)
    (namedRows : Array NamedRow) (namedSpans : Array NamedEntrySpan) :
    Option (Array NamedRow × Array NamedEntrySpan × Nat) :=
  if i < nNamed then
    let eStart := cur.toNat
    readTag0U backing cur szU hSz none fun nameIdx c1 =>
      let ni := nameIdx.toNat
      if ni ≥ nNames then none
      else readTag0U backing c1 szU hSz none fun constRank c2 =>
        let cr := constRank.toNat
        if cr ≥ constOrder.size then none
        else readTag0U backing c2 szU hSz none fun hintVal c3 =>
          let hintsOpt : Option (Option Lean.ReducibilityHints) :=
            if hintVal == 0 then some none
            else if hintVal == 1 then some (some .opaque)
            else if hintVal == 2 then some (some .abbrev)
            else if hintVal - 3 ≤ (0xFFFFFFFF : UInt64) then some (some (.regular (hintVal - 3).toUInt32))
            else none
          match hintsOpt with
          | none => none
          | some hints =>
            readTag0U backing c3 szU hSz none fun metaLen64 metaOffU =>
              let metaLen := metaLen64.toNat
              if (szU - metaOffU).toNat < metaLen then none
              else
                let metaOff := metaOffU.toNat
                let eEnd := metaOff + metaLen
                let name := nameArr[ni]!
                let nameHash := nameRev[ni]!
                if hasPrev && !Ixon.addrLt prevHash nameHash then none
                else
                  let sp : NamedEntrySpan := { eStart, nameIdx, constRank, hints, metaOff, metaLen, eEnd }
                  let rw : NamedRow := { name, nameIdx, constRank, addr := constOrder[cr]!, hints, metaOff, metaLen }
                  scanS5Loop backing szU hSz constOrder nameArr nameRev nNames nNamed (i + 1)
                    (metaOffU + metaLen.toUSize) true nameHash (namedRows.push rw) (namedSpans.push sp)
  else some (namedRows, namedSpans, cur.toNat)
termination_by nNamed - i

/-- Fast parallel §4 + §5 parser & verifier:
1. Tail-recursive `USize` §4 framing scan (with parallel `Address` extraction when `workers > 1`),
2. 256-bucket parallel 56-bit key radix sort + duplicate check + L2-resident per-bucket open-addressed hash table,
3. Parallel O(1) parent lookup + zero-alloc `rootSliceFast` 8×`UInt64` hash verification + UTF-8/Nat decode,
4. Tail-recursive `nameArr` assembly + dense `visited` DFS verification of `Env.topologicalSortNames`,
5. Tail-recursive `USize` §5 scan indexing `nameArr[nameIdx]` directly (zero HashMap lookups),
6. Parallel zero-alloc tail-recursive `USize` streaming §5 validation (+ optional HashMap construction).
Falls back cleanly to `parseNamesAndNamedPre` on any anomaly so exact error messages stay intact. -/
private def parseAndVerifyNamesCore (backing : ByteArray) (constOrder : Array Address)
    (s4Start : Nat) (workers : Nat) (persistTables : Bool) (buildMaps : Bool)
    (phaseLog : Bool := false) : IO (Except String (FastMeta × Nat)) := do
  let t0 ← IO.monoMsNow
  let maxTasks := Nat.max 1 workers
  let fallback (why : String) : IO (Except String (FastMeta × Nat)) := do
    if phaseLog then
      IO.eprintln s!"[fast-load]   names detail: FALLBACK ({why})"
    match (parseNamesAndNamedPre constOrder).run { idx := s4Start, bytes := backing } with
    | .error e _ => return .error e
    | .ok (fm, namedSpans, fileNameIdx) st =>
      let (nameRev, fileNameIdx) ←
        if persistTables && maxTasks > 1 && namedSpans.size > 256 then do
          let nr ← unsafe Runtime.markPersistent fm.nameRev
          let fni ← unsafe Runtime.markPersistent fileNameIdx
          pure (nr, fni)
        else pure (fm.nameRev, fileNameIdx)
      match verifyAllNamedSpans backing namedSpans nameRev (some fileNameIdx) maxTasks with
      | .error e => return .error e
      | .ok () => return .ok ({ fm with nameRev }, st.idx)
  let sz := backing.size
  let szU := sz.toUSize
  let s4StartU := s4Start.toUSize
  if hBounds : szU.toNat = sz ∧ s4StartU.toNat = s4Start then
    let hSz : szU.toNat ≤ backing.size := Nat.le_of_eq hBounds.1
    let anonAddr := Ix.Name.mkAnon.getHash
    let extractInScan := maxTasks == 1
    -- Step 1: §4 framing scan + 256-bucket scatter by byte 0 of `addr`.
    let scanRes : Option ScanNamesRes :=
      readTag0U backing s4StartU szU hSz none fun numNames64 cur0 =>
        let nNames := numNames64.toNat
        if nNames == 0 then none
        else
          let buckets := Array.replicate 256 (Array.emptyWithCapacity (nNames / 256 + 16))
          scanNamesLoop backing szU hSz anonAddr extractInScan nNames 0 cur0
            (if extractInScan then Array.emptyWithCapacity nNames else #[])
            (if extractInScan then #[] else Array.emptyWithCapacity nNames)
            (ByteArray.emptyWithCapacity nNames)
            (Array.emptyWithCapacity nNames)
            (Array.emptyWithCapacity nNames)
            (Array.emptyWithCapacity nNames)
            buckets
    let some sr := scanRes | return ← fallback "step1-scan"
    let nNames := sr.tags.size
    let nameRev0 : Array Address :=
      if extractInScan then sr.nameRev
      else if nNames ≤ 1024 then
        extractAddrRangeLoop backing sr.addrOffs 0 nNames (Array.emptyWithCapacity nNames)
      else Id.run do
        let nW := Nat.min maxTasks 16
        let cs := (nNames + nW - 1) / nW
        let tasks := (Array.range nW).map fun w =>
          let lo := w * cs
          let hi := Nat.min nNames (lo + cs)
          Task.spawn fun _ =>
            extractAddrRangeLoop backing sr.addrOffs lo hi (Array.emptyWithCapacity (hi - lo))
        let mut out := Array.emptyWithCapacity nNames
        for t in tasks do
          out := out ++ t.get
        return out
    let nameRev ← if persistTables && maxTasks > 1 then
        unsafe Runtime.markPersistent nameRev0
      else pure nameRev0
    let tScan ← IO.monoMsNow
    -- Step 2: 256-bucket parallel 56-bit key radix sort + duplicate check + L2-resident hash table.
    let useFastTab := nNames < 16777216
    let sortBucketFallback (bkt : Array Nat) : Option (Array Nat) := Id.run do
      if bkt.size ≤ 1 then return some bkt
      let s := bkt.qsort fun i j => Ixon.addrLt nameRev[i]! nameRev[j]!
      for k in [1:s.size] do
        if nameRev[s[k - 1]!]! == nameRev[s[k]!]! then return none
      return some s
    let step2Opt : Option (Array (Array Nat) × Option (Array (Array Nat))) :=
      if useFastTab then
        if maxTasks == 1 || nNames ≤ 512 then Id.run do
          let mut sbs : Array (Array Nat) := Array.emptyWithCapacity 256
          let mut tabs : Array (Array Nat) := Array.emptyWithCapacity 256
          for b in [0:256] do
            match sortAndIndexBucket nameRev sr.buckets[b]! with
            | some (sb, tb) => sbs := sbs.push sb; tabs := tabs.push tb
            | none => return none
          return some (sbs, some tabs)
        else Id.run do
          let nW := Nat.min maxTasks 16
          let step := (256 + nW - 1) / nW
          let tasks := (Array.range nW).map fun w =>
            let bLo := w * step
            let bHi := Nat.min 256 (bLo + step)
            Task.spawn fun _ => Id.run do
              let mut sbs : Array (Array Nat) := Array.emptyWithCapacity (bHi - bLo)
              let mut tabs : Array (Array Nat) := Array.emptyWithCapacity (bHi - bLo)
              for b in [bLo:bHi] do
                match sortAndIndexBucket nameRev sr.buckets[b]! with
                | some (sb, tb) => sbs := sbs.push sb; tabs := tabs.push tb
                | none => return none
              return some (sbs, tabs)
          let mut allSbs : Array (Array Nat) := Array.emptyWithCapacity 256
          let mut allTabs : Array (Array Nat) := Array.emptyWithCapacity 256
          for t in tasks do
            match t.get with
            | some (cs, ct) => allSbs := allSbs ++ cs; allTabs := allTabs ++ ct
            | none => return none
          return some (allSbs, some allTabs)
      else Id.run do
        let mut sbs : Array (Array Nat) := Array.emptyWithCapacity 256
        for b in [0:256] do
          match sortBucketFallback sr.buckets[b]! with
          | some sb => sbs := sbs.push sb
          | none => return none
        return some (sbs, none)
    let some (sortedBuckets, bucketTabs?) := step2Opt | return ← fallback "step2-radix"
    let tRadix ← IO.monoMsNow
    -- Step 3: Parallel O(1) parent lookup + zero-alloc `rootSliceFast` hash verify + UTF-8/Nat decode.
    let compChunksOpt : Option (Array (Array (Nat × ParsedNameComp))) :=
      if maxTasks == 1 || nNames ≤ 512 then
        match verifyNameChunkLoop backing nameRev sr.tags sr.parentOffs sr.payOffs sr.payLens
            sortedBuckets bucketTabs? nNames 0 (mkZeroBytes 256) (Array.emptyWithCapacity nNames) with
        | some c => some #[c]
        | none => none
      else Id.run do
        let cs := Nat.max 512 ((nNames + maxTasks - 1) / maxTasks)
        let nc := (nNames + cs - 1) / cs
        let tasks := (Array.range nc).map fun c =>
          let lo := c * cs
          let hi := Nat.min nNames (lo + cs)
          Task.spawn fun _ =>
            verifyNameChunkLoop backing nameRev sr.tags sr.parentOffs sr.payOffs sr.payLens
              sortedBuckets bucketTabs? hi lo (mkZeroBytes 256) (Array.emptyWithCapacity (hi - lo))
        let mut all : Array (Array (Nat × ParsedNameComp)) := Array.emptyWithCapacity nc
        for t in tasks do
          match t.get with
          | some ch => all := all.push ch
          | none => return none
        return some all
    let some compChunks := compChunksOpt | return ← fallback "step3-hash"
    let tHash ← IO.monoMsNow
    -- Step 4: Tail-recursive `nameArr` assembly + dense `visited` DFS verification of `topologicalSortNames`.
    let mut nameArr : Array Ix.Name := Array.emptyWithCapacity nNames
    let mut parentIdxs : Array Nat := Array.emptyWithCapacity nNames
    for ch in compChunks do
      let (na, pi) := assembleChunkLoop nameRev ch 0 nameArr parentIdxs
      nameArr := na
      parentIdxs := pi
    let visited0 := (mkZeroBytes nNames).set! 0 1
    let topoOk := topoBucketsLoop parentIdxs sortedBuckets nNames 0 1 visited0 (Array.emptyWithCapacity 32)
    if !topoOk then return ← fallback "step4-topo"
    let tTopo ← IO.monoMsNow
    -- Step 5: Direct `USize` §5 framing scan indexing `nameArr[nameIdx]` directly (zero HashMap lookups!).
    let s5StartU := sr.s5Start.toUSize
    let s5Res : Option (Array NamedRow × Array NamedEntrySpan × Nat) :=
      if s5StartU.toNat == sr.s5Start then
        readTag0U backing s5StartU szU hSz none fun numNamed64 cur0 =>
          let nNamed := numNamed64.toNat
          scanS5Loop backing szU hSz constOrder nameArr nameRev nNames nNamed 0 cur0 false anonAddr
            (Array.emptyWithCapacity nNamed) (Array.emptyWithCapacity nNamed)
      else none
    let some (namedRows, namedSpans, s6Start) := s5Res | return ← fallback "step5-s5"
    let tS5 ← IO.monoMsNow
    -- Step 6: Streaming §5 byte verification (+ optional concurrent HashMap construction).
    if !buildMaps then
      match verifyAllNamedSpans backing namedSpans nameRev none maxTasks with
      | .error e => return .error e
      | .ok () =>
        if phaseLog then
          let tEnd ← IO.monoMsNow
          IO.eprintln s!"[fast-load]   names detail: scan={tScan - t0}ms radix={tRadix - tScan}ms hash={tHash - tRadix}ms topo={tTopo - tHash}ms s5={tS5 - tTopo}ms verifyNamed={tEnd - tS5}ms (w={maxTasks}, maps=false)"
        return .ok ({ names := {}, addrToName := {}, namedRows, rowIdx := {}, nameRev }, s6Start)
    else
      let tVerify ← IO.asTask (prio := .default) do
        return verifyAllNamedSpans backing namedSpans nameRev none maxTasks
      let tNames ← IO.asTask (prio := .default) do
        let mut m : Std.HashMap Address Ix.Name := Std.HashMap.emptyWithCapacity nNames
        for i in [0:nNames] do
          m := m.insert nameRev[i]! nameArr[i]!
        return m
      let tRowIdx ← IO.asTask (prio := .default) do
        let mut m : Std.HashMap Ix.Name Nat := Std.HashMap.emptyWithCapacity namedRows.size
        for i in [0:namedRows.size] do
          m := m.insert namedRows[i]!.name i
        return m
      let mut addrToName : Std.HashMap Address Ix.Name := Std.HashMap.emptyWithCapacity namedRows.size
      for r in namedRows do
        addrToName := addrToName.insert r.addr r.name
      match ← IO.ofExcept (← IO.wait tVerify) with
      | .error e =>
        let _ ← IO.wait tNames
        let _ ← IO.wait tRowIdx
        return .error e
      | .ok () =>
        let names ← IO.ofExcept (← IO.wait tNames)
        let rowIdx ← IO.ofExcept (← IO.wait tRowIdx)
        if phaseLog then
          let tEnd ← IO.monoMsNow
          IO.eprintln s!"[fast-load]   names detail: scan={tScan - t0}ms radix={tRadix - tScan}ms hash={tHash - tRadix}ms topo={tTopo - tHash}ms s5={tS5 - tTopo}ms verifyNamed+maps={tEnd - tS5}ms (w={maxTasks}, maps=true)"
        return .ok ({ names, addrToName, namedRows, rowIdx, nameRev }, s6Start)
  else
    return ← fallback "step0-usize"

/-- Parse and verify §4 + §5 starting from `s4Start`, returning `(meta, s6Start)`. -/
def parseAndVerifyNamesIO (backing : ByteArray) (constOrder : Array Address)
    (s4Start : Nat) (workers : Nat) (persistTables : Bool) (phaseLog : Bool := false) :
    IO (Except String (FastMeta × Nat)) :=
  parseAndVerifyNamesCore backing constOrder s4Start workers persistTables (buildMaps := true) phaseLog

private def verifyTailCommsGetM (initComms : Std.HashMap Address Comm) (storedRoot : Address)
    (merkleTask : Task Address) : GetM (Std.HashMap Address Comm × Option CircuitMeta) := do
  let mut comms := initComms
  -- Section 6: Comms
  let s6Start := (← get).idx
  let numComms := (← getTagN 0).value
  reserCheck "§6 count" s6Start <| runPut (putTagN 0 0 numComms)
  let mut prevCommAddr : Option Address := none
  for _ in [:numComms.toNat] do
    let eStart := (← get).idx
    let addr : Address ← Serialize.get
    let comm ← getComm
    if let some prev := prevCommAddr then
      if !Ixon.addrLt prev addr then
        throw "Env.get: §6 comms not in strictly ascending address order"
    prevCommAddr := some addr
    comms := comms.insert addr comm
    reserCheck "§6 comm" eStart <| runPut do
      Serialize.put addr
      putComm comm

  -- Optional Section 7: circuit_meta
  let circuitMeta ← if ← CircuitMeta.peekHasSection then
    let s7Start := (← get).idx
    let cm ← CircuitMeta.getSection
    match CircuitMeta.serSection cm with
    | .ok frag => reserCheck "§7 circuit_meta" s7Start frag
    | .error e => throw s!"serde gate (§7 circuit_meta): {e}"
    pure (some cm)
  else
    pure none

  let computedRoot := merkleTask.get
  if computedRoot != storedRoot then
    throw "Env.get: merkle root mismatch"

  let st ← get
  if st.idx != st.bytes.size then
    throw s!"Env.get: {st.bytes.size - st.idx} trailing bytes after final section"

  pure (comms, circuitMeta)

private def verifyTailGetM (env : Ixon.Env) (storedRoot : Address)
    (merkleTask : Task Address) : GetM (Ixon.Env × Option CircuitMeta) := do
  let (comms, cm) ← verifyTailCommsGetM env.comms storedRoot merkleTask
  pure ({ env with comms }, cm)

/-- Load and verify an `.ixe` in a single fused pass (synchronous). -/
def loadVerifiedSync (bytes : ByteArray) (limits : Limits)
    (needNames : Bool) (workers : Nat) (persistTables : Bool)
    (phaseLog : Bool := false) : IO (Except String (FastLoaded limits)) := do
  let t0 ← IO.monoMsNow
  match ← parseHeaderAndPrefixIO bytes limits workers persistTables phaseLog with
  | .error e => return .error e
  | .ok pre =>
    let t1 ← IO.monoMsNow
    if !needNames then
      match skipNamesAndNamedFast pre.backing pre.s4Start pre.constOrder.size with
      | .error e => return .error e
      | .ok s6Idx =>
        match (verifyTailGetM pre.env pre.storedRoot pre.merkleTask).run { idx := s6Idx, bytes := pre.backing } with
        | .error e _ => return .error e
        | .ok (env', circuitMeta) _ =>
          if phaseLog then
            IO.eprintln s!"[fast-load] prefix={t1 - t0}ms skip+tail={(← IO.monoMsNow) - t1}ms"
          return .ok {
            parts := { env := env', namedRows := #[], rowIdx := {}, nameRev := #[],
                       backing := .empty, circuitMeta }
            store := pre.store, litFlags := pre.litFlags, hasTier := pre.hasTier
            vcMap := pre.vcMap, vbMap := pre.vbMap, constIssue := pre.constIssue
          }
    else
      match ← parseAndVerifyNamesIO pre.backing pre.constOrder pre.s4Start workers persistTables phaseLog with
      | .error e => return .error e
      | .ok (fm, s6Start) =>
        let t2 ← IO.monoMsNow
        let envWithNames := { pre.env with names := fm.names, addrToName := fm.addrToName }
        match (verifyTailGetM envWithNames pre.storedRoot pre.merkleTask).run
            { idx := s6Start, bytes := pre.backing } with
        | .error e _ => return .error e
        | .ok (env', circuitMeta) _ =>
          if phaseLog then
            IO.eprintln s!"[fast-load] prefix={t1 - t0}ms names+named={t2 - t1}ms tail={(← IO.monoMsNow) - t2}ms"
          return .ok {
            parts := { env := env', namedRows := fm.namedRows, rowIdx := fm.rowIdx,
                       nameRev := fm.nameRev, backing := pre.backing, circuitMeta }
            store := pre.store, litFlags := pre.litFlags, hasTier := pre.hasTier
            vcMap := pre.vcMap, vbMap := pre.vbMap, constIssue := pre.constIssue
          }

/-- Split-mode load: verifies Header + §1 + §2 + §3 + §4/§5 framing + §6 + §7 +
Merkle + EOF immediately (~300ms @ 32T), skipping `store`/`skeleton`/`literalKinds`
on the critical path and pre-spawning `preSorted` (`rawRecords`/`blobs` qsort)
to overlap with §4/§5 skip + prefix check, while running full §4/§5 parsing &
serde verification (`parseAndVerifyNamesIO`) concurrently in `metaTask`. -/
structure FastLoadedSplit (limits : Limits) where
  env : Ixon.Env
  circuitMeta : Option CircuitMeta
  hasTier : Bool
  vcMap : Std.HashMap Address (VerifiedConst limits)
  vbMap : Std.HashMap Address VerifiedBlob
  constIssue : Option ConstIssue
  backing : ByteArray
  preSorted : PreSortedEnv env
  metaTask : Task (Except IO.Error (Except String (FastMeta × Nat)))
  litMasks : VerifiedLitMasks limits vcMap := VerifiedLitMasks.empty limits vcMap

def loadVerifiedSplit (bytes : ByteArray) (limits : Limits)
    (workers : Nat) (persistTables : Bool) (phaseLog : Bool := false) :
    IO (Except String (FastLoadedSplit limits)) := do
  let t0 ← IO.monoMsNow
  match ← parseHeaderAndPrefixIO bytes limits workers persistTables phaseLog (buildStore := false) (skipTail := true) with
  | .error e => return .error e
  | .ok pre =>
    let t1 ← IO.monoMsNow
    -- `pre.env.consts` and `pre.env.blobs` are already persistent and unmodified
    -- by §6/§7 tail verification, so spawn `rawRecords`/`blobs` sorting right now
    -- to overlap with §6/§7 tail + prefixCheck (~60ms saved!).
    let preSorted0 := spawnPreSortedEnv pre.env workers
    -- Reuse §4/§5 framing result precomputed during `parTasks` wait (`skip = 24ms → 0ms`)
    -- and verify §6/§7/Merkle/EOF right now so any structural tail error surfaces immediately,
    -- while full §4/§5 verification runs in parallel in `metaTask`.
    let skipRes := match pre.s6Start? with
      | some r => r
      | none => skipNamesAndNamedFast pre.backing pre.s4Start pre.constOrder.size
    match skipRes with
    | .error e =>
      let _ := preSorted0.rawTask.get
      let _ := preSorted0.blobsTask.get
      return .error e
    | .ok s6Idx =>
      let tSkip ← IO.monoMsNow
      match (verifyTailCommsGetM pre.env.comms pre.storedRoot pre.merkleTask).run
          { idx := s6Idx, bytes := pre.backing } with
      | .error e _ =>
        let _ := preSorted0.rawTask.get
        let _ := preSorted0.blobsTask.get
        return .error e
      | .ok (comms, circuitMeta) _ =>
        let tP0 ← IO.monoMsNow
        let comms ← if persistTables && workers > 1 then
            unsafe Runtime.markPersistent comms
          else pure comms
        let env' : Ixon.Env := { pre.env with comms }
        let bytes := pre.backing
        let tP1 ← IO.monoMsNow
        -- `env' = { pre.env with comms }`, so `env'.consts = pre.env.consts` and
        -- `env'.blobs = pre.env.blobs` definitionally!
        let preSorted : PreSortedEnv env' :=
          { rawTask := preSorted0.rawTask
            hRaw := preSorted0.hRaw
            blobsTask := preSorted0.blobsTask
            hBlobs := preSorted0.hBlobs }
        let metaWorkers := Nat.min workers (Nat.min 3 (Nat.max 2 (workers / 8)))
        let metaTask ←
          if workers ≤ 1 then do
            let res ← parseAndVerifyNamesCore bytes pre.constOrder pre.s4Start 1 false (buildMaps := false) phaseLog
            pure (Task.pure (.ok res))
          else
            IO.asTask (prio := .dedicated)
              (parseAndVerifyNamesCore bytes pre.constOrder pre.s4Start metaWorkers persistTables (buildMaps := false) phaseLog)
        if phaseLog then
          IO.eprintln s!"[fast-load-split] prefix={t1 - t0}ms skip={tSkip - t1}ms tail={tP0 - tSkip}ms markP={tP1 - tP0}ms (metaTask spawned w={metaWorkers})"
        return .ok {
          env := env', circuitMeta, hasTier := pre.hasTier
          vcMap := pre.vcMap, vbMap := pre.vbMap
          constIssue := pre.constIssue, backing := bytes, preSorted, metaTask
          litMasks := pre.litMasks
        }

end Ix.KernelCheck.FastLoad
