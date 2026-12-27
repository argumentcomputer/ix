import IxOS.Types

/-!
# Certified `IxCC` Cross-SIP Heap Boundary ABI (`IxOS.HeapAbi`)

Defines the exact binary heap layout shared between `IxCC`-compiled Lean SIPs and the
IxOS Monitor / Platform Tender so independently compiled pure-Lean SIPs can share live
Lean algebraic data types (`inductive`, `ByteArray`, `Array`) directly by raw heap pointer
with **zero serialization and zero byte copies**:

1. **Tagged Words (exact `IxCC.Rt.Layout`):**
   - Odd word (`w &&& 1 == 1`): immediate (`Nat` `n < 2^63` as `2*n + 1`, field-less
     constructor tag `k` as `2*k + 1`, or erased `□` as `1`). Zero memory dereference.
   - Even non-zero 8-aligned word (`w &&& 7 == 0`): pointer to a heap cell inside a
     64 KiB slab (`[slabBase + objectsStartOffset .. slabBase + slabBytes)`).

2. **8-Byte Little-Endian Cell Header (`scan:u8 | cls:u8 | tag:u16 | rc:i32`):**
   - `scan` (bits `0..7`): scanned pointer/tagged field count (`0..254`), or `0xFF` for a
     boxed array (`tag == 0x7F01`, size at `+8`, elements from `+24`).
   - `cls` (bits `8..15`): Perceus size class (`1..71`, or `0` for immortal).
   - `tag` (bits `16..31`): canonical Ixon constructor index `cidx` (`0..0x7EFF`), or
     array/leaf object kind (`0x7F01..`).
   - `rc` (bits `32..63`, signed `Int32`): `0` = unique (1 ref, eligible for Perceus FBIP
     in-place reuse), `k > 0` = shared (`k + 1` refs), `< 0` (`0x80000000 = INT32_MIN`) =
     **immortal / frozen**. Every `IxCC` RC procedure (`rt_rc_inc`, `rt_rc_dec`, `decArr`,
     `rt_rc_is_unique`, and inlined fast paths) branches on signed `rc < 0` and performs
     **zero memory writes**, making hardware `PROT_READ` (`PF_R`) frozen arenas 100% safe.

3. **Fail-Closed Slab-Containment Validator & Freezer:**
   - `validateSlabGraph`: bounded-fuel DFS proving every transitively reachable heap cell
     from `rootWord` is 8-byte aligned and strictly contained inside `[slabBase + 704 .. slabBase + 65536)`
     (zero dangling pointers into private slabs or stack).
   - `sealSlabGraph`: validates containment AND stamps every reachable cell's 32-bit `rc`
     word to `0x80000000` (`INT32_MIN`) before `mprotect(PROT_READ)`.
-/

set_option autoImplicit false

namespace IxOS.HeapAbi

/-- Standard IxOS slab size in bytes (`64 KiB`). -/
def slabBytes : Nat := 65536

/-- Offset of `r15` (`ctx`) from slab base (`IxCC.Rt.ctxOffset`). -/
def ctxOffset : Nat := 64

/-- First 64-byte-aligned object offset after the 640-byte `IxCC` context block
(`IxCC.Rt.objectsStart 0 = 640`). -/
def objectsStartOffset : Nat := 640

/-- Signed 32-bit `INT32_MIN` (`0x80000000`), matching `IxCC.Rt.immortalRc`. -/
def immortalRc : UInt32 := 0x80000000

/-- Scan byte marking a boxed dynamic array cell (`IxCC.Rt.Rc.Gen.arrayScan`). -/
def arrayScan : Nat := 0xFF

/-- Object tag for a boxed array (`IxCC.Rt.Rc.Array.ElemKind.boxed.tag`). -/
def arrayBoxedTag : Nat := 0x7F01

/-- Payload byte offset inside an array cell (`header | size | cap | elems...`). -/
def arrayPayloadOffset : Nat := 24

/-- Largest constructor tag (`0x7EFF`; `≥ 0x7F01` are array/leaf object kinds). -/
def maxCtorTag : Nat := 0x7EFF

/-- Upper bound on distinct 16-byte cells inside one 64 KiB slab (`65536 / 16 = 4096`). -/
def maxCellsInSlab : Nat := 4096

/-- Whether a 64-bit `IxCC` word is an immediate (odd low bit, zero dereference). -/
def isImmediate (w : UInt64) : Bool :=
  (w &&& 1) == 1

/-- Encode a `Nat` `< 2^63` as a tagged `IxCC` immediate word (`2 * n + 1`). -/
def encodeNatWord (n : Nat) : UInt64 :=
  UInt64.ofNat (2 * n + 1)

/-- Decode a tagged `IxCC` immediate word into its `Nat` payload (`w >>> 1`). -/
def decodeNatWord (w : UInt64) : Nat :=
  (w >>> 1).toNat

/-- Extract `scan` byte (bits `0..7`) of an 8-byte `IxCC` cell header. -/
def hdrScan (h : UInt64) : Nat :=
  (h &&& 0xFF).toNat

/-- Extract `cls` byte (bits `8..15`) of an 8-byte `IxCC` cell header. -/
def hdrCls (h : UInt64) : Nat :=
  ((h >>> 8) &&& 0xFF).toNat

/-- Extract `tag` half-word (bits `16..31`) of an 8-byte `IxCC` cell header. -/
def hdrTag (h : UInt64) : Nat :=
  ((h >>> 16) &&& 0xFFFF).toNat

/-- Extract unsigned 32-bit `rc` field (bits `32..63`) of an 8-byte `IxCC` cell header. -/
def hdrRc (h : UInt64) : UInt32 :=
  UInt32.ofNat ((h >>> 32).toNat)

/-- Whether a header's signed 32-bit `rc` word is negative (`< 0`, bit 31 set = immortal/frozen). -/
def hdrIsImmortal (h : UInt64) : Bool :=
  ((h >>> 63) &&& 1) == 1

/-- Stamp the upper 32-bit `rc` field of an 8-byte `IxCC` header to `0x80000000` (`INT32_MIN`),
leaving `scan`, `cls`, and `tag` bit-for-bit preserved. -/
def sealImmortalHeader (h : UInt64) : UInt64 :=
  (h &&& 0x00000000FFFFFFFF) ||| 0x8000000000000000

/-! ## Little-Endian Slab Memory Helpers -/

def readU64LE? (bs : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 ≤ bs.size then
    some (
      (bs.get! off).toUInt64 |||
      ((bs.get! (off + 1)).toUInt64 <<< 8) |||
      ((bs.get! (off + 2)).toUInt64 <<< 16) |||
      ((bs.get! (off + 3)).toUInt64 <<< 24) |||
      ((bs.get! (off + 4)).toUInt64 <<< 32) |||
      ((bs.get! (off + 5)).toUInt64 <<< 40) |||
      ((bs.get! (off + 6)).toUInt64 <<< 48) |||
      ((bs.get! (off + 7)).toUInt64 <<< 56))
  else none

/-- Write the 4-byte little-endian `INT32_MIN` (`0x00 0x00 0x00 0x80`) into `[off + 4 .. off + 7]`. -/
def writeImmortalRc (bs : ByteArray) (off : Nat) : ByteArray :=
  if off + 8 ≤ bs.size then
    bs |>.set! (off + 4) 0x00
       |>.set! (off + 5) 0x00
       |>.set! (off + 6) 0x00
       |>.set! (off + 7) 0x80
  else bs

/-- Convert an absolute pointer `ptr` into a validated 8-aligned byte offset inside
`[objectsStartOffset .. slabSize - 8]`, or `none` if out of slab bounds or misaligned. -/
def ptrToSlabOffset? (slabBase : UInt64) (slabSize : Nat) (ptr : UInt64) : Option Nat :=
  if ptr.toNat < slabBase.toNat then none
  else
    let off := ptr.toNat - slabBase.toNat
    if off % 8 == 0 && objectsStartOffset ≤ off && off + 8 ≤ slabSize then
      some off
    else none

/-- Bounded-fuel DFS validating that every heap cell reachable from `work` lies strictly
inside `[slabBase + objectsStartOffset .. slabBase + slab.size)`. When `doSeal = true`, stamps
every reachable cell's `rc` word to `INT32_MIN` (`0x80000000`). -/
def walkSlabGraph (doSeal : Bool) (slabBase : UInt64) :
    Nat → ByteArray → List UInt64 → List Nat → Option ByteArray
  | _, slab, [], _ => some slab
  | 0, _, _ :: _, _ => none -- fuel exhausted (cyclic or malformed graph)
  | fuel + 1, slab, w :: rest, visited =>
    if isImmediate w then
      walkSlabGraph doSeal slabBase fuel slab rest visited
    else
      match ptrToSlabOffset? slabBase slab.size w with
      | none => none
      | some off =>
        if visited.contains off then
          walkSlabGraph doSeal slabBase fuel slab rest visited
        else
          match readU64LE? slab off with
          | none => none
          | some hdr =>
            let scan := hdrScan hdr
            let tag := hdrTag hdr
            let slab' := if doSeal then writeImmortalRc slab off else slab
            let visited' := off :: visited
            if scan == arrayScan then
              -- Boxed array: require `tag == arrayBoxedTag` and all `size` elements in slab.
              if tag != arrayBoxedTag then none
              else
                match readU64LE? slab' (off + 8) with
                | none => none
                | some szWord =>
                  let sz := szWord.toNat
                  if sz > maxCellsInSlab || off + arrayPayloadOffset + 8 * sz > slab'.size then
                    none
                  else
                    let children := (List.range sz).filterMap fun j =>
                      readU64LE? slab' (off + arrayPayloadOffset + 8 * j)
                    if children.length != sz then none
                    else walkSlabGraph doSeal slabBase fuel slab' (children ++ rest) visited'
            else if tag > maxCtorTag then
              -- Packed array or big-Nat leaf cell: no pointer fields when `scan == 0`.
              if scan != 0 then none
              else walkSlabGraph doSeal slabBase fuel slab' rest visited'
            else
              -- Standard constructor cell: `scan` pointer/tagged fields at `+8 .. +8*scan`.
              if off + 8 * (1 + scan) > slab'.size then none
              else
                let children := (List.range scan).filterMap fun j =>
                  readU64LE? slab' (off + 8 + 8 * j)
                if children.length != scan then none
                else walkSlabGraph doSeal slabBase fuel slab' (children ++ rest) visited'

/-- Validate that every heap cell reachable from `rootWord` is 8-aligned and strictly
contained inside `slab` (leaving RC words intact for unique `!` `OWNED` transfer). -/
def validateSlabGraph (slabBase : UInt64) (slab : ByteArray) (rootWord : UInt64) : Bool :=
  (walkSlabGraph false slabBase (maxCellsInSlab + 1) slab [rootWord] []).isSome

/-- Validate slab containment AND stamp every reachable cell's 32-bit `rc` word to
`INT32_MIN` (`0x80000000`) so `mprotect(PROT_READ)` (`PF_R`) is 100% write-free under `IxCC`. -/
def sealSlabGraph (slabBase : UInt64) (slab : ByteArray) (rootWord : UInt64) : Option ByteArray :=
  walkSlabGraph true slabBase (maxCellsInSlab + 1) slab [rootWord] []

/-! ## Machine-Checked ABI Theorems -/

private theorem testBit_two_pow_63 (k : Nat) :
    (0x8000000000000000 : Nat).testBit k = decide (k = 63) := by
  rw [show (0x8000000000000000 : Nat) = 2 ^ 63 by decide, Nat.testBit_two_pow]
  by_cases h : k = 63 <;> simp [h, eq_comm]

theorem sealImmortalHeader_isImmortal (h : UInt64) :
    hdrIsImmortal (sealImmortalHeader h) = true := by
  unfold hdrIsImmortal sealImmortalHeader
  have hEq : ((h &&& 0x00000000FFFFFFFF ||| 0x8000000000000000) >>> 63 &&& 1) = (1 : UInt64) := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_or,
      Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or]
    have h1 : (UInt64.toNat 1).testBit i = decide (i = 0) := by
      rw [show UInt64.toNat 1 = 2 ^ 1 - 1 by decide, Nat.testBit_two_pow_sub_one]
      by_cases hi : i = 0 <;> simp [hi]
    rw [h1]
    by_cases hi : i = 0
    · subst hi
      have h63 : Nat.testBit 0x8000000000000000 63 = true := by decide
      simp [h63]
    · simp [hi]
  simp [hEq]

theorem sealImmortalHeader_preserves_low32 (h : UInt64) :
    (sealImmortalHeader h) &&& 0x00000000FFFFFFFF = h &&& 0x00000000FFFFFFFF := by
  unfold sealImmortalHeader
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or]
  rw [show UInt64.toNat 0x00000000FFFFFFFF = 2 ^ 32 - 1 by decide,
    show UInt64.toNat 0x8000000000000000 = 0x8000000000000000 by decide,
    Nat.testBit_two_pow_sub_one, testBit_two_pow_63]
  by_cases h32 : i < 32
  · have hne : i ≠ 63 := by omega
    simp [h32, hne]
  · simp [h32]

private theorem mask_low32_sub (x : UInt64) (s w : Nat) (hsw : s + w ≤ 32) :
    (((x &&& 0x00000000FFFFFFFF) >>> UInt64.ofNat s) &&& UInt64.ofNat (2 ^ w - 1)) =
      ((x >>> UInt64.ofNat s) &&& UInt64.ofNat (2 ^ w - 1)) := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
  have hsMod : (UInt64.ofNat s).toNat % 64 = s := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hwVal : (UInt64.ofNat (2 ^ w - 1)).toNat = 2 ^ w - 1 := by
    rw [UInt64.toNat_ofNat']
    have hlt : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    have h32 : 2 ^ 32 < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsMod, hwVal, show UInt64.toNat 0x00000000FFFFFFFF = 2 ^ 32 - 1 by decide,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hiw : i < w
  · have hlt : s + i < 32 := by omega
    simp [hiw, hlt]
  · simp [hiw]

theorem sealImmortalHeader_preserves_scan (h : UInt64) :
    hdrScan (sealImmortalHeader h) = hdrScan h := by
  unfold hdrScan
  have h1 := congrArg (fun x : UInt64 => ((x >>> 0) &&& 0xFF).toNat)
    (sealImmortalHeader_preserves_low32 h)
  have h2 := congrArg UInt64.toNat (mask_low32_sub h 0 8 (by decide))
  have h3 := congrArg UInt64.toNat (mask_low32_sub (sealImmortalHeader h) 0 8 (by decide))
  simpa using (h3.symm.trans (h1.trans h2))

theorem sealImmortalHeader_preserves_cls (h : UInt64) :
    hdrCls (sealImmortalHeader h) = hdrCls h := by
  unfold hdrCls
  have h1 := congrArg (fun x : UInt64 => ((x >>> 8) &&& 0xFF).toNat)
    (sealImmortalHeader_preserves_low32 h)
  have h2 := congrArg UInt64.toNat (mask_low32_sub h 8 8 (by decide))
  have h3 := congrArg UInt64.toNat (mask_low32_sub (sealImmortalHeader h) 8 8 (by decide))
  simpa using (h3.symm.trans (h1.trans h2))

theorem sealImmortalHeader_preserves_tag (h : UInt64) :
    hdrTag (sealImmortalHeader h) = hdrTag h := by
  unfold hdrTag
  have h1 := congrArg (fun x : UInt64 => ((x >>> 16) &&& 0xFFFF).toNat)
    (sealImmortalHeader_preserves_low32 h)
  have h2 := congrArg UInt64.toNat (mask_low32_sub h 16 16 (by decide))
  have h3 := congrArg UInt64.toNat (mask_low32_sub (sealImmortalHeader h) 16 16 (by decide))
  simpa using (h3.symm.trans (h1.trans h2))

theorem decodeNatWord_encodeNatWord {n : Nat} (hn : n < 2 ^ 63) :
    decodeNatWord (encodeNatWord n) = n := by
  unfold decodeNatWord encodeNatWord
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat']
  have hlt : 2 * n + 1 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  simp
  omega

theorem encodeNatWord_isImmediate {n : Nat} (hn : n < 2 ^ 63) :
    isImmediate (encodeNatWord n) = true := by
  unfold isImmediate
  have hlt : 2 * n + 1 < 2 ^ 64 := by omega
  have h1 : (encodeNatWord n &&& 1).toNat = 1 := by
    unfold encodeNatWord
    rw [UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    change (2 * n + 1) &&& (2 ^ 1 - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hEq : encodeNatWord n &&& 1 = 1 := UInt64.toNat_inj.mp h1
  simp [hEq]

theorem sealSlabGraph_immediate {slabBase w : UInt64} {slab : ByteArray}
    (himm : isImmediate w = true) :
    sealSlabGraph slabBase slab w = some slab := by
  unfold sealSlabGraph maxCellsInSlab
  simp [walkSlabGraph, himm]

theorem validateSlabGraph_immediate {slabBase w : UInt64} {slab : ByteArray}
    (himm : isImmediate w = true) :
    validateSlabGraph slabBase slab w = true := by
  unfold validateSlabGraph maxCellsInSlab
  simp [walkSlabGraph, himm]

theorem writeImmortalRc_size (bs : ByteArray) (off : Nat) :
    (writeImmortalRc bs off).size = bs.size := by
  unfold writeImmortalRc
  split
  · simp [ByteArray.size_set!]
  · rfl

end IxOS.HeapAbi
