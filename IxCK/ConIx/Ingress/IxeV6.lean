module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.Order
public import IxCK.Kernel.Checker.Native

@[expose] public section

/-!
# Pure Total `.ixe` v6 `soa_radix` Reader (`IxCK.ConIx.Ingress.IxeV6`)

Track 2 Ingress Path 1 of `ConIx-KHM` (`con-ix-06-design.md` §3.1):
* Reads footer-indexed 64B-aligned SoA `.ixe` v6 containers (`[0xE9, 0x00, 0x00, 0x06]`)
  directly from flat byte slices (`Array UInt8` / `ByteArray` / `Array UInt32` window)
  with zero `Std.HashMap`, zero `String`, zero `USize`, zero `unsafe`/`partial`.
* Parses and validates:
  - 16B prefix + 64B footer (`tag_mirror == [0xE9, 0x00, 0x00, 0x06]`, `flags_mirror`,
    `reserved == 0`) + `§D` `DirEntry64` table + 64B section alignment;
  - `§1i`/`§2i` strictly ascending 64B `Addr64` tables (`O(log N)` zero-copy binary search);
  - `§R` `RoleTableV6` (`0xE8 0x0C`, version `[0x00, 0x06]`, 112-slot union, Tier 0/1A/1B
    atomicity, address injectivity, mapping bound roles to pinned `ConstId` slots `0..49`);
  - `§1` `BigNatV6` blobs (`0x01` trimmed LE and `0x02` greedy-3-run `RLE64`, capped at `128 MiB`)
    and UTF-8 `STR` blobs;
  - `§2` header-first `ConstantV6` (`0xD0..0xD7` singleton / `0xC` mutual) + post-order
    `NodeV6` DAG (`0x0..0xE`, rejecting `0xF` reserved, non-minimal `NAT_IMM`, bad mask pad
    bits, `.thm` moded opcodes, and invalid backward deltas).
* **Sub-1 GiB Phase-A / Phase-B Split:**
  - In Phase A (`loadIxeV6Bytes`), installs ONLY `type` roots and `defn`/`recr` bodies into
    `EnvExprSoA`. For `.thm` (and `.opaq`) records, marks ONLY nodes reachable from `roots[0]`
    (the type) into `EnvExprSoA`, enforces `valOrOff = 0`, and records the record's exact
    `(proofByteOff, proofByteLen)` inside `TaskPermSoA` for lazy Phase-B decoding!
  - In Phase B (`decodeIxeV6TaskProofToScratch`), decodes a theorem's proof body lazily
    straight into per-worker `ScratchExprSoA` (`bit 29 = 1`) with zero `PhaseA` writes!
  - Computes `maxDepKey` directly from `ConstantV6.constRefs[]` + `§4 names` (`SEC_NAMES = 0x14`)
    and schedules Phase-B tasks via `Order.scheduleEnvTasks`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Key Role Level Expr HExpr PropWhen ConstantVal ConstantInfo HConstInfo
  Declaration QuotKind BasisKind ReducibilityHint FinalHEnv FinalTrie KeyTrie
  CheckCache LiftCache UnliftCache DualArena CachedCheckState Env
  checkConstantValCached hStdAxiomOk quotSoundAxiomCanonEqFO quotPinHitFO
  seqInstallBasis hOptIsEqA declAnchorOkFO keyListContainsFO reservedBasisNames
  keyIsProjFnShapeFO keyIsCompilerTrustFO keyEqArr natOpNames natDivModNames
  sorryAxName quotSoundName propextName choiceName eqName
  hConstsResolveAtC annotateCached hAllLevelParamsDefined hUnliftIfChanged)

local instance (priority := high) instBEqU8IxeV6 : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32IxeV6 : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64IxeV6 : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatIxeV6 : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolIxeV6 : BEq Bool := ⟨beqBool⟩

/-! ## Shared Flat Byte-Slice Primitives (`Array UInt32` ↔ `Array UInt8`) -/

/-- Convert a little-endian `Array UInt32` word window (`byteLen` valid bytes)
into a flat `Array UInt8` buffer (`O(byteLen)`, zero `USize`). -/
def wordsToBytesLoop (ws : Array UInt32) (byteLen : Nat) :
    Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble byteLen i then acc
    else
      let w := (ws.getD (i >>> 2) (0 : UInt32)) ||| (0 : UInt32)
      let shift := UInt32.ofNat ((i &&& 3) * 8)
      let b := ((w >>> shift) &&& (0xFF : UInt32)).toUInt8
      wordsToBytesLoop ws byteLen rem (i + 1) (acc.push b)

def wordsToBytes (ws : Array UInt32) (byteLen : Nat) : Array UInt8 :=
  let maxBytes := ws.size * 4
  let n := natMin byteLen maxBytes
  wordsToBytesLoop ws n n 0 (emptyU8 n)

/-- Pack a flat `Array UInt8` into little-endian `Array UInt32` words (zero-padded tail). -/
def bytesToWordsLoop (bs : Array UInt8) (nWords : Nat) :
    Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | rem + 1, wi, acc =>
    if Nat.ble nWords wi then acc
    else
      let base := wi * 4
      let b0 := (bs.getD base (0 : UInt8)).toUInt32
      let b1 := (bs.getD (base + 1) (0 : UInt8)).toUInt32
      let b2 := (bs.getD (base + 2) (0 : UInt8)).toUInt32
      let b3 := (bs.getD (base + 3) (0 : UInt8)).toUInt32
      let w := b0 ||| (b1 <<< (8 : UInt32)) ||| (b2 <<< (16 : UInt32)) ||| (b3 <<< (24 : UInt32))
      bytesToWordsLoop bs nWords rem (wi + 1) (acc.push w)

def bytesToWords (bs : Array UInt8) : Array UInt32 :=
  let nWords := (bs.size + 3) / 4
  bytesToWordsLoop bs nWords nWords 0 (emptyU32 nWords)

/-- Read `UInt8` at `off` in `bs[0 .. endPos)`. -/
@[inline] def bsReadU8 (bs : Array UInt8) (endPos off : Nat) : Bool × UInt8 :=
  if Nat.blt off endPos && Nat.blt off bs.size then
    (true, (bs.getD off (0 : UInt8)) ||| (0 : UInt8))
  else (false, (0 : UInt8))

/-- Read little-endian `UInt32` at `off` (out-of-line barrier avoids 100× ANF duplication). -/
def bsReadU32LEBody (bs : Array UInt8) (endPos off : Nat) : Bool × UInt32 :=
  if Nat.ble (off + 4) endPos && Nat.ble (off + 4) bs.size then
    let b0 := (bs.getD off (0 : UInt8)).toUInt32
    let b1 := (bs.getD (off + 1) (0 : UInt8)).toUInt32
    let b2 := (bs.getD (off + 2) (0 : UInt8)).toUInt32
    let b3 := (bs.getD (off + 3) (0 : UInt8)).toUInt32
    (true, b0 ||| (b1 <<< (8 : UInt32)) ||| (b2 <<< (16 : UInt32)) ||| (b3 <<< (24 : UInt32)))
  else (false, (0 : UInt32))

def bsReadU32LEGo (bs : Array UInt8) (endPos off : Nat) : Nat → Bool × UInt32
  | 0 => bsReadU32LEBody bs endPos off
  | n + 1 => bsReadU32LEGo bs endPos off n

@[inline] def bsReadU32LE (bs : Array UInt8) (endPos off : Nat) : Bool × UInt32 :=
  bsReadU32LEGo bs endPos off 0

/-- Read little-endian `UInt64` at `off` (out-of-line barrier avoids 100× ANF duplication). -/
def bsReadU64LEBody (bs : Array UInt8) (endPos off : Nat) : Bool × UInt64 :=
  if Nat.ble (off + 8) endPos && Nat.ble (off + 8) bs.size then
    let (okLo, lo) := bsReadU32LE bs endPos off
    let (okHi, hi) := bsReadU32LE bs endPos (off + 4)
    (okLo && okHi, lo.toUInt64 ||| (hi.toUInt64 <<< (32 : UInt64)))
  else (false, (0 : UInt64))

def bsReadU64LEGo (bs : Array UInt8) (endPos off : Nat) : Nat → Bool × UInt64
  | 0 => bsReadU64LEBody bs endPos off
  | n + 1 => bsReadU64LEGo bs endPos off n

@[inline] def bsReadU64LE (bs : Array UInt8) (endPos off : Nat) : Bool × UInt64 :=
  bsReadU64LEGo bs endPos off 0

/-- Read `len` (`≤ 8`) little-endian bytes into `Nat`. -/
def bsReadNatLELenLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Nat → Nat → Bool × Nat × Nat
  | 0, pos, _, acc => (true, acc, pos)
  | rem + 1, pos, shift, acc =>
    let (ok, b) := bsReadU8 bs endPos pos
    if !ok then (false, 0, pos)
    else bsReadNatLELenLoop bs endPos rem (pos + 1) (shift + 8) (acc + (b.toNat <<< shift))

/-- Extract `len` bytes from `bs[off .. off + len)` into a fresh `Array UInt8`. -/
def bsSliceU8Loop (bs : Array UInt8) (off len : Nat) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble len i then acc
    else bsSliceU8Loop bs off len rem (i + 1) (acc.push ((bs.getD (off + i) (0 : UInt8)) ||| (0 : UInt8)))

def bsSliceU8 (bs : Array UInt8) (off len : Nat) : Array UInt8 :=
  bsSliceU8Loop bs off len len 0 (emptyU8 len)

/-- Extract a 64-byte `Address` from `bs[off .. off + 64)`. -/
def bsReadAddr64 (bs : Array UInt8) (endPos off : Nat) : Bool × Address :=
  if Nat.ble (off + 64) endPos && Nat.ble (off + 64) bs.size then
    (true, ⟨ByteArray.mk (bsSliceU8 bs off 64)⟩)
  else (false, conIxZeroAddr)

/-- Compare two 64-byte addresses in-place inside `bs` (`0 = lt`, `1 = eq`, `2 = gt`). -/
def bsCmpAddr64Loop (bs1 bs2 : Array UInt8) (o1 o2 : Nat) : Nat → Nat → UInt32
  | 0, _ => (1 : UInt32)
  | rem + 1, i =>
    let a := (bs1.getD (o1 + i) (0 : UInt8)) ||| (0 : UInt8)
    let b := (bs2.getD (o2 + i) (0 : UInt8)) ||| (0 : UInt8)
    if Nat.blt a.toNat b.toNat then (0 : UInt32)
    else if Nat.blt b.toNat a.toNat then (2 : UInt32)
    else bsCmpAddr64Loop bs1 bs2 o1 o2 rem (i + 1)

@[inline] def bsCmpAddr64 (bs1 bs2 : Array UInt8) (o1 o2 : Nat) : UInt32 :=
  bsCmpAddr64Loop bs1 bs2 o1 o2 64 0

/-! ## `.ixe` v6 Constants (`[0xE9, 0x00, 0x00, 0x06]`, `§D`, `0xE8 0x0C`) -/

def ixeV6MagicWordLE : UInt32 := 0x060000E9
def ixeV6FooterSize  : Nat    := 64

def ixeFlagHasNames       : UInt32 := 1
def ixeFlagHasCircuitMeta : UInt32 := 2
def ixeFlagHasCostIndex   : UInt32 := 4
def ixeFlagRoleBound      : UInt32 := 8

def ixeSecBlobsData   : UInt32 := 0x01
def ixeSecConstsData  : UInt32 := 0x02
def ixeSecAnonHints   : UInt32 := 0x03
def ixeSecRoleBinding : UInt32 := 0x04
def ixeSecAssumptions : UInt32 := 0x05
def ixeSecComms       : UInt32 := 0x06
def ixeSecCircuitMeta : UInt32 := 0x07
def ixeSecBlobsIdx    : UInt32 := 0x11
def ixeSecConstsIdx   : UInt32 := 0x12
def ixeSecNames       : UInt32 := 0x14
def ixeSecCostIndex   : UInt32 := 0x20

def ixeMaxBigNatBits : Nat := 1073741824  -- 128 MiB cap (`hMaxNatBits`)

/-- Additional `TaskPermSoA.taskFlags` bits identifying ingress source for lazy Phase-B decoding. -/
def taskFlagSrcIxeV6  : UInt32 := 0x00000100
def taskFlagSrcExport : UInt32 := 0x00000200
def taskFlagSrcOlean  : UInt32 := 0x00000400
def taskFlagSrcCfk1   : UInt32 := 0x00000800

/-! ## Pure Total `TagN(0/2/4)` Decoder (`IxCK/Ixon/Codec.lean` exact grammar) -/

structure TagNRes where
  ok   : Bool
  flag : UInt8
  val  : Nat
  pos  : Nat
  deriving Inhabited

@[inline] def tagNEnd1Of (f : Nat) : Nat :=
  if Nat.beq f 0 then 128 else if Nat.beq f 2 then 32 else 8

@[inline] def tagNEnd2Of (f : Nat) : Nat :=
  if Nat.beq f 0 then 16512 else if Nat.beq f 2 then 4128 else 1032

@[inline] def tagNEnd3Of (f : Nat) : Nat := tagNEnd2Of f + 65536
@[inline] def tagNEnd4Of (f : Nat) : Nat := tagNEnd3Of f + 16777216
@[inline] def tagNEnd5Of (f : Nat) : Nat := tagNEnd4Of f + 4294967296
def twoPow64Nat : Nat := 18446744073709551616

def bsReadTagN (bs : Array UInt8) (endPos pos f : Nat) : TagNRes :=
  let (ok, b) := bsReadU8 bs endPos pos
  if !ok then ⟨false, 0, 0, pos⟩
  else
    let pos1 := pos + 1
    let shiftFlag := 8 - f
    let divFlag := if Nat.beq f 0 then 256 else if Nat.beq f 2 then 64 else 16
    let flag := UInt8.ofNat (b.toNat >>> shiftFlag)
    let p := b.toNat % divFlag
    let lead := tagNEnd1Of f
    let mbit := lead / 2
    if Nat.blt p lead then
      ⟨true, flag, p, pos1⟩
    else if Nat.blt (p - lead) mbit then
      let (ok2, lo) := bsReadU8 bs endPos pos1
      if !ok2 then ⟨false, 0, 0, pos1⟩
      else ⟨true, flag, lead + (p - lead) * 256 + lo.toNat, pos1 + 1⟩
    else
      let code := p - lead - mbit
      if Nat.beq code 0 then
        let (ok2, x, p2) := bsReadNatLELenLoop bs endPos 2 pos1 0 0
        ⟨ok2, flag, tagNEnd2Of f + x, p2⟩
      else if Nat.beq code 1 then
        let (ok2, x, p2) := bsReadNatLELenLoop bs endPos 3 pos1 0 0
        ⟨ok2, flag, tagNEnd3Of f + x, p2⟩
      else if Nat.beq code 2 then
        let (ok2, x, p2) := bsReadNatLELenLoop bs endPos 4 pos1 0 0
        ⟨ok2, flag, tagNEnd4Of f + x, p2⟩
      else if Nat.beq code 3 then
        let (ok2, x, p2) := bsReadNatLELenLoop bs endPos 8 pos1 0 0
        let v := tagNEnd5Of f + x
        if ok2 && Nat.blt v twoPow64Nat then ⟨true, flag, v, p2⟩
        else ⟨false, 0, 0, p2⟩
      else
        ⟨false, 0, 0, pos1⟩

@[inline] def bsReadTagN0 (bs : Array UInt8) (endPos pos : Nat) : TagNRes :=
  bsReadTagN bs endPos pos 0
@[inline] def bsReadTagN2 (bs : Array UInt8) (endPos pos : Nat) : TagNRes :=
  bsReadTagN bs endPos pos 2
@[inline] def bsReadTagN4 (bs : Array UInt8) (endPos pos : Nat) : TagNRes :=
  bsReadTagN bs endPos pos 4

/-! ## `BigNatV6` Blob Decoder (`0x01` Trimmed LE & `0x02` `RLE64`) -/

def decodeTrimmedLELoop (bs : Array UInt8) (base : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let b := (bs.getD (base + i) (0 : UInt8)).toNat
    decodeTrimmedLELoop bs base i (acc * 256 + b)

def repeatLimbsLoop (w : UInt64) : Nat → Array UInt64 → Array UInt64
  | 0, acc => acc
  | rem + 1, acc => repeatLimbsLoop w rem (acc.push w)

def readRawLimbsLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Array UInt64 → Bool × Nat × Array UInt64
  | 0, pos, acc => (true, pos, acc)
  | rem + 1, pos, acc =>
    let (ok, w) := bsReadU64LE bs endPos pos
    if !ok then (false, pos, acc)
    else readRawLimbsLoop bs endPos rem (pos + 8) (acc.push w)

def decodeRle64Loop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Bool → Array UInt64 → Bool × Array UInt64
  | 0, pos, _, limbs => (Nat.ble endPos pos, limbs)
  | fuel + 1, pos, prevRaw, limbs =>
    if Nat.ble endPos pos then (true, limbs)
    else
      let (okH, h) := bsReadU8 bs endPos pos
      if !okH then (false, limbs)
      else if (h &&& (0x80 : UInt8)) == (0 : UInt8) then
        if prevRaw then (false, limbs)
        else
          let (okLen, len, p1) :=
            if Nat.blt h.toNat 127 then (true, h.toNat + 1, pos + 1)
            else
              let r := bsReadTagN0 bs endPos (pos + 1)
              (r.ok, 128 + r.val, r.pos)
          if !okLen || !Nat.ble (limbs.size + len) (ixeMaxBigNatBits / 64) then (false, limbs)
          else
            let (okW, p2, limbs') := readRawLimbsLoop bs endPos len p1 limbs
            if !okW then (false, limbs')
            else decodeRle64Loop bs endPos fuel p2 true limbs'
      else
        let lo := (h &&& (0x7F : UInt8)).toNat
        let (okCnt, cnt, p1) :=
          if Nat.blt lo 127 then (true, lo + 3, pos + 1)
          else
            let r := bsReadTagN0 bs endPos (pos + 1)
            (r.ok, 130 + r.val, r.pos)
        if !okCnt || !Nat.ble (limbs.size + cnt) (ixeMaxBigNatBits / 64) then (false, limbs)
        else
          let (okW, w) := bsReadU64LE bs endPos p1
          if !okW then (false, limbs)
          else decodeRle64Loop bs endPos fuel (p1 + 8) false (repeatLimbsLoop w cnt limbs)

def limbsU64ToNatLoop (limbs : Array UInt64) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let w := (limbs.getD i (0 : UInt64)).toNat
    limbsU64ToNatLoop limbs i (acc * twoPow64Nat + w)

/-- Decode a canonical `BigNatV6` blob (`0x01` trimmed LE or `0x02` `RLE64`, value `≥ 2^64`). -/
def decodeBigNatV6Slice (bs : Array UInt8) (off len : Nat) : Bool × Nat :=
  let endPos := off + len
  if Nat.beq len 0 || !Nat.ble endPos bs.size then (false, 0)
  else
    let tag := bs.getD off (0 : UInt8)
    if tag == (0x01 : UInt8) then
      let bodyLen := len - 1
      if Nat.blt bodyLen 9 || Nat.blt (ixeMaxBigNatBits / 8) bodyLen then (false, 0)
      else if bs.getD (endPos - 1) (0 : UInt8) == (0 : UInt8) then (false, 0)
      else
        let v := decodeTrimmedLELoop bs (off + 1) bodyLen 0
        if Nat.blt v twoPow64Nat then (false, 0) else (true, v)
    else if tag == (0x02 : UInt8) then
      let (ok, limbs) := decodeRle64Loop bs endPos (len + 1) (off + 1) false (emptyU64 16)
      if !ok || Nat.blt limbs.size 2 then (false, 0)
      else if limbs.getD (limbs.size - 1) (0 : UInt64) == (0 : UInt64) then (false, 0)
      else
        let v := limbsU64ToNatLoop limbs limbs.size 0
        if Nat.blt v twoPow64Nat then (false, 0) else (true, v)
    else (false, 0)

/-! ## `§D` Directory, `§1i`/`§2i` Binary Search & `RoleTableV6` (`0xE8 0x0C`) -/

structure IxeSectionSpan where
  present : Bool   := false
  off     : Nat    := 0
  len     : Nat    := 0
  count   : Nat    := 0
  deriving Inhabited

structure IxeV6Index where
  ok          : Bool := false
  flags       : UInt32 := 0
  mainRank    : UInt32 := 0
  blobsData   : IxeSectionSpan := {}
  constsData  : IxeSectionSpan := {}
  blobsIdx    : IxeSectionSpan := {}
  constsIdx   : IxeSectionSpan := {}
  anonHints   : IxeSectionSpan := {}
  roleBinding : IxeSectionSpan := {}
  assumptions : IxeSectionSpan := {}
  namesSec    : IxeSectionSpan := {}
  deriving Inhabited

/-- Verify `nc` contiguous 64-byte addresses at `base` are strictly ascending. -/
def checkAddrsAscLoop (bs : Array UInt8) (base nc : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble nc i then true
    else if bsCmpAddr64 bs bs (base + (i - 1) * 64) (base + i * 64) == (0 : UInt32) then
      checkAddrsAscLoop bs base nc rem (i + 1)
    else false

/-- Zero-copy `O(log N)` binary search of a 64-byte `Addr64` inside `bs[base .. base + nc*64)`.
Returns rank `0 .. nc-1` or `notFound32`. -/
def binSearchAddr64Loop (bs : Array UInt8) (tblBase needleOff : Nat) :
    Nat → Nat → Nat → UInt32
  | 0, _, _ => notFound32
  | fuel + 1, lo, hi =>
    if Nat.ble hi lo then notFound32
    else
      let mid := lo + ((hi - lo) >>> 1)
      let c := bsCmpAddr64 bs bs (tblBase + mid * 64) needleOff
      if c == (1 : UInt32) then UInt32.ofNat mid
      else if c == (0 : UInt32) then binSearchAddr64Loop bs tblBase needleOff fuel (mid + 1) hi
      else binSearchAddr64Loop bs tblBase needleOff fuel lo mid

@[inline] def lookupAddrRankInIdx (bs : Array UInt8) (idxSpan : IxeSectionSpan)
    (needleOff : Nat) : UInt32 :=
  if !idxSpan.present || Nat.beq idxSpan.count 0 then notFound32
  else binSearchAddr64Loop bs idxSpan.off needleOff 34 0 idxSpan.count

/-- Read `(blobOff, blobLen, blobKind)` for rank `r` from `§1i` (`blobs_idx` SoA:
`addrs[nc*64] || offs[nc*8] || lens[nc*8] || kinds[nc*1]`). -/
def ixeBlobSpanAt (bs : Array UInt8) (ix : IxeV6Index) (rank : Nat) : Bool × Nat × Nat × UInt8 :=
  let nc := ix.blobsIdx.count
  if !Nat.blt rank nc then (false, 0, 0, 0)
  else
    let base := ix.blobsIdx.off
    let endIdx := base + ix.blobsIdx.len
    let offPos := base + nc * 64 + rank * 8
    let lenPos := base + nc * 72 + rank * 8
    let kindPos := base + nc * 80 + rank
    let (okO, relOff) := bsReadU64LE bs endIdx offPos
    let (okL, bLen) := bsReadU64LE bs endIdx lenPos
    let (okK, kind) := bsReadU8 bs endIdx kindPos
    let absOff := ix.blobsData.off + relOff.toNat
    if okO && okL && okK && Nat.ble (relOff.toNat + bLen.toNat) ix.blobsData.len then
      (true, absOff, bLen.toNat, kind)
    else (false, 0, 0, 0)

/-- Read `(constAbsOff, constLen, constFlags)` for rank `r` from `§2i` (`consts_idx` SoA:
`addrs[nc*64] || offs[nc*8] || lens[nc*4] || flags[nc*4]`). -/
def ixeConstSpanAt (bs : Array UInt8) (ix : IxeV6Index) (rank : Nat) : Bool × Nat × Nat × UInt32 :=
  let nc := ix.constsIdx.count
  if !Nat.blt rank nc then (false, 0, 0, 0)
  else
    let base := ix.constsIdx.off
    let endIdx := base + ix.constsIdx.len
    let offPos := base + nc * 64 + rank * 8
    let lenPos := base + nc * 72 + rank * 4
    let flgPos := base + nc * 76 + rank * 4
    let (okO, relOff) := bsReadU64LE bs endIdx offPos
    let (okL, cLen) := bsReadU32LE bs endIdx lenPos
    let (okF, flgs) := bsReadU32LE bs endIdx flgPos
    let absOff := ix.constsData.off + relOff.toNat
    if okO && okL && okF && Nat.ble (relOff.toNat + cLen.toNat) ix.constsData.len then
      (true, absOff, cLen.toNat, flgs)
    else (false, 0, 0, 0)

def parseDirEntriesLoop (bs : Array UInt8) (dirOff nSecs : Nat) :
    Nat → Nat → IxeV6Index → IxeV6Index
  | 0, _, ix => ix
  | rem + 1, i, ix =>
    if !ix.ok || Nat.ble nSecs i then ix
    else
      let eOff := dirOff + 72 + i * 64
      let endPos := bs.size
      let (okId, secId) := bsReadU32LE bs endPos eOff
      let (okO, sOff) := bsReadU64LE bs endPos (eOff + 8)
      let (okL, sLen) := bsReadU64LE bs endPos (eOff + 16)
      let (okC, sCnt) := bsReadU64LE bs endPos (eOff + 24)
      if !okId || !okO || !okL || !okC then { ix with ok := false }
      else if !Nat.beq (sOff.toNat % 64) 0 || !Nat.ble (sOff.toNat + sLen.toNat) dirOff then
        { ix with ok := false }
      else
        let sp : IxeSectionSpan := ⟨true, sOff.toNat, sLen.toNat, sCnt.toNat⟩
        let ix' :=
          if secId == ixeSecBlobsData then { ix with blobsData := sp }
          else if secId == ixeSecConstsData then { ix with constsData := sp }
          else if secId == ixeSecBlobsIdx then { ix with blobsIdx := sp }
          else if secId == ixeSecConstsIdx then { ix with constsIdx := sp }
          else if secId == ixeSecAnonHints then { ix with anonHints := sp }
          else if secId == ixeSecRoleBinding then { ix with roleBinding := sp }
          else if secId == ixeSecAssumptions then { ix with assumptions := sp }
          else if secId == ixeSecNames then { ix with namesSec := sp }
          else ix
        parseDirEntriesLoop bs dirOff nSecs rem (i + 1) ix'

def validateIxeV6Sections (bs : Array UInt8) (ix1 : IxeV6Index) : IxeV6Index :=
  if !ix1.ok || !ix1.constsIdx.present || !ix1.constsData.present then { ix1 with ok := false }
  else
    let nc := ix1.constsIdx.count
    let nb := ix1.blobsIdx.count
    let okConstsIdx :=
      Nat.ble (nc * 80) ix1.constsIdx.len &&
      (Nat.ble nc 1 || checkAddrsAscLoop bs ix1.constsIdx.off nc nc 1)
    let okBlobsIdx :=
      !ix1.blobsIdx.present ||
      (Nat.ble (nb * 81) ix1.blobsIdx.len &&
       (Nat.ble nb 1 || checkAddrsAscLoop bs ix1.blobsIdx.off nb nb 1))
    if okConstsIdx && okBlobsIdx then ix1 else { ix1 with ok := false }

def parseIxeV6Footer (bs : Array UInt8) (flags : UInt32) : Bool × Nat × Nat × UInt32 :=
  let sz := bs.size
  let fOff := sz - ixeV6FooterSize
  let (okDO, dirOff64) := bsReadU64LE bs sz fOff
  let (okDL, dirLen64) := bsReadU64LE bs sz (fOff + 8)
  let (okMR, mainRank) := bsReadU32LE bs sz (fOff + 16)
  let (okFM, flagsMirror) := bsReadU32LE bs sz (fOff + 20)
  let (okTM, tagMirror) := bsReadU32LE bs sz (fOff + 56)
  let (okFR, fResv) := bsReadU32LE bs sz (fOff + 60)
  let dirOff := dirOff64.toNat
  let dirLen := dirLen64.toNat
  if !okDO || !okDL || !okMR || !okFM || !okTM || !okFR then (false, 0, 0, 0)
  else if tagMirror != ixeV6MagicWordLE || flagsMirror != flags || fResv != (0 : UInt32) then (false, 0, 0, 0)
  else if !Nat.beq (dirOff % 64) 0 || !Nat.ble (dirOff + dirLen) fOff || Nat.blt dirLen 72 then (false, 0, 0, 0)
  else (true, dirOff, dirLen, mainRank)

/-- Parse & structurally verify a `.ixe` v6 container header, 64B footer, `§D` directory,
and `§1i`/`§2i` strictly ascending 64B `Addr64` tables. -/
def parseIxeV6Index (bs : Array UInt8) : IxeV6Index :=
  let sz := bs.size
  if Nat.blt sz (64 + ixeV6FooterSize) then {}
  else
    let (okM, magic) := bsReadU32LE bs sz 0
    let (okF, flags) := bsReadU32LE bs sz 4
    let (okR, resv) := bsReadU64LE bs sz 8
    if !okM || !okF || !okR || magic != ixeV6MagicWordLE || resv != (0 : UInt64) then {}
    else
      let (okFt, dirOff, dirLen, mainRank) := parseIxeV6Footer bs flags
      if !okFt then {}
      else
        let (okNS, nSecs32) := bsReadU32LE bs sz dirOff
        let (okDP, dirPad) := bsReadU32LE bs sz (dirOff + 4)
        let nSecs := nSecs32.toNat
        if !okNS || !okDP || dirPad != (0 : UInt32) || !Nat.beq dirLen (72 + nSecs * 64) then {}
        else
          let ix0 : IxeV6Index := { ok := true, flags, mainRank }
          let ix1 := parseDirEntriesLoop bs dirOff nSecs nSecs 0 ix0
          validateIxeV6Sections bs ix1

/-! ## `RoleTableV6` (`0xE8 0x0C`) Pure Total Decoder & Pinned-`ConstId` Mapper -/

/-- Map a `RoleTableV6` slot index (`0..111`) to `ConIx.Arena`'s pinned `ConstId` (`0..49`),
or `notFound32` for non-pinned optional Tier-2 slots (compact arithmetic ranges, zero 50-way match). -/
def roleSlotV6ToPinnedCid (slot : Nat) : ConstId :=
  if Nat.ble slot 17 then UInt32.ofNat slot
  else if Nat.ble 24 slot && Nat.ble slot 28 then UInt32.ofNat (slot - 6)
  else if Nat.ble 29 slot && Nat.ble slot 30 then UInt32.ofNat (slot + 19)
  else if Nat.ble 31 slot && Nat.ble slot 37 then UInt32.ofNat (slot + 7)
  else if Nat.ble 46 slot && Nat.ble slot 48 then UInt32.ofNat (slot - 1)
  else if Nat.ble 50 slot && Nat.ble slot 64 then UInt32.ofNat (slot - 27)
  else notFound32

structure RoleTableV6Parsed where
  ok              : Bool := false
  boundPresent    : Array UInt8 := mkFillU8 112 (0 : UInt8)
  boundAddrOff    : Array UInt32 := mkFill32 112 (0 : UInt32)
  hasFullTier0    : Bool := false
  hasStrBundle    : Bool := false
  deriving Inhabited

def checkAddrUniqueInBoundLoop (bs : Array UInt8) (addrOffs : Array UInt32) (curOff : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble addrOffs.size i then true
    else
      let prevOff := ((addrOffs.getD i (0 : UInt32)) ||| (0 : UInt32)).toNat
      if bsCmpAddr64 bs bs prevOff curOff == (1 : UInt32) then false
      else checkAddrUniqueInBoundLoop bs addrOffs curOff rem (i + 1)

def parseRoleBoundLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Nat → Bool → Array UInt8 → Array UInt32 → Array UInt32 →
    Bool × Nat × Array UInt8 × Array UInt32
  | 0, pos, _, _, pres, offs, _ => (true, pos, pres, offs)
  | rem + 1, pos, prevIdx, hasPrev, pres, offs, seenOffs =>
    let rSlot := bsReadTagN0 bs endPos pos
    if !rSlot.ok || !Nat.blt rSlot.val 112 then (false, rSlot.pos, pres, offs)
    else if hasPrev && !Nat.blt prevIdx rSlot.val then (false, rSlot.pos, pres, offs)
    else if !Nat.ble (rSlot.pos + 64) endPos then (false, rSlot.pos, pres, offs)
    else
      let aOff := rSlot.pos
      if !checkAddrUniqueInBoundLoop bs seenOffs aOff seenOffs.size 0 then
        (false, aOff, pres, offs)
      else
        parseRoleBoundLoop bs endPos rem (aOff + 64) rSlot.val true
          (pres.setIfInBounds rSlot.val (1 : UInt8))
          (offs.setIfInBounds rSlot.val (UInt32.ofNat aOff))
          (seenOffs.push (UInt32.ofNat aOff))

def skipEvItemsLoop (bs : Array UInt8) (endPos : Nat) : Nat → Nat → Bool × Nat
  | 0, pos => (true, pos)
  | rem + 1, pos =>
    let (okT, tag) := bsReadU8 bs endPos pos
    if !okT then (false, pos)
    else if tag == (0 : UInt8) then skipEvItemsLoop bs endPos rem (pos + 1)
    else if tag == (1 : UInt8) then
      if Nat.ble (pos + 65) endPos then skipEvItemsLoop bs endPos rem (pos + 65)
      else (false, pos + 1)
    else (false, pos)

def parseRoleEvLoop (bs : Array UInt8) (endPos : Nat) (pres : Array UInt8) :
    Nat → Nat → Nat → Bool → Bool × Nat
  | 0, pos, _, _ => (true, pos)
  | rem + 1, pos, prevIdx, hasPrev =>
    let rSlot := bsReadTagN0 bs endPos pos
    if !rSlot.ok || !Nat.blt rSlot.val 112 then (false, rSlot.pos)
    else if hasPrev && !Nat.blt prevIdx rSlot.val then (false, rSlot.pos)
    else if pres.getD rSlot.val (0 : UInt8) == (0 : UInt8) then (false, rSlot.pos)
    else
      let rK := bsReadTagN0 bs endPos rSlot.pos
      if !rK.ok || !Nat.ble rK.val (endPos - rK.pos) then (false, rK.pos)
      else
        let (okItems, p2) := skipEvItemsLoop bs endPos rK.val rK.pos
        if !okItems then (false, p2)
        else parseRoleEvLoop bs endPos pres rem p2 rSlot.val true

def countBoundInRangeLoop (pres : Array UInt8) (start : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let inc := if pres.getD (start + i) (0 : UInt8) != (0 : UInt8) then 1 else 0
    countBoundInRangeLoop pres start rem (i + 1) (acc + inc)

/-- Parse and validate `RoleTableV6` (`0xE8 0x0C`, version `[0x00, 0x06]`) directly from
`bs[off .. off + len)`. Checks strict `roleIdx < 112` ascending order, 64B address
injectivity, Tier 1A & Tier 1B atomicity, and (when `requireTier0 = true`) all 31 Tier 0 roles. -/
def parseRoleTableV6 (bs : Array UInt8) (off len : Nat) (requireTier0 : Bool := true) :
    RoleTableV6Parsed :=
  let endPos := off + len
  if Nat.blt len 6 || !Nat.ble endPos bs.size then {}
  else
    let b0 := bs.getD off (0 : UInt8)
    let b1 := bs.getD (off + 1) (0 : UInt8)
    let maj := bs.getD (off + 2) (0 : UInt8)
    let min := bs.getD (off + 3) (0 : UInt8)
    if b0 != (0xE8 : UInt8) || b1 != (0x0C : UInt8) ||
        maj != (0x00 : UInt8) || min != (0x06 : UInt8) then {}
    else
      let rNB := bsReadTagN0 bs endPos (off + 4)
      if !rNB.ok || !Nat.ble (rNB.val * 65) (endPos - rNB.pos) then {}
      else
        let (okB, p1, pres, offs) :=
          parseRoleBoundLoop bs endPos rNB.val rNB.pos 0 false
            (mkFillU8 112 (0 : UInt8)) (mkFill32 112 (0 : UInt32)) (emptyU32 rNB.val)
        if !okB then {}
        else
          let rNE := bsReadTagN0 bs endPos p1
          if !rNE.ok || !Nat.ble (rNE.val * 2) (endPos - rNE.pos) then {}
          else
            let (okE, p2) := parseRoleEvLoop bs endPos pres rNE.val rNE.pos 0 false
            if !okE || !Nat.beq p2 endPos then {}
            else
              let t0 := countBoundInRangeLoop pres 0 31 0 0
              let t1a := countBoundInRangeLoop pres 31 7 0 0
              let t1bTrue := countBoundInRangeLoop pres 39 2 0 0
              let t1bRed := countBoundInRangeLoop pres 42 4 0 0
              let okT0 := !requireTier0 || Nat.beq t0 31
              let okT1A := Nat.beq t1a 0 || Nat.beq t1a 7
              let okT1B := (Nat.beq t1bTrue 0 || Nat.beq t1bTrue 2) &&
                           (Nat.beq t1bRed 0 || Nat.beq t1bRed 4)
              if okT0 && okT1A && okT1B then
                ⟨true, pres, offs, Nat.beq t0 31, Nat.beq t1a 7⟩
              else {}

/-! ## `Univ` Decoder (Direct to `EnvLevelSoA` or `ConIxArena` Scratch) -/

def applyEnvSuccLoop : Nat → EnvLevelSoA → LevelId → EnvLevelSoA × LevelId
  | 0, lvls, u => (lvls, u)
  | n + 1, lvls, u =>
    let (lvls1, su) := lvls.mkSucc u
    if isSentinel32 su then (lvls1, su) else applyEnvSuccLoop n lvls1 su

def readUnivToEnv (bs : Array UInt8) (endPos numLvls : Nat) :
    Nat → Nat → EnvLevelSoA → Bool × Nat × EnvLevelSoA × LevelId
  | 0, pos, lvls => (false, pos, lvls, (0 : UInt32))
  | fuel + 1, pos, lvls =>
    let r := bsReadTagN2 bs endPos pos
    if !r.ok then (false, r.pos, lvls, (0 : UInt32))
    else if r.flag == (0 : UInt8) then
      if Nat.beq r.val 0 then (true, r.pos, lvls, (0 : UInt32))
      else if Nat.blt 200 r.val then (false, r.pos, lvls, (0 : UInt32))
      else
        let (okB, p1, lvls1, base) := readUnivToEnv bs endPos numLvls fuel r.pos lvls
        if !okB then (false, p1, lvls1, (0 : UInt32))
        else
          let (lvls2, res) := applyEnvSuccLoop r.val lvls1 base
          (!isSentinel32 res, p1, lvls2, res)
    else if r.flag == (1 : UInt8) then
      if !Nat.beq r.val 0 then (false, r.pos, lvls, (0 : UInt32))
      else
        let (okA, p1, lvls1, a) := readUnivToEnv bs endPos numLvls fuel r.pos lvls
        if !okA then (false, p1, lvls1, (0 : UInt32))
        else
          let (okB, p2, lvls2, b) := readUnivToEnv bs endPos numLvls fuel p1 lvls1
          if !okB then (false, p2, lvls2, (0 : UInt32))
          else
            let (lvls3, res) := lvls2.mkMax a b
            (!isSentinel32 res, p2, lvls3, res)
    else if r.flag == (2 : UInt8) then
      if !Nat.beq r.val 0 then (false, r.pos, lvls, (0 : UInt32))
      else
        let (okA, p1, lvls1, a) := readUnivToEnv bs endPos numLvls fuel r.pos lvls
        if !okA then (false, p1, lvls1, (0 : UInt32))
        else
          let (okB, p2, lvls2, b) := readUnivToEnv bs endPos numLvls fuel p1 lvls1
          if !okB then (false, p2, lvls2, (0 : UInt32))
          else
            let (lvls3, res) := lvls2.mkIMax a b
            (!isSentinel32 res, p2, lvls3, res)
    else if r.flag == (3 : UInt8) then
      -- Pass-4 `P1-3`: strictly enforce `r.val < numLvls` (`< 65536`)!
      if Nat.ble 65536 r.val || !Nat.blt r.val numLvls then (false, r.pos, lvls, (0 : UInt32))
      else
        let (lvls1, res) := lvls.mkParam (UInt32.ofNat r.val)
        (!isSentinel32 res, r.pos, lvls1, res)
    else (false, r.pos, lvls, (0 : UInt32))

def applyScratchSuccLoop (epoch : UInt32) : Nat → ConIxArena → LevelId → ConIxArena × LevelId
  | 0, a, u => (a, u)
  | n + 1, a, u =>
    let (a1, su) := a.mkLvlSucc u epoch
    if isSentinel32 su then (a1, su) else applyScratchSuccLoop epoch n a1 su

def readUnivToScratch (bs : Array UInt8) (endPos numLvls : Nat) (epoch : UInt32) :
    Nat → Nat → ConIxArena → Bool × Nat × ConIxArena × LevelId
  | 0, pos, a => (false, pos, a, (0 : UInt32))
  | fuel + 1, pos, a =>
    let r := bsReadTagN2 bs endPos pos
    if !r.ok then (false, r.pos, a, (0 : UInt32))
    else if r.flag == (0 : UInt8) then
      if Nat.beq r.val 0 then (true, r.pos, a, (0 : UInt32))
      else if Nat.blt 200 r.val then (false, r.pos, a, (0 : UInt32))
      else
        let (okB, p1, a1, base) := readUnivToScratch bs endPos numLvls epoch fuel r.pos a
        if !okB then (false, p1, a1, (0 : UInt32))
        else
          let (a2, res) := applyScratchSuccLoop epoch r.val a1 base
          (!isSentinel32 res, p1, a2, res)
    else if r.flag == (1 : UInt8) then
      if !Nat.beq r.val 0 then (false, r.pos, a, (0 : UInt32))
      else
        let (okA, p1, a1, u) := readUnivToScratch bs endPos numLvls epoch fuel r.pos a
        if !okA then (false, p1, a1, (0 : UInt32))
        else
          let (okB, p2, a2, v) := readUnivToScratch bs endPos numLvls epoch fuel p1 a1
          if !okB then (false, p2, a2, (0 : UInt32))
          else
            let (a3, res) := a2.mkLvlMax u v epoch
            (!isSentinel32 res, p2, a3, res)
    else if r.flag == (2 : UInt8) then
      if !Nat.beq r.val 0 then (false, r.pos, a, (0 : UInt32))
      else
        let (okA, p1, a1, u) := readUnivToScratch bs endPos numLvls epoch fuel r.pos a
        if !okA then (false, p1, a1, (0 : UInt32))
        else
          let (okB, p2, a2, v) := readUnivToScratch bs endPos numLvls epoch fuel p1 a1
          if !okB then (false, p2, a2, (0 : UInt32))
          else
            let (a3, res) := a2.mkLvlIMax u v epoch
            (!isSentinel32 res, p2, a3, res)
    else if r.flag == (3 : UInt8) then
      -- Pass-4 `P1-3`: strictly enforce `r.val < numLvls` (`< 65536`)!
      if Nat.ble 65536 r.val || !Nat.blt r.val numLvls then (false, r.pos, a, (0 : UInt32))
      else
        let (a1, res) := a.mkLvlParam (UInt32.ofNat r.val) epoch
        (!isSentinel32 res, r.pos, a1, res)
    else (false, r.pos, a, (0 : UInt32))

/-! ## Header-First `ConstantV6` + Flat Post-Order `NodeV6` Parser (`0x0..0xE`, `0xF` Rejected) -/

/-- Parsed `VariantHdr` summary (zero boxed `String`, `.packed .w32` friendly). -/
structure V6HdrInfo where
  ok        : Bool   := false
  isProj    : Bool   := false
  /-- `0=defn, 1=opaq, 2=thm, 3=recr, 4=axio, 5=quot, 6=muts, 7=proj` -/
  vkind     : UInt32 := 0
  /-- `0=unsaf, 1=safe, 2=part` -/
  safety    : UInt32 := 1
  numLvls   : UInt32 := 0
  nRoots    : Nat    := 0
  recParams : UInt32 := 0
  recIndices : UInt32 := 0
  recMotives : UInt32 := 0
  recMinors : UInt32 := 0
  recRules  : UInt32 := 0
  quotKind  : UInt32 := 0
  pos       : Nat    := 0
  deriving Inhabited

def parseDefnHdr (bs : Array UInt8) (endPos pos : Nat) : V6HdrInfo :=
  let (okB, b) := bsReadU8 bs endPos pos
  if !okB then {}
  else
    let safety := (b &&& (0x03 : UInt8)).toUInt32
    let dkind := ((b >>> (2 : UInt8)) &&& (0x03 : UInt8)).toUInt32
    let aCode := (b >>> (4 : UInt8))
    if u32Lt (2 : UInt32) safety || u32Lt (2 : UInt32) dkind then {}
    else
      let (okExt, p1) :=
        if (aCode &&& (8 : UInt8)) == (8 : UInt8) then
          let (okE, ext) := bsReadU8 bs endPos (pos + 1)
          (okE && ext != (0 : UInt8) && Nat.blt ext.toNat 4, pos + 2)
        else (true, pos + 1)
      if !okExt then {}
      else if dkind == (2 : UInt32) && aCode != (0 : UInt8) then {}  -- thm must have empty asserts!
      else
        let rL := bsReadTagN0 bs endPos p1
        if !rL.ok || !Nat.blt rL.val 64 then {}
        else
          { ok := true, vkind := dkind, safety, numLvls := UInt32.ofNat rL.val,
            nRoots := 2, pos := rL.pos }

def parseRecrHdr (bs : Array UInt8) (endPos pos : Nat) : V6HdrInfo :=
  let (okF, fl) := bsReadU8 bs endPos pos
  if !okF || Nat.blt 1 fl.toNat then {}
  else
    let rL := bsReadTagN0 bs endPos (pos + 1)
    let rP := bsReadTagN0 bs endPos rL.pos
    let rI := bsReadTagN0 bs endPos rP.pos
    let rM := bsReadTagN0 bs endPos rI.pos
    let rMn := bsReadTagN0 bs endPos rM.pos
    let rNR := bsReadTagN0 bs endPos rMn.pos
    if !rL.ok || !rP.ok || !rI.ok || !rM.ok || !rMn.ok || !rNR.ok then {}
    else
      { ok := true, vkind := (3 : UInt32),
        safety := if fl == (1 : UInt8) then (0 : UInt32) else (1 : UInt32),
        numLvls := UInt32.ofNat rL.val, nRoots := 1 + rNR.val,
        recParams := UInt32.ofNat rP.val, recIndices := UInt32.ofNat rI.val,
        recMotives := UInt32.ofNat rM.val, recMinors := UInt32.ofNat rMn.val,
        recRules := UInt32.ofNat rNR.val, pos := rNR.pos }

def skipCtorHdrsLoop (bs : Array UInt8) (endPos : Nat) : Nat → Nat → Bool × Nat
  | 0, pos => (true, pos)
  | rem + 1, pos =>
    let (okF, fl) := bsReadU8 bs endPos pos
    if !okF || Nat.blt 3 fl.toNat then (false, pos)
    else
      let hasModes := (fl &&& (2 : UInt8)) != (0 : UInt8)
      let rL := bsReadTagN0 bs endPos (pos + 1)
      let rC := bsReadTagN0 bs endPos rL.pos
      let rP := bsReadTagN0 bs endPos rC.pos
      let rF := bsReadTagN0 bs endPos rP.pos
      if !rL.ok || !rC.ok || !rP.ok || !rF.ok then (false, rF.pos)
      else
        let pNext := if hasModes then rF.pos + rF.val else rF.pos
        if !Nat.ble pNext endPos then (false, pNext)
        else skipCtorHdrsLoop bs endPos rem pNext

def parseMutMembersLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Nat → Bool × Nat × Nat
  | 0, pos, rootsAcc => (true, pos, rootsAcc)
  | rem + 1, pos, rootsAcc =>
    let (okT, tag) := bsReadU8 bs endPos pos
    if !okT then (false, pos, rootsAcc)
    else if tag == (0 : UInt8) then
      let h := parseDefnHdr bs endPos (pos + 1)
      if !h.ok then (false, pos + 1, rootsAcc)
      else parseMutMembersLoop bs endPos rem h.pos (rootsAcc + 2)
    else if tag == (1 : UInt8) then
      let (okF, fl) := bsReadU8 bs endPos (pos + 1)
      if !okF || Nat.blt 1 fl.toNat then (false, pos + 1, rootsAcc)
      else
        let rL := bsReadTagN0 bs endPos (pos + 2)
        let rP := bsReadTagN0 bs endPos rL.pos
        let rI := bsReadTagN0 bs endPos rP.pos
        let rC := bsReadTagN0 bs endPos rI.pos
        if !rL.ok || !rP.ok || !rI.ok || !rC.ok then (false, rC.pos, rootsAcc)
        else
          let (okCs, p2) := skipCtorHdrsLoop bs endPos rC.val rC.pos
          if !okCs then (false, p2, rootsAcc)
          else parseMutMembersLoop bs endPos rem p2 (rootsAcc + 1 + rC.val)
    else if tag == (2 : UInt8) then
      let h := parseRecrHdr bs endPos (pos + 1)
      if !h.ok then (false, pos + 1, rootsAcc)
      else parseMutMembersLoop bs endPos rem h.pos (rootsAcc + h.nRoots)
    else (false, pos, rootsAcc)

def parseVariantHdrD (bs : Array UInt8) (endPos pos val : Nat) : V6HdrInfo :=
  if Nat.beq val 0 then parseDefnHdr bs endPos pos
  else if Nat.beq val 1 then parseRecrHdr bs endPos pos
  else if Nat.beq val 2 then
    let (okU, u) := bsReadU8 bs endPos pos
    if !okU || Nat.blt 1 u.toNat then {}
    else
      let rL := bsReadTagN0 bs endPos (pos + 1)
      if !rL.ok || !Nat.blt rL.val 64 then {}
      else { ok := true, vkind := (4 : UInt32),
             safety := if u == (1 : UInt8) then (0 : UInt32) else (1 : UInt32),
             numLvls := UInt32.ofNat rL.val, nRoots := 1, pos := rL.pos }
  else if Nat.beq val 3 then
    let (okQ, q) := bsReadU8 bs endPos pos
    if !okQ || Nat.blt 3 q.toNat then {}
    else
      let rL := bsReadTagN0 bs endPos (pos + 1)
      if !rL.ok || !Nat.blt rL.val 64 then {}
      else { ok := true, vkind := (5 : UInt32), safety := (1 : UInt32),
             numLvls := UInt32.ofNat rL.val, nRoots := 1, quotKind := q.toUInt32, pos := rL.pos }
  else if Nat.beq val 4 then
    let rM := bsReadTagN0 bs endPos pos
    let rC := bsReadTagN0 bs endPos rM.pos
    if !rM.ok || !rC.ok || !Nat.ble (rC.pos + 64) endPos then {}
    else { ok := true, isProj := true, vkind := (7 : UInt32), pos := rC.pos + 64 }
  else if Nat.ble 5 val && Nat.ble val 7 then
    let rM := bsReadTagN0 bs endPos pos
    if !rM.ok || !Nat.ble (rM.pos + 64) endPos then {}
    else { ok := true, isProj := true, vkind := (7 : UInt32), pos := rM.pos + 64 }
  else {}

def parseVariantHdrV6 (bs : Array UInt8) (endPos pos : Nat) : V6HdrInfo :=
  let r := bsReadTagN4 bs endPos pos
  if !r.ok then {}
  else if r.flag == (0xD : UInt8) then
    parseVariantHdrD bs endPos r.pos r.val
  else if r.flag == (0xC : UInt8) then
    if Nat.beq r.val 0 then {}
    else
      let (okM, p2, nRoots) := parseMutMembersLoop bs endPos r.val r.pos 0
      if !okM then {}
      else { ok := true, vkind := (6 : UInt32), nRoots, pos := p2 }
  else {}

/-! ### Flat Parsed `NodeV6` DAG Buffer (`.packed .w32`, O(N) Post-Order Resolution) -/

/-- Flat `.packed .w32` decoded representation of one `ConstantV6`'s `NodeV6` DAG
prior to selective materialization into `EnvExprSoA` (Phase A) or `ScratchExprSoA` (Phase B). -/
structure ParsedV6Dag where
  ok          : Bool := false
  nodeOp      : Array UInt32 := emptyU32 0
  nodeAux0    : Array UInt32 := emptyU32 0
  nodeAux1    : Array UInt32 := emptyU32 0
  nodeSlotOff : Array UInt32 := emptyU32 0
  nodeSlotLen : Array UInt32 := emptyU32 0
  nodeModed   : Array UInt8  := emptyU8 0
  resolvedIds : Array UInt32 := emptyU32 0
  lvlArgs     : Array UInt32 := emptyU32 0
  natImmPool  : Array Nat    := emptyNat 0 0
  rootIds     : Array UInt32 := emptyU32 0
  pos         : Nat          := 0
  deriving Inhabited

def readTagN0U32Loop (bs : Array UInt8) (endPos nUnivs : Nat) :
    Nat → Nat → Array UInt32 → Bool × Nat × Array UInt32
  | 0, pos, acc => (true, pos, acc)
  | rem + 1, pos, acc =>
    let r := bsReadTagN0 bs endPos pos
    if !r.ok || Nat.ble 4294967296 r.val || !Nat.blt r.val nUnivs then (false, r.pos, acc)
    else readTagN0U32Loop bs endPos nUnivs rem r.pos (acc.push (UInt32.ofNat r.val))

def readInlineIdxV6 (bs : Array UInt8) (endPos pos : Nat) (aux : UInt8) : Bool × Nat × Nat :=
  if Nat.ble aux.toNat 14 then (true, aux.toNat, pos)
  else
    let r := bsReadTagN0 bs endPos pos
    (r.ok, 15 + r.val, r.pos)

/-- Parse a spine node's slot list (`.implicit` = `notFound32`, `.explicit d` = `d`). -/
def readSpineSlotsFromMaskLoop (bs : Array UInt8) (endPos maskOff count : Nat) :
    Nat → Nat → Nat → Bool → Array UInt32 → Bool × Nat × Bool × Array UInt32
  | 0, _, pos, allImp, acc => (true, pos, allImp, acc)
  | rem + 1, i, pos, allImp, acc =>
    if Nat.ble count i then (true, pos, allImp, acc)
    else
      let mb := bs.getD (maskOff + (i >>> 3)) (0 : UInt8)
      let isImp := ((mb >>> UInt8.ofNat (i &&& 7)) &&& (1 : UInt8)) == (1 : UInt8)
      if isImp then
        readSpineSlotsFromMaskLoop bs endPos maskOff count rem (i + 1) pos allImp (acc.push notFound32)
      else
        let r := bsReadTagN0 bs endPos pos
        if !r.ok || Nat.ble 4294967295 r.val then (false, r.pos, false, acc)
        else
          readSpineSlotsFromMaskLoop bs endPos maskOff count rem (i + 1) r.pos false
            (acc.push (UInt32.ofNat r.val))

def readSpineSlotsV6 (bs : Array UInt8) (endPos pos : Nat) (aux : UInt8) :
    Bool × Nat × Array UInt32 :=
  let a := aux.toNat
  if Nat.ble a 3 then
    let (ok0, s0, p1) :=
      if (aux &&& (1 : UInt8)) == (1 : UInt8) then (true, notFound32, pos)
      else
        let r := bsReadTagN0 bs endPos pos
        (r.ok && Nat.blt r.val 4294967295, UInt32.ofNat r.val, r.pos)
    if !ok0 then (false, p1, emptyU32 0)
    else
      let (ok1, s1, p2) :=
        if (aux &&& (2 : UInt8)) == (2 : UInt8) then (true, notFound32, p1)
        else
          let r := bsReadTagN0 bs endPos p1
          (r.ok && Nat.blt r.val 4294967295, UInt32.ofNat r.val, r.pos)
      if !ok1 then (false, p2, emptyU32 0)
      else (true, p2, ((emptyU32 2).push s0).push s1)
  else if Nat.ble a 13 then
    let count := a - 1
    let nBytes := (count + 7) / 8
    if !Nat.ble (pos + nBytes) endPos then (false, pos, emptyU32 0)
    else
      let remBits := count % 8
      let padOk :=
        if Nat.beq remBits 0 || Nat.beq nBytes 0 then true
        else
          let last := bs.getD (pos + nBytes - 1) (0 : UInt8)
          let padMask := UInt8.ofNat ((0xFF : Nat) <<< remBits)
          (last &&& padMask) == (0 : UInt8)
      if !padOk then (false, pos, emptyU32 0)
      else
        let (okS, p2, allImp, slots) :=
          readSpineSlotsFromMaskLoop bs endPos pos count count 0 (pos + nBytes) true (emptyU32 count)
        if !okS || allImp then (false, p2, slots) else (true, p2, slots)
  else if Nat.beq a 14 then
    let rEx := bsReadTagN0 bs endPos pos
    let count := 13 + rEx.val
    let nBytes := (count + 7) / 8
    if !rEx.ok || !Nat.ble (rEx.pos + nBytes) endPos then (false, rEx.pos, emptyU32 0)
    else
      let remBits := count % 8
      let padOk :=
        if Nat.beq remBits 0 || Nat.beq nBytes 0 then true
        else
          let last := bs.getD (rEx.pos + nBytes - 1) (0 : UInt8)
          let padMask := UInt8.ofNat ((0xFF : Nat) <<< remBits)
          (last &&& padMask) == (0 : UInt8)
      if !padOk then (false, rEx.pos, emptyU32 0)
      else
        let (okS, p2, allImp, slots) :=
          readSpineSlotsFromMaskLoop bs endPos rEx.pos count count 0 (rEx.pos + nBytes) true (emptyU32 count)
        if !okS || allImp then (false, p2, slots) else (true, p2, slots)
  else
    -- `aux == 15`: all implicit, `k = 2 + TagN0`, `count = k + 1`
    let rEx := bsReadTagN0 bs endPos pos
    let count := 3 + rEx.val
    if !rEx.ok || !Nat.ble count (endPos + 64) || Nat.ble 4294967296 count then (false, rEx.pos, emptyU32 0)
    else (true, rEx.pos, mkFill32 count notFound32)

/-- Resolve `rawSlots` right-to-left using `lo[]` into child node IDs, checking all
`NodeV6` post-order invariants (`top > 0` for implicit, `d < curIdx`, `cid ≠ top - 1`). -/
def resolveSlotsRTL (curIdx : Nat) (rawSlots lo : Array UInt32) (modedSub : Array UInt8) :
    Nat → Nat → Array UInt32 → UInt8 → Bool × Nat × Array UInt32 × UInt8
  | 0, top, out, hasMod => (true, top, out, hasMod)
  | s + 1, top, out, hasMod =>
    let slot := (rawSlots.getD s notFound32) ||| (0 : UInt32)
    if slot == notFound32 then
      if Nat.beq top 0 then (false, 0, out, hasMod)
      else
        let cid := top - 1
        let m := hasMod ||| (modedSub.getD cid (0 : UInt8))
        let nextTop := ((lo.getD cid (0 : UInt32)) ||| (0 : UInt32)).toNat
        resolveSlotsRTL curIdx rawSlots lo modedSub s nextTop (out.setIfInBounds s (UInt32.ofNat cid)) m
    else
      let d := slot.toNat
      if !Nat.blt d curIdx then (false, top, out, hasMod)
      else
        let cid := curIdx - 1 - d
        if Nat.blt 0 top && Nat.beq cid (top - 1) then (false, top, out, hasMod)
        else
          let m := hasMod ||| (modedSub.getD cid (0 : UInt8))
          resolveSlotsRTL curIdx rawSlots lo modedSub s top (out.setIfInBounds s (UInt32.ofNat cid)) m

def appendU32SliceLoop (src : Array UInt32) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if Nat.ble src.size i then dst
    else appendU32SliceLoop src rem (i + 1) (dst.push ((src.getD i (0 : UInt32)) ||| (0 : UInt32)))

structure ParseNodesAcc where
  ok     : Bool := false
  pos    : Nat := 0
  ops    : Array UInt32 := emptyU32 0
  a0s    : Array UInt32 := emptyU32 0
  a1s    : Array UInt32 := emptyU32 0
  sOffs  : Array UInt32 := emptyU32 0
  sLens  : Array UInt32 := emptyU32 0
  modeds : Array UInt8 := emptyU8 0
  lo     : Array UInt32 := emptyU32 0
  resIds : Array UInt32 := emptyU32 0
  lArgs  : Array UInt32 := emptyU32 0
  nPool  : Array Nat := emptyNat 0 0
  deriving Inhabited

def emptyParseNodesAcc : ParseNodesAcc := {}

def pushParseNode (acc : ParseNodesAcc) (pos : Nat) (op32 a0 a1 sOff sLen : UInt32)
    (mBit : UInt8) (lo : UInt32) (resIds lArgs : Array UInt32) (nPool : Array Nat) :
    ParseNodesAcc :=
  ⟨true, pos,
   acc.ops.push op32, acc.a0s.push a0, acc.a1s.push a1,
   acc.sOffs.push sOff, acc.sLens.push sLen, acc.modeds.push mBit,
   acc.lo.push lo, resIds, lArgs, nPool⟩

def parseNodeV6RefBody (bs : Array UInt8) (endPos nRefs nUnivs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  let op32 := op.toUInt32
  if aux == (15 : UInt8) then emptyParseNodesAcc
  else
    let (okNU, nUs, p1) :=
      if Nat.ble aux.toNat 13 then (true, aux.toNat, p0)
      else
        let r := bsReadTagN0 bs endPos p0
        (r.ok, 14 + r.val, r.pos)
    if !okNU || !Nat.ble nUs (endPos - p1) then emptyParseNodesAcc
    else
      let rIdx := bsReadTagN0 bs endPos p1
      if !rIdx.ok || Nat.ble 4294967296 rIdx.val || (op == (0x2 : UInt8) && !Nat.blt rIdx.val nRefs) then emptyParseNodesAcc
      else
        let lStart := acc.lArgs.size
        let (okUs, p2, lArgs') := readTagN0U32Loop bs endPos nUnivs nUs rIdx.pos acc.lArgs
        let packedL := packLvlSlice lStart nUs
        if !okUs || isSentinel32 packedL then emptyParseNodesAcc
        else
          pushParseNode acc p2 op32 (UInt32.ofNat rIdx.val) packedL 0 0 0 (UInt32.ofNat i)
            acc.resIds lArgs' acc.nPool

def parseNodeV6RefGo (bs : Array UInt8) (endPos nRefs nUnivs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : Nat → ParseNodesAcc
  | 0 => parseNodeV6RefBody bs endPos nRefs nUnivs i p0 op aux acc
  | n + 1 => parseNodeV6RefGo bs endPos nRefs nUnivs i p0 op aux acc n

@[inline] def parseNodeV6Ref (bs : Array UInt8) (endPos nRefs nUnivs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  parseNodeV6RefGo bs endPos nRefs nUnivs i p0 op aux acc 0

def parseNodeV6PrjBody (bs : Array UInt8) (endPos nRefs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  let op32 := op.toUInt32
  if (aux &&& (0x0C : UInt8)) != (0 : UInt8) then emptyParseNodesAcc
  else
    let childImp := (aux &&& (1 : UInt8)) == (1 : UInt8)
    let fieldZero := (aux &&& (2 : UInt8)) == (2 : UInt8)
    let rRef := bsReadTagN0 bs endPos p0
    if !rRef.ok || !Nat.blt rRef.val nRefs then emptyParseNodesAcc
    else
      let (okF, fld, p1) :=
        if fieldZero then (true, 0, rRef.pos)
        else
          let r := bsReadTagN0 bs endPos rRef.pos
          (r.ok, r.val + 1, r.pos)
      if !okF || Nat.ble 4294967296 fld then emptyParseNodesAcc
      else
        let (okC, cSlot, p2) :=
          if childImp then (true, notFound32, p1)
          else
            let r := bsReadTagN0 bs endPos p1
            (r.ok && Nat.blt r.val 4294967295, UInt32.ofNat r.val, r.pos)
        if !okC then emptyParseNodesAcc
        else
          let raw := (emptyU32 1).push cSlot
          let (okR, nLo, res1, mBit) :=
            resolveSlotsRTL i raw acc.lo acc.modeds 1 i (mkFill32 1 0) 0
          if !okR then emptyParseNodesAcc
          else
            let sOff := acc.resIds.size
            let resIds' := appendU32SliceLoop res1 1 0 acc.resIds
            pushParseNode acc p2 op32 (UInt32.ofNat rRef.val) (UInt32.ofNat fld)
              (UInt32.ofNat sOff) 1 mBit (UInt32.ofNat nLo) resIds' acc.lArgs acc.nPool

def parseNodeV6PrjGo (bs : Array UInt8) (endPos nRefs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : Nat → ParseNodesAcc
  | 0 => parseNodeV6PrjBody bs endPos nRefs i p0 op aux acc
  | n + 1 => parseNodeV6PrjGo bs endPos nRefs i p0 op aux acc n

@[inline] def parseNodeV6Prj (bs : Array UInt8) (endPos nRefs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  parseNodeV6PrjGo bs endPos nRefs i p0 op aux acc 0

def parseNodeV6RefPrj (bs : Array UInt8) (endPos nRefs nUnivs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  if op == (0x2 : UInt8) || op == (0x3 : UInt8) then
    parseNodeV6Ref bs endPos nRefs nUnivs i p0 op aux acc
  else
    parseNodeV6Prj bs endPos nRefs i p0 op aux acc

def parseNodeV6LitBody (bs : Array UInt8) (endPos nNats nStrs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  let op32 := op.toUInt32
  if op == (0x5 : UInt8) then
    let (ok, sIdx, p1) := readInlineIdxV6 bs endPos p0 aux
    if !ok || !Nat.blt sIdx nStrs then emptyParseNodesAcc
    else
      pushParseNode acc p1 op32 (UInt32.ofNat sIdx) 0 0 0 0 (UInt32.ofNat i)
        acc.resIds acc.lArgs acc.nPool
  else if op == (0x6 : UInt8) then
    let (okN, v, p1) :=
      if Nat.ble aux.toNat 11 then (true, aux.toNat, p0)
      else if aux == (12 : UInt8) then
        let (ok, b) := bsReadU8 bs endPos p0
        (ok && Nat.blt 11 b.toNat, b.toNat, p0 + 1)
      else if aux == (13 : UInt8) then
        let (ok, x, p') := bsReadNatLELenLoop bs endPos 2 p0 0 0
        (ok && Nat.blt 0xFF x, x, p')
      else if aux == (14 : UInt8) then
        let (ok, x, p') := bsReadNatLELenLoop bs endPos 4 p0 0 0
        (ok && Nat.blt 0xFFFF x, x, p')
      else
        let (ok, x, p') := bsReadNatLELenLoop bs endPos 8 p0 0 0
        (ok && Nat.blt 0xFFFFFFFF x, x, p')
    if !okN then emptyParseNodesAcc
    else
      let pIdx := acc.nPool.size
      pushParseNode acc p1 op32 (UInt32.ofNat pIdx) 0 0 0 0 (UInt32.ofNat i)
        acc.resIds acc.lArgs (acc.nPool.push v)
  else
    -- op == 0x7 NAT_BLOB
    let (ok, bIdx, p1) := readInlineIdxV6 bs endPos p0 aux
    if !ok || !Nat.blt bIdx nNats then emptyParseNodesAcc
    else
      pushParseNode acc p1 op32 (UInt32.ofNat bIdx) 0 0 0 0 (UInt32.ofNat i)
        acc.resIds acc.lArgs acc.nPool

def parseNodeV6LitGo (bs : Array UInt8) (endPos nNats nStrs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : Nat → ParseNodesAcc
  | 0 => parseNodeV6LitBody bs endPos nNats nStrs i p0 op aux acc
  | n + 1 => parseNodeV6LitGo bs endPos nNats nStrs i p0 op aux acc n

@[inline] def parseNodeV6Lit (bs : Array UInt8) (endPos nNats nStrs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  parseNodeV6LitGo bs endPos nNats nStrs i p0 op aux acc 0

def parseNodeV6SpineBody (bs : Array UInt8) (endPos i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  let op32 := op.toUInt32
  let isModed := op == (0xD : UInt8) || op == (0xE : UInt8)
  let (okS, p1, rawSlots) := readSpineSlotsV6 bs endPos p0 aux
  if !okS || Nat.blt rawSlots.size 2 then emptyParseNodesAcc
  else
    let k := rawSlots.size - 1
    let (okModes, p2) :=
      if !isModed then (true, p1)
      else if !Nat.ble (p1 + k) endPos then (false, p1)
      else
        let rec chk : Nat → Nat → Bool → Bool
          | 0, _, anyNZ => anyNZ
          | r + 1, j, anyNZ =>
            let mb := bs.getD (p1 + j) (0xFF : UInt8)
            if Nat.ble 32 mb.toNat || Nat.beq (mb &&& (7 : UInt8)).toNat 7 then false
            else chk r (j + 1) (anyNZ || mb != (0 : UInt8))
        (chk k 0 false, p1 + k)
    if !okModes then emptyParseNodesAcc
    else
      let cnt := rawSlots.size
      let (okR, nLo, res1, mBit) :=
        resolveSlotsRTL i rawSlots acc.lo acc.modeds cnt i (mkFill32 cnt 0) (if isModed then 1 else 0)
      if !okR then emptyParseNodesAcc
      else
        let sOff := acc.resIds.size
        let resIds' := appendU32SliceLoop res1 cnt 0 acc.resIds
        pushParseNode acc p2 op32 0 0 (UInt32.ofNat sOff) (UInt32.ofNat cnt) mBit
          (UInt32.ofNat nLo) resIds' acc.lArgs acc.nPool

def parseNodeV6SpineGo (bs : Array UInt8) (endPos i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : Nat → ParseNodesAcc
  | 0 => parseNodeV6SpineBody bs endPos i p0 op aux acc
  | n + 1 => parseNodeV6SpineGo bs endPos i p0 op aux acc n

@[inline] def parseNodeV6Spine (bs : Array UInt8) (endPos i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  parseNodeV6SpineGo bs endPos i p0 op aux acc 0

def readLetSlotV6 (bs : Array UInt8) (endPos : Nat) (aux bit : UInt8) (curPos : Nat) :
    Bool × UInt32 × Nat :=
  if (aux &&& bit) != (0 : UInt8) then (true, notFound32, curPos)
  else
    let r := bsReadTagN0 bs endPos curPos
    (r.ok && Nat.blt r.val 4294967295, UInt32.ofNat r.val, r.pos)

def parseNodeV6LetBody (bs : Array UInt8) (endPos i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  let op32 := op.toUInt32
  let isModed := op == (0xC : UInt8)
  let nonDep : UInt32 := if (aux &&& (8 : UInt8)) != (0 : UInt8) then 1 else 0
  let (ok0, s0, p1) := readLetSlotV6 bs endPos aux (1 : UInt8) p0
  let (ok1, s1, p2) := if ok0 then readLetSlotV6 bs endPos aux (2 : UInt8) p1 else (false, 0, p1)
  let (ok2, s2, p3) := if ok1 then readLetSlotV6 bs endPos aux (4 : UInt8) p2 else (false, 0, p2)
  if !ok2 then emptyParseNodesAcc
  else
    let (okM, p4) :=
      if !isModed then (true, p3)
      else
        let (okB, mb) := bsReadU8 bs endPos p3
        (okB && mb != (0 : UInt8) && Nat.ble mb.toNat 7, p3 + 1)
    if !okM then emptyParseNodesAcc
    else
      let raw := (((emptyU32 3).push s0).push s1).push s2
      let (okR, nLo, res1, mBit) :=
        resolveSlotsRTL i raw acc.lo acc.modeds 3 i (mkFill32 3 0) (if isModed then 1 else 0)
      if !okR then emptyParseNodesAcc
      else
        let sOff := acc.resIds.size
        let resIds' := appendU32SliceLoop res1 3 0 acc.resIds
        pushParseNode acc p4 op32 nonDep 0 (UInt32.ofNat sOff) 3 mBit
          (UInt32.ofNat nLo) resIds' acc.lArgs acc.nPool

def parseNodeV6LetGo (bs : Array UInt8) (endPos i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : Nat → ParseNodesAcc
  | 0 => parseNodeV6LetBody bs endPos i p0 op aux acc
  | n + 1 => parseNodeV6LetGo bs endPos i p0 op aux acc n

@[inline] def parseNodeV6Let (bs : Array UInt8) (endPos i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  parseNodeV6LetGo bs endPos i p0 op aux acc 0

def parseNodesV6LoopGo (bs : Array UInt8) (endPos nRefs nNats nStrs nUnivs nNodes : Nat) :
    Nat → Nat → ParseNodesAcc → ParsedV6Dag
  | 0, i, acc =>
    if Nat.beq i nNodes then
      ⟨true, acc.ops, acc.a0s, acc.a1s, acc.sOffs, acc.sLens, acc.modeds,
       acc.resIds, acc.lArgs, acc.nPool, emptyU32 0, acc.pos⟩
    else {}
  | rem + 1, i, acc =>
    if Nat.ble nNodes i then
      ⟨true, acc.ops, acc.a0s, acc.a1s, acc.sOffs, acc.sLens, acc.modeds,
       acc.resIds, acc.lArgs, acc.nPool, emptyU32 0, acc.pos⟩
    else
      let (okH, hdr) := bsReadU8 bs endPos acc.pos
      if !okH then {}
      else
        let op := hdr >>> (4 : UInt8)
        let aux := hdr &&& (0x0F : UInt8)
        let p0 := acc.pos + 1
        let op32 := op.toUInt32
        let acc1 : ParseNodesAcc :=
          if op == (0x0 : UInt8) then
            let (ok, u, p1) := readInlineIdxV6 bs endPos p0 aux
            if !ok || !Nat.blt u nUnivs then {}
            else
              { acc with
                ok := true, pos := p1
                ops := acc.ops.push op32, a0s := acc.a0s.push (UInt32.ofNat u), a1s := acc.a1s.push 0
                sOffs := acc.sOffs.push 0, sLens := acc.sLens.push 0, modeds := acc.modeds.push 0
                lo := acc.lo.push (UInt32.ofNat i) }
          else if op == (0x1 : UInt8) then
            let (ok, bv, p1) := readInlineIdxV6 bs endPos p0 aux
            if !ok || Nat.ble 4294967296 bv then {}
            else
              { acc with
                ok := true, pos := p1
                ops := acc.ops.push op32, a0s := acc.a0s.push (UInt32.ofNat bv), a1s := acc.a1s.push 0
                sOffs := acc.sOffs.push 0, sLens := acc.sLens.push 0, modeds := acc.modeds.push 0
                lo := acc.lo.push (UInt32.ofNat i) }
          else if op == (0x2 : UInt8) || op == (0x3 : UInt8) || op == (0x4 : UInt8) then
            parseNodeV6RefPrj bs endPos nRefs nUnivs i p0 op aux acc
          else if op == (0x5 : UInt8) || op == (0x6 : UInt8) || op == (0x7 : UInt8) then
            parseNodeV6Lit bs endPos nNats nStrs i p0 op aux acc
          else if op == (0x8 : UInt8) || op == (0x9 : UInt8) || op == (0xA : UInt8) ||
                  op == (0xD : UInt8) || op == (0xE : UInt8) then
            parseNodeV6Spine bs endPos i p0 op aux acc
          else if op == (0xB : UInt8) || op == (0xC : UInt8) then
            parseNodeV6Let bs endPos i p0 op aux acc
          else {}
        if !acc1.ok then {}
        else parseNodesV6LoopGo bs endPos nRefs nNats nStrs nUnivs nNodes rem (i + 1) acc1

def parseNodesV6Loop (bs : Array UInt8) (endPos nRefs nNats nStrs nUnivs nNodes : Nat)
    (rem i pos : Nat)
    (ops a0s a1s sOffs sLens : Array UInt32) (modeds : Array UInt8)
    (lo resIds lArgs : Array UInt32) (nPool : Array Nat) : ParsedV6Dag :=
  parseNodesV6LoopGo bs endPos nRefs nNats nStrs nUnivs nNodes rem i
    ⟨true, pos, ops, a0s, a1s, sOffs, sLens, modeds, lo, resIds, lArgs, nPool⟩

def parseRootsLoop (bs : Array UInt8) (endPos nNodes : Nat) :
    Nat → Nat → Array UInt32 → Bool × Nat × Array UInt32
  | 0, pos, acc => (true, pos, acc)
  | rem + 1, pos, acc =>
    let r := bsReadTagN0 bs endPos pos
    if !r.ok || !Nat.blt r.val nNodes then (false, r.pos, acc)
    else parseRootsLoop bs endPos nNodes rem r.pos (acc.push (UInt32.ofNat (nNodes - 1 - r.val)))

/-! ### Selective Reachability Marking (Phase-A `.thm` Proof-Node Elision!) -/

/-- Mark every node index reachable from `rootNodeId` in reverse topological order
(`n - 1 .. 0`, single `O(N)` pass — ZERO recursion stack!).
For `.thm` records in Phase A, we call this ONLY on `rootIds[0]` (the type), so
`roots[1]`-only proof nodes stay `0` and are NEVER inserted into `EnvExprSoA`! -/
def markReachableDescLoop (dag : ParsedV6Dag) : Nat → Array UInt8 → Array UInt8
  | 0, marks => marks
  | i + 1, marks =>
    if marks.getD i (0 : UInt8) == (0 : UInt8) then
      markReachableDescLoop dag i marks
    else
      let sOff := (dag.nodeSlotOff.getD i 0).toNat
      let sLen := (dag.nodeSlotLen.getD i 0).toNat
      let rec markKids : Nat → Nat → Array UInt8 → Array UInt8
        | 0, _, ms => ms
        | r + 1, j, ms =>
          let cid := (dag.resolvedIds.getD (sOff + j) 0).toNat
          markKids r (j + 1) (ms.setIfInBounds cid (1 : UInt8))
      markReachableDescLoop dag i (markKids sLen 0 marks)

def computeReachableMask (dag : ParsedV6Dag) (rootId : UInt32) : Array UInt8 :=
  let n := dag.nodeOp.size
  let m0 := (mkFillU8 n (0 : UInt8)).setIfInBounds rootId.toNat (1 : UInt8)
  markReachableDescLoop dag n m0

/-! ### Syntactic `pwCode8` Inference on Decoded Binders -/

/-- Conservative syntactic `pwCode8` deduction for a `forallE` body in `EnvExprSoA`
(so closed `Prop`/`Type` telescopes hit `ConIx-KHM` directly without needing `.ixh`). -/
def inferEnvBinderPwCode (env : ConIxEnv) (domId bodyId : ExprId) : UInt32 :=
  let bInf := env.exprs.infoAt bodyId
  let bTag := infoTag bInf
  if bTag == etagSort then
    -- Type of `Sort u` is `Sort (u + 1)`, which is NEVER `Sort 0` (`Prop`)!
    pwCodeNever
  else if bTag == etagForallE then
    let bpw := infoPwCode bInf
    if pwCodeValid bpw then bpw else pwCodeUnknown
  else if bTag == etagBVar then
    let bv := env.exprs.arg0At bodyId
    if bv == (0 : UInt32) && infoTag (env.exprs.infoAt domId) == etagSort then
      let du := (env.exprs.arg0At domId).toNat
      if env.levels.isAlwaysZeroAt du then pwCodeAlways
      else if env.levels.isNeverZeroAt du then pwCodeNever
      else pwCodeUnknown
    else pwCodeUnknown
  else if isAlwaysPropType env 16 bodyId then pwCodeAlways
  else
    let (head, nArgs) := unwindEnvAppLoop env.exprs 64 bodyId 0
    if isConstTag (infoTag (env.exprs.infoAt head)) then
      let cid := env.exprs.arg0At head
      let m0 := env.consts.meta0At cid
      let pf := cmetaPropFlags m0
      let ar := cmetaTypeArity m0
      if ar != (0xFFFF : UInt32) && Nat.beq nArgs ar.toNat &&
          Nat.beq (envConstLvlCount env.exprs head) (cmetaNumLvls m0).toNat then
        if (pf &&& pflagTypeNeverZero) != (0 : UInt32) then pwCodeNever
        else if (pf &&& pflagTypeAlwaysZero) != (0 : UInt32) then pwCodeAlways
        else pwCodeUnknown
      else pwCodeUnknown
    else pwCodeUnknown

def inferEnvLamPwCode (env : ConIxEnv) (domId bodyId : ExprId) : UInt32 :=
  let bInf := env.exprs.infoAt bodyId
  let bTag := infoTag bInf
  if bTag == etagLam then
    let bpw := infoPwCode bInf
    if pwCodeValid bpw then bpw else pwCodeUnknown
  else if infoIsProofFast bInf then pwCodeAlways
  else if bTag == etagBVar && env.exprs.arg0At bodyId == (0 : UInt32) then
    if isAlwaysPropType env 16 domId then pwCodeAlways
    else if infoTag (env.exprs.infoAt domId) == etagSort then pwCodeNever
    else pwCodeUnknown
  else if isNatTag bTag || bTag == etagStrLit || bTag == etagSort then pwCodeNever
  else pwCodeUnknown

def inferScratchBinderPwCode (a : ConIxArena) (domId bodyId : ExprId) : UInt32 :=
  let bTag := a.exprTag bodyId
  if bTag == etagSort then
    -- Type of `Sort u` is `Sort (u + 1)`, which is NEVER `Sort 0` (`Prop`)!
    pwCodeNever
  else if bTag == etagForallE then
    let bpw := a.exprPwCode bodyId
    if pwCodeValid bpw then bpw else pwCodeUnknown
  else if bTag == etagBVar && a.exprArg0 bodyId == (0 : UInt32) && a.exprTag domId == etagSort then
    a.lvlZeronessPwCode (a.exprArg0 domId)
  else pwCodeUnknown

def inferScratchLamPwCode (a : ConIxArena) (domId bodyId : ExprId) : UInt32 :=
  let bTag := a.exprTag bodyId
  if bTag == etagLam then
    let bpw := a.exprPwCode bodyId
    if pwCodeValid bpw then bpw else pwCodeUnknown
  else if a.exprIsProofFast bodyId then pwCodeAlways
  else if bTag == etagBVar && a.exprArg0 bodyId == (0 : UInt32) then
    if a.exprTag domId == etagSort then pwCodeNever
    else pwCodeUnknown
  else if isNatTag bTag || bTag == etagStrLit || bTag == etagSort then pwCodeNever
  else pwCodeUnknown

/-! ### Materializing `ParsedV6Dag` into `EnvExprSoA` (Phase A) or `ScratchExprSoA` (Phase B) -/

def buildAppSpineEnvLoop (dag : ParsedV6Dag) (sOff : Nat) (nodeIds : Array ExprId) :
    Nat → Nat → ConIxEnv → ExprId → ConIxEnv × ExprId
  | 0, _, env, acc => (env, acc)
  | rem + 1, j, env, acc =>
    let argNode := (dag.resolvedIds.getD (sOff + j) 0).toNat
    let argId := nodeIds.getD argNode nullHandle
    if argId == nullHandle then (env, fallbackSentinel32)
    else
      let (env1, acc1) := env.mkApp acc argId
      if isSentinel32 acc1 then (env1, acc1)
      else buildAppSpineEnvLoop dag sOff nodeIds rem (j + 1) env1 acc1

/-- Deduce `pwCode8` for binder `j` inside a fused `ALL`/`LAM` spine `[t_0, ..., t_{k-1}, body]`
by checking both immediate `body` and (when `body` is a `BVar`) the enclosing binder domain! -/
def inferSpineBinderPwEnv (isLam : Bool) (env : ConIxEnv) (dag : ParsedV6Dag) (sOff k : Nat)
    (nodeIds : Array ExprId) (domId bodyId : ExprId) : UInt32 :=
  let direct :=
    if isLam then inferEnvLamPwCode env domId bodyId
    else inferEnvBinderPwCode env domId bodyId
  if pwCodeValid direct then direct
  else if !isLam && infoTag (env.exprs.infoAt bodyId) == etagBVar then
    let bv := (env.exprs.arg0At bodyId).toNat
    if Nat.blt bv k then
      let refSlot := k - 1 - bv
      let refDom := nodeIds.getD (dag.resolvedIds.getD (sOff + refSlot) 0).toNat nullHandle
      if infoTag (env.exprs.infoAt refDom) == etagSort then
        let u := (env.exprs.arg0At refDom).toNat
        if env.levels.isAlwaysZeroAt u then pwCodeAlways
        else if env.levels.isNeverZeroAt u then pwCodeNever
        else pwCodeUnknown
      else pwCodeUnknown
    else pwCodeUnknown
  else if isLam && infoTag (env.exprs.infoAt bodyId) == etagBVar && Nat.ble 2 k then
    let bv := (env.exprs.arg0At bodyId).toNat
    if Nat.blt bv k then
      let refSlot := k - 1 - bv
      let refDom := nodeIds.getD (dag.resolvedIds.getD (sOff + refSlot) 0).toNat nullHandle
      if infoTag (env.exprs.infoAt refDom) == etagBVar then
        let bv2 := (env.exprs.arg0At refDom).toNat
        if Nat.blt bv2 refSlot then
          let tySlot := refSlot - 1 - bv2
          let tyDom := nodeIds.getD (dag.resolvedIds.getD (sOff + tySlot) 0).toNat nullHandle
          if infoTag (env.exprs.infoAt tyDom) == etagSort &&
             env.levels.isAlwaysZeroAt (env.exprs.arg0At tyDom).toNat then pwCodeAlways
          else pwCodeUnknown
        else pwCodeUnknown
      else pwCodeUnknown
    else pwCodeUnknown
  else pwCodeUnknown

def inferSpineBinderPwScratch (isLam : Bool) (a : ConIxArena) (dag : ParsedV6Dag) (sOff k : Nat)
    (nodeIds : Array ExprId) (domId bodyId : ExprId) : UInt32 :=
  let direct :=
    if isLam then inferScratchLamPwCode a domId bodyId
    else inferScratchBinderPwCode a domId bodyId
  if pwCodeValid direct then direct
  else if !isLam && a.exprTag bodyId == etagBVar then
    let bv := (a.exprArg0 bodyId).toNat
    if Nat.blt bv k then
      let refSlot := k - 1 - bv
      let refDom := nodeIds.getD (dag.resolvedIds.getD (sOff + refSlot) 0).toNat nullHandle
      if a.exprTag refDom == etagSort then a.lvlZeronessPwCode (a.exprArg0 refDom)
      else pwCodeUnknown
    else pwCodeUnknown
  else if isLam && a.exprTag bodyId == etagBVar && Nat.ble 2 k then
    let bv := (a.exprArg0 bodyId).toNat
    if Nat.blt bv k then
      let refSlot := k - 1 - bv
      let refDom := nodeIds.getD (dag.resolvedIds.getD (sOff + refSlot) 0).toNat nullHandle
      if a.exprTag refDom == etagBVar then
        let bv2 := (a.exprArg0 refDom).toNat
        if Nat.blt bv2 refSlot then
          let tySlot := refSlot - 1 - bv2
          let tyDom := nodeIds.getD (dag.resolvedIds.getD (sOff + tySlot) 0).toNat nullHandle
          if a.exprTag tyDom == etagSort && a.lvlIsAlwaysZero (a.exprArg0 tyDom) then pwCodeAlways
          else pwCodeUnknown
        else pwCodeUnknown
      else pwCodeUnknown
    else pwCodeUnknown
  else pwCodeUnknown

def buildBinderSpineEnvLoop (isLam : Bool) (dag : ParsedV6Dag) (sOff k : Nat) (nodeIds : Array ExprId) :
    Nat → ConIxEnv → ExprId → ConIxEnv × ExprId
  | 0, env, acc => (env, acc)
  | j + 1, env, acc =>
    let domNode := (dag.resolvedIds.getD (sOff + j) 0).toNat
    let domId := nodeIds.getD domNode nullHandle
    if domId == nullHandle then (env, fallbackSentinel32)
    else
      let pw := inferSpineBinderPwEnv isLam env dag sOff k nodeIds domId acc
      let (env1, acc1) :=
        if isLam then env.mkLam domId acc pw
        else env.mkForallE domId acc pw
      if isSentinel32 acc1 then (env1, acc1)
      else buildBinderSpineEnvLoop isLam dag sOff k nodeIds j env1 acc1

def gatherIxeDagUnivsLoop (dag : ParsedV6Dag) (univIds : Array UInt32) (lSt : Nat) :
    Nat → Nat → Array LevelId → Bool × Array LevelId
  | 0, _, acc => (true, acc)
  | r + 1, j, acc =>
    if !Nat.blt (lSt + j) dag.lvlArgs.size then (false, acc)
    else
      let uIdx := (dag.lvlArgs.getD (lSt + j) 0).toNat
      if !Nat.blt uIdx univIds.size then (false, acc)
      else gatherIxeDagUnivsLoop dag univIds lSt r (j + 1) (acc.push (univIds.getD uIdx 0))

def materializeOneDagNodeToEnv (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (i : Nat)
    (env : ConIxEnv) (out : Array ExprId) : Bool × ConIxEnv × ExprId :=
  let op := dag.nodeOp.getD i 0
  let a0 := dag.nodeAux0.getD i 0
  let a1 := dag.nodeAux1.getD i 0
  let sOff := (dag.nodeSlotOff.getD i 0).toNat
  let sLen := (dag.nodeSlotLen.getD i 0).toNat
  if op == (0x0 : UInt32) then
    if !Nat.blt a0.toNat univIds.size then (false, env, nullHandle)
    else
      let (e1, id) := env.mkSort (univIds.getD a0.toNat 0)
      (!isSentinel32 id, e1, id)
  else if op == (0x1 : UInt32) then
    let (e1, id) := env.mkBVar a0
    (!isSentinel32 id, e1, id)
  else if op == (0x2 : UInt32) then
    let cid := refCids.getD a0.toNat notFound32
    if cid == notFound32 then (false, env, nullHandle)
    else
      let lSt := lvlSliceStart a1
      let lLn := lvlSliceLen a1
      let (okU, us) := gatherIxeDagUnivsLoop dag univIds lSt lLn 0 (emptyU32 lLn)
      if !okU then (false, env, nullHandle)
      else
        let (e1, id) := env.mkConst cid us
        (!isSentinel32 id, e1, id)
  else if op == (0x4 : UInt32) then
    let scid := refCids.getD a0.toNat notFound32
    let subN := (dag.resolvedIds.getD sOff 0).toNat
    let subId := out.getD subN nullHandle
    if scid == notFound32 || subId == nullHandle then (false, env, nullHandle)
    else
      let (e1, id) := env.mkProj scid a1 subId
      (!isSentinel32 id, e1, id)
  else if op == (0x5 : UInt32) then
    let bRank := (strBlobRanks.getD a0.toNat notFound32).toNat
    let (okB, bOff, bLen, _) := ixeBlobSpanAt bs ix bRank
    if !okB then (false, env, nullHandle)
    else
      let (e1, id) := env.mkStrLit (bsSliceU8 bs bOff bLen)
      (!isSentinel32 id, e1, id)
  else if op == (0x6 : UInt32) then
    let v := dag.natImmPool.getD a0.toNat 0
    let (e1, id) := env.mkNatLit v
    (!isSentinel32 id, e1, id)
  else if op == (0x7 : UInt32) then
    let bRank := (natBlobRanks.getD a0.toNat notFound32).toNat
    let (okB, bOff, bLen, _) := ixeBlobSpanAt bs ix bRank
    if !okB then (false, env, nullHandle)
    else
      let (okN, v) := decodeBigNatV6Slice bs bOff bLen
      if !okN then (false, env, nullHandle)
      else
        let (e1, id) := env.mkNatLit v
        (!isSentinel32 id, e1, id)
  else if op == (0x8 : UInt32) then
    let fnN := (dag.resolvedIds.getD sOff 0).toNat
    let fnId := out.getD fnN nullHandle
    if fnId == nullHandle then (false, env, nullHandle)
    else
      let (e1, id) := buildAppSpineEnvLoop dag sOff out (sLen - 1) 1 env fnId
      (!isSentinel32 id, e1, id)
  else if op == (0x9 : UInt32) || op == (0xD : UInt32) then
    let bodyN := (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat
    let bodyId := out.getD bodyN nullHandle
    if bodyId == nullHandle then (false, env, nullHandle)
    else
      let (e1, id) := buildBinderSpineEnvLoop true dag sOff (sLen - 1) out (sLen - 1) env bodyId
      (!isSentinel32 id, e1, id)
  else if op == (0xA : UInt32) || op == (0xE : UInt32) then
    let bodyN := (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat
    let bodyId := out.getD bodyN nullHandle
    if bodyId == nullHandle then (false, env, nullHandle)
    else
      let (e1, id) := buildBinderSpineEnvLoop false dag sOff (sLen - 1) out (sLen - 1) env bodyId
      (!isSentinel32 id, e1, id)
  else if op == (0xB : UInt32) || op == (0xC : UInt32) then
    let tyId := out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle
    let valId := out.getD (dag.resolvedIds.getD (sOff + 1) 0).toNat nullHandle
    let bodyId := out.getD (dag.resolvedIds.getD (sOff + 2) 0).toNat nullHandle
    if tyId == nullHandle || valId == nullHandle || bodyId == nullHandle then (false, env, nullHandle)
    else
      let (e1, id) := env.mkLetE tyId valId bodyId
      (!isSentinel32 id, e1, id)
  else (false, env, nullHandle)

def materializeDagToEnvLoop (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (marks : Array UInt8) :
    Nat → Nat → ConIxEnv → Array ExprId → Bool × ConIxEnv × Array ExprId
  | 0, _, env, out => (true, env, out)
  | rem + 1, i, env, out =>
    if Nat.ble dag.nodeOp.size i then (true, env, out)
    else if marks.getD i (0 : UInt8) == (0 : UInt8) then
      materializeDagToEnvLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks
        rem (i + 1) env (out.push nullHandle)
    else
      let (ok, env1, eid) :=
        materializeOneDagNodeToEnv bs ix dag refCids natBlobRanks strBlobRanks univIds i env out
      if !ok then (false, env1, out)
      else
        materializeDagToEnvLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks
          rem (i + 1) env1 (out.push eid)

/-! ### Lazy Phase-B Scratch Materializer (`ScratchExprSoA`, ZERO `PhaseA` Writes!) -/

def buildAppSpineScratchLoop (dag : ParsedV6Dag) (sOff : Nat) (nodeIds : Array ExprId)
    (epoch : UInt32) : Nat → Nat → ConIxArena → ExprId → ConIxArena × ExprId
  | 0, _, a, acc => (a, acc)
  | rem + 1, j, a, acc =>
    let argNode := (dag.resolvedIds.getD (sOff + j) 0).toNat
    let argId := nodeIds.getD argNode nullHandle
    if argId == nullHandle then (a, fallbackSentinel32)
    else
      let (a1, acc1) := a.mkApp acc argId epoch
      if isSentinel32 acc1 then (a1, acc1)
      else buildAppSpineScratchLoop dag sOff nodeIds epoch rem (j + 1) a1 acc1

def buildBinderSpineScratchLoop (isLam : Bool) (dag : ParsedV6Dag) (sOff k : Nat)
    (nodeIds : Array ExprId) (epoch : UInt32) :
    Nat → ConIxArena → ExprId → ConIxArena × ExprId
  | 0, a, acc => (a, acc)
  | j + 1, a, acc =>
    let domNode := (dag.resolvedIds.getD (sOff + j) 0).toNat
    let domId := nodeIds.getD domNode nullHandle
    if domId == nullHandle then (a, fallbackSentinel32)
    else
      let pw := inferSpineBinderPwScratch isLam a dag sOff k nodeIds domId acc
      let (a1, acc1) :=
        if isLam then a.mkLam domId acc pw epoch
        else a.mkForallE domId acc pw epoch
      if isSentinel32 acc1 then (a1, acc1)
      else buildBinderSpineScratchLoop isLam dag sOff k nodeIds epoch j a1 acc1

def materializeOneDagNodeToScratch (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (epoch : UInt32) (i : Nat)
    (a : ConIxArena) (out : Array ExprId) : Bool × ConIxArena × ExprId :=
  let op := dag.nodeOp.getD i 0
  let a0 := dag.nodeAux0.getD i 0
  let a1 := dag.nodeAux1.getD i 0
  let sOff := (dag.nodeSlotOff.getD i 0).toNat
  let sLen := (dag.nodeSlotLen.getD i 0).toNat
  if op == (0x0 : UInt32) then
    if !Nat.blt a0.toNat univIds.size then (false, a, nullHandle)
    else
      let (a1', id) := a.mkSort (univIds.getD a0.toNat 0) epoch
      (!isSentinel32 id, a1', id)
  else if op == (0x1 : UInt32) then
    let (a1', id) := a.mkBVar a0 epoch
    (!isSentinel32 id, a1', id)
  else if op == (0x2 : UInt32) then
    let cid := refCids.getD a0.toNat notFound32
    if cid == notFound32 then (false, a, nullHandle)
    else
      let lSt := lvlSliceStart a1
      let lLn := lvlSliceLen a1
      let (okU, us) := gatherIxeDagUnivsLoop dag univIds lSt lLn 0 (emptyU32 lLn)
      if !okU then (false, a, nullHandle)
      else
        let (a1', id) := a.mkConst cid us epoch
        (!isSentinel32 id, a1', id)
  else if op == (0x4 : UInt32) then
    let scid := refCids.getD a0.toNat notFound32
    let subId := out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle
    if scid == notFound32 || subId == nullHandle then (false, a, nullHandle)
    else
      let (a1', id) := a.mkProj scid a1 subId epoch
      (!isSentinel32 id, a1', id)
  else if op == (0x5 : UInt32) then
    let bRank := (strBlobRanks.getD a0.toNat notFound32).toNat
    let (okB, bOff, bLen, _) := ixeBlobSpanAt bs ix bRank
    if !okB then (false, a, nullHandle)
    else
      let (a1', id) := a.mkStrLit (bsSliceU8 bs bOff bLen) epoch
      (!isSentinel32 id, a1', id)
  else if op == (0x6 : UInt32) then
    let v := dag.natImmPool.getD a0.toNat 0
    let (a1', id) := a.mkNatLit v epoch
    (!isSentinel32 id, a1', id)
  else if op == (0x7 : UInt32) then
    let bRank := (natBlobRanks.getD a0.toNat notFound32).toNat
    let (okB, bOff, bLen, _) := ixeBlobSpanAt bs ix bRank
    if !okB then (false, a, nullHandle)
    else
      let (okN, v) := decodeBigNatV6Slice bs bOff bLen
      if !okN then (false, a, nullHandle)
      else
        let (a1', id) := a.mkNatLit v epoch
        (!isSentinel32 id, a1', id)
  else if op == (0x8 : UInt32) then
    let fnId := out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle
    if fnId == nullHandle then (false, a, nullHandle)
    else
      let (a1', id) := buildAppSpineScratchLoop dag sOff out epoch (sLen - 1) 1 a fnId
      (!isSentinel32 id, a1', id)
  else if op == (0x9 : UInt32) || op == (0xD : UInt32) then
    let bodyId := out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle
    if bodyId == nullHandle then (false, a, nullHandle)
    else
      let (a1', id) := buildBinderSpineScratchLoop true dag sOff (sLen - 1) out epoch (sLen - 1) a bodyId
      (!isSentinel32 id, a1', id)
  else if op == (0xA : UInt32) || op == (0xE : UInt32) then
    let bodyId := out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle
    if bodyId == nullHandle then (false, a, nullHandle)
    else
      let (a1', id) := buildBinderSpineScratchLoop false dag sOff (sLen - 1) out epoch (sLen - 1) a bodyId
      (!isSentinel32 id, a1', id)
  else if op == (0xB : UInt32) || op == (0xC : UInt32) then
    let tyId := out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle
    let valId := out.getD (dag.resolvedIds.getD (sOff + 1) 0).toNat nullHandle
    let bodyId := out.getD (dag.resolvedIds.getD (sOff + 2) 0).toNat nullHandle
    if tyId == nullHandle || valId == nullHandle || bodyId == nullHandle then (false, a, nullHandle)
    else
      let (a1', id) := a.mkLetE tyId valId bodyId epoch
      (!isSentinel32 id, a1', id)
  else (false, a, nullHandle)

def materializeDagToScratchLoop (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (marks : Array UInt8)
    (epoch : UInt32) :
    Nat → Nat → ConIxArena → Array ExprId → Bool × ConIxArena × Array ExprId
  | 0, _, a, out => (true, a, out)
  | rem + 1, i, a, out =>
    if Nat.ble dag.nodeOp.size i then (true, a, out)
    else if marks.getD i (0 : UInt8) == (0 : UInt8) then
      materializeDagToScratchLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks epoch
        rem (i + 1) a (out.push nullHandle)
    else
      let (ok, a', eid) :=
        materializeOneDagNodeToScratch bs ix dag refCids natBlobRanks strBlobRanks univIds epoch i a out
      if !ok then (false, a', out)
      else
        materializeDagToScratchLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks epoch
          rem (i + 1) a' (out.push eid)

/-! ## Complete `.ixe` v6 Phase-A Loader & Phase-B Lazy Proof Reader -/

/-- Loaded `.ixe` v6 Phase-A state (kept read-only in Phase B alongside `ConIxEnv`). -/
structure IxeV6LoadResult where
  ok          : Bool := false
  status      : UInt32 := 1  -- `0 = ACCEPT, 1 = REJECT, 2 = DECLINE`
  env         : ConIxEnv := default
  index       : IxeV6Index := {}
  rankToCid   : Array ConstId := #[]
  perm        : Array UInt32 := #[]
  nativeCtx   : FinalHEnv .anon := FinalHEnv.empty 16 false
  nativeLimit : Nat := 0
  nativeTrie  : FinalTrie .anon := KeyTrie.empty
  deriving Inhabited

def mkIxeFailRes (status : UInt32) : IxeV6LoadResult :=
  ⟨false, status, default, {}, #[], #[], FinalHEnv.empty 16 false, 0, KeyTrie.empty⟩

def resolveRefAddrsToCidsLoop (bs : Array UInt8) (ix : IxeV6Index) (rankToCid : Array ConstId)
    (endPos : Nat) : Nat → Nat → Array ConstId → Bool × Nat × Array ConstId
  | 0, pos, acc => (true, pos, acc)
  | rem + 1, pos, acc =>
    if !Nat.ble (pos + 64) endPos then (false, pos, acc)
    else
      let rk := lookupAddrRankInIdx bs ix.constsIdx pos
      if rk == notFound32 then (false, pos, acc)
      else
        let cid := rankToCid.getD rk.toNat notFound32
        if cid == notFound32 then (false, pos, acc)
        else resolveRefAddrsToCidsLoop bs ix rankToCid endPos rem (pos + 64) (acc.push cid)

def resolveBlobAddrsLoop (bs : Array UInt8) (ix : IxeV6Index) (endPos : Nat) :
    Nat → Nat → Array UInt32 → Bool × Nat × Array UInt32
  | 0, pos, acc => (true, pos, acc)
  | rem + 1, pos, acc =>
    if !Nat.ble (pos + 64) endPos then (false, pos, acc)
    else
      let rk := lookupAddrRankInIdx bs ix.blobsIdx pos
      if rk == notFound32 then (false, pos, acc)
      else resolveBlobAddrsLoop bs ix endPos rem (pos + 64) (acc.push rk)

/-- Exact fail-closed depth bound check for `EnvLevelSoA` (`< 200 < 256 = lvlFuel`). -/
def envLvlDepthOk (lvls : EnvLevelSoA) : Nat → LevelId → Bool
  | 0, _ => false
  | fuel + 1, u =>
    let t := lvls.tagAt u.toNat
    if t == ltagZero || t == ltagParam then true
    else if t == ltagSucc then envLvlDepthOk lvls fuel (lvls.arg0At u.toNat)
    else if t == ltagMax || t == ltagIMax then
      envLvlDepthOk lvls fuel (lvls.arg0At u.toNat) && envLvlDepthOk lvls fuel (lvls.arg1At u.toNat)
    else false

/-- Exact fail-closed depth bound check for `ConIxArena` levels (`< 200 < 256 = lvlFuel`). -/
def arenaLvlDepthOk (a : ConIxArena) : Nat → LevelId → Bool
  | 0, _ => false
  | fuel + 1, u =>
    let t := a.lvlTag u
    if t == ltagZero || t == ltagParam then true
    else if t == ltagSucc then arenaLvlDepthOk a fuel (a.lvlArg0 u)
    else if t == ltagMax || t == ltagIMax then
      arenaLvlDepthOk a fuel (a.lvlArg0 u) && arenaLvlDepthOk a fuel (a.lvlArg1 u)
    else false

/-- Exact fail-closed DAG AST depth bound check for `ConIxArena` expressions (`< 2048 < 4096 = exprFuel`),
computed in `O(DAG)` over `ParsedV6Dag` nodes (`nodeDepths[i]`). -/
def checkDagExprDepthOk (dag : ParsedV6Dag) (marks : Array UInt8) (maxDepth : UInt32 := 2048) : Bool :=
  let rec go : Nat → Nat → Array UInt32 → Bool
    | 0, _, _ => true
    | rem + 1, i, ds =>
      if Nat.ble dag.nodeOp.size i then true
      else if marks.getD i (0 : UInt8) == (0 : UInt8) then
        go rem (i + 1) (ds.push (0 : UInt32))
      else
        let op := dag.nodeOp.getD i 0
        let sOff := (dag.nodeSlotOff.getD i 0).toNat
        let sLen := (dag.nodeSlotLen.getD i 0).toNat
        let d : UInt32 :=
          if op == (0x0 : UInt32) || op == (0x1 : UInt32) || op == (0x2 : UInt32) ||
             op == (0x5 : UInt32) || op == (0x6 : UInt32) || op == (0x7 : UInt32) then
            (1 : UInt32)
          else if op == (0x4 : UInt32) then
            let subN := (dag.resolvedIds.getD sOff 0).toNat
            ds.getD subN 0 + (1 : UInt32)
          else if op == (0x8 : UInt32) || op == (0x9 : UInt32) || op == (0xD : UInt32) ||
                  op == (0xA : UInt32) || op == (0xE : UInt32) then
            -- `sLen` slots form a spine of `sLen - 1` nested `app`/`lam`/`forallE` constructors!
            let rec maxSlots : Nat → Nat → UInt32 → UInt32
              | 0, _, acc => acc
              | r + 1, j, acc =>
                let cn := (dag.resolvedIds.getD (sOff + j) 0).toNat
                maxSlots r (j + 1) (u32Max acc (ds.getD cn 0))
            if Nat.ble sLen 1 || Nat.blt maxDepth.toNat sLen then maxDepth + (1 : UInt32)
            else maxSlots sLen 0 (0 : UInt32) + UInt32.ofNat (sLen - 1)
          else if op == (0xB : UInt32) || op == (0xC : UInt32) then
            let d0 := ds.getD (dag.resolvedIds.getD sOff 0).toNat 0
            let d1 := ds.getD (dag.resolvedIds.getD (sOff + 1) 0).toNat 0
            let d2 := ds.getD (dag.resolvedIds.getD (sOff + 2) 0).toNat 0
            u32Max d0 (u32Max d1 d2) + (1 : UInt32)
          else maxDepth + (1 : UInt32)
        if u32Lt maxDepth d then false
        else go rem (i + 1) (ds.push d)
  go dag.nodeOp.size 0 (emptyU32 dag.nodeOp.size)

def readUnivsEnvLoop (bs : Array UInt8) (endPos numLvls : Nat) :
    Nat → Nat → EnvLevelSoA → Array LevelId → Bool × Nat × EnvLevelSoA × Array LevelId
  | 0, pos, lvls, acc => (true, pos, lvls, acc)
  | rem + 1, pos, lvls, acc =>
    let (ok, p1, lvls1, u) := readUnivToEnv bs endPos numLvls 64 pos lvls
    if !ok || !envLvlDepthOk lvls1 200 u then (false, p1, lvls1, acc)
    else readUnivsEnvLoop bs endPos numLvls rem p1 lvls1 (acc.push u)

def readUnivsScratchLoop (bs : Array UInt8) (endPos numLvls : Nat) (epoch : UInt32) :
    Nat → Nat → ConIxArena → Array LevelId → Bool × Nat × ConIxArena × Array LevelId
  | 0, pos, a, acc => (true, pos, a, acc)
  | rem + 1, pos, a, acc =>
    let (ok, p1, a1, u) := readUnivToScratch bs endPos numLvls epoch 64 pos a
    if !ok || !arenaLvlDepthOk a1 200 u then (false, p1, a1, acc)
    else readUnivsScratchLoop bs endPos numLvls epoch rem p1 a1 (acc.push u)

/-- Parse `§4 names` (`SEC_NAMES = 0x14`) parent-rank groups into per-rank `nsGroup`s. -/
def computeIxeNameGroupsLoop (bs : Array UInt8) (base nc : Nat) :
    Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble nc i then acc
    else
      let pr := (bsReadU32LE bs bs.size (base + i * 4)).2
      let ng := hashToNsGroup23 (mixHash32 (0x4E414D45 : UInt32) pr)
      computeIxeNameGroupsLoop bs base nc rem (i + 1) (acc.push ng)

/-- Assign dense `ConstId`s to all `nc` constants in `§2i`:
role-bound constants receive their pinned `ConstId` (`0..49`), all others receive
`cidFirstUser (64) + k`. -/
def assignRankCidsLoop (bs : Array UInt8) (ix : IxeV6Index) (rt : RoleTableV6Parsed) (nc : Nat) :
    Nat → Nat → UInt32 → Array ConstId → Array ConstId
  | 0, _, _, acc => acc
  | rem + 1, r, nextUser, acc =>
    if Nat.ble nc r then acc
    else
      let rec findRole : Nat → Nat → ConstId
        | 0, _ => notFound32
        | k + 1, s =>
          if rt.boundPresent.getD s (0 : UInt8) != (0 : UInt8) then
            let aOff := (rt.boundAddrOff.getD s 0).toNat
            if bsCmpAddr64 bs bs (ix.constsIdx.off + r * 64) aOff == (1 : UInt32) then
              roleSlotV6ToPinnedCid s
            else findRole k (s + 1)
          else findRole k (s + 1)
      let pinned := if rt.ok then findRole 112 0 else notFound32
      if pinned != notFound32 then
        assignRankCidsLoop bs ix rt nc rem (r + 1) nextUser (acc.push pinned)
      else
        assignRankCidsLoop bs ix rt nc rem (r + 1) (nextUser + (1 : UInt32)) (acc.push nextUser)

/-- Synchronized Phase-A native certification state for `.ixe` v6 `axio`/`quot` validation
(`P0-1`: NEVER install unvalidated axioms/quotients/recursors/inductives or route them to
Phase-B `checkTypeOnlyNativeFallback`!). -/
structure IxeV6PhaseAState where
  status      : UInt32
  env         : ConIxEnv
  taskNs      : Array UInt32
  capsSnap    : UInt32
  nativeCtx   : FinalHEnv .anon
  nativeLimit : Nat
  nativeTrie  : FinalTrie .anon
  nativeCache : CheckCache .anon
  nativeLC    : LiftCache .anon
  nativeUC    : UnliftCache .anon
  keyToCid    : KeyTrie .anon ConstId

def rejectIxeSt (st : IxeV6PhaseAState) : IxeV6PhaseAState := { st with status := 1 }
def declineIxeSt (st : IxeV6PhaseAState) : IxeV6PhaseAState := { st with status := 2 }
def rejectIxeStEnv (st : IxeV6PhaseAState) (e : ConIxEnv) : IxeV6PhaseAState := { st with status := 1, env := e }

@[noinline] def IxeV6PhaseAState.mkInit (nc : Nat) : IxeV6PhaseAState :=
  let smallInit := Nat.ble nc 8
  let env0 :=
    if smallInit then ConIxEnv.empty 16 32
    else ConIxEnv.empty (natMax 128 (nc + 64)) (natMax 256 (nc * 8))
  let ctxCap := if smallInit then 16 else FinalHEnv.nextPow2Loop 26 (nc * 2 + 16) 256
  let cCap := if smallInit then 16 else 128
  let cCap2 := if smallInit then 16 else 256
  let cCap3 := if smallInit then 16 else 64
  { status      := 0
    env         := env0
    taskNs      := emptyU32 nc
    capsSnap    := 0
    nativeCtx   := FinalHEnv.empty ctxCap false
    nativeLimit := 0
    nativeTrie  := KeyTrie.empty
    nativeCache := CheckCache.empty cCap cCap2 cCap2 cCap3
    nativeLC    := LiftCache.empty cCap
    nativeUC    := UnliftCache.empty cCap
    keyToCid    := KeyTrie.empty }

@[inline] def mkEnvMaxExactIxe (el : EnvLevelSoA) (u v : LevelId) : EnvLevelSoA × LevelId :=
  let fu := el.flagsAt u.toNat
  let fv := el.flagsAt v.toNat
  let fl := ((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)
  el.internRaw ltagMax u v fl

@[inline] def mkEnvIMaxExactIxe (el : EnvLevelSoA) (u v : LevelId) : EnvLevelSoA × LevelId :=
  let fu := el.flagsAt u.toNat
  let fv := el.flagsAt v.toNat
  let fl := ((fu ||| fv) &&& lflagHasParam) ||| (fv &&& (lflagAlwaysZero ||| lflagNeverZero))
  el.internRaw ltagIMax u v fl

def internIxeLvlToEnv (el : EnvLevelSoA) (numLvls : Nat) : Level → EnvLevelSoA × LevelId
  | .zero => (el, (0 : UInt32))
  | .succ u =>
    let (el1, uId) := internIxeLvlToEnv el numLvls u
    if isSentinel32 uId then (el1, uId) else el1.mkSucc uId
  | .max u v =>
    let (el1, uId) := internIxeLvlToEnv el numLvls u
    if isSentinel32 uId then (el1, uId)
    else
      let (el2, vId) := internIxeLvlToEnv el1 numLvls v
      if isSentinel32 vId then (el2, vId) else mkEnvMaxExactIxe el2 uId vId
  | .imax u v =>
    let (el1, uId) := internIxeLvlToEnv el numLvls u
    if isSentinel32 uId then (el1, uId)
    else
      let (el2, vId) := internIxeLvlToEnv el1 numLvls v
      if isSentinel32 vId then (el2, vId) else mkEnvIMaxExactIxe el2 uId vId
  | .param p =>
    if !Nat.blt p numLvls || Nat.ble 65536 p then (el, fallbackSentinel32)
    else el.mkParam (UInt32.ofNat p)

def encodeIxePwCode (numLvls : Nat) (pw : PropWhen) : UInt32 :=
  match pw.toList? with
  | none => pwCodeNever
  | some [] => pwCodeAlways
  | some [p] =>
    if Nat.blt p numLvls && Nat.blt p 65536 then pwCodeOfOne (UInt32.ofNat p) else pwCodeOverflow
  | some [p, q] =>
    if Nat.blt p numLvls && Nat.blt q numLvls && Nat.blt p 65536 && Nat.blt q 65536 then
      pwCodeOfTwo (UInt32.ofNat p) (UInt32.ofNat q)
    else pwCodeOverflow
  | some _ => pwCodeOverflow

def internIxeHExprToEnvGo (keyToCid : KeyTrie .anon ConstId) (numLvls : Nat) :
    Nat → HExpr .anon → ConIxEnv → Nat → Bool × ConIxEnv × ExprId × Nat
  | 0, _, env, _ => (false, env, nullHandle, 0)
  | fuel + 1, e, env, budget =>
    if Nat.beq budget 0 then (false, env, nullHandle, 0)
    else
      let b0 := budget - 1
      match e with
      | .bvar _ _ i =>
        if !Nat.blt i 0x100000000 then (false, env, nullHandle, b0)
        else
          let (e1, id) := env.mkBVar (UInt32.ofNat i)
          (!isSentinel32 id, e1, id, b0)
      | .fvar _ _ _ _ => (false, env, nullHandle, b0)
      | .sort _ _ u =>
        let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
        let (l1, uid) := internIxeLvlToEnv levels numLvls u
        let env1 : ConIxEnv := ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
        if isSentinel32 uid then (false, env1, nullHandle, b0)
        else
          let (e1, id) := env1.mkSort uid
          (!isSentinel32 id, e1, id, b0)
      | .const _ _ k us =>
        match keyToCid.find? k with
        | none => (false, env, nullHandle, b0)
        | some cid =>
          let rec gatherUs : List Level → EnvLevelSoA → Array LevelId → Bool × EnvLevelSoA × Array LevelId
            | [], el, acc => (true, el, acc)
            | u :: rest, el, acc =>
              let (el1, uid) := internIxeLvlToEnv el numLvls u
              if isSentinel32 uid then (false, el1, acc)
              else gatherUs rest el1 (acc.push uid)
          let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
          let (okU, l1, uIds) := gatherUs us levels (emptyU32 us.length)
          let env1 : ConIxEnv := ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
          if !okU then (false, env1, nullHandle, b0)
          else
            let (e1, id) := env1.mkConst cid uIds
            (!isSentinel32 id, e1, id, b0)
      | .app _ _ f a =>
        let (ok1, e1, fid, b1) := internIxeHExprToEnvGo keyToCid numLvls fuel f env b0
        if !ok1 then (false, e1, nullHandle, b1)
        else
          let (ok2, e2, aid, b2) := internIxeHExprToEnvGo keyToCid numLvls fuel a e1 b1
          if !ok2 then (false, e2, nullHandle, b2)
          else
            let (e3, id) := e2.mkApp fid aid
            (!isSentinel32 id, e3, id, b2)
      | .lam _ _ ty bd bm =>
        let pw := encodeIxePwCode numLvls bm.pw
        if !pwCodeValid pw then (false, env, nullHandle, b0)
        else
        let (ok1, e1, tid, b1) := internIxeHExprToEnvGo keyToCid numLvls fuel ty env b0
        if !ok1 then (false, e1, nullHandle, b1)
        else
          let (ok2, e2, bid, b2) := internIxeHExprToEnvGo keyToCid numLvls fuel bd e1 b1
          if !ok2 then (false, e2, nullHandle, b2)
          else
            let (e3, id) := e2.mkLam tid bid pw
            (!isSentinel32 id, e3, id, b2)
      | .forallE _ _ ty bd bm =>
        let pw := encodeIxePwCode numLvls bm.pw
        if !pwCodeValid pw then (false, env, nullHandle, b0)
        else
        let (ok1, e1, tid, b1) := internIxeHExprToEnvGo keyToCid numLvls fuel ty env b0
        if !ok1 then (false, e1, nullHandle, b1)
        else
          let (ok2, e2, bid, b2) := internIxeHExprToEnvGo keyToCid numLvls fuel bd e1 b1
          if !ok2 then (false, e2, nullHandle, b2)
          else
            let (e3, id) := e2.mkForallE tid bid pw
            (!isSentinel32 id, e3, id, b2)
      | .letE _ _ _ _ _ _ => (false, env, nullHandle, b0)
      | .lit _ _ (.natVal n) =>
        let (e1, id) := env.mkNatLit n
        (!isSentinel32 id, e1, id, b0)
      | .lit _ _ (.strVal s) =>
        let bs := s.toUTF8.data
        if !Nat.blt bs.size 0x100000000 then (false, env, nullHandle, b0)
        else
          let (e1, id) := env.mkStrLit bs
          (!isSentinel32 id, e1, id, b0)
      | .proj _ _ sn i sub =>
        if !Nat.blt i 0x100000000 then (false, env, nullHandle, b0)
        else match keyToCid.find? sn with
        | none => (false, env, nullHandle, b0)
        | some scid =>
          let (ok1, e1, sid, b1) := internIxeHExprToEnvGo keyToCid numLvls fuel sub env b0
          if !ok1 then (false, e1, nullHandle, b1)
          else
            let (e2, id) := e1.mkProj scid (UInt32.ofNat i) sid
            (!isSentinel32 id, e2, id, b1)

@[inline] def internIxeHExprToEnv (keyToCid : KeyTrie .anon ConstId) (numLvls fuel : Nat)
    (e : HExpr .anon) (env : ConIxEnv) : Bool × ConIxEnv × ExprId :=
  let (ok, e1, id, _) := internIxeHExprToEnvGo keyToCid numLvls fuel e env 32768
  (ok, e1, id)

def mkIxeLpListLoop : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc => mkIxeLpListLoop rem (i + 1) (i :: acc)

def ixeReservedNonDefKey (k : Key .anon) : Bool :=
  keyListContainsFO natOpNames k ||
  keyListContainsFO natDivModNames k ||
  keyIsCompilerTrustFO k ||
  keyEqArr k sorryAxName ||
  keyListContainsFO reservedBasisNames k ||
  keyIsProjFnShapeFO k

def ixeQuotKindOfU32 (q : UInt32) : Option QuotKind :=
  if q == (0 : UInt32) then some .type
  else if q == (1 : UInt32) then some .ctor
  else if q == (2 : UInt32) then some .lift
  else if q == (3 : UInt32) then some .ind
  else none

/-- Decode one `ConstantV6` record at `rank` in Phase A:
* `.thm`: materializes ONLY `roots[0]` (type) into `EnvExprSoA`, sets `valOrOff = 0`,
  and records `(proofByteOff = cOff, proofByteLen = cLen)` in `TaskPermSoA` for lazy Phase-B!
* `.opaq`: materializes ONLY `roots[0]` (type), `canUnfold = false`, `valOrOff = 0`,
  records `(cOff, cLen)` in `TaskPermSoA`!
* `.defn`: materializes `roots[0]` (type) and `roots[1]` (value) into `EnvExprSoA`,
  installs with `canUnfold = true`, queues Phase-B check!
* `.axio`: synchronously certifies standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
  via `IxCK.Kernel.Checker.Native` (`checkConstantValCached` + `hStdAxiomOk`/`quotSoundAxiomCanonEqFO`),
  tolerates `sorryAx` without installing, and DECLINES (`status = 2`) non-standard axioms when
  `allowAxioms = false` — NEVER routed to `checkTypeOnlyNativeFallback` (`P0-1`)!
* `.quot`: synchronously certifies via `quotPinHitFO` + `seqInstallBasis .quotK` — NEVER routed to
  `checkTypeOnlyNativeFallback` (`P0-1`)!
* `.recr` / `.muts`: FAILS CLOSED (`status = 1`, REJECT) — NEVER installs unvalidated constructors,
  recursors, or inductive blocks and NEVER routes to `checkTypeOnlyNativeFallback` (`P0-1`)!
* Enforces `param < hdr.numLvls` on EVERY universe expression (`P1-3`)! -/
def loadOneIxeLazy (isThm : Bool) (hdr : V6HdrInfo)
    (cid : ConstId) (key : Key .anon) (lpList : List Nat) (tyId declLim myKey nsGroup : UInt32)
    (tyH : HExpr .anon) (cOff cLen : Nat) (env2 : ConIxEnv) (st : IxeV6PhaseAState) :
    IxeV6PhaseAState :=
  if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH || !hAllLevelParamsDefined lpList tyH ||
     Nat.ble 0x100000000 cOff || Nat.ble 0x100000000 cLen || Nat.ble 0x100000000 (cOff + cLen) then
    rejectIxeStEnv st env2
  else
    let c0 := st.nativeCache.bumpIntern
    let ⟨tyResOk, c0a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit tyH c0
    if !tyResOk then rejectIxeStEnv st env2
    else
      let hasB := HExpr.hasBLP tyH
      let tyAnnRes : Ix.Kernel.CacheRes .anon :=
        if !hasB then .ok tyH c0a
        else annotateCached 1000000 st.nativeCtx false 0 tyH c0a
      match tyAnnRes with
      | .err => rejectIxeStEnv st env2
      | .ok tyA c1 =>
        if !hAllLevelParamsDefined lpList tyA then rejectIxeStEnv st env2
        else
          let (tyRawA, uc1) := hUnliftIfChanged tyH.toExpr tyH tyA st.nativeUC
          let decl : Declaration .anon :=
            if isThm then .thmDecl ⟨key, lpList, tyRawA⟩ (.bvar 0)
            else .opaqueDecl ⟨key, lpList, tyRawA⟩ (.bvar 0)
          if !declAnchorOkFO decl then rejectIxeStEnv st env2
          else
            let (okTeRaw, env2a, tyIdA) :=
              if hasB then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 tyA env2
              else (true, env2, tyId)
            let okTe := okTeRaw && isValidHandle32 tyIdA &&
              env2a.exprs.maskLoAt tyIdA == (0 : UInt32) && env2a.exprs.maskHiAt tyIdA == (0 : UInt32)
            let ckind := if isThm then ckindThm else ckindOpaque
            let fbBit : UInt32 := if okTe then 0 else taskFlagNeedsFallback
            let safeTyId := if okTe then tyIdA else nullHandle
            let tFlags := (if isThm then taskFlagIsThm else taskFlagIsOpaque) ||| taskFlagSrcIxeV6 ||| fbBit
            let env3 := installConstWithMasks env2a cid key ckind hintOpaque false
              hdr.numLvls safeTyId nullHandle 0 0 declLim myKey st.capsSnap
            let tasks' := env3.tasks.pushTask cid declLim st.capsSnap tFlags
              (UInt32.ofNat cOff) (UInt32.ofNat cLen)
            let limit' := st.nativeLimit + 1
            let hci : HConstInfo .anon :=
              if isThm then .thmInfo ⟨key, lpList, tyA⟩ (HExpr.mkBVar 0)
              else .axiomInfo ⟨key, lpList, tyA⟩
            let ci : ConstantInfo .anon :=
              if isThm then .thmInfo ⟨key, lpList, tyRawA⟩ (.bvar 0)
              else .axiomInfo ⟨key, lpList, tyRawA⟩
            let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
            { st with
              env         := { env3 with tasks := tasks' }
              taskNs      := st.taskNs.push nsGroup
              nativeCtx   := ctx'
              nativeLimit := limit'
              nativeTrie  := st.nativeTrie.overlay ci
              nativeCache := c1
              nativeUC    := uc1
              keyToCid    := st.keyToCid.insert key cid }

def loadOneIxeDefn (hdr : V6HdrInfo) (cid : ConstId) (key : Key .anon) (lpList : List Nat)
    (tyId valId declLim myKey nsGroup : UInt32) (tyH valH : HExpr .anon) (cOff cLen : Nat)
    (env2 : ConIxEnv) (st : IxeV6PhaseAState) : IxeV6PhaseAState :=
  if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH || !hAllLevelParamsDefined lpList tyH ||
     !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH || !hAllLevelParamsDefined lpList valH ||
     Nat.ble 0x100000000 cOff || Nat.ble 0x100000000 cLen || Nat.ble 0x100000000 (cOff + cLen) then
    rejectIxeStEnv st env2
  else
    let c0 := st.nativeCache.bumpIntern
    let ⟨tyResOk, c0a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit tyH c0
    if !tyResOk then rejectIxeStEnv st env2
    else
      let hasBT := HExpr.hasBLP tyH
      let tyAnnRes : Ix.Kernel.CacheRes .anon :=
        if !hasBT then .ok tyH c0a
        else annotateCached 1000000 st.nativeCtx false 0 tyH c0a
      match tyAnnRes with
      | .err => rejectIxeStEnv st env2
      | .ok tyA c1 =>
        if !hAllLevelParamsDefined lpList tyA then rejectIxeStEnv st env2
        else
          let ⟨valResOk, c1a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit valH c1
          if !valResOk then rejectIxeStEnv st env2
          else
            let hasBV := HExpr.hasBLP valH
            let valAnnRes : Ix.Kernel.CacheRes .anon :=
              if !hasBV then .ok valH c1a
              else annotateCached 1000000 st.nativeCtx false 0 valH c1a
            match valAnnRes with
            | .err => rejectIxeStEnv st env2
            | .ok valA c2 =>
              if !hAllLevelParamsDefined lpList valA then rejectIxeStEnv st env2
              else
                let (tyRawA, uc1) := hUnliftIfChanged tyH.toExpr tyH tyA st.nativeUC
                let (valRawA, uc2) := hUnliftIfChanged valH.toExpr valH valA uc1
                if !declAnchorOkFO (.defnDecl ⟨key, lpList, tyRawA⟩ valRawA (.regular 1)) then
                  rejectIxeStEnv st env2
                else
                  let (okTeRaw, env2a, tyIdA) :=
                    if hasBT then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 tyA env2
                    else (true, env2, tyId)
                  let okTe := okTeRaw && isValidHandle32 tyIdA &&
                    env2a.exprs.maskLoAt tyIdA == (0 : UInt32) && env2a.exprs.maskHiAt tyIdA == (0 : UInt32)
                  let (okVeRaw, env2b, valIdA) :=
                    if okTe then
                      if hasBV then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 valA env2a
                      else (true, env2a, valId)
                    else (false, env2a, nullHandle)
                  let okVe := okVeRaw && isValidHandle32 valIdA &&
                    env2b.exprs.maskLoAt valIdA == (0 : UInt32) && env2b.exprs.maskHiAt valIdA == (0 : UInt32)
                  let okBoth := okTe && okVe
                  let safeTyId := if okBoth then tyIdA else nullHandle
                  let safeValId := if okBoth then valIdA else nullHandle
                  let fbBit : UInt32 := if okBoth then 0 else taskFlagNeedsFallback
                  let env3 := installConstWithMasks env2b cid key ckindDefn hintRegular okBoth
                    hdr.numLvls safeTyId safeValId 1 0 declLim myKey st.capsSnap
                  let tFlags := taskFlagIsDefn ||| taskFlagSrcIxeV6 ||| fbBit
                  let tasks' := env3.tasks.pushTask cid declLim st.capsSnap tFlags
                    (UInt32.ofNat cOff) (UInt32.ofNat cLen)
                  let limit' := st.nativeLimit + 1
                  let hci : HConstInfo .anon := .defnInfo ⟨key, lpList, tyA⟩ valA (.regular 1)
                  let ci : ConstantInfo .anon := .defnInfo ⟨key, lpList, tyRawA⟩ valRawA (.regular 1)
                  let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                  { st with
                    env         := { env3 with tasks := tasks' }
                    taskNs      := st.taskNs.push nsGroup
                    nativeCtx   := ctx'
                    nativeLimit := limit'
                    nativeTrie  := st.nativeTrie.overlay ci
                    nativeCache := c2
                    nativeUC    := uc2
                    keyToCid    := st.keyToCid.insert key cid }

def installIxeAxio (hdr : V6HdrInfo) (cid : ConstId) (key : Key .anon) (tyId declLim myKey : UInt32)
    (cvA : ConstantVal .anon) (tyH' : HExpr .anon)
    (c1 : CheckCache .anon) (lc1 : LiftCache .anon) (uc1 : UnliftCache .anon)
    (env2 : ConIxEnv) (st : IxeV6PhaseAState) : IxeV6PhaseAState :=
  let (okTe, env2a, tyIdA) :=
    if HExpr.hasBLP tyH' then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 tyH' env2
    else (true, env2, tyId)
  let safeTyId := if okTe then tyIdA else nullHandle
  let env3 := installConstWithMasks env2a cid key ckindAxiom hintOpaque false
    hdr.numLvls safeTyId nullHandle 0 0 declLim myKey st.capsSnap
  let limit' := st.nativeLimit + 1
  let hci : HConstInfo .anon := .axiomInfo ⟨cvA.name, cvA.levelParams, tyH'⟩
  let ci : ConstantInfo .anon := .axiomInfo cvA
  let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
  { st with
    env         := env3
    nativeCtx   := ctx'
    nativeLimit := limit'
    nativeTrie  := st.nativeTrie.overlay ci
    nativeCache := c1
    nativeLC    := lc1
    nativeUC    := uc1
    keyToCid    := st.keyToCid.insert key cid }

def loadOneIxeAxio (hdr : V6HdrInfo) (allowAxioms : Bool) (cid : ConstId) (key : Key .anon)
    (lpList : List Nat) (tyId declLim myKey : UInt32) (tyE : Expr .anon)
    (env1 env2 : ConIxEnv) (st : IxeV6PhaseAState) : IxeV6PhaseAState :=
  let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
  if keyEqArr key quotSoundName then
    if quotSoundAxiomCanonEqFO cvRaw && capsHasQuot st.capsSnap then
      { st with env := env2, keyToCid := st.keyToCid.insert key cid }
    else rejectIxeStEnv st env2
  else
    match checkConstantValCached 1000000 false st.nativeCtx st.nativeLimit
        cvRaw st.nativeCache st.nativeLC st.nativeUC with
    | .error _ => rejectIxeStEnv st env2
    | .ok ⟨cvA, tyH', c1, lc1, uc1⟩ =>
      if hStdAxiomOk st.nativeCtx st.nativeLimit cvA then
        installIxeAxio hdr cid key tyId declLim myKey cvA tyH' c1 lc1 uc1 env2 st
      else if keyEqArr cvA.name propextName || keyEqArr cvA.name choiceName then
        rejectIxeStEnv st env2
      else if keyEqArr cvA.name sorryAxName then
        { st with env := env1, nativeCache := c1, nativeLC := lc1, nativeUC := uc1 }
      else if allowAxioms then
        installIxeAxio hdr cid key tyId declLim myKey cvA tyH' c1 lc1 uc1 env2 st
      else
        { st with status := 2, env := env1 }

def loadOneIxeQuot (hdr : V6HdrInfo) (cid : ConstId) (key : Key .anon)
    (lpList : List Nat) (_tyId declLim myKey : UInt32) (tyE : Expr .anon)
    (env2 : ConIxEnv) (st : IxeV6PhaseAState) : IxeV6PhaseAState :=
  match ixeQuotKindOfU32 hdr.quotKind with
  | none => rejectIxeStEnv st env2
  | some qk =>
    let cv : ConstantVal .anon := ⟨key, lpList, tyE⟩
    if !quotPinHitFO qk cv then rejectIxeStEnv st env2
    else match qk with
      | .type =>
        if !hOptIsEqA (st.nativeCtx.indexedFind? st.nativeLimit eqName) then
          { st with status := 2, env := env2 }
        else
          let st0N : CachedCheckState .anon :=
            ⟨st.nativeCtx, st.nativeLimit, Env.empty, st.nativeTrie,
             st.nativeCache, st.nativeLC, st.nativeUC, DualArena.ofEmpty 32⟩
          match seqInstallBasis st0N .quotK with
          | .error _ => rejectIxeStEnv st env2
          | .ok st1N =>
            let env3 := installConstWithMasks env2 cid key ckindAxiom hintOpaque false
              hdr.numLvls nullHandle nullHandle 0 0 declLim myKey st.capsSnap
            { st with
              env         := env3
              capsSnap    := st.capsSnap ||| capBitQuot
              nativeCtx   := st1N.ctx
              nativeLimit := st1N.limit
              nativeTrie  := st1N.indTrie
              nativeCache := st1N.cache
              nativeLC    := st1N.lc
              nativeUC    := st1N.uc
              keyToCid    := st.keyToCid.insert key cid }
      | .ctor | .lift | .ind | .sound =>
        if !capsHasQuot st.capsSnap then rejectIxeStEnv st env2
        else { st with env := env2, keyToCid := st.keyToCid.insert key cid }

def loadOneIxeConstPhaseA (bs : Array UInt8) (ix : IxeV6Index) (rankToCid : Array ConstId)
    (allowAxioms : Bool) (rank : Nat) (nsGroup : UInt32) (st : IxeV6PhaseAState) :
    IxeV6PhaseAState :=
  let (okSp, cOff, cLen, _) := ixeConstSpanAt bs ix rank
  if !okSp then rejectIxeSt st
  else
    let endPos := cOff + cLen
    let hdr := parseVariantHdrV6 bs endPos cOff
    if !hdr.ok || hdr.isProj || hdr.vkind == (3 : UInt32) || hdr.vkind == (6 : UInt32) ||
       Nat.blt 5 hdr.vkind.toNat then
      rejectIxeSt st
    else if hdr.safety != (1 : UInt32) then
      declineIxeSt st
    else
      let rNR := bsReadTagN0 bs endPos hdr.pos
      let rNN := bsReadTagN0 bs endPos rNR.pos
      let rNS := bsReadTagN0 bs endPos rNN.pos
      let rNU := bsReadTagN0 bs endPos rNS.pos
      let rND := bsReadTagN0 bs endPos rNU.pos
      if !rNR.ok || !rNN.ok || !rNS.ok || !rNU.ok || !rND.ok || Nat.beq rND.val 0 then
        rejectIxeSt st
      else
        let (okRefs, p1, refCids) :=
          resolveRefAddrsToCidsLoop bs ix rankToCid endPos rNR.val rND.pos (emptyU32 rNR.val)
        if !okRefs then rejectIxeSt st
        else
          let (okNats, p2, natRanks) :=
            resolveBlobAddrsLoop bs ix endPos rNN.val p1 (emptyU32 rNN.val)
          if !okNats then rejectIxeSt st
          else
            let (okStrs, p3, strRanks) :=
              resolveBlobAddrsLoop bs ix endPos rNS.val p2 (emptyU32 rNS.val)
            if !okStrs then rejectIxeSt st
            else
              let (okUs, p4, lvls1, univIds) :=
                readUnivsEnvLoop bs endPos hdr.numLvls.toNat rNU.val p3 st.env.levels (emptyU32 rNU.val)
              if !okUs then rejectIxeSt st
              else
                let env1 := { st.env with levels := lvls1 }
                let dag0 := parseNodesV6Loop bs endPos rNR.val rNN.val rNS.val rNU.val rND.val
                  rND.val 0 p4
                  (emptyU32 rND.val) (emptyU32 rND.val) (emptyU32 rND.val)
                  (emptyU32 rND.val) (emptyU32 rND.val) (emptyU8 rND.val)
                  (emptyU32 rND.val) (emptyU32 (rND.val * 2)) (emptyU32 16) (emptyNat 8 0)
                if !dag0.ok then rejectIxeStEnv st env1
                else
                  let (okRts, p5, rootIds) := parseRootsLoop bs endPos rND.val hdr.nRoots dag0.pos (emptyU32 hdr.nRoots)
                  if !okRts || !Nat.beq p5 endPos then rejectIxeStEnv st env1
                  else
                    let dag := { dag0 with rootIds }
                    let cid := rankToCid.getD rank notFound32
                    let (okAddr, addr) := bsReadAddr64 bs bs.size (ix.constsIdx.off + rank * 64)
                    if cid == notFound32 || !okAddr ||
                       cmetaKind (env1.consts.meta0At cid) != ckindEmpty then
                      rejectIxeStEnv st env1
                    else
                      let key : Key .anon := match cidToRole? cid with
                        | some r => .role r
                        | none => .id addr
                      if !Nat.blt st.nativeLimit 1073741823 ||
                         (st.nativeCtx.indexedFind? st.nativeLimit key).isSome then
                        rejectIxeStEnv st env1
                      else
                      let tyNode := rootIds.getD 0 0
                      let valNode := rootIds.getD 1 0
                      let preBad :=
                        if hdr.vkind == (2 : UInt32) then
                          ixeReservedNonDefKey key ||
                          dag.nodeModed.getD tyNode.toNat 0 != (0 : UInt8) ||
                          dag.nodeModed.getD valNode.toNat 0 != (0 : UInt8)
                        else if hdr.vkind == (1 : UInt32) || hdr.vkind == (0 : UInt32) then
                          ixeReservedNonDefKey key
                        else if hdr.vkind == (4 : UInt32) then
                          keyListContainsFO natOpNames key || keyListContainsFO natDivModNames key
                        else false
                      if preBad then rejectIxeStEnv st env1
                      else
                        let marks :=
                          if hdr.vkind == (0 : UInt32) then mkFillU8 dag.nodeOp.size (1 : UInt8)
                          else computeReachableMask dag tyNode
                        if !checkDagExprDepthOk dag marks 2048 then rejectIxeStEnv st env1
                        else
                        let (okM, env2, nodeIds) :=
                          materializeDagToEnvLoop bs ix dag refCids natRanks strRanks univIds marks
                            dag.nodeOp.size 0 env1 (emptyU32 dag.nodeOp.size)
                        if !okM then rejectIxeStEnv st env2
                        else
                          let rec maxDepLoop : Nat → Nat → UInt32 → UInt32
                            | 0, _, acc => acc
                            | r + 1, j, acc =>
                              let depCid := refCids.getD j 0
                              let dk := env2.consts.maxDepKeyAt depCid
                              maxDepLoop r (j + 1) (u32Max acc dk)
                          let depMax := maxDepLoop refCids.size 0 0
                          let declLim := UInt32.ofNat st.nativeLimit
                          let myKey := computeSchedKey declLim nsGroup depMax
                          let lpList := mkIxeLpListLoop hdr.numLvls.toNat 0 []
                          let tyId := nodeIds.getD tyNode.toNat nullHandle
                          let ar2 := ConIxArena.ofEnv env2 64 64
                          if !isValidHandle32 tyId then rejectIxeStEnv st env2
                          else
                          match ar2.toHExpr? 256 4096 tyId with
                          | none => rejectIxeStEnv st env2
                          | some tyH =>
                            if hdr.vkind == (2 : UInt32) then
                              loadOneIxeLazy true hdr cid key lpList tyId declLim myKey nsGroup tyH cOff cLen env2 st
                            else if hdr.vkind == (1 : UInt32) then
                              loadOneIxeLazy false hdr cid key lpList tyId declLim myKey nsGroup tyH cOff cLen env2 st
                            else if hdr.vkind == (0 : UInt32) then
                              let valId := nodeIds.getD valNode.toNat nullHandle
                              if !isValidHandle32 valId then rejectIxeStEnv st env2
                              else
                              match ar2.toHExpr? 256 4096 valId with
                              | none => rejectIxeStEnv st env2
                              | some valH =>
                                loadOneIxeDefn hdr cid key lpList tyId valId declLim myKey nsGroup tyH valH cOff cLen env2 st
                            else if hdr.vkind == (4 : UInt32) then
                              loadOneIxeAxio hdr allowAxioms cid key lpList tyId declLim myKey tyH.toExpr env1 env2 st
                            else
                              loadOneIxeQuot hdr cid key lpList tyId declLim myKey tyH.toExpr env2 st

def loadAllIxeConstsLoop (bs : Array UInt8) (ix : IxeV6Index) (rankToCid nsGroups : Array UInt32)
    (allowAxioms : Bool) (nc : Nat) :
    Nat → Nat → IxeV6PhaseAState → IxeV6PhaseAState
  | 0, _, st => st
  | rem + 1, r, st =>
    if st.status != (0 : UInt32) || Nat.ble nc r then st
    else
      let ng := nsGroups.getD r (1 : UInt32)
      let st1 := loadOneIxeConstPhaseA bs ix rankToCid allowAxioms r ng st
      if st1.status != (0 : UInt32) then st1
      else loadAllIxeConstsLoop bs ix rankToCid nsGroups allowAxioms nc rem (r + 1) st1

/-- Top-level `.ixe` v6 `soa_radix` Phase-A loader (`[0xE9, 0x00, 0x00, 0x06]`).
Decodes header/footer/`§D`/`RoleTableV6`/`§2` into `ConIxEnv` (eliding `.thm` proof bodies
from `EnvExprSoA`, certifying `.axio`/`.quot` synchronously via `IxCK.Native`, rejecting
unvalidated `.recr`/`.muts`, enforcing `param < numLvls`) and schedules Phase-B tasks via
`Order.scheduleEnvTasks`. -/
def loadIxeV6BytesBody (bs : Array UInt8) (requireTier0 : Bool := true)
    (allowAxioms : Bool := false) : IxeV6LoadResult :=
  if Nat.ble 0x100000000 bs.size then mkIxeFailRes 1
  else
  let ix := parseIxeV6Index bs
  if !ix.ok then mkIxeFailRes 1
  else
    let rt : RoleTableV6Parsed :=
      if ix.roleBinding.present then
        parseRoleTableV6 bs ix.roleBinding.off ix.roleBinding.len requireTier0
      else if (ix.flags &&& ixeFlagRoleBound) != (0 : UInt32) then {}  -- flag set but section missing!
      else { ok := true }
    if !rt.ok then mkIxeFailRes 1
    else
      let nc := ix.constsIdx.count
      if Nat.blt 1073741816 nc then mkIxeFailRes 1
      else
      let rankToCid := assignRankCidsLoop bs ix rt nc nc 0 cidFirstUser (emptyU32 nc)
      let nsGroups :=
        if ix.namesSec.present then
          computeIxeNameGroupsLoop bs ix.namesSec.off nc nc 0 (emptyU32 nc)
        else mkFill32 nc (1 : UInt32)
      let st0 := IxeV6PhaseAState.mkInit nc
      let stFin := loadAllIxeConstsLoop bs ix rankToCid nsGroups allowAxioms nc nc 0 st0
      if !Nat.beq stFin.status.toNat 0 then mkIxeFailRes stFin.status
      else
        let (env2, perm) := scheduleEnvTasks stFin.env stFin.taskNs orderChunkSize
        if !isPermBijection perm stFin.env.tasks.size then mkIxeFailRes 1
        else ⟨true, 0, env2, ix, rankToCid, perm, stFin.nativeCtx, stFin.nativeLimit, stFin.nativeTrie⟩

def loadIxeV6BytesGo (bs : Array UInt8) (requireTier0 allowAxioms : Bool) : Nat → IxeV6LoadResult
  | 0 => loadIxeV6BytesBody bs requireTier0 allowAxioms
  | n + 1 => loadIxeV6BytesGo bs requireTier0 allowAxioms n

@[inline] def loadIxeV6Bytes (bs : Array UInt8) (requireTier0 : Bool := true)
    (allowAxioms : Bool := false) : IxeV6LoadResult :=
  loadIxeV6BytesGo bs requireTier0 allowAxioms 0

/-- Phase-B lazy `.thm`/`.opaq` proof decoder: reads ONLY `[proofOff .. proofOff + proofLen)`
from the `PROT_READ` `.ixe` buffer directly into worker-local `ScratchExprSoA` (`bit 29 = 1`).
Enforces `hdr.numLvls == expectedNumLvls` and `param < hdr.numLvls` (`P1-3`).
Returns `(ok, arena', tyId, valId)` with ZERO writes to `PhaseA`. -/
def decodeIxeV6TaskProofToScratchBody (bs : Array UInt8) (ix : IxeV6Index)
    (rankToCid : Array ConstId) (proofOff proofLen : Nat) (expectedNumLvls : UInt32)
    (a : ConIxArena) (epoch : UInt32) :
    Bool × ConIxArena × ExprId × ExprId :=
  let endPos := proofOff + proofLen
  if !Nat.ble endPos bs.size || Nat.beq proofLen 0 then (false, a, nullHandle, nullHandle)
  else
    let hdr := parseVariantHdrV6 bs endPos proofOff
    if !hdr.ok || hdr.isProj || Nat.blt hdr.nRoots 2 || hdr.numLvls != expectedNumLvls then
      (false, a, nullHandle, nullHandle)
    else
      let rNR := bsReadTagN0 bs endPos hdr.pos
      let rNN := bsReadTagN0 bs endPos rNR.pos
      let rNS := bsReadTagN0 bs endPos rNN.pos
      let rNU := bsReadTagN0 bs endPos rNS.pos
      let rND := bsReadTagN0 bs endPos rNU.pos
      if !rNR.ok || !rNN.ok || !rNS.ok || !rNU.ok || !rND.ok || Nat.beq rND.val 0 then
        (false, a, nullHandle, nullHandle)
      else
        let (okRefs, p1, refCids) :=
          resolveRefAddrsToCidsLoop bs ix rankToCid endPos rNR.val rND.pos (emptyU32 rNR.val)
        if !okRefs then (false, a, nullHandle, nullHandle)
        else
          let (okNats, p2, natRanks) := resolveBlobAddrsLoop bs ix endPos rNN.val p1 (emptyU32 rNN.val)
          let (okStrs, p3, strRanks) :=
            if okNats then resolveBlobAddrsLoop bs ix endPos rNS.val p2 (emptyU32 rNS.val)
            else (false, p2, emptyU32 0)
          if !okStrs then (false, a, nullHandle, nullHandle)
          else
            let (okUs, p4, a1, univIds) :=
              readUnivsScratchLoop bs endPos hdr.numLvls.toNat epoch rNU.val p3 a (emptyU32 rNU.val)
            if !okUs then (false, a1, nullHandle, nullHandle)
            else
              let dag0 := parseNodesV6Loop bs endPos rNR.val rNN.val rNS.val rNU.val rND.val
                rND.val 0 p4
                (emptyU32 rND.val) (emptyU32 rND.val) (emptyU32 rND.val)
                (emptyU32 rND.val) (emptyU32 rND.val) (emptyU8 rND.val)
                (emptyU32 rND.val) (emptyU32 (rND.val * 2)) (emptyU32 16) (emptyNat 8 0)
              if !dag0.ok then (false, a1, nullHandle, nullHandle)
              else
                let (okRts, p5, rootIds) :=
                  parseRootsLoop bs endPos rND.val hdr.nRoots dag0.pos (emptyU32 hdr.nRoots)
                if !okRts || !Nat.beq p5 endPos then (false, a1, nullHandle, nullHandle)
                else
                  let dag := { dag0 with rootIds }
                  let allMarks := mkFillU8 dag.nodeOp.size (1 : UInt8)
                  if !checkDagExprDepthOk dag allMarks 2048 then (false, a1, nullHandle, nullHandle)
                  else
                  let (okM, a2, nodeIds) :=
                    materializeDagToScratchLoop bs ix dag refCids natRanks strRanks univIds allMarks epoch
                      dag.nodeOp.size 0 a1 (emptyU32 dag.nodeOp.size)
                  if !okM then (false, a2, nullHandle, nullHandle)
                  else
                    let tyId := nodeIds.getD (rootIds.getD 0 0).toNat nullHandle
                    let valId := nodeIds.getD (rootIds.getD 1 0).toNat nullHandle
                    (true, a2, tyId, valId)

def decodeIxeV6TaskProofToScratchGo (bs : Array UInt8) (ix : IxeV6Index)
    (rankToCid : Array ConstId) (proofOff proofLen : Nat) (expectedNumLvls : UInt32)
    (a : ConIxArena) (epoch : UInt32) : Nat → Bool × ConIxArena × ExprId × ExprId
  | 0 => decodeIxeV6TaskProofToScratchBody bs ix rankToCid proofOff proofLen expectedNumLvls a epoch
  | n + 1 => decodeIxeV6TaskProofToScratchGo bs ix rankToCid proofOff proofLen expectedNumLvls a epoch n

@[inline] def decodeIxeV6TaskProofToScratch (bs : Array UInt8) (ix : IxeV6Index)
    (rankToCid : Array ConstId) (proofOff proofLen : Nat) (expectedNumLvls : UInt32)
    (a : ConIxArena) (epoch : UInt32) : Bool × ConIxArena × ExprId × ExprId :=
  decodeIxeV6TaskProofToScratchGo bs ix rankToCid proofOff proofLen expectedNumLvls a epoch 0

/-! ## Pure Total `.ixe` v6 Fixture Builder (for `conIxIngressSelfTest`, Zero `String`) -/

def pushU32LEBytes (arr : Array UInt8) (v : UInt32) : Array UInt8 :=
  let a1 := arr.push (v &&& (0xFF : UInt32)).toUInt8
  let a2 := a1.push ((v >>> (8 : UInt32)) &&& (0xFF : UInt32)).toUInt8
  let a3 := a2.push ((v >>> (16 : UInt32)) &&& (0xFF : UInt32)).toUInt8
  a3.push ((v >>> (24 : UInt32)) &&& (0xFF : UInt32)).toUInt8

def pushU64LEBytes (arr : Array UInt8) (v : UInt64) : Array UInt8 :=
  pushU32LEBytes (pushU32LEBytes arr v.toUInt32) (v >>> (32 : UInt64)).toUInt32

def padTo64BytesLoop : Nat → Array UInt8 → Array UInt8
  | 0, acc => acc
  | n + 1, acc => padTo64BytesLoop n (acc.push (0 : UInt8))

def padTo64Bytes (arr : Array UInt8) : Array UInt8 :=
  let rem := arr.size % 64
  if Nat.beq rem 0 then arr else padTo64BytesLoop (64 - rem) arr

def appendU8ArrLoop (src : Array UInt8) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if Nat.ble src.size i then dst
    else appendU8ArrLoop src rem (i + 1) (dst.push ((src.getD i (0 : UInt8)) ||| (0 : UInt8)))

/-- Construct a deterministic 64-byte strictly ascending address from `tag : UInt8`. -/
def mkSyntheticAddr64Bytes (tag : UInt8) : Array UInt8 :=
  (mkFillU8 63 (0 : UInt8)).push tag

/-- Build a valid minimal `.ixe` v6 `[0xE9, 0x00, 0x00, 0x06]` container containing:
* `rank 0` (`thm` `idProp : ∀ (A : Prop), A → A := λ (A : Prop) (x : A), x`, `valid = true`), OR
* `rank 0` (`thm` `badProp : Prop := Prop`, `valid = false`) for adversarial rejection!
Optionally embeds a full 31-role `RoleTableV6` (`0xE8 0x0C`) section when `withRoles = true`. -/
def mkIxeV6SelfTestBytes (valid : Bool) : Array UInt8 :=
  -- ConstantV6 record 0:
  -- Header: `0xD0` (singleton defn), flags = `0x09` (safety=1 safe | dkind=2 thm << 2), lvls = `0x00`
  -- Tables: nRefs=0, nNats=0, nStrs=0, nUnivs=1, univ[0]=0x00 (.zero)
  let cRec : Array UInt8 :=
    if valid then
      -- Nodes (7 nodes, post-order):
      -- 0: SORT 0          (0x00)
      -- 1: VAR 0           (0x10)
      -- 2: VAR 1           (0x11)
      -- 3: ALL [0, 1, 2]   (0xAF, 0x01) -> all-implicit k=3 => ∀ (A:Prop) (x:A), A!
      --    Wait: ALL [dom0=Sort0, dom1=Var0, body=Var1]:
      --    slot 0 = node 0 (Sort 0), slot 1 = node 1 (Var 0), slot 2 = node 2 (Var 1)
      --    all-implicit aux=15, extra = k-2 = 2-2 = 0 (count=3: k=2!) => [0xAF, 0x00]
      -- 4: SORT 0          (0x00)
      -- 5: VAR 0           (0x10)
      -- 6: VAR 0           (0x10)
      -- 7: LAM [4, 5, 6]   [0x9F, 0x00] -> λ (A:Prop) (x:A), x!
      -- Roots: tyRoot delta = 7 - 3 = 4, valRoot delta = 7 - 7 = 0!
      #[0xD0, 0x09, 0x00,          -- hdr: defn(thm, safe), lvls=0
        0x00, 0x00, 0x00, 0x01,    -- nRefs=0, nNats=0, nStrs=0, nUnivs=1
        0x08,                      -- nNodes=8
        0x00,                      -- univ[0] = zero
        0x00, 0x10, 0x11, 0xAF, 0x00,  -- nodes 0..3: ∀ (A : Prop), A → A
        0x00, 0x10, 0x10, 0x9F, 0x00,  -- nodes 4..7: λ (A : Prop) (x : A), x
        0x04, 0x00]                -- roots: [ty=node 3 (delta 4), val=node 7 (delta 0)]
    else
      -- Adversarial `thm bad : Prop := Prop` (`Prop : Prop`!):
      -- 0: SORT 0 (0x00), 1: SORT 0 (0x00), roots: ty delta=1 (node 0), val delta=0 (node 1)
      #[0xD0, 0x09, 0x00,
        0x00, 0x00, 0x00, 0x01,
        0x02,
        0x00,
        0x00, 0x00,
        0x01, 0x00]
  -- 16B prefix + pad to 64B
  let b0 := pushU64LEBytes (pushU32LEBytes (pushU32LEBytes (emptyU8 512) ixeV6MagicWordLE) 0) 0
  let b1 := padTo64Bytes b0
  -- §1 blobs_data (empty, off=64, len=0)
  let s1Off := b1.size
  -- §2 consts_data (off=64, len=cRec.size)
  let s2Off := b1.size
  let b2 := padTo64Bytes (appendU8ArrLoop cRec cRec.size 0 b1)
  -- §1i blobs_idx (empty)
  let s1iOff := b2.size
  -- §2i consts_idx (1 const: 64B addr + u64 off=0 + u32 len + u32 flags=0 = 80B)
  let s2iOff := b2.size
  let cIdx0 := mkSyntheticAddr64Bytes (1 : UInt8)
  let cIdx1 := pushU64LEBytes cIdx0 0
  let cIdx2 := pushU32LEBytes cIdx1 (UInt32.ofNat cRec.size)
  let cIdx3 := pushU32LEBytes cIdx2 0
  let b3 := padTo64Bytes (appendU8ArrLoop cIdx3 cIdx3.size 0 b2)
  -- §D directory (4 entries: §1, §2, §1i, §2i)
  let dirOff := b3.size
  let mkEntry := fun (secId : UInt32) (off len cnt : Nat) =>
    let e0 := pushU32LEBytes (pushU32LEBytes (emptyU8 64) secId) 0
    let e1 := pushU64LEBytes (pushU64LEBytes (pushU64LEBytes e0 (UInt64.ofNat off)) (UInt64.ofNat len)) (UInt64.ofNat cnt)
    appendU8ArrLoop (mkFillU8 32 0) 32 0 e1
  let d0 := pushU32LEBytes (pushU32LEBytes (emptyU8 384) 4) 0
  let d1 := appendU8ArrLoop (mkFillU8 64 0) 64 0 d0
  let d2 := appendU8ArrLoop (mkEntry ixeSecBlobsData s1Off 0 0) 64 0 d1
  let d3 := appendU8ArrLoop (mkEntry ixeSecConstsData s2Off cRec.size 1) 64 0 d2
  let d4 := appendU8ArrLoop (mkEntry ixeSecBlobsIdx s1iOff 0 0) 64 0 d3
  let d5 := appendU8ArrLoop (mkEntry ixeSecConstsIdx s2iOff cIdx3.size 1) 64 0 d4
  let dirLen := d5.size
  let b4 := padTo64Bytes (appendU8ArrLoop d5 d5.size 0 b3)
  -- 64B footer
  let f0 := pushU64LEBytes (pushU64LEBytes (emptyU8 64) (UInt64.ofNat dirOff)) (UInt64.ofNat dirLen)
  let f1 := pushU32LEBytes (pushU32LEBytes f0 0) 0
  let f2 := appendU8ArrLoop (mkFillU8 32 0) 32 0 f1
  let f3 := pushU32LEBytes (pushU32LEBytes f2 ixeV6MagicWordLE) 0
  appendU8ArrLoop f3 64 0 b4

/-- Build a valid 31-role `RoleTableV6` (`0xE8 0x0C`, version `[0x00, 0x06]`) wire payload
covering all 31 mandatory Tier 0 core roles for `parseRoleTableV6` verification! -/
def mkValidTier0RoleTableBytes : Array UInt8 :=
  let b0 : Array UInt8 := #[0xE8, 0x0C, 0x00, 0x06, 31]
  let rec pushRoles : Nat → Nat → Array UInt8 → Array UInt8
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      let acc1 := acc.push (UInt8.ofNat i)
      let acc2 := appendU8ArrLoop (mkSyntheticAddr64Bytes (UInt8.ofNat (i + 1))) 64 0 acc1
      pushRoles rem (i + 1) acc2
  let b1 := pushRoles 31 0 b0
  b1.push (0 : UInt8) -- nEvidence = 0

/-- Helper: pack 2 `ConstantV6` records `(rec0, rec1)` with ascending 64B addresses `(tag=1, tag=2)`
into a valid `.ixe` v6 container (used for Pass-4 `P0-1` adversarial 2-decl regression tests!). -/
def mkIxeV6TwoConstBytes (rec0 rec1 : Array UInt8) : Array UInt8 :=
  let b0 := pushU64LEBytes (pushU32LEBytes (pushU32LEBytes (emptyU8 512) ixeV6MagicWordLE) 0) 0
  let b1 := padTo64Bytes b0
  let s1Off := b1.size
  let s2Off := b1.size
  let b2a := appendU8ArrLoop rec0 rec0.size 0 b1
  let b2b := appendU8ArrLoop rec1 rec1.size 0 b2a
  let s2Len := rec0.size + rec1.size
  let b2 := padTo64Bytes b2b
  let s1iOff := b2.size
  let s2iOff := b2.size
  let i0 := pushU32LEBytes (pushU32LEBytes (pushU64LEBytes (mkSyntheticAddr64Bytes 1) 0) (UInt32.ofNat rec0.size)) 0
  let i1 := pushU32LEBytes (pushU32LEBytes (pushU64LEBytes (mkSyntheticAddr64Bytes 2) (UInt64.ofNat rec0.size)) (UInt32.ofNat rec1.size)) 0
  let cIdx := appendU8ArrLoop i1 i1.size 0 i0
  let b3 := padTo64Bytes (appendU8ArrLoop cIdx cIdx.size 0 b2)
  let dirOff := b3.size
  let mkEntry := fun (secId : UInt32) (off len cnt : Nat) =>
    let e0 := pushU32LEBytes (pushU32LEBytes (emptyU8 64) secId) 0
    let e1 := pushU64LEBytes (pushU64LEBytes (pushU64LEBytes e0 (UInt64.ofNat off)) (UInt64.ofNat len)) (UInt64.ofNat cnt)
    appendU8ArrLoop (mkFillU8 32 0) 32 0 e1
  let d0 := pushU32LEBytes (pushU32LEBytes (emptyU8 384) 4) 0
  let d1 := appendU8ArrLoop (mkFillU8 64 0) 64 0 d0
  let d2 := appendU8ArrLoop (mkEntry ixeSecBlobsData s1Off 0 0) 64 0 d1
  let d3 := appendU8ArrLoop (mkEntry ixeSecConstsData s2Off s2Len 2) 64 0 d2
  let d4 := appendU8ArrLoop (mkEntry ixeSecBlobsIdx s1iOff 0 0) 64 0 d3
  let d5 := appendU8ArrLoop (mkEntry ixeSecConstsIdx s2iOff cIdx.size 2) 64 0 d4
  let dirLen := d5.size
  let b4 := padTo64Bytes (appendU8ArrLoop d5 d5.size 0 b3)
  let f0 := pushU64LEBytes (pushU64LEBytes (emptyU8 64) (UInt64.ofNat dirOff)) (UInt64.ofNat dirLen)
  let f1 := pushU32LEBytes (pushU32LEBytes f0 0) 0
  let f2 := appendU8ArrLoop (mkFillU8 32 0) 32 0 f1
  let f3 := pushU32LEBytes (pushU32LEBytes f2 ixeV6MagicWordLE) 0
  appendU8ArrLoop f3 64 0 b4

/-- **Pass-4 `P0-1` Adversarial `.ixe` v6 Regression Counterexample 1 (`.axio`):**
Rank 0: `.axio` `∀ P : Prop, P`; Rank 1: `.thm` `∀ P : Prop, P := REF 0`.
MUST NOT ACCEPT (`allowAxioms = false` → DECLINE in Phase A)! -/
def mkIxeV6EvilAxiomBytes : Array UInt8 :=
  -- Rank 0: 0xD2 (axio), unsafe=0, lvls=0; nRefs=0, nNats=0, nStrs=0, nUnivs=1, nNodes=3; univ[0]=zero;
  -- nodes: 0=SORT 0 (0x00), 1=VAR 0 (0x10), 2=ALL [0,1] (0xA3 = 2 implicit slots); root: delta=0 (node 2)
  let rec0 : Array UInt8 := #[0xD2, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x03, 0x00, 0x00, 0x10, 0xA3, 0x00]
  -- Rank 1: 0xD0 (thm, safe), lvls=0; nRefs=1 (addr 1), nNats=0, nStrs=0, nUnivs=1, nNodes=4;
  -- nodes: 0=SORT 0, 1=VAR 0, 2=ALL[0,1], 3=REF 0 (0x20, 0x00 -> const ref 0 with 0 lvls); roots: ty delta=1 (node 2), val delta=0 (node 3)
  let rec1Hdr : Array UInt8 := #[0xD0, 0x09, 0x00, 0x01, 0x00, 0x00, 0x01, 0x04]
  let rec1Mid := appendU8ArrLoop (mkSyntheticAddr64Bytes 1) 64 0 rec1Hdr
  let rec1Tail : Array UInt8 := #[0x00, 0x00, 0x10, 0xA3, 0x20, 0x00, 0x01, 0x00]
  let rec1 := appendU8ArrLoop rec1Tail rec1Tail.size 0 rec1Mid
  mkIxeV6TwoConstBytes rec0 rec1

/-- **Pass-4 `P0-1` Adversarial `.ixe` v6 Regression Counterexample 2 (orphan `.recr`):**
Rank 0: `0xD1` `.recr` `∀ P : Prop, P`; Rank 1: `.thm` `∀ P : Prop, P := REF 0`.
MUST REJECT (`status = 1`) in Phase A! -/
def mkIxeV6EvilRecrBytes : Array UInt8 :=
  -- Rank 0: 0xD1 (recr), fl=0, lvls=0, P=0, I=0, M=0, Mn=0, nRules=0 (1 root);
  -- nRefs=0, nNats=0, nStrs=0, nUnivs=1, nNodes=3; univ[0]=zero; nodes: SORT 0, VAR 0, ALL[0,1]; root=0
  let rec0 : Array UInt8 := #[0xD1, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                              0x00, 0x00, 0x00, 0x01, 0x03, 0x00, 0x00, 0x10, 0xA3, 0x00]
  let rec1Hdr : Array UInt8 := #[0xD0, 0x09, 0x00, 0x01, 0x00, 0x00, 0x01, 0x04]
  let rec1Mid := appendU8ArrLoop (mkSyntheticAddr64Bytes 1) 64 0 rec1Hdr
  let rec1Tail : Array UInt8 := #[0x00, 0x00, 0x10, 0xA3, 0x20, 0x00, 0x01, 0x00]
  let rec1 := appendU8ArrLoop rec1Tail rec1Tail.size 0 rec1Mid
  mkIxeV6TwoConstBytes rec0 rec1

/-- **Pass-4 `P1-3` Adversarial `.ixe` v6 Regression Counterexample (undeclared `Level.param 0`):**
`numLvls = 0`, `ty = ∀ A : Sort (param 0), A → A`, `val = λ A x, x`.
MUST REJECT (`readUnivToEnv` fails closed on `param 0 >= numLvls = 0`)! -/
def mkIxeV6UndeclaredParamBytes : Array UInt8 :=
  -- univ[0] = flag 3 (0xC0) with param index 0!
  let cRec : Array UInt8 :=
    #[0xD0, 0x09, 0x00,            -- hdr: defn(thm, safe), numLvls=0!
      0x00, 0x00, 0x00, 0x01,      -- nRefs=0, nNats=0, nStrs=0, nUnivs=1
      0x08,                        -- nNodes=8
      0xC0,                        -- univ[0] = Level.param 0 (UNDECLARED when numLvls = 0!)
      0x00, 0x10, 0x11, 0xAF, 0x00,
      0x00, 0x10, 0x10, 0x9F, 0x00,
      0x04, 0x00]
  let b0 := pushU64LEBytes (pushU32LEBytes (pushU32LEBytes (emptyU8 512) ixeV6MagicWordLE) 0) 0
  let b1 := padTo64Bytes b0
  let s1Off := b1.size
  let s2Off := b1.size
  let b2 := padTo64Bytes (appendU8ArrLoop cRec cRec.size 0 b1)
  let s1iOff := b2.size
  let s2iOff := b2.size
  let cIdx := pushU32LEBytes (pushU32LEBytes (pushU64LEBytes (mkSyntheticAddr64Bytes 1) 0) (UInt32.ofNat cRec.size)) 0
  let b3 := padTo64Bytes (appendU8ArrLoop cIdx cIdx.size 0 b2)
  let dirOff := b3.size
  let mkEntry := fun (secId : UInt32) (off len cnt : Nat) =>
    let e0 := pushU32LEBytes (pushU32LEBytes (emptyU8 64) secId) 0
    let e1 := pushU64LEBytes (pushU64LEBytes (pushU64LEBytes e0 (UInt64.ofNat off)) (UInt64.ofNat len)) (UInt64.ofNat cnt)
    appendU8ArrLoop (mkFillU8 32 0) 32 0 e1
  let d0 := pushU32LEBytes (pushU32LEBytes (emptyU8 384) 4) 0
  let d1 := appendU8ArrLoop (mkFillU8 64 0) 64 0 d0
  let d2 := appendU8ArrLoop (mkEntry ixeSecBlobsData s1Off 0 0) 64 0 d1
  let d3 := appendU8ArrLoop (mkEntry ixeSecConstsData s2Off cRec.size 1) 64 0 d2
  let d4 := appendU8ArrLoop (mkEntry ixeSecBlobsIdx s1iOff 0 0) 64 0 d3
  let d5 := appendU8ArrLoop (mkEntry ixeSecConstsIdx s2iOff cIdx.size 1) 64 0 d4
  let dirLen := d5.size
  let b4 := padTo64Bytes (appendU8ArrLoop d5 d5.size 0 b3)
  let f0 := pushU64LEBytes (pushU64LEBytes (emptyU8 64) (UInt64.ofNat dirOff)) (UInt64.ofNat dirLen)
  let f1 := pushU32LEBytes (pushU32LEBytes f0 0) 0
  let f2 := appendU8ArrLoop (mkFillU8 32 0) 32 0 f1
  let f3 := pushU32LEBytes (pushU32LEBytes f2 ixeV6MagicWordLE) 0
  appendU8ArrLoop f3 64 0 b4

def wrapSingleConstIxeV6 (cRec : Array UInt8) : Array UInt8 :=
  let b0 := pushU64LEBytes (pushU32LEBytes (pushU32LEBytes (emptyU8 (cRec.size + 512)) ixeV6MagicWordLE) 0) 0
  let b1 := padTo64Bytes b0
  let s1Off := b1.size
  let s2Off := b1.size
  let b2 := padTo64Bytes (appendU8ArrLoop cRec cRec.size 0 b1)
  let s1iOff := b2.size
  let s2iOff := b2.size
  let cIdx := pushU32LEBytes (pushU32LEBytes (pushU64LEBytes (mkSyntheticAddr64Bytes 1) 0) (UInt32.ofNat cRec.size)) 0
  let b3 := padTo64Bytes (appendU8ArrLoop cIdx cIdx.size 0 b2)
  let dirOff := b3.size
  let mkEntry := fun (secId : UInt32) (off len cnt : Nat) =>
    let e0 := pushU32LEBytes (pushU32LEBytes (emptyU8 64) secId) 0
    let e1 := pushU64LEBytes (pushU64LEBytes (pushU64LEBytes e0 (UInt64.ofNat off)) (UInt64.ofNat len)) (UInt64.ofNat cnt)
    appendU8ArrLoop (mkFillU8 32 0) 32 0 e1
  let d0 := pushU32LEBytes (pushU32LEBytes (emptyU8 384) 4) 0
  let d1 := appendU8ArrLoop (mkFillU8 64 0) 64 0 d0
  let d2 := appendU8ArrLoop (mkEntry ixeSecBlobsData s1Off 0 0) 64 0 d1
  let d3 := appendU8ArrLoop (mkEntry ixeSecConstsData s2Off cRec.size 1) 64 0 d2
  let d4 := appendU8ArrLoop (mkEntry ixeSecBlobsIdx s1iOff 0 0) 64 0 d3
  let d5 := appendU8ArrLoop (mkEntry ixeSecConstsIdx s2iOff cIdx.size 1) 64 0 d4
  let dirLen := d5.size
  let b4 := padTo64Bytes (appendU8ArrLoop d5 d5.size 0 b3)
  let f0 := pushU64LEBytes (pushU64LEBytes (emptyU8 64) (UInt64.ofNat dirOff)) (UInt64.ofNat dirLen)
  let f1 := pushU32LEBytes (pushU32LEBytes f0 0) 0
  let f2 := appendU8ArrLoop (mkFillU8 32 0) 32 0 f1
  let f3 := pushU32LEBytes (pushU32LEBytes f2 ixeV6MagicWordLE) 0
  appendU8ArrLoop f3 64 0 b4

/-- **Helium QC `#1073` `P0-1` Adversarial `.ixe` v6 Regression 1 (`Sort (succ^256 0)`):**
Encodes `univ[0] = succ^256 0` (`8 × succ^31 + succ^8 + zero`), exceeding `lvlFuel = 256`
(and fail-closed depth bound `< 200`). Without `P0-1` fail-closed `toLevel?` + `envLvlDepthOk`,
this silently collapsed to `Sort 0 = Prop`! MUST REJECT fail-closed! -/
def mkIxeV6DeepLevelBytes : Array UInt8 :=
  let cRec : Array UInt8 :=
    #[0xD0, 0x09, 0x00,            -- hdr: defn(thm, safe), numLvls=0
      0x00, 0x00, 0x00, 0x01,      -- nRefs=0, nNats=0, nStrs=0, nUnivs=1
      0x02,                        -- nNodes=2
      0x1F, 0x1F, 0x1F, 0x1F, 0x1F, 0x1F, 0x1F, 0x1F, 0x08, 0x00, -- univ[0] = succ^256 zero!
      0x00, 0x00,                  -- node 0 = Sort(univ[0]), node 1 = Sort(univ[0])
      0x01, 0x00]                  -- roots: ty=node 0, val=node 1
  wrapSingleConstIxeV6 cRec

def pushDeepAppLoop : Nat → Array UInt8 → Array UInt8
  | 0, acc => acc
  | n + 1, acc => pushDeepAppLoop n ((acc.push (0x82 : UInt8)).push (0x00 : UInt8))

/-- **Helium QC `#1073` `P0-1` Adversarial `.ixe` v6 Regression 2 (depth-4098 unbound `bvar`):**
Encodes a `4100`-node `.ixe` v6 DAG whose `tyRoot = Sort 0` (passes Phase A!) and whose
lazy `.thm` `valRoot` has depth `4098 > 2048` (`> 4096` fallback fuel!) wrapping an unbound
`bvar 14` (`0x1E`) via `4098` `APP(prev, prev)` nodes (`[0x82, 0x00]`). Without `P0-1`
fail-closed `arenaToHExpr?` + O(DAG) depth bound `< 2048`, fallback silently truncated the
unbound `bvar` to `Sort 0`! MUST REJECT fail-closed! -/
def mkIxeV6DeepBVarBytes : Array UInt8 :=
  -- nNodes = 4100 (TagN0: 128 + 15*256 + 132 = [0x8F, 0x84])
  -- node 0: SORT 0 (0x00), node 1: VAR 14 (0x1E), nodes 2..4099: 4098 × APP(prev, prev) [0x82, 0x00]
  -- tyRoot delta = 4099 (TagN0: 128 + 15*256 + 131 = [0x8F, 0x83]), valRoot delta = 0 ([0x00])
  let hdr : Array UInt8 :=
    #[0xD0, 0x09, 0x00,
      0x00, 0x00, 0x00, 0x01,
      0x8F, 0x84,
      0x00,
      0x00, 0x1E]
  let body := pushDeepAppLoop 4098 (appendU8ArrLoop hdr hdr.size 0 (emptyU8 8256))
  let cRec := ((body.push (0x8F : UInt8)).push (0x83 : UInt8)).push (0x00 : UInt8)
  wrapSingleConstIxeV6 cRec

end Ix.ConIx
