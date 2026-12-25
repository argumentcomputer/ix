module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.Order
public import IxCK.ConIx.Ingress.IxeV6
public import IxCK.ConIx.Ingress.Export

@[expose] public section

/-!
# Pure-Lean Bounds-Checked `.olean` `v1`–`v4` Multi-Module Region Reader (`IxCK.ConIx.Ingress.Olean`)

Track 2 Ingress Path 2B of `ConIx-KHM` (`con-ix-06-design.md` §3.1):
* Pure-Lean bounds-checked compacted-region `.olean` reader (zero raw pointer casts,
  zero `USize`, zero `String`, zero `Std.HashMap`, zero `unsafe`/`partial`) modeling
  `crates/olean-reader/src/{header,region,decode}.rs` across Lean `v4.28`–`v4.38+`.
* Supports:
  - `.olean` format `v1`/`v2` (`dataOffset = 96`, `root_ptr` at byte `88`) AND
    `v3`/`v4` (`region_size` at byte `88`, `root_ptr` at byte `96`, `dataOffset = 104`),
    with exact `v3` disambiguation;
  - Both single-module `.olean` buffers AND `64 B`-aligned multi-module packed region
    bundles (`"OLPK"` = `0x4B504C4F` header + module directory, e.g. `.olean` +
    `.olean.server` + `.olean.private` mapped continuously into `0x0200_0000_0000`);
  - Strict 8-byte alignment and `[dataOffset .. dataEnd)` bounds checks on every
    virtual pointer dereference, constructor field, scalar byte, `String` (`tag 249`),
    `Array` (`tag 246`/`247`), and `Nat` (tagged scalar or `TAG_MPZ = 250`);
  - `ModuleData` decoding across both 5-field (`v4.34`) and 7-field (`v4.37+`) layouts;
  - **Sub-1 GiB Phase-A / Phase-B split:** loads signatures and `defn` bodies into `PhaseA`
    `EnvExprSoA`, while keeping `.thm` (and `.opaq`) proof bodies unexpanded as virtual
    pointer slices `(ptrLo32, ptrHi32)` inside `TaskPermSoA` for lazy Phase-B decoding
    directly into per-worker `ScratchExprSoA` (`decodeOleanTaskProofToScratch`).
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Key Role)

local instance (priority := high) instBEqU8Olean : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32Olean : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64Olean : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatOlean : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolOlean : BEq Bool := ⟨beqBool⟩

/-! ## Lean Runtime Compacted-Region Constants (`lean.h`) -/

/-- First 4 bytes of `"olean"` (`[0x6F, 0x6C, 0x65, 0x61]`, LE word `0x61656C6F`). -/
def oleanMagic4LE : UInt32 := 0x61656C6F
/-- 5th magic byte `'n'` (`0x6E`). -/
def oleanMagicByte4 : UInt8 := 0x6E
/-- Packed multi-module `.olean` bundle magic `"OLPK"` (`0x4B504C4F`). -/
def oleanPackMagicLE : UInt32 := 0x4B504C4F

def oleanBaseHeaderLen : Nat := 88
def oleanFlagIsModule  : UInt8 := 0x01

def leanMaxCtorTag     : UInt8 := 243
def leanTagArray       : UInt8 := 246
def leanTagStructArray : UInt8 := 247
def leanTagScalarArray : UInt8 := 248
def leanTagString      : UInt8 := 249
def leanTagMpz         : UInt8 := 250

def oleanMaxDepth : Nat := 2048

/-! ## `.olean` Header & Multi-Region Virtual-Pointer Resolver -/

/-- Parsed `.olean` header & byte-window descriptor (zero `String`, zero raw pointers). -/
structure OleanRegionDesc where
  ok            : Bool   := false
  formatVersion : UInt8  := 0
  flags         : UInt8  := 0
  bufStart      : Nat    := 0
  bufEnd        : Nat    := 0
  baseAddr      : UInt64 := 0
  hasRegionSize : Bool   := false
  regionSize    : UInt64 := 0
  rootPtr       : UInt64 := 0
  dataOffset    : Nat    := 0
  dataEnd       : Nat    := 0
  deriving Inhabited

/-- Validate ASCII NUL-padded version/githash field in `[off .. off + len)`. -/
def checkAsciiPaddedLoop (bs : Array UInt8) (off len : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble len i then true
    else
      let b := bs.getD (off + i) (0 : UInt8)
      if b == (0 : UInt8) then true
      else if Nat.blt b.toNat 0x80 then checkAsciiPaddedLoop bs off len rem (i + 1)
      else false

/-- Parse & validate one `.olean` header inside `bs[bufStart .. bufEnd)` across
Lean `v4.28`–`v4.38+` (`format_version ∈ 1..4`). -/
def parseOleanHeaderAt (bs : Array UInt8) (bufStart bufEnd : Nat) : OleanRegionDesc :=
  let sz := bufEnd - bufStart
  if !Nat.ble bufEnd bs.size || Nat.blt sz (oleanBaseHeaderLen + 8) then {}
  else
    let (okM4, m4) := bsReadU32LE bs bufEnd bufStart
    let (okM5, m5) := bsReadU8 bs bufEnd (bufStart + 4)
    let (okV, fmtVer) := bsReadU8 bs bufEnd (bufStart + 5)
    let (okFl, flags) := bsReadU8 bs bufEnd (bufStart + 6)
    if !okM4 || !okM5 || !okV || !okFl || m4 != oleanMagic4LE || m5 != oleanMagicByte4 then {}
    else if Nat.blt fmtVer.toNat 1 || Nat.blt 4 fmtVer.toNat then {}
    else if !checkAsciiPaddedLoop bs (bufStart + 7) 33 33 0 ||
            !checkAsciiPaddedLoop bs (bufStart + 40) 40 40 0 then {}
    else
      let (okBase, baseAddr) := bsReadU64LE bs bufEnd (bufStart + 80)
      if !okBase then {}
      else
        let hasRegSz :=
          if Nat.ble 4 fmtVer.toNat then true
          else if Nat.ble fmtVer.toNat 2 then false
          else
            -- Format `v3`: disambiguate cleanly using exact `region_size == sz - 104`
            let (okW, w88) := bsReadU64LE bs bufEnd (bufStart + 88)
            okW && Nat.ble 104 sz && Nat.beq w88.toNat (sz - 104)
        let (okSpan, rsz, rootPtr, dOff, dEnd) : Bool × UInt64 × UInt64 × Nat × Nat :=
          if hasRegSz then
            if Nat.blt sz 104 then (false, 0, 0, 0, 0)
            else
              let (okR, r) := bsReadU64LE bs bufEnd (bufStart + 88)
              let (okRt, rt) := bsReadU64LE bs bufEnd (bufStart + 96)
              let avail := sz - 104
              if !okR || !okRt || Nat.blt avail r.toNat then (false, 0, 0, 0, 0)
              else (true, r, rt, 104, 104 + r.toNat)
          else
            let (okRt, rt) := bsReadU64LE bs bufEnd (bufStart + 88)
            if !okRt then (false, 0, 0, 0, 0) else (true, 0, rt, 96, sz)
        if !okSpan then {}
        else
          -- Validate `rootPtr` (either tagged scalar or in-bounds 8B-aligned heap pointer)
          let rootOk :=
            if (rootPtr &&& (1 : UInt64)) != (0 : UInt64) then true
            else if (rootPtr &&& (7 : UInt64)) != (0 : UInt64) || !u64Le baseAddr rootPtr then false
            else
              let rel := (rootPtr - baseAddr).toNat
              Nat.ble dOff rel && Nat.ble (rel + 8) dEnd
          if !rootOk then {}
          else
            { ok := true, formatVersion := fmtVer, flags, bufStart, bufEnd,
              baseAddr, hasRegionSize := hasRegSz, regionSize := rsz,
              rootPtr, dataOffset := dOff, dataEnd := dEnd }

/-- Multi-module `.olean` region resolver backed by a single flat `PROT_READ` byte buffer. -/
structure OleanRegionSet where
  ok      : Bool := false
  regions : Array OleanRegionDesc := #[]
  deriving Inhabited

def parsePackedOleanLoop (bs : Array UInt8) (nMods : Nat) :
    Nat → Nat → Array OleanRegionDesc → Bool × Array OleanRegionDesc
  | 0, _, acc => (true, acc)
  | rem + 1, i, acc =>
    if Nat.ble nMods i then (true, acc)
    else
      let eOff := 8 + i * 16
      let (okO, mOff) := bsReadU64LE bs bs.size eOff
      let (okL, mLen) := bsReadU64LE bs bs.size (eOff + 8)
      if !okO || !okL || !Nat.ble (mOff.toNat + mLen.toNat) bs.size then (false, acc)
      else
        let desc := parseOleanHeaderAt bs mOff.toNat (mOff.toNat + mLen.toNat)
        if !desc.ok then (false, acc)
        else parsePackedOleanLoop bs nMods rem (i + 1) (acc.push desc)

/-- Parse either a single `.olean` file OR a packed multi-module `"OLPK"` bundle. -/
def parseOleanRegionSet (bs : Array UInt8) : OleanRegionSet :=
  if Nat.blt bs.size 8 then {}
  else
    let (okM, m4) := bsReadU32LE bs bs.size 0
    if !okM then {}
    else if m4 == oleanPackMagicLE then
      let (okN, cnt) := bsReadU32LE bs bs.size 4
      let nMods := cnt.toNat
      if !okN || Nat.beq nMods 0 || !Nat.ble (8 + nMods * 16) bs.size then {}
      else
        let (okAll, regs) := parsePackedOleanLoop bs nMods nMods 0 #[]
        ⟨okAll, regs⟩
    else
      let desc := parseOleanHeaderAt bs 0 bs.size
      if !desc.ok then {} else ⟨true, #[desc]⟩

/-! ## Bounds-Checked Lean Object Accessors (Zero Raw Pointer Casts) -/

structure LeanObjHdr where
  ok    : Bool  := false
  regIdx : Nat  := 0
  absOff : Nat  := 0
  relEnd : Nat  := 0
  other : UInt8 := 0
  tag   : UInt8 := 0
  deriving Inhabited

@[inline] def unboxLeanScalar (ptr : UInt64) : Bool × UInt64 :=
  if (ptr &&& (1 : UInt64)) != (0 : UInt64) then (true, ptr >>> (1 : UInt64))
  else (false, 0)

def resolveOleanPtrLoop (rs : OleanRegionSet) (ptr : UInt64) : Nat → Nat → Bool × Nat × Nat × Nat
  | 0, _ => (false, 0, 0, 0)
  | rem + 1, i =>
    if Nat.ble rs.regions.size i then (false, 0, 0, 0)
    else
      let r := rs.regions.getD i {}
      if u64Le r.baseAddr ptr then
        let rel := (ptr - r.baseAddr).toNat
        if Nat.ble r.dataOffset rel && Nat.ble (rel + 8) r.dataEnd then
          (true, i, r.bufStart + rel, r.bufStart + r.dataEnd)
        else resolveOleanPtrLoop rs ptr rem (i + 1)
      else resolveOleanPtrLoop rs ptr rem (i + 1)

/-- Bounds- & alignment-checked 8-byte `lean_object` header read (`rc[4] | cs_sz[2] | other[1] | tag[1]`). -/
def oleanReadHdr (bs : Array UInt8) (rs : OleanRegionSet) (ptr : UInt64) : LeanObjHdr :=
  if (ptr &&& (7 : UInt64)) != (0 : UInt64) then {}
  else
    let (ok, rIdx, absOff, absEnd) := resolveOleanPtrLoop rs ptr rs.regions.size 0
    if !ok || !Nat.ble (absOff + 8) absEnd || !Nat.ble (absOff + 8) bs.size then {}
    else
      let other := bs.getD (absOff + 6) (0 : UInt8)
      let tag := bs.getD (absOff + 7) (0 : UInt8)
      ⟨true, rIdx, absOff, absEnd, other, tag⟩

@[inline] def oleanCtorField (bs : Array UInt8) (h : LeanObjHdr) (idx : Nat) : Bool × UInt64 :=
  if !h.ok || Nat.blt leanMaxCtorTag.toNat h.tag.toNat || !Nat.blt idx h.other.toNat then
    (false, 0)
  else
    bsReadU64LE bs h.relEnd (h.absOff + 8 + idx * 8)

@[inline] def oleanCtorScalarU8 (bs : Array UInt8) (h : LeanObjHdr) (scalarIdx : Nat) : Bool × UInt8 :=
  if !h.ok || Nat.blt leanMaxCtorTag.toNat h.tag.toNat then (false, 0)
  else bsReadU8 bs h.relEnd (h.absOff + 8 + h.other.toNat * 8 + scalarIdx)

/-- Read a Lean `String` (`tag 249`) directly into UTF-8 bytes (excluding trailing NUL). -/
def oleanReadStringBytes (bs : Array UInt8) (rs : OleanRegionSet) (ptr : UInt64) :
    Bool × Array UInt8 :=
  let h := oleanReadHdr bs rs ptr
  if !h.ok || h.tag != leanTagString then (false, emptyU8 0)
  else
    let (okSz, sz64) := bsReadU64LE bs h.relEnd (h.absOff + 8)
    let sz := sz64.toNat
    if !okSz || Nat.beq sz 0 || !Nat.ble (h.absOff + 32 + sz) h.relEnd then (false, emptyU8 0)
    else (true, bsSliceU8 bs (h.absOff + 32) (sz - 1))

def oleanReadArrayPtrsLoop (bs : Array UInt8) (endPos base : Nat) :
    Nat → Nat → Array UInt64 → Bool × Array UInt64
  | 0, _, acc => (true, acc)
  | rem + 1, i, acc =>
    let (ok, p) := bsReadU64LE bs endPos (base + i * 8)
    if !ok then (false, acc) else oleanReadArrayPtrsLoop bs endPos base rem (i + 1) (acc.push p)

/-- Read element pointers of a Lean `Array` (`tag 246` / `247`). -/
def oleanReadArrayPtrs (bs : Array UInt8) (rs : OleanRegionSet) (ptr : UInt64) :
    Bool × Array UInt64 :=
  let h := oleanReadHdr bs rs ptr
  if !h.ok || (h.tag != leanTagArray && h.tag != leanTagStructArray) then (false, emptyU64 0)
  else
    let (okSz, sz64) := bsReadU64LE bs h.relEnd (h.absOff + 8)
    let sz := sz64.toNat
    if !okSz || !Nat.ble (h.absOff + 24 + sz * 8) h.relEnd then (false, emptyU64 0)
    else oleanReadArrayPtrsLoop bs h.relEnd (h.absOff + 24) sz 0 (emptyU64 sz)

/-- Iteratively read a Lean `List α` (`scalar 0 = nil`, `tag 1 = cons`) into element pointers. -/
def oleanReadListPtrsLoop (bs : Array UInt8) (rs : OleanRegionSet) :
    Nat → UInt64 → Array UInt64 → Bool × Array UInt64
  | 0, _, acc => (false, acc)
  | rem + 1, ptr, acc =>
    let (isSc, sc) := unboxLeanScalar ptr
    if isSc then (sc == (0 : UInt64), acc)
    else
      let h := oleanReadHdr bs rs ptr
      if !h.ok || h.tag != (1 : UInt8) then (false, acc)
      else
        let (okHd, hd) := oleanCtorField bs h 0
        let (okTl, tl) := oleanCtorField bs h 1
        if !okHd || !okTl then (false, acc)
        else oleanReadListPtrsLoop bs rs rem tl (acc.push hd)

/-- Decode a Lean `Nat` (tagged 63-bit scalar, or clean decline on raw GMP `TAG_MPZ = 250`). -/
def oleanDecodeNat (bs : Array UInt8) (rs : OleanRegionSet) (ptr : UInt64) : Bool × Bool × Nat :=
  let (isSc, sc) := unboxLeanScalar ptr
  if isSc then (true, false, sc.toNat)
  else
    let h := oleanReadHdr bs rs ptr
    if h.ok && h.tag == leanTagMpz then (false, true, 0)  -- MPZ → clean Arena DECLINE!
    else (false, false, 0)

/-! ## Iterative `Name` Decoder & Pointer-Keyed Symbol Table -/

/-- Decoded Lean `Name` fingerprint (hash63, pinned `ConstId`, `nsGroup`, `isAnonymous`). -/
structure OleanNameInfo where
  ok        : Bool   := false
  isAnon    : Bool   := false
  hash63    : UInt64 := 0
  nsGroup   : UInt32 := 1
  pinnedCid : ConstId := notFound32
  deriving Inhabited

def oleanCollectNamePartsLoop (bs : Array UInt8) (rs : OleanRegionSet) :
    Nat → UInt64 → Array (Bool × Array UInt8 × Nat) → Bool × Array (Bool × Array UInt8 × Nat)
  | 0, _, acc => (false, acc)
  | rem + 1, ptr, acc =>
    let (isSc, sc) := unboxLeanScalar ptr
    if isSc then (sc == (0 : UInt64), acc)
    else
      let h := oleanReadHdr bs rs ptr
      if !h.ok then (false, acc)
      else if h.tag == (1 : UInt8) then
        let (okP, pre) := oleanCtorField bs h 0
        let (okS, sPtr) := oleanCtorField bs h 1
        if !okP || !okS then (false, acc)
        else
          let (okB, seg) := oleanReadStringBytes bs rs sPtr
          if !okB then (false, acc)
          else oleanCollectNamePartsLoop bs rs rem pre (acc.push (true, seg, 0))
      else if h.tag == (2 : UInt8) then
        let (okP, pre) := oleanCtorField bs h 0
        let (okN, nPtr) := oleanCtorField bs h 1
        if !okP || !okN then (false, acc)
        else
          let (okV, _, nv) := oleanDecodeNat bs rs nPtr
          if !okV then (false, acc)
          else oleanCollectNamePartsLoop bs rs rem pre (acc.push (false, emptyU8 0, nv))
      else (false, acc)

/-- Iteratively decode a Lean `Name` from compacted `.olean` memory into `(hash63, nsGroup, pinnedCid)`. -/
def oleanDecodeName (bs : Array UInt8) (rs : OleanRegionSet) (ptr : UInt64) : OleanNameInfo :=
  let (ok, partsRev) := oleanCollectNamePartsLoop bs rs oleanMaxDepth ptr #[]
  if !ok then {}
  else if Nat.beq partsRev.size 0 then ⟨true, true, 1, 1, notFound32⟩
  else
    -- Walk parts top-down (reverse of `partsRev`) through `ExportNameTable` recognition!
    let rec foldParts : Nat → ExportNameTable → Nat → UInt64 → ExportNameTable × Nat × UInt64
      | 0, nt, curIdx, h63 => (nt, curIdx, h63)
      | i + 1, nt, curIdx, h63 =>
        let (isStr, seg, nv) := partsRev.getD i (true, emptyU8 0, 0)
        if isStr then
          let nt1 := nt.pushStr curIdx seg
          let sh := (hashSliceU8Loop seg 0 seg.size seg.size 0 (0x2E : UInt32)).toUInt64
          let h' := mix58 h63 (sh ||| ((1 : UInt64) <<< (33 : UInt64)))
          foldParts i nt1 (nt.size) h'
        else
          let nt1 := nt.pushNum curIdx nv
          let h' := mix58 h63 ((UInt64.ofNat nv) ||| ((2 : UInt64) <<< (33 : UInt64)))
          foldParts i nt1 (nt.size) h'
    let (ntFin, lastIdx, h63) := foldParts partsRev.size (ExportNameTable.empty 8) 0 (0x13579BDF : UInt64)
    let pin := ntFin.pinnedCid.getD lastIdx notFound32
    let ng := ntFin.nsGroup.getD lastIdx 1
    let hNonZero := if (h63 &&& keyMask63) == (0 : UInt64) then (1 : UInt64) else (h63 &&& keyMask63)
    ⟨true, false, hNonZero, ng, pin⟩

/-! ## `Level` & `Expr` Decoders (Phase A `EnvExprSoA` & Phase B Lazy `ScratchExprSoA`) -/

def findOleanLvlParamLoop (lpHashes : Array UInt64) (h : UInt64) : Nat → Nat → UInt32
  | 0, _ => notFound32
  | rem + 1, i =>
    if Nat.ble lpHashes.size i then notFound32
    else if lpHashes.getD i 0 == h then UInt32.ofNat i
    else findOleanLvlParamLoop lpHashes h rem (i + 1)

def oleanDecodeLevelToEnv (bs : Array UInt8) (rs : OleanRegionSet) (lpHashes : Array UInt64) :
    Nat → UInt64 → EnvLevelSoA → Bool × EnvLevelSoA × LevelId
  | 0, _, el => (false, el, 0)
  | fuel + 1, ptr, el =>
    let (isSc, sc) := unboxLeanScalar ptr
    if isSc then (sc == (0 : UInt64), el, 0)
    else
      let h := oleanReadHdr bs rs ptr
      if !h.ok then (false, el, 0)
      else if h.tag == (1 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        if !ok0 then (false, el, 0)
        else
          let (ok1, el1, u) := oleanDecodeLevelToEnv bs rs lpHashes fuel p0 el
          if !ok1 then (false, el1, 0)
          else
            let (el2, su) := el1.mkSucc u
            (!isSentinel32 su, el2, su)
      else if h.tag == (2 : UInt8) || h.tag == (3 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        let (ok1, p1) := oleanCtorField bs h 1
        if !ok0 || !ok1 then (false, el, 0)
        else
          let (okA, el1, u) := oleanDecodeLevelToEnv bs rs lpHashes fuel p0 el
          if !okA then (false, el1, 0)
          else
            let (okB, el2, v) := oleanDecodeLevelToEnv bs rs lpHashes fuel p1 el1
            if !okB then (false, el2, 0)
            else
              let (el3, m) := if h.tag == (2 : UInt8) then el2.mkMax u v else el2.mkIMax u v
              (!isSentinel32 m, el3, m)
      else if h.tag == (4 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        if !ok0 then (false, el, 0)
        else
          let nm := oleanDecodeName bs rs p0
          if !nm.ok then (false, el, 0)
          else
            let pIdx := findOleanLvlParamLoop lpHashes nm.hash63 lpHashes.size 0
            if pIdx == notFound32 then (false, el, 0)
            else
              let (el1, u) := el.mkParam pIdx
              (!isSentinel32 u, el1, u)
      else (false, el, 0)

def oleanDecodeLevelToScratch (bs : Array UInt8) (rs : OleanRegionSet) (lpHashes : Array UInt64)
    (epoch : UInt32) : Nat → UInt64 → ConIxArena → Bool × ConIxArena × LevelId
  | 0, _, a => (false, a, 0)
  | fuel + 1, ptr, a =>
    let (isSc, sc) := unboxLeanScalar ptr
    if isSc then (sc == (0 : UInt64), a, 0)
    else
      let h := oleanReadHdr bs rs ptr
      if !h.ok then (false, a, 0)
      else if h.tag == (1 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        if !ok0 then (false, a, 0)
        else
          let (ok1, a1, u) := oleanDecodeLevelToScratch bs rs lpHashes epoch fuel p0 a
          if !ok1 then (false, a1, 0)
          else
            let (a2, su) := a1.mkLvlSucc u epoch
            (!isSentinel32 su, a2, su)
      else if h.tag == (2 : UInt8) || h.tag == (3 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        let (ok1, p1) := oleanCtorField bs h 1
        if !ok0 || !ok1 then (false, a, 0)
        else
          let (okA, a1, u) := oleanDecodeLevelToScratch bs rs lpHashes epoch fuel p0 a
          if !okA then (false, a1, 0)
          else
            let (okB, a2, v) := oleanDecodeLevelToScratch bs rs lpHashes epoch fuel p1 a1
            if !okB then (false, a2, 0)
            else
              let (a3, m) := if h.tag == (2 : UInt8) then a2.mkLvlMax u v epoch else a2.mkLvlIMax u v epoch
              (!isSentinel32 m, a3, m)
      else if h.tag == (4 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        if !ok0 then (false, a, 0)
        else
          let nm := oleanDecodeName bs rs p0
          if !nm.ok then (false, a, 0)
          else
            let pIdx := findOleanLvlParamLoop lpHashes nm.hash63 lpHashes.size 0
            if pIdx == notFound32 then (false, a, 0)
            else
              let (a1, u) := a.mkLvlParam pIdx epoch
              (!isSentinel32 u, a1, u)
      else (false, a, 0)

def oleanDecodeExprToEnv (bs : Array UInt8) (rs : OleanRegionSet) (nameToCid : EnvHashMap64)
    (lpHashes : Array UInt64) :
    Nat → UInt64 → ConIxEnv → UInt32 → Bool × ConIxEnv × ExprId × UInt32
  | 0, _, env, dm => (false, env, nullHandle, dm)
  | fuel + 1, ptr, env, dm =>
    let h := oleanReadHdr bs rs ptr
    if !h.ok then (false, env, nullHandle, dm)
    else if h.tag == (0 : UInt8) then
      -- BVar
      let (ok0, p0) := oleanCtorField bs h 0
      let (okN, _, bv) := if ok0 then oleanDecodeNat bs rs p0 else (false, false, 0)
      if !okN then (false, env, nullHandle, dm)
      else
        let (e1, id) := env.mkBVar (UInt32.ofNat bv)
        (!isSentinel32 id, e1, id, dm)
    else if h.tag == (3 : UInt8) then
      -- Sort
      let (ok0, p0) := oleanCtorField bs h 0
      if !ok0 then (false, env, nullHandle, dm)
      else
        let (okL, lvls1, u) := oleanDecodeLevelToEnv bs rs lpHashes 64 p0 env.levels
        if !okL then (false, { env with levels := lvls1 }, nullHandle, dm)
        else
          let (e1, id) := ({ env with levels := lvls1 }).mkSort u
          (!isSentinel32 id, e1, id, dm)
    else if h.tag == (4 : UInt8) then
      -- Const
      let (ok0, nmPtr) := oleanCtorField bs h 0
      let (ok1, usPtr) := oleanCtorField bs h 1
      if !ok0 || !ok1 then (false, env, nullHandle, dm)
      else
        let nm := oleanDecodeName bs rs nmPtr
        let cid := if nm.ok then nameToCid.getRaw nm.hash63 else notFound32
        if cid == notFound32 then (false, env, nullHandle, dm)
        else
          let (okList, uPtrs) := oleanReadListPtrsLoop bs rs 128 usPtr (emptyU64 4)
          if !okList then (false, env, nullHandle, dm)
          else
            let rec decUs : Nat → Nat → EnvLevelSoA → Array LevelId → Bool × EnvLevelSoA × Array LevelId
              | 0, _, el, acc => (true, el, acc)
              | r + 1, j, el, acc =>
                if Nat.ble uPtrs.size j then (true, el, acc)
                else
                  let (okU, el1, u) := oleanDecodeLevelToEnv bs rs lpHashes 64 (uPtrs.getD j 0) el
                  if !okU then (false, el1, acc) else decUs r (j + 1) el1 (acc.push u)
            let (okUs, lvls1, us) := decUs uPtrs.size 0 env.levels (emptyU32 uPtrs.size)
            if !okUs then (false, { env with levels := lvls1 }, nullHandle, dm)
            else
              let dm' := u32Max dm (env.consts.maxDepKeyAt cid)
              let (e1, id) := ({ env with levels := lvls1 }).mkConst cid us
              (!isSentinel32 id, e1, id, dm')
    else if h.tag == (5 : UInt8) then
      -- App
      let (ok0, fPtr) := oleanCtorField bs h 0
      let (ok1, aPtr) := oleanCtorField bs h 1
      if !ok0 || !ok1 then (false, env, nullHandle, dm)
      else
        let (okF, e1, fid, dm1) := oleanDecodeExprToEnv bs rs nameToCid lpHashes fuel fPtr env dm
        if !okF then (false, e1, nullHandle, dm1)
        else
          let (okA, e2, aid, dm2) := oleanDecodeExprToEnv bs rs nameToCid lpHashes fuel aPtr e1 dm1
          if !okA then (false, e2, nullHandle, dm2)
          else
            let (e3, id) := e2.mkApp fid aid
            (!isSentinel32 id, e3, id, dm2)
    else if h.tag == (6 : UInt8) || h.tag == (7 : UInt8) then
      -- Lam (6) / ForallE (7): field 0 = binderName, field 1 = binderType, field 2 = body
      let (ok1, tyPtr) := oleanCtorField bs h 1
      let (ok2, bdPtr) := oleanCtorField bs h 2
      if !ok1 || !ok2 then (false, env, nullHandle, dm)
      else
        let (okT, e1, tid, dm1) := oleanDecodeExprToEnv bs rs nameToCid lpHashes fuel tyPtr env dm
        if !okT then (false, e1, nullHandle, dm1)
        else
          let (okB, e2, bid, dm2) := oleanDecodeExprToEnv bs rs nameToCid lpHashes fuel bdPtr e1 dm1
          if !okB then (false, e2, nullHandle, dm2)
          else
            let (e3, id) :=
              if h.tag == (6 : UInt8) then e2.mkLam tid bid (inferEnvLamPwCode e2 tid bid)
              else e2.mkForallE tid bid (inferEnvBinderPwCode e2 tid bid)
            (!isSentinel32 id, e3, id, dm2)
    else if h.tag == (8 : UInt8) then
      -- LetE: field 0 = declName, 1 = ty, 2 = val, 3 = body
      let (ok1, tyPtr) := oleanCtorField bs h 1
      let (ok2, vlPtr) := oleanCtorField bs h 2
      let (ok3, bdPtr) := oleanCtorField bs h 3
      if !ok1 || !ok2 || !ok3 then (false, env, nullHandle, dm)
      else
        let (okT, e1, tid, dm1) := oleanDecodeExprToEnv bs rs nameToCid lpHashes fuel tyPtr env dm
        if !okT then (false, e1, nullHandle, dm1)
        else
          let (okV, e2, vid, dm2) := oleanDecodeExprToEnv bs rs nameToCid lpHashes fuel vlPtr e1 dm1
          if !okV then (false, e2, nullHandle, dm2)
          else
            let (okB, e3, bid, dm3) := oleanDecodeExprToEnv bs rs nameToCid lpHashes fuel bdPtr e2 dm2
            if !okB then (false, e3, nullHandle, dm3)
            else
              let (e4, id) := e3.mkLetE tid vid bid
              (!isSentinel32 id, e4, id, dm3)
    else if h.tag == (9 : UInt8) then
      -- Lit (0 = NatVal, 1 = StrVal)
      let (ok0, lPtr) := oleanCtorField bs h 0
      if !ok0 then (false, env, nullHandle, dm)
      else
        let lh := oleanReadHdr bs rs lPtr
        if !lh.ok then (false, env, nullHandle, dm)
        else if lh.tag == (0 : UInt8) then
          let (okF, nPtr) := oleanCtorField bs lh 0
          let (okN, _, nv) := if okF then oleanDecodeNat bs rs nPtr else (false, false, 0)
          if !okN then (false, env, nullHandle, dm)
          else
            let (e1, id) := env.mkNatLit nv
            (!isSentinel32 id, e1, id, dm)
        else if lh.tag == (1 : UInt8) then
          let (okF, sPtr) := oleanCtorField bs lh 0
          let (okS, sb) := if okF then oleanReadStringBytes bs rs sPtr else (false, emptyU8 0)
          if !okS then (false, env, nullHandle, dm)
          else
            let (e1, id) := env.mkStrLit sb
            (!isSentinel32 id, e1, id, dm)
        else (false, env, nullHandle, dm)
    else if h.tag == (10 : UInt8) then
      -- MData: unwrap field 1 (`expr`)
      let (ok1, ePtr) := oleanCtorField bs h 1
      if !ok1 then (false, env, nullHandle, dm)
      else oleanDecodeExprToEnv bs rs nameToCid lpHashes fuel ePtr env dm
    else if h.tag == (11 : UInt8) then
      -- Proj: field 0 = typeName, 1 = idx, 2 = structExpr
      let (ok0, tPtr) := oleanCtorField bs h 0
      let (ok1, iPtr) := oleanCtorField bs h 1
      let (ok2, sPtr) := oleanCtorField bs h 2
      if !ok0 || !ok1 || !ok2 then (false, env, nullHandle, dm)
      else
        let nm := oleanDecodeName bs rs tPtr
        let scid := if nm.ok then nameToCid.getRaw nm.hash63 else notFound32
        let (okN, _, fIdx) := oleanDecodeNat bs rs iPtr
        if scid == notFound32 || !okN then (false, env, nullHandle, dm)
        else
          let (okS, e1, sid, dm1) := oleanDecodeExprToEnv bs rs nameToCid lpHashes fuel sPtr env dm
          if !okS then (false, e1, nullHandle, dm1)
          else
            let (e2, id) := e1.mkProj scid (UInt32.ofNat fIdx) sid
            (!isSentinel32 id, e2, id, u32Max dm1 (e1.consts.maxDepKeyAt scid))
    else (false, env, nullHandle, dm)

/-- Phase-B lazy `.olean` `.thm`/`.opaq` proof decoder: walks compacted-region heap
pointers directly into worker-local `ScratchExprSoA` (`bit 29 = 1`) with `EpochMap64`
pointer-memoization so DAG sharing in `.olean` never blows up! -/
def oleanDecodeExprToScratch (bs : Array UInt8) (rs : OleanRegionSet) (nameToCid : EnvHashMap64)
    (lpHashes : Array UInt64) (epoch : UInt32) :
    Nat → UInt64 → ConIxArena → EpochMap64 → Bool × ConIxArena × EpochMap64 × ExprId
  | 0, _, a, memo => (false, a, memo, nullHandle)
  | fuel + 1, ptr, a, memo =>
    let pKey := (ptr >>> (3 : UInt64)) &&& keyMask63
    let hit := memo.getSessionRaw pKey epoch
    if hit != notFound32 then (true, a, memo, hit)
    else
      let h := oleanReadHdr bs rs ptr
      if !h.ok then (false, a, memo, nullHandle)
      else
        let (ok, a', memo', id) : Bool × ConIxArena × EpochMap64 × ExprId :=
          if h.tag == (0 : UInt8) then
            let (ok0, p0) := oleanCtorField bs h 0
            let (okN, _, bv) := if ok0 then oleanDecodeNat bs rs p0 else (false, false, 0)
            if !okN then (false, a, memo, nullHandle)
            else
              let (a1, id) := a.mkBVar (UInt32.ofNat bv) epoch
              (!isSentinel32 id, a1, memo, id)
          else if h.tag == (3 : UInt8) then
            let (ok0, p0) := oleanCtorField bs h 0
            if !ok0 then (false, a, memo, nullHandle)
            else
              let (okL, a1, u) := oleanDecodeLevelToScratch bs rs lpHashes epoch 64 p0 a
              if !okL then (false, a1, memo, nullHandle)
              else
                let (a2, id) := a1.mkSort u epoch
                (!isSentinel32 id, a2, memo, id)
          else if h.tag == (4 : UInt8) then
            let (ok0, nmPtr) := oleanCtorField bs h 0
            let (ok1, usPtr) := oleanCtorField bs h 1
            if !ok0 || !ok1 then (false, a, memo, nullHandle)
            else
              let nm := oleanDecodeName bs rs nmPtr
              let cid := if nm.ok then nameToCid.getRaw nm.hash63 else notFound32
              if cid == notFound32 then (false, a, memo, nullHandle)
              else
                let (okList, uPtrs) := oleanReadListPtrsLoop bs rs 128 usPtr (emptyU64 4)
                if !okList then (false, a, memo, nullHandle)
                else
                  let rec decUs : Nat → Nat → ConIxArena → Array LevelId → Bool × ConIxArena × Array LevelId
                    | 0, _, ar, acc => (true, ar, acc)
                    | r + 1, j, ar, acc =>
                      if Nat.ble uPtrs.size j then (true, ar, acc)
                      else
                        let (okU, ar1, u) := oleanDecodeLevelToScratch bs rs lpHashes epoch 64 (uPtrs.getD j 0) ar
                        if !okU then (false, ar1, acc) else decUs r (j + 1) ar1 (acc.push u)
                  let (okUs, a1, us) := decUs uPtrs.size 0 a (emptyU32 uPtrs.size)
                  if !okUs then (false, a1, memo, nullHandle)
                  else
                    let (a2, id) := a1.mkConst cid us epoch
                    (!isSentinel32 id, a2, memo, id)
          else if h.tag == (5 : UInt8) then
            let (ok0, fPtr) := oleanCtorField bs h 0
            let (ok1, aPtr) := oleanCtorField bs h 1
            if !ok0 || !ok1 then (false, a, memo, nullHandle)
            else
              let (okF, a1, m1, fid) := oleanDecodeExprToScratch bs rs nameToCid lpHashes epoch fuel fPtr a memo
              if !okF then (false, a1, m1, nullHandle)
              else
                let (okA, a2, m2, aid) := oleanDecodeExprToScratch bs rs nameToCid lpHashes epoch fuel aPtr a1 m1
                if !okA then (false, a2, m2, nullHandle)
                else
                  let (a3, id) := a2.mkApp fid aid epoch
                  (!isSentinel32 id, a3, m2, id)
          else if h.tag == (6 : UInt8) || h.tag == (7 : UInt8) then
            let (ok1, tyPtr) := oleanCtorField bs h 1
            let (ok2, bdPtr) := oleanCtorField bs h 2
            if !ok1 || !ok2 then (false, a, memo, nullHandle)
            else
              let (okT, a1, m1, tid) := oleanDecodeExprToScratch bs rs nameToCid lpHashes epoch fuel tyPtr a memo
              if !okT then (false, a1, m1, nullHandle)
              else
                let (okB, a2, m2, bid) := oleanDecodeExprToScratch bs rs nameToCid lpHashes epoch fuel bdPtr a1 m1
                if !okB then (false, a2, m2, nullHandle)
                else
                  let (a3, id) :=
                    if h.tag == (6 : UInt8) then a2.mkLam tid bid (inferScratchLamPwCode a2 tid bid) epoch
                    else a2.mkForallE tid bid (inferScratchBinderPwCode a2 tid bid) epoch
                  (!isSentinel32 id, a3, m2, id)
          else if h.tag == (8 : UInt8) then
            let (ok1, tyPtr) := oleanCtorField bs h 1
            let (ok2, vlPtr) := oleanCtorField bs h 2
            let (ok3, bdPtr) := oleanCtorField bs h 3
            if !ok1 || !ok2 || !ok3 then (false, a, memo, nullHandle)
            else
              let (okT, a1, m1, tid) := oleanDecodeExprToScratch bs rs nameToCid lpHashes epoch fuel tyPtr a memo
              if !okT then (false, a1, m1, nullHandle)
              else
                let (okV, a2, m2, vid) := oleanDecodeExprToScratch bs rs nameToCid lpHashes epoch fuel vlPtr a1 m1
                if !okV then (false, a2, m2, nullHandle)
                else
                  let (okB, a3, m3, bid) := oleanDecodeExprToScratch bs rs nameToCid lpHashes epoch fuel bdPtr a2 m2
                  if !okB then (false, a3, m3, nullHandle)
                  else
                    let (a4, id) := a3.mkLetE tid vid bid epoch
                    (!isSentinel32 id, a4, m3, id)
          else if h.tag == (9 : UInt8) then
            let (ok0, lPtr) := oleanCtorField bs h 0
            if !ok0 then (false, a, memo, nullHandle)
            else
              let lh := oleanReadHdr bs rs lPtr
              if !lh.ok then (false, a, memo, nullHandle)
              else if lh.tag == (0 : UInt8) then
                let (okF, nPtr) := oleanCtorField bs lh 0
                let (okN, _, nv) := if okF then oleanDecodeNat bs rs nPtr else (false, false, 0)
                if !okN then (false, a, memo, nullHandle)
                else
                  let (a1, id) := a.mkNatLit nv epoch
                  (!isSentinel32 id, a1, memo, id)
              else if lh.tag == (1 : UInt8) then
                let (okF, sPtr) := oleanCtorField bs lh 0
                let (okS, sb) := if okF then oleanReadStringBytes bs rs sPtr else (false, emptyU8 0)
                if !okS then (false, a, memo, nullHandle)
                else
                  let (a1, id) := a.mkStrLit sb epoch
                  (!isSentinel32 id, a1, memo, id)
              else (false, a, memo, nullHandle)
          else if h.tag == (10 : UInt8) then
            let (ok1, ePtr) := oleanCtorField bs h 1
            if !ok1 then (false, a, memo, nullHandle)
            else oleanDecodeExprToScratch bs rs nameToCid lpHashes epoch fuel ePtr a memo
          else if h.tag == (11 : UInt8) then
            let (ok0, tPtr) := oleanCtorField bs h 0
            let (ok1, iPtr) := oleanCtorField bs h 1
            let (ok2, sPtr) := oleanCtorField bs h 2
            if !ok0 || !ok1 || !ok2 then (false, a, memo, nullHandle)
            else
              let nm := oleanDecodeName bs rs tPtr
              let scid := if nm.ok then nameToCid.getRaw nm.hash63 else notFound32
              let (okN, _, fIdx) := oleanDecodeNat bs rs iPtr
              if scid == notFound32 || !okN then (false, a, memo, nullHandle)
              else
                let (okS, a1, m1, sid) := oleanDecodeExprToScratch bs rs nameToCid lpHashes epoch fuel sPtr a memo
                if !okS then (false, a1, m1, nullHandle)
                else
                  let (a2, id) := a1.mkProj scid (UInt32.ofNat fIdx) sid epoch
                  (!isSentinel32 id, a2, m1, id)
          else (false, a, memo, nullHandle)
        if !ok then (false, a', memo', nullHandle)
        else (true, a', memo'.insertSession pKey id epoch, id)

/-! ## `ModuleData` Phase-A Loader & Phase-B Lazy Proof Entry Point -/

structure OleanLoadResult where
  ok          : Bool := false
  status      : UInt32 := arenaAccept
  regions     : OleanRegionSet := {}
  env         : ConIxEnv := ConIxEnv.empty 128 256
  nameToCid   : EnvHashMap64 := EnvHashMap64.empty 128
  taskLpOff   : Array UInt32 := emptyU32 64
  taskLpLen   : Array UInt32 := emptyU32 64
  taskLpPool  : Array UInt64 := emptyU64 64
  perm        : Array UInt32 := emptyU32 0
  deriving Inhabited

def oleanDecodeLpHashesLoop (bs : Array UInt8) (rs : OleanRegionSet) (lpPtrs : Array UInt64) :
    Nat → Nat → Array UInt64 → Bool × Array UInt64
  | 0, _, acc => (true, acc)
  | rem + 1, i, acc =>
    if Nat.ble lpPtrs.size i then (true, acc)
    else
      let nm := oleanDecodeName bs rs (lpPtrs.getD i 0)
      if !nm.ok then (false, acc)
      else oleanDecodeLpHashesLoop bs rs lpPtrs rem (i + 1) (acc.push nm.hash63)

def appendU64ArrLoop (src : Array UInt64) : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if Nat.ble src.size i then dst
    else appendU64ArrLoop src rem (i + 1) (dst.push (src.getD i 0))

def oleanKeyOfHash (h63 : UInt64) (cid : ConstId) : Key .anon :=
  match cidToRole? cid with
  | some r => .role r
  | none =>
    let b0 := pushU64LEBytes (emptyU8 64) h63
    let b1 := appendU8ArrLoop (mkFillU8 56 0) 56 0 b0
    .id ⟨ByteArray.mk b1⟩

def loadOleanConstsLoop (bs : Array UInt8) (rs : OleanRegionSet) (ciPtrs : Array UInt64)
    (allowAxioms : Bool) :
    Nat → Nat → UInt32 → UInt32 → ConIxEnv → EnvHashMap64 →
    Array UInt32 → Array UInt32 → Array UInt32 → Array UInt64 →
    UInt32 × UInt32 × UInt32 × ConIxEnv × EnvHashMap64 × Array UInt32 × Array UInt32 × Array UInt32 × Array UInt64
  | 0, _, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool =>
    (arenaAccept, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool)
  | rem + 1, i, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool =>
    if Nat.ble ciPtrs.size i then
      (arenaAccept, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool)
    else
      let cp := ciPtrs.getD i 0
      let ch := oleanReadHdr bs rs cp
      if !ch.ok || Nat.blt 7 ch.tag.toNat then
        (arenaReject, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool)
      else
        let (okV, valPtr) := oleanCtorField bs ch 0
        let vh := if okV then oleanReadHdr bs rs valPtr else {}
        let (okCV, cvPtr) := if vh.ok then oleanCtorField bs vh 0 else (false, 0)
        let cvh := if okCV then oleanReadHdr bs rs cvPtr else {}
        if !cvh.ok || cvh.tag != (0 : UInt8) || Nat.blt cvh.other.toNat 3 then
          (arenaReject, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool)
        else
          let (okN, nmPtr) := oleanCtorField bs cvh 0
          let (okL, lpPtr) := oleanCtorField bs cvh 1
          let (okT, tyPtr) := oleanCtorField bs cvh 2
          if !okN || !okL || !okT then
            (arenaReject, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool)
          else
            let nm := oleanDecodeName bs rs nmPtr
            let (okLps, lpPtrs) := oleanReadListPtrsLoop bs rs 64 lpPtr (emptyU64 4)
            let (okLH, lpHashes) :=
              if okLps then oleanDecodeLpHashesLoop bs rs lpPtrs lpPtrs.size 0 (emptyU64 lpPtrs.size)
              else (false, emptyU64 0)
            if !nm.ok || !okLH then
              (arenaReject, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool)
            else if nm.pinnedCid == cidSorryAxMarker then
              -- Tolerate `sorryAx` declaration without installing it
              loadOleanConstsLoop bs rs ciPtrs allowAxioms rem (i + 1) nextCid declSeq env n2c tns lOffs lLens lPool
            else if n2c.getRaw nm.hash63 != notFound32 then
              -- Duplicate constant name → REJECT!
              (arenaReject, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool)
            else
              let (cid, nextCid') :=
                if nm.pinnedCid != notFound32 && cmetaKind (env.consts.meta0At nm.pinnedCid) == ckindEmpty then
                  (nm.pinnedCid, nextCid)
                else (nextCid, nextCid + (1 : UInt32))
              let n2c1 := n2c.insert nm.hash63 cid
              let key := oleanKeyOfHash nm.hash63 cid
              let (okTy, env1, tyId, dm1) := oleanDecodeExprToEnv bs rs n2c1 lpHashes 4096 tyPtr env 0
              if !okTy then
                (arenaReject, nextCid', declSeq, env1, n2c1, tns, lOffs, lLens, lPool)
              else if ch.tag == (1 : UInt8) then
                -- `ConstantInfo.defnInfo` (`DefinitionVal`: field 0 = ConstantVal, field 1 = value)
                let (okBody, bodyPtr) := oleanCtorField bs vh 1
                if !okBody then (arenaReject, nextCid', declSeq, env1, n2c1, tns, lOffs, lLens, lPool)
                else
                  let (okVl, env2, valId, dm2) := oleanDecodeExprToEnv bs rs n2c1 lpHashes 4096 bodyPtr env1 dm1
                  if !okVl then (arenaReject, nextCid', declSeq, env2, n2c1, tns, lOffs, lLens, lPool)
                  else
                    let myKey := computeSchedKey declSeq nm.nsGroup dm2
                    let env3 := installConstWithMasks env2 cid key ckindDefn hintRegular true
                      (UInt32.ofNat lpHashes.size) tyId valId 1 0 declSeq myKey 0
                    let lo := lPool.size
                    let tFlags := taskFlagIsDefn ||| taskFlagSrcOlean
                    let tasks' := env3.tasks.pushTask cid declSeq 0 tFlags
                      bodyPtr.toUInt32 (bodyPtr >>> (32 : UInt64)).toUInt32
                    loadOleanConstsLoop bs rs ciPtrs allowAxioms rem (i + 1) nextCid' (declSeq + (1 : UInt32))
                      { env3 with tasks := tasks' } n2c1 (tns.push nm.nsGroup)
                      (lOffs.push (UInt32.ofNat lo)) (lLens.push (UInt32.ofNat lpHashes.size))
                      (appendU64ArrLoop lpHashes lpHashes.size 0 lPool)
              else if ch.tag == (2 : UInt8) then
                -- `ConstantInfo.thmInfo` (`TheoremVal`: field 0 = ConstantVal, field 1 = value)
                -- LAZY PROOF BODY: do NOT decode `bodyPtr` into `EnvExprSoA`!
                let (okBody, bodyPtr) := oleanCtorField bs vh 1
                if !okBody then (arenaReject, nextCid', declSeq, env1, n2c1, tns, lOffs, lLens, lPool)
                else
                  let myKey := computeSchedKey declSeq nm.nsGroup dm1
                  let env2 := installConstWithMasks env1 cid key ckindThm hintOpaque false
                    (UInt32.ofNat lpHashes.size) tyId nullHandle 0 0 declSeq myKey 0
                  let lo := lPool.size
                  let tFlags := taskFlagIsThm ||| taskFlagSrcOlean
                  let tasks' := env2.tasks.pushTask cid declSeq 0 tFlags
                    bodyPtr.toUInt32 (bodyPtr >>> (32 : UInt64)).toUInt32
                  loadOleanConstsLoop bs rs ciPtrs allowAxioms rem (i + 1) nextCid' (declSeq + (1 : UInt32))
                    { env2 with tasks := tasks' } n2c1 (tns.push nm.nsGroup)
                    (lOffs.push (UInt32.ofNat lo)) (lLens.push (UInt32.ofNat lpHashes.size))
                    (appendU64ArrLoop lpHashes lpHashes.size 0 lPool)
              else if ch.tag == (3 : UInt8) then
                -- `ConstantInfo.opaqueInfo` (`OpaqueVal`: field 0 = ConstantVal, field 1 = value)
                let (okBody, bodyPtr) := oleanCtorField bs vh 1
                if !okBody then (arenaReject, nextCid', declSeq, env1, n2c1, tns, lOffs, lLens, lPool)
                else
                  let myKey := computeSchedKey declSeq nm.nsGroup dm1
                  let env2 := installConstWithMasks env1 cid key ckindOpaque hintOpaque false
                    (UInt32.ofNat lpHashes.size) tyId nullHandle 0 0 declSeq myKey 0
                  let lo := lPool.size
                  let tFlags := taskFlagIsOpaque ||| taskFlagSrcOlean
                  let tasks' := env2.tasks.pushTask cid declSeq 0 tFlags
                    bodyPtr.toUInt32 (bodyPtr >>> (32 : UInt64)).toUInt32
                  loadOleanConstsLoop bs rs ciPtrs allowAxioms rem (i + 1) nextCid' (declSeq + (1 : UInt32))
                    { env2 with tasks := tasks' } n2c1 (tns.push nm.nsGroup)
                    (lOffs.push (UInt32.ofNat lo)) (lLens.push (UInt32.ofNat lpHashes.size))
                    (appendU64ArrLoop lpHashes lpHashes.size 0 lPool)
              else
                -- `Axiom` (0), `Quot` (4), `Induct` (5), `Ctor` (6), `Rec` (7)
                let isStdAx := cid == cidPropext || cid == cidChoice || cid == cidQuotSound
                if ch.tag == (0 : UInt8) && !isStdAx && !allowAxioms then
                  (arenaDecline, nextCid', declSeq, env1, n2c1, tns, lOffs, lLens, lPool)
                else
                  let ckind :=
                    if ch.tag == (5 : UInt8) then ckindInd
                    else if ch.tag == (6 : UInt8) then ckindCtor
                    else if ch.tag == (7 : UInt8) then ckindRec
                    else ckindAxiom
                  let myKey := computeSchedKey declSeq nm.nsGroup dm1
                  let env2 := installConstWithMasks env1 cid key ckind hintOpaque false
                    (UInt32.ofNat lpHashes.size) tyId nullHandle 0 0 declSeq myKey 0
                  let lo := lPool.size
                  let tFlags := taskFlagNeedsFallback ||| taskFlagSrcOlean
                  let tasks' := env2.tasks.pushTask cid declSeq 0 tFlags 0 0
                  loadOleanConstsLoop bs rs ciPtrs allowAxioms rem (i + 1) nextCid' (declSeq + (1 : UInt32))
                    { env2 with tasks := tasks' } n2c1 (tns.push nm.nsGroup)
                    (lOffs.push (UInt32.ofNat lo)) (lLens.push (UInt32.ofNat lpHashes.size))
                    (appendU64ArrLoop lpHashes lpHashes.size 0 lPool)

/-- Load one or more `.olean` `v1`–`v4` regions into `ConIxEnv` (`PhaseA`), eliding `.thm`
proof bodies from `EnvExprSoA` and scheduling Phase-B tasks via `Order.scheduleEnvTasks`. -/
def loadOleanBytes (bs : Array UInt8) (allowAxioms : Bool := false) : OleanLoadResult :=
  let rs := parseOleanRegionSet bs
  if !rs.ok || Nat.beq rs.regions.size 0 then { status := arenaReject }
  else
    let rec loadMods : Nat → Nat → UInt32 → UInt32 → ConIxEnv → EnvHashMap64 →
        Array UInt32 → Array UInt32 → Array UInt32 → Array UInt64 →
        UInt32 × ConIxEnv × EnvHashMap64 × Array UInt32 × Array UInt32 × Array UInt32 × Array UInt64
      | 0, _, _, _, env, n2c, tns, lOffs, lLens, lPool =>
        (arenaAccept, env, n2c, tns, lOffs, lLens, lPool)
      | rem + 1, mi, nextCid, declSeq, env, n2c, tns, lOffs, lLens, lPool =>
        if Nat.ble rs.regions.size mi then
          (arenaAccept, env, n2c, tns, lOffs, lLens, lPool)
        else
          let desc := rs.regions.getD mi {}
          let rh := oleanReadHdr bs rs desc.rootPtr
          if !rh.ok || rh.tag != (0 : UInt8) || Nat.blt rh.other.toNat 5 then
            (arenaReject, env, n2c, tns, lOffs, lLens, lPool)
          else
            let (okCI, ciArrPtr) := oleanCtorField bs rh 2
            let (okPtrs, ciPtrs) := if okCI then oleanReadArrayPtrs bs rs ciArrPtr else (false, emptyU64 0)
            if !okPtrs then (arenaReject, env, n2c, tns, lOffs, lLens, lPool)
            else
              let (stC, nextCid1, declSeq1, env1, n2c1, tns1, lOffs1, lLens1, lPool1) :=
                loadOleanConstsLoop bs rs ciPtrs allowAxioms ciPtrs.size 0
                  nextCid declSeq env n2c tns lOffs lLens lPool
              if stC != arenaAccept then
                (stC, env1, n2c1, tns1, lOffs1, lLens1, lPool1)
              else
                loadMods rem (mi + 1) nextCid1 declSeq1 env1 n2c1 tns1 lOffs1 lLens1 lPool1
    let (stFin, env1, n2c1, tns1, lOffs1, lLens1, lPool1) :=
      loadMods rs.regions.size 0 cidFirstUser 0 (ConIxEnv.empty 128 256) (EnvHashMap64.empty 128)
        (emptyU32 64) (emptyU32 64) (emptyU32 64) (emptyU64 64)
    if stFin != arenaAccept then { ok := false, status := stFin, regions := rs }
    else
      let (env2, perm) := scheduleEnvTasks env1 tns1 orderChunkSize
      ⟨true, arenaAccept, rs, env2, n2c1, lOffs1, lLens1, lPool1, perm⟩

/-- Phase-B lazy `.thm`/`.opaq` proof decoder for `.olean` tasks: reconstructs the
64-bit virtual `bodyPtr` from `(proofByteOff, proofByteLen)` and decodes directly
into worker-local `ScratchExprSoA` (`bit 29 = 1`)! -/
def decodeOleanTaskProofToScratch (bs : Array UInt8) (ol : OleanLoadResult) (origTaskIdx : Nat)
    (ptrLo ptrHi : UInt32) (a : ConIxArena) (epoch : UInt32) : Bool × ConIxArena × ExprId :=
  let bodyPtr : UInt64 := ptrLo.toUInt64 ||| (ptrHi.toUInt64 <<< (32 : UInt64))
  if bodyPtr == (0 : UInt64) then (false, a, nullHandle)
  else
    let lo := (ol.taskLpOff.getD origTaskIdx 0).toNat
    let ln := (ol.taskLpLen.getD origTaskIdx 0).toNat
    let rec gatherLps : Nat → Nat → Array UInt64 → Array UInt64
      | 0, _, acc => acc
      | r + 1, j, acc => gatherLps r (j + 1) (acc.push (ol.taskLpPool.getD (lo + j) 0))
    let lpHashes := gatherLps ln 0 (emptyU64 ln)
    let memo0 := EpochMap64.empty 256 8
    let (ok, a1, _, eid) :=
      oleanDecodeExprToScratch bs ol.regions ol.nameToCid lpHashes epoch 4096 bodyPtr a memo0
    (ok, a1, eid)

/-! ## Pure Total Binary `.olean` `v2` & `v4` Fixture Builder (for `conIxIngressSelfTest`) -/

def oleanPushObjHdr (buf : Array UInt8) (other tag : UInt8) : Array UInt8 :=
  -- `rc = 0` (4B), `cs_sz = 0` (2B), `other` (1B), `tag` (1B)
  ((((((buf.push 0).push 0).push 0).push 0).push 0).push 0).push other |>.push tag

def oleanPushCtor (buf : Array UInt8) (baseAddr : UInt64) (tag : UInt8)
    (fields : Array UInt64) : Array UInt8 × UInt64 :=
  let ptr := baseAddr + UInt64.ofNat buf.size
  let b1 := oleanPushObjHdr buf (UInt8.ofNat fields.size) tag
  let rec go : Nat → Nat → Array UInt8 → Array UInt8
    | 0, _, acc => acc
    | r + 1, i, acc => go r (i + 1) (pushU64LEBytes acc (fields.getD i 0))
  (go fields.size 0 b1, ptr)

def oleanPushArray (buf : Array UInt8) (baseAddr : UInt64) (elems : Array UInt64) :
    Array UInt8 × UInt64 :=
  let ptr := baseAddr + UInt64.ofNat buf.size
  let b1 := oleanPushObjHdr buf 0 leanTagArray
  let b2 := pushU64LEBytes b1 (UInt64.ofNat elems.size) -- size
  let b3 := pushU64LEBytes b2 (UInt64.ofNat elems.size) -- capacity
  let rec go : Nat → Nat → Array UInt8 → Array UInt8
    | 0, _, acc => acc
    | r + 1, i, acc => go r (i + 1) (pushU64LEBytes acc (elems.getD i 0))
  (go elems.size 0 b3, ptr)

def oleanPushString (buf : Array UInt8) (baseAddr : UInt64) (strBytes : Array UInt8) :
    Array UInt8 × UInt64 :=
  let ptr := baseAddr + UInt64.ofNat buf.size
  let szWithNul := strBytes.size + 1
  let padded := ((szWithNul + 7) / 8) * 8
  let b1 := oleanPushObjHdr buf 0 leanTagString
  let b2 := pushU64LEBytes b1 (UInt64.ofNat szWithNul)      -- m_size
  let b3 := pushU64LEBytes b2 (UInt64.ofNat szWithNul)      -- m_capacity
  let b4 := pushU64LEBytes b3 (UInt64.ofNat strBytes.size)  -- m_length
  let b5 := appendU8ArrLoop strBytes strBytes.size 0 b4
  let b6 := appendU8ArrLoop (mkFillU8 (padded - strBytes.size) 0) (padded - strBytes.size) 0 b5
  (b6, ptr)

/-- Construct a real binary `.olean` (`fmtVer = 2` for `v4.34.1`, `fmtVer = 4` for `v4.37.1`)
containing a `ModuleData` with 1 theorem (`valid = true`: `idProp : ∀ (A : Prop), A → A := λ A x, x`,
`valid = false`: `badProp : Prop := Prop`) for end-to-end verification! -/
def mkOleanSelfTestBytesNamed (fmtVer : UInt8) (valid : Bool) (baseAddr : UInt64)
    (nameBytes : Array UInt8) : Array UInt8 :=
  let isV4 := Nat.ble 4 fmtVer.toNat
  let dataOff : Nat := if isV4 then 104 else 96
  -- Build placeholder header bytes [0 .. dataOff)
  let h0 : Array UInt8 := #[0x6F, 0x6C, 0x65, 0x61, 0x6E, fmtVer, 0]
  -- 33B lean_version ("4.37.1" or "4.34.1") + 40B githash ("0" * 40)
  let verBytes : Array UInt8 :=
    if isV4 then #[0x34, 0x2E, 0x33, 0x37, 0x2E, 0x31] else #[0x34, 0x2E, 0x33, 0x34, 0x2E, 0x31]
  let h1 := appendU8ArrLoop verBytes verBytes.size 0 h0
  let h2 := appendU8ArrLoop (mkFillU8 (33 - verBytes.size) 0) (33 - verBytes.size) 0 h1
  let h3 := appendU8ArrLoop (mkFillU8 40 0x30) 40 0 h2
  let h4 := pushU64LEBytes h3 baseAddr
  -- Reserve 8B (`root_ptr`) for v2 or 16B (`region_size`, `root_ptr`) for v4
  let b0 := appendU8ArrLoop (mkFillU8 (dataOff - h4.size) 0) (dataOff - h4.size) 0 h4
  -- Heap objects inside `[dataOff ..)`
  let scalarZero : UInt64 := 1   -- `(0 << 1) | 1` (`Name.anonymous`, `Level.zero`, `List.nil`, `Nat 0`)
  let scalarOne  : UInt64 := 3   -- `(1 << 1) | 1` (`Nat 1`)
  -- Name `nameBytes` (str anonymous nameBytes)
  let (b1, sNamePtr) := oleanPushString b0 baseAddr nameBytes
  let (b2, nmPtr) := oleanPushCtor b1 baseAddr 1 #[scalarZero, sNamePtr]
  -- Expr: `Sort 0` (tag 3, field 0 = Level.zero)
  let (b3, ePropPtr) := oleanPushCtor b2 baseAddr 3 #[scalarZero]
  -- Expr: `BVar 0` (tag 0, field 0 = scalar 0) and `BVar 1` (tag 0, field 0 = scalar 1)
  let (b4, eBv0Ptr) := oleanPushCtor b3 baseAddr 0 #[scalarZero]
  let (b5, eBv1Ptr) := oleanPushCtor b4 baseAddr 0 #[scalarOne]
  let (b6, tyPtr, valPtr) : Array UInt8 × UInt64 × UInt64 :=
    if valid then
      -- `ty = ForallE _ (Sort 0) (ForallE _ (BVar 0) (BVar 1))`
      let (ba, tyInner) := oleanPushCtor b5 baseAddr 7 #[scalarZero, eBv0Ptr, eBv1Ptr]
      let (bb, tyOuter) := oleanPushCtor ba baseAddr 7 #[scalarZero, ePropPtr, tyInner]
      -- `val = Lam _ (Sort 0) (Lam _ (BVar 0) (BVar 0))`
      let (bc, vlInner) := oleanPushCtor bb baseAddr 6 #[scalarZero, eBv0Ptr, eBv0Ptr]
      let (bd, vlOuter) := oleanPushCtor bc baseAddr 6 #[scalarZero, ePropPtr, vlInner]
      (bd, tyOuter, vlOuter)
    else
      -- Adversarial `Prop : Prop`!
      (b5, ePropPtr, ePropPtr)
  -- `ConstantVal`: tag 0, fields [name, levelParams=nil, type]
  let (b7, cvPtr) := oleanPushCtor b6 baseAddr 0 #[nmPtr, scalarZero, tyPtr]
  -- `TheoremVal`: tag 0, fields [ConstantVal, value, all=nil]
  let (b8, thmValPtr) := oleanPushCtor b7 baseAddr 0 #[cvPtr, valPtr, scalarZero]
  -- `ConstantInfo.thmInfo`: tag 2, fields [thmValPtr]
  let (b9, ciPtr) := oleanPushCtor b8 baseAddr 2 #[thmValPtr]
  -- Empty arrays + `constNames` + `constants`
  let (b10, emptyArrPtr) := oleanPushArray b9 baseAddr #[]
  let (b11, cnArrPtr) := oleanPushArray b10 baseAddr #[nmPtr]
  let (b12, ciArrPtr) := oleanPushArray b11 baseAddr #[ciPtr]
  -- `ModuleData`: tag 0, 5 fields (v2) or 7 fields (v4)
  let modFields : Array UInt64 :=
    if isV4 then #[emptyArrPtr, cnArrPtr, ciArrPtr, emptyArrPtr, emptyArrPtr, emptyArrPtr, emptyArrPtr]
    else #[emptyArrPtr, cnArrPtr, ciArrPtr, emptyArrPtr, emptyArrPtr]
  let (b13, rootPtr) := oleanPushCtor b12 baseAddr 0 modFields
  let regSz : UInt64 := UInt64.ofNat (b13.size - dataOff)
  -- Patch header bytes `88..dataOff`
  let patchU64 := fun (arr : Array UInt8) (off : Nat) (v : UInt64) =>
    let w := pushU64LEBytes (emptyU8 8) v
    let rec go : Nat → Nat → Array UInt8 → Array UInt8
      | 0, _, a => a
      | r + 1, j, a => go r (j + 1) (a.setIfInBounds (off + j) (w.getD j 0))
    go 8 0 arr
  if isV4 then
    patchU64 (patchU64 b13 88 regSz) 96 rootPtr
  else
    patchU64 b13 88 rootPtr

def mkOleanSelfTestBytes (fmtVer : UInt8) (valid : Bool) : Array UInt8 :=
  mkOleanSelfTestBytesNamed fmtVer valid 0x0000100000000000 #[0x69, 0x64, 0x50, 0x72, 0x6F, 0x70]

/-- Construct a 64B-aligned 2-module `"OLPK"` packed `.olean` bundle (`v2` + `v4` modules
with disjoint virtual bases) to test multi-module region resolution end-to-end! -/
def mkOleanPack2SelfTestBytes : Array UInt8 :=
  let m1 := mkOleanSelfTestBytesNamed 2 true 0x0000100000000000 #[0x69, 0x64, 0x31]
  let m2 := mkOleanSelfTestBytesNamed 4 true 0x0000200000000000 #[0x69, 0x64, 0x32]
  -- Header: magic(4B) + count(4B) + 2 × (off:8B, len:8B) = 40B, padded to 64B
  let off1 : Nat := 64
  let m1Pad := padTo64Bytes m1
  let off2 : Nat := off1 + m1Pad.size
  let h0 := pushU32LEBytes (pushU32LEBytes (emptyU8 64) oleanPackMagicLE) 2
  let h1 := pushU64LEBytes (pushU64LEBytes h0 (UInt64.ofNat off1)) (UInt64.ofNat m1.size)
  let h2 := pushU64LEBytes (pushU64LEBytes h1 (UInt64.ofNat off2)) (UInt64.ofNat m2.size)
  let h3 := padTo64Bytes h2
  let b1 := appendU8ArrLoop m1Pad m1Pad.size 0 h3
  appendU8ArrLoop m2 m2.size 0 b1

end Ix.ConIx
