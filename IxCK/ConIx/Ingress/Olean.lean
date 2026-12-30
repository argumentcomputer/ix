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

open Ix.Kernel (Key Role Level Expr HExpr ConstantVal ConstantInfo HConstInfo
  Declaration QuotKind BasisKind ReducibilityHint FinalHEnv FinalTrie KeyTrie
  CheckCache LiftCache UnliftCache DualArena CachedCheckState Env
  checkConstantValCached hStdAxiomOk quotSoundAxiomCanonEqFO quotPinHitFO
  seqInstallBasis hOptIsEqA declAnchorOkFO anchorMismatch?FO
  keyListContainsFO reservedBasisNames keyIsProjFnShapeFO
  keyIsCompilerTrustFO keyIsCompilerTrustAxiomFO keyIsCompilerTrustOpaqueFO
  keyEqArr natOpNames natDivModNames natOpEquationsFO natOpDepsFO
  hNatOpGuard hAllNatOpStoredOk substNatOpEqs hAllNatOpEqsResolveAt
  certifyNatEqsCached hConstsResolveAtC annotateCached inferCached isDefEqCached
  hAllLevelParamsDefined hThmFastAnnot? exprThmFastAnnot hUnliftIfChanged
  sorryAxName quotSoundName propextName choiceName eqName)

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

def parsePackedOleanLoop (bs : Array UInt8) (nMods dirBase dirStride : Nat) :
    Nat → Nat → Nat → Array OleanRegionDesc → Bool × Array OleanRegionDesc
  | 0, _, _, acc => (true, acc)
  | rem + 1, i, prevEnd, acc =>
    if Nat.ble nMods i then (true, acc)
    else
      let eOff := dirBase + i * dirStride
      let (okO, mOff) := bsReadU64LE bs bs.size eOff
      let (okL, mLen) := bsReadU64LE bs bs.size (eOff + 8)
      let mOffN := mOff.toNat
      let mLenN := mLen.toNat
      let mEndN := mOffN + mLenN
      if !okO || !okL || !Nat.ble prevEnd mOffN || !Nat.ble mEndN bs.size then (false, acc)
      else
        let desc := parseOleanHeaderAt bs mOffN mEndN
        if !desc.ok then (false, acc)
        else parsePackedOleanLoop bs nMods dirBase dirStride rem (i + 1) mEndN (acc.push desc)

/-- Parse either a single `.olean` file OR a packed multi-module `"OLPK"` bundle
(supporting both compact 8B-header/16B-dir bundles and `ConIxNativeElf`'s 64B-header/32B-dir
bundles, enforcing strict pairwise disjointness `prevEnd ≤ mOff` across all slices). -/
def parseOleanRegionSet (bs : Array UInt8) : OleanRegionSet :=
  if Nat.blt bs.size 8 then {}
  else
    let (okM, m4) := bsReadU32LE bs bs.size 0
    if !okM then {}
    else if m4 == oleanPackMagicLE then
      let (okN, cnt) := bsReadU32LE bs bs.size 4
      let nMods := cnt.toNat
      if !okN || Nat.beq nMods 0 then {}
      else
        let (okTot, totW) := bsReadU64LE bs bs.size 8
        let isNative32 := okTot && Nat.ble 64 bs.size && Nat.beq totW.toNat bs.size
        let dirBase := if isNative32 then 64 else 8
        let dirStride := if isNative32 then 32 else 16
        let dirEnd := dirBase + nMods * dirStride
        if !Nat.ble dirEnd bs.size then {}
        else
          let (okAll, regs) := parsePackedOleanLoop bs nMods dirBase dirStride nMods 0 dirEnd #[]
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

/-! ## Exact Canonical `Name` Interning & Read-Only Lookup (`P1-3`: Zero 63-Bit Hash Aliasing!) -/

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

/-- Fold collected `.olean` `Name` parts top-down into canonical `ExportNameTable`
(exact byte-for-byte `(parent, kind, seg/num)` deduplication, zero 63-bit hash aliasing!). -/
def oleanInternNamePartsLoop (partsRev : Array (Bool × Array UInt8 × Nat)) :
    Nat → ExportNameTable → UInt32 → ExportNameTable × UInt32
  | 0, nt, curSlot => (nt, curSlot)
  | i + 1, nt, curSlot =>
    let (isStr, seg, nv) := partsRev.getD i (true, emptyU8 0, 0)
    if isStr then
      let h63 := ExportNameTable.strHash63 curSlot.toNat seg
      let hit := ExportNameTable.findExistingStrLoop nt curSlot seg 64 (nt.dedupHead.getRaw h63)
      if hit != notFound32 then oleanInternNamePartsLoop partsRev i nt hit
      else
        let newSlot := UInt32.ofNat nt.parent.size
        oleanInternNamePartsLoop partsRev i (nt.pushStr curSlot.toNat seg) newSlot
    else
      let h63 := ExportNameTable.numHash63 curSlot.toNat nv
      let hit := ExportNameTable.findExistingNumLoop nt curSlot nv 64 (nt.dedupHead.getRaw h63)
      if hit != notFound32 then oleanInternNamePartsLoop partsRev i nt hit
      else
        let newSlot := UInt32.ofNat nt.parent.size
        oleanInternNamePartsLoop partsRev i (nt.pushNum curSlot.toNat nv) newSlot

/-- Phase-A exact canonical `.olean` `Name` interning into `ExportNameTable`. -/
def oleanInternName (bs : Array UInt8) (rs : OleanRegionSet) (ptr : UInt64)
    (nt : ExportNameTable) : Bool × ExportNameTable × UInt32 :=
  let (ok, partsRev) := oleanCollectNamePartsLoop bs rs oleanMaxDepth ptr #[]
  if !ok then (false, nt, notFound32)
  else if Nat.beq partsRev.size 0 then (true, nt, 0)
  else
    let (nt1, sl) := oleanInternNamePartsLoop partsRev partsRev.size nt 0
    (true, nt1, sl)

/-- Phase-A intern a `List Name` from `.olean` memory into canonical `Array UInt32` name slots. -/
def oleanInternNameListLoop (bs : Array UInt8) (rs : OleanRegionSet) (ptrs : Array UInt64) :
    Nat → Nat → ExportNameTable → Array UInt32 → Bool × ExportNameTable × Array UInt32
  | 0, _, nt, acc => (true, nt, acc)
  | rem + 1, i, nt, acc =>
    if Nat.ble ptrs.size i then (true, nt, acc)
    else
      let (ok, nt1, sl) := oleanInternName bs rs (ptrs.getD i 0) nt
      if !ok then (false, nt1, acc)
      else oleanInternNameListLoop bs rs ptrs rem (i + 1) nt1 (acc.push sl)

/-- Phase-B read-only exact canonical `Name` lookup in immutable `ExportNameTable`
(zero mutation, zero 63-bit hash collision aliasing!). -/
def oleanLookupNamePartsLoop (nt : ExportNameTable) (partsRev : Array (Bool × Array UInt8 × Nat)) :
    Nat → UInt32 → UInt32
  | 0, curSlot => curSlot
  | i + 1, curSlot =>
    let (isStr, seg, nv) := partsRev.getD i (true, emptyU8 0, 0)
    if isStr then
      let h63 := ExportNameTable.strHash63 curSlot.toNat seg
      let hit := ExportNameTable.findExistingStrLoop nt curSlot seg 64 (nt.dedupHead.getRaw h63)
      if hit == notFound32 then notFound32
      else oleanLookupNamePartsLoop nt partsRev i hit
    else
      let h63 := ExportNameTable.numHash63 curSlot.toNat nv
      let hit := ExportNameTable.findExistingNumLoop nt curSlot nv 64 (nt.dedupHead.getRaw h63)
      if hit == notFound32 then notFound32
      else oleanLookupNamePartsLoop nt partsRev i hit

def oleanLookupName (bs : Array UInt8) (rs : OleanRegionSet) (nt : ExportNameTable)
    (ptr : UInt64) : Bool × UInt32 :=
  let (ok, partsRev) := oleanCollectNamePartsLoop bs rs oleanMaxDepth ptr #[]
  if !ok then (false, notFound32)
  else if Nat.beq partsRev.size 0 then (true, 0)
  else
    let sl := oleanLookupNamePartsLoop nt partsRev partsRev.size 0
    (sl != notFound32, sl)

/-! ## `Level` & `Expr` Decoders (`O(DAG)`-Memoized `Expr × HExpr` + Lazy Phase-B `ScratchExprSoA`) -/

def oleanDecodeLevelToKernel (bs : Array UInt8) (rs : OleanRegionSet)
    (lpNames lpNums : Array UInt32) :
    Nat → UInt64 → ExportNameTable → UInt32 × ExportNameTable × Level
  | 0, _, nt => (arenaReject, nt, .zero)
  | fuel + 1, ptr, nt =>
    let (isSc, sc) := unboxLeanScalar ptr
    if isSc then
      if sc == (0 : UInt64) then (arenaAccept, nt, .zero) else (arenaReject, nt, .zero)
    else
      let h := oleanReadHdr bs rs ptr
      if !h.ok then (arenaReject, nt, .zero)
      else if h.tag == (1 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        if !ok0 then (arenaReject, nt, .zero)
        else
          let (st1, nt1, u) := oleanDecodeLevelToKernel bs rs lpNames lpNums fuel p0 nt
          (st1, nt1, .succ u)
      else if h.tag == (2 : UInt8) || h.tag == (3 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        let (ok1, p1) := oleanCtorField bs h 1
        if !ok0 || !ok1 then (arenaReject, nt, .zero)
        else
          let (stA, nt1, u) := oleanDecodeLevelToKernel bs rs lpNames lpNums fuel p0 nt
          if stA != arenaAccept then (stA, nt1, .zero)
          else
            let (stB, nt2, v) := oleanDecodeLevelToKernel bs rs lpNames lpNums fuel p1 nt1
            (stB, nt2, if h.tag == (2 : UInt8) then .max u v else .imax u v)
      else if h.tag == (4 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        if !ok0 then (arenaReject, nt, .zero)
        else
          let (okN, nt1, nmSl) := oleanInternName bs rs p0 nt
          if !okN then (arenaReject, nt1, .zero)
          else
            let pNum := findLvlParamNumLoop lpNames lpNums nmSl lpNames.size 0
            if pNum == notFound32 then (arenaReject, nt1, .zero)
            else (arenaAccept, nt1, .param pNum.toNat)
      else (arenaReject, nt, .zero)

@[inline] def ehMemoStore (pKey : UInt64) (nt' : ExportNameTable) (m : EHMemo)
    (e : Expr .anon) (he : HExpr .anon) :
    UInt32 × ExportNameTable × EHMemo × Expr .anon × HExpr .anon :=
  let ⟨mp, es, hs⟩ := m
  let slot := UInt32.ofNat es.size
  let m' : EHMemo := ⟨mp.insert pKey slot, es.push e, hs.push he⟩
  (arenaAccept, nt', m', e, he)

def oleanDecodeExprEHLeaf (bs : Array UInt8) (rs : OleanRegionSet)
    (lpNames lpNums : Array UInt32) (inertMask : UInt32) (pKey : UInt64) (h : LeanObjHdr)
    (nt : ExportNameTable) (memo : EHMemo) :
    UInt32 × ExportNameTable × EHMemo × Expr .anon × HExpr .anon :=
  if h.tag == (0 : UInt8) then
    let (ok0, p0) := oleanCtorField bs h 0
    let (okN, isMpz, bv) := if ok0 then oleanDecodeNat bs rs p0 else (false, false, 0)
    if !okN then (if isMpz then arenaDecline else arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
    else ehMemoStore pKey nt memo (.bvar bv) (HExpr.mkBVar bv)
  else if h.tag == (3 : UInt8) then
    let (ok0, p0) := oleanCtorField bs h 0
    if !ok0 then (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
    else
      let (stL, nt1, u) := oleanDecodeLevelToKernel bs rs lpNames lpNums 128 p0 nt
      if stL != arenaAccept then (stL, nt1, memo, .sort .zero, HExpr.mkSort .zero)
      else ehMemoStore pKey nt1 memo (.sort u) (HExpr.mkSort u)
  else if h.tag == (4 : UInt8) then
    let (ok0, nmPtr) := oleanCtorField bs h 0
    let (ok1, usPtr) := oleanCtorField bs h 1
    if !ok0 || !ok1 then (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
    else
      let (okN, nt1, nmSl) := oleanInternName bs rs nmPtr nt
      if !okN then (arenaReject, nt1, memo, .sort .zero, HExpr.mkSort .zero)
      else
        let key := nt1.keyOfSlot nmSl.toNat
        if (inertMask &&& inertBitOfKey key) != (0 : UInt32) then
          (arenaDecline, nt1, memo, .sort .zero, HExpr.mkSort .zero)
        else
          let (okList, uPtrs) := oleanReadListPtrsLoop bs rs 128 usPtr (emptyU64 4)
          if !okList then (arenaReject, nt1, memo, .sort .zero, HExpr.mkSort .zero)
          else
            let rec decUs : Nat → Nat → ExportNameTable → List Level → UInt32 × ExportNameTable × List Level
              | 0, _, n0, acc => (arenaAccept, n0, acc.reverse)
              | r + 1, j, n0, acc =>
                if Nat.ble uPtrs.size j then (arenaAccept, n0, acc.reverse)
                else
                  let (stU, n1, u) := oleanDecodeLevelToKernel bs rs lpNames lpNums 128 (uPtrs.getD j 0) n0
                  if stU != arenaAccept then (stU, n1, [])
                  else decUs r (j + 1) n1 (u :: acc)
            let (stUs, nt2, us) := decUs uPtrs.size 0 nt1 []
            if stUs != arenaAccept then (stUs, nt2, memo, .sort .zero, HExpr.mkSort .zero)
            else ehMemoStore pKey nt2 memo (.const key us) (HExpr.mkConst key us)
  else
    let (ok0, lPtr) := oleanCtorField bs h 0
    if !ok0 then (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
    else
      let lh := oleanReadHdr bs rs lPtr
      if !lh.ok then (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
      else if lh.tag == (0 : UInt8) then
        let (okF, nPtr) := oleanCtorField bs lh 0
        let (okN, isMpz, nv) := if okF then oleanDecodeNat bs rs nPtr else (false, false, 0)
        if !okN then (if isMpz then arenaDecline else arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
        else ehMemoStore pKey nt memo (.lit (.natVal nv)) (HExpr.mkLit (.natVal nv))
      else if lh.tag == (1 : UInt8) then
        let (okF, sPtr) := oleanCtorField bs lh 0
        let (okS, sb) := if okF then oleanReadStringBytes bs rs sPtr else (false, emptyU8 0)
        if !okS then (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
        else
          let s := exportStrSliceToString sb 0 sb.size
          ehMemoStore pKey nt memo (.lit (.strVal s)) (HExpr.mkLit (.strVal s))
      else (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)

def oleanDecodeExprEHProj (bs : Array UInt8) (rs : OleanRegionSet) (inertMask : UInt32)
    (h : LeanObjHdr) (nt : ExportNameTable) : UInt32 × ExportNameTable × Key .anon × Nat × UInt64 :=
  let (ok0, tPtr) := oleanCtorField bs h 0
  let (ok1, iPtr) := oleanCtorField bs h 1
  let (ok2, sPtr) := oleanCtorField bs h 2
  if !ok0 || !ok1 || !ok2 then (arenaReject, nt, .id conIxZeroAddr, 0, 0)
  else
    let (okN, nt1, tSl) := oleanInternName bs rs tPtr nt
    let (okI, isMpz, fIdx) := oleanDecodeNat bs rs iPtr
    if !okN || !okI then
      (if isMpz then arenaDecline else arenaReject, nt1, .id conIxZeroAddr, 0, 0)
    else
      let sKey := nt1.keyOfSlot tSl.toNat
      if (inertMask &&& inertBitOfKey sKey) != (0 : UInt32) then
        (arenaDecline, nt1, .id conIxZeroAddr, 0, 0)
      else (arenaAccept, nt1, sKey, fIdx, sPtr)

/-- Phase-A `O(DAG)`-memoized `.olean` `Expr` → `(Expr .anon × HExpr .anon)` decoder
(exact canonical `Name` interning, strict UTF-8 / MPZ decline / inert constant checks). -/
def oleanDecodeExprToEHGo (bs : Array UInt8) (rs : OleanRegionSet)
    (lpNames lpNums : Array UInt32) (inertMask : UInt32) :
    Nat → UInt64 → ExportNameTable → EHMemo → UInt32 × ExportNameTable × EHMemo × Expr .anon × HExpr .anon
  | 0, _, nt, memo => (arenaDecline, nt, memo, .sort .zero, HExpr.mkSort .zero)
  | fuel + 1, ptr, nt, memo =>
    let pKey0 := (ptr >>> (3 : UInt64)) &&& keyMask63
    let pKey := if pKey0 == (0 : UInt64) || pKey0 == emptyKey64 then (1 : UInt64) else pKey0
    let hit := memo.map.getRaw pKey
    if hit != notFound32 then
      let hi := hit.toNat
      (arenaAccept, nt, memo, memo.exprs.getD hi (.sort .zero), memo.hexprs.getD hi (HExpr.mkSort .zero))
    else
      let h := oleanReadHdr bs rs ptr
      if !h.ok then (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
      else if h.tag == (0 : UInt8) || h.tag == (3 : UInt8) || h.tag == (4 : UInt8) || h.tag == (9 : UInt8) then
        oleanDecodeExprEHLeaf bs rs lpNames lpNums inertMask pKey h nt memo
      else if h.tag == (5 : UInt8) || h.tag == (6 : UInt8) || h.tag == (7 : UInt8) then
        let fIdx0 := if h.tag == (5 : UInt8) then 0 else 1
        let fIdx1 := if h.tag == (5 : UInt8) then 1 else 2
        let (ok0, p0) := oleanCtorField bs h fIdx0
        let (ok1, p1) := oleanCtorField bs h fIdx1
        if !ok0 || !ok1 then (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
        else
          let (st1, nt1, m1, e1, h1) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel p0 nt memo
          if st1 != arenaAccept then (st1, nt1, m1, .sort .zero, HExpr.mkSort .zero)
          else
            let (st2, nt2, m2, e2, h2) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel p1 nt1 m1
            if st2 != arenaAccept then (st2, nt2, m2, .sort .zero, HExpr.mkSort .zero)
            else if h.tag == (5 : UInt8) then
              ehMemoStore pKey nt2 m2 (.app e1 e2) (HExpr.mkApp h1 h2)
            else if h.tag == (6 : UInt8) then
              ehMemoStore pKey nt2 m2 (.lam e1 e2 { pw := .never }) (HExpr.mkLam h1 h2 { pw := .never })
            else
              ehMemoStore pKey nt2 m2 (.forallE e1 e2 { pw := .never }) (HExpr.mkForallE h1 h2 { pw := .never })
      else if h.tag == (8 : UInt8) then
        let (ok1, tyPtr) := oleanCtorField bs h 1
        let (ok2, vlPtr) := oleanCtorField bs h 2
        let (ok3, bdPtr) := oleanCtorField bs h 3
        if !ok1 || !ok2 || !ok3 then (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
        else
          let (st1, nt1, m1, et, ht) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel tyPtr nt memo
          if st1 != arenaAccept then (st1, nt1, m1, .sort .zero, HExpr.mkSort .zero)
          else
            let (st2, nt2, m2, ev, hv) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel vlPtr nt1 m1
            if st2 != arenaAccept then (st2, nt2, m2, .sort .zero, HExpr.mkSort .zero)
            else
              let (st3, nt3, m3, eb, hb) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel bdPtr nt2 m2
              if st3 != arenaAccept then (st3, nt3, m3, .sort .zero, HExpr.mkSort .zero)
              else ehMemoStore pKey nt3 m3 (.letE et ev eb { nonDep := false }) (HExpr.mkLetE ht hv hb { nonDep := false })
      else if h.tag == (10 : UInt8) then
        let (ok1, ePtr) := oleanCtorField bs h 1
        if !ok1 then (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)
        else
          let (st1, nt1, m1, e, he) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel ePtr nt memo
          if st1 != arenaAccept then (st1, nt1, m1, .sort .zero, HExpr.mkSort .zero)
          else ehMemoStore pKey nt1 m1 e he
      else if h.tag == (11 : UInt8) then
        let (stP, nt1, sKey, fIdx, sPtr) := oleanDecodeExprEHProj bs rs inertMask h nt
        if stP != arenaAccept then (stP, nt1, memo, .sort .zero, HExpr.mkSort .zero)
        else
          let (st1, nt2, m1, es, hs) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel sPtr nt1 memo
          if st1 != arenaAccept then (st1, nt2, m1, .sort .zero, HExpr.mkSort .zero)
          else ehMemoStore pKey nt2 m1 (.proj sKey fIdx es) (HExpr.mkProj sKey fIdx hs)
      else (arenaReject, nt, memo, .sort .zero, HExpr.mkSort .zero)

def oleanDecodeExprToEH (bs : Array UInt8) (rs : OleanRegionSet)
    (lpNames lpNums : Array UInt32) (inertMask : UInt32) (ptr : UInt64)
    (nt : ExportNameTable) : UInt32 × ExportNameTable × Expr .anon × HExpr .anon :=
  let (st, nt1, _, e, he) :=
    oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask 16384 ptr nt (EHMemo.empty 32)
  (st, nt1, e, he)

/-- Phase-B read-only `.olean` `Level` decoder into `ScratchExprSoA` (exact canonical `Name` lookup). -/
def oleanDecodeLevelToScratch (bs : Array UInt8) (rs : OleanRegionSet) (nt : ExportNameTable)
    (lpSlots : Array UInt32) (epoch : UInt32) : Nat → UInt64 → ConIxArena → UInt32 × ConIxArena × LevelId
  | 0, _, a => (1, a, 0)
  | fuel + 1, ptr, a =>
    let (isSc, sc) := unboxLeanScalar ptr
    if isSc then (if sc == (0 : UInt64) then 0 else 3, a, 0)
    else
      let h := oleanReadHdr bs rs ptr
      if !h.ok then (3, a, 0)
      else if h.tag == (1 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        if !ok0 then (3, a, 0)
        else
          let (st1, a1, u) := oleanDecodeLevelToScratch bs rs nt lpSlots epoch fuel p0 a
          if st1 != (0 : UInt32) then (st1, a1, 0)
          else
            let (a2, su) := a1.mkLvlSucc u epoch
            (if isSentinel32 su then 1 else 0, a2, su)
      else if h.tag == (2 : UInt8) || h.tag == (3 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        let (ok1, p1) := oleanCtorField bs h 1
        if !ok0 || !ok1 then (3, a, 0)
        else
          let (stA, a1, u) := oleanDecodeLevelToScratch bs rs nt lpSlots epoch fuel p0 a
          if stA != (0 : UInt32) then (stA, a1, 0)
          else
            let (stB, a2, v) := oleanDecodeLevelToScratch bs rs nt lpSlots epoch fuel p1 a1
            if stB != (0 : UInt32) then (stB, a2, 0)
            else
              let (a3, m) := if h.tag == (2 : UInt8) then a2.mkLvlMax u v epoch else a2.mkLvlIMax u v epoch
              (if isSentinel32 m then 1 else 0, a3, m)
      else if h.tag == (4 : UInt8) then
        let (ok0, p0) := oleanCtorField bs h 0
        if !ok0 then (3, a, 0)
        else
          let (okN, nmSl) := oleanLookupName bs rs nt p0
          if !okN then (3, a, 0)
          else
            let pIdx := findLvlParamIdxLoop lpSlots nmSl lpSlots.size 0
            if pIdx == notFound32 then (3, a, 0)
            else
              let (a1, u) := a.mkLvlParam pIdx epoch
              (if isSentinel32 u then 1 else 0, a1, u)
      else (3, a, 0)

@[inline] def scratchMemoFinish (pKey : UInt64) (epoch : UInt32) (a' : ConIxArena)
    (m' : EpochMap64) (id : ExprId) : UInt32 × ConIxArena × EpochMap64 × ExprId :=
  if isSentinel32 id then (1, a', m', nullHandle)
  else (0, a', m'.insertSession pKey id epoch, id)

def oleanDecodeExprScratchLeaf (bs : Array UInt8) (rs : OleanRegionSet)
    (nt : ExportNameTable) (keyToCid : KeyTrie .anon ConstId)
    (lpSlots : Array UInt32) (inertMask epoch : UInt32) (pKey : UInt64) (h : LeanObjHdr)
    (a : ConIxArena) (memo : EpochMap64) : UInt32 × ConIxArena × EpochMap64 × ExprId :=
  if h.tag == (0 : UInt8) then
    let (ok0, p0) := oleanCtorField bs h 0
    let (okN, isMpz, bv) := if ok0 then oleanDecodeNat bs rs p0 else (false, false, 0)
    if !okN then (if isMpz then 2 else 3, a, memo, nullHandle)
    else
      let (a1, id) := a.mkBVar (UInt32.ofNat bv) epoch
      scratchMemoFinish pKey epoch a1 memo id
  else if h.tag == (3 : UInt8) then
    let (ok0, p0) := oleanCtorField bs h 0
    if !ok0 then (3, a, memo, nullHandle)
    else
      let (stL, a1, u) := oleanDecodeLevelToScratch bs rs nt lpSlots epoch 64 p0 a
      if stL != (0 : UInt32) then (stL, a1, memo, nullHandle)
      else
        let (a2, id) := a1.mkSort u epoch
        scratchMemoFinish pKey epoch a2 memo id
  else if h.tag == (4 : UInt8) then
    let (ok0, nmPtr) := oleanCtorField bs h 0
    let (ok1, usPtr) := oleanCtorField bs h 1
    if !ok0 || !ok1 then (3, a, memo, nullHandle)
    else
      let (okN, nmSl) := oleanLookupName bs rs nt nmPtr
      if !okN then (1, a, memo, nullHandle)
      else
        let key := nt.keyOfSlot nmSl.toNat
        if (inertMask &&& inertBitOfKey key) != (0 : UInt32) then (2, a, memo, nullHandle)
        else match keyToCid.find? key with
        | none => (1, a, memo, nullHandle)
        | some cid =>
          let (okList, uPtrs) := oleanReadListPtrsLoop bs rs 128 usPtr (emptyU64 4)
          if !okList then (3, a, memo, nullHandle)
          else
            let rec decUs : Nat → Nat → ConIxArena → Array LevelId → UInt32 × ConIxArena × Array LevelId
              | 0, _, ar, acc => (0, ar, acc)
              | r + 1, j, ar, acc =>
                if Nat.ble uPtrs.size j then (0, ar, acc)
                else
                  let (stU, ar1, u) := oleanDecodeLevelToScratch bs rs nt lpSlots epoch 64 (uPtrs.getD j 0) ar
                  if stU != (0 : UInt32) then (stU, ar1, acc) else decUs r (j + 1) ar1 (acc.push u)
            let (stUs, a1, us) := decUs uPtrs.size 0 a (emptyU32 uPtrs.size)
            if stUs != (0 : UInt32) then (stUs, a1, memo, nullHandle)
            else
              let (a2, id) := a1.mkConst cid us epoch
              scratchMemoFinish pKey epoch a2 memo id
  else
    let (ok0, lPtr) := oleanCtorField bs h 0
    if !ok0 then (3, a, memo, nullHandle)
    else
      let lh := oleanReadHdr bs rs lPtr
      if !lh.ok then (3, a, memo, nullHandle)
      else if lh.tag == (0 : UInt8) then
        let (okF, nPtr) := oleanCtorField bs lh 0
        let (okN, isMpz, nv) := if okF then oleanDecodeNat bs rs nPtr else (false, false, 0)
        if !okN then (if isMpz then 2 else 3, a, memo, nullHandle)
        else
          let (a1, id) := a.mkNatLit nv epoch
          scratchMemoFinish pKey epoch a1 memo id
      else if lh.tag == (1 : UInt8) then
        let (okF, sPtr) := oleanCtorField bs lh 0
        let (okS, sb) := if okF then oleanReadStringBytes bs rs sPtr else (false, emptyU8 0)
        if !okS then (3, a, memo, nullHandle)
        else
          let (a1, id) := a.mkStrLit sb epoch
          scratchMemoFinish pKey epoch a1 memo id
      else (3, a, memo, nullHandle)

def oleanDecodeExprScratchProj (bs : Array UInt8) (rs : OleanRegionSet)
    (nt : ExportNameTable) (keyToCid : KeyTrie .anon ConstId)
    (inertMask : UInt32) (h : LeanObjHdr) : UInt32 × ConstId × UInt32 × UInt64 :=
  let (ok0, tPtr) := oleanCtorField bs h 0
  let (ok1, iPtr) := oleanCtorField bs h 1
  let (ok2, sPtr) := oleanCtorField bs h 2
  if !ok0 || !ok1 || !ok2 then (3, 0, 0, 0)
  else
    let (okN, tSl) := oleanLookupName bs rs nt tPtr
    let (okI, isMpz, fIdx) := oleanDecodeNat bs rs iPtr
    if !okI then (if isMpz then 2 else 3, 0, 0, 0)
    else if !okN then (1, 0, 0, 0)
    else
      let sKey := nt.keyOfSlot tSl.toNat
      if (inertMask &&& inertBitOfKey sKey) != (0 : UInt32) then (2, 0, 0, 0)
      else match keyToCid.find? sKey with
      | none => (1, 0, 0, 0)
      | some scid => (0, scid, UInt32.ofNat fIdx, sPtr)

/-- Phase-B lazy `.olean` `.thm`/`.opaq` proof decoder into worker-local `ScratchExprSoA`
using exact canonical `ExportNameTable` + `KeyTrie` lookup (ZERO 63-bit hash aliasing!).
Returns `(code, arena', memo', id)`: `0=ok`, `1=fallbackToHExpr`, `2=decline`, `3=reject`. -/
def oleanDecodeExprToScratch (bs : Array UInt8) (rs : OleanRegionSet)
    (nt : ExportNameTable) (keyToCid : KeyTrie .anon ConstId)
    (lpSlots : Array UInt32) (inertMask epoch : UInt32) :
    Nat → UInt64 → ConIxArena → EpochMap64 → UInt32 × ConIxArena × EpochMap64 × ExprId
  | 0, _, a, memo => (1, a, memo, nullHandle)
  | fuel + 1, ptr, a, memo =>
    let pKey0 := (ptr >>> (3 : UInt64)) &&& keyMask63
    let pKey := if pKey0 == (0 : UInt64) || pKey0 == emptyKey64 then (1 : UInt64) else pKey0
    let hit := memo.getSessionRaw pKey epoch
    if hit != notFound32 then (0, a, memo, hit)
    else
      let h := oleanReadHdr bs rs ptr
      if !h.ok then (3, a, memo, nullHandle)
      else if h.tag == (0 : UInt8) || h.tag == (3 : UInt8) || h.tag == (4 : UInt8) || h.tag == (9 : UInt8) then
        oleanDecodeExprScratchLeaf bs rs nt keyToCid lpSlots inertMask epoch pKey h a memo
      else if h.tag == (5 : UInt8) || h.tag == (6 : UInt8) || h.tag == (7 : UInt8) then
        let fIdx0 := if h.tag == (5 : UInt8) then 0 else 1
        let fIdx1 := if h.tag == (5 : UInt8) then 1 else 2
        let (ok0, p0) := oleanCtorField bs h fIdx0
        let (ok1, p1) := oleanCtorField bs h fIdx1
        if !ok0 || !ok1 then (3, a, memo, nullHandle)
        else
          let (st0, a1, m1, id0) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel p0 a memo
          if st0 != (0 : UInt32) then (st0, a1, m1, nullHandle)
          else
            let (st1, a2, m2, id1) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel p1 a1 m1
            if st1 != (0 : UInt32) then (st1, a2, m2, nullHandle)
            else
              let (a3, id) :=
                if h.tag == (5 : UInt8) then a2.mkApp id0 id1 epoch
                else if h.tag == (6 : UInt8) then a2.mkLam id0 id1 (inferScratchLamPwCode a2 id0 id1) epoch
                else a2.mkForallE id0 id1 (inferScratchBinderPwCode a2 id0 id1) epoch
              scratchMemoFinish pKey epoch a3 m2 id
      else if h.tag == (8 : UInt8) then
        let (ok1, tyPtr) := oleanCtorField bs h 1
        let (ok2, vlPtr) := oleanCtorField bs h 2
        let (ok3, bdPtr) := oleanCtorField bs h 3
        if !ok1 || !ok2 || !ok3 then (3, a, memo, nullHandle)
        else
          let (stT, a1, m1, tid) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel tyPtr a memo
          if stT != (0 : UInt32) then (stT, a1, m1, nullHandle)
          else
            let (stV, a2, m2, vid) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel vlPtr a1 m1
            if stV != (0 : UInt32) then (stV, a2, m2, nullHandle)
            else
              let (stB, a3, m3, bid) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel bdPtr a2 m2
              if stB != (0 : UInt32) then (stB, a3, m3, nullHandle)
              else
                let (a4, id) := a3.mkLetE tid vid bid epoch
                scratchMemoFinish pKey epoch a4 m3 id
      else if h.tag == (10 : UInt8) then
        let (ok1, ePtr) := oleanCtorField bs h 1
        if !ok1 then (3, a, memo, nullHandle)
        else oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel ePtr a memo
      else if h.tag == (11 : UInt8) then
        let (stP, scid, fIdx32, sPtr) := oleanDecodeExprScratchProj bs rs nt keyToCid inertMask h
        if stP != (0 : UInt32) then (stP, a, memo, nullHandle)
        else
          let (stS, a1, m1, sid) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel sPtr a memo
          if stS != (0 : UInt32) then (stS, a1, m1, nullHandle)
          else
            let (a2, id) := a1.mkProj scid fIdx32 sid epoch
            scratchMemoFinish pKey epoch a2 m1 id
      else (3, a, memo, nullHandle)

/-! ## `ModuleData` Synchronized Verified Phase-A Loader (`P0-1` + `P1-3`) & Phase-B Lazy Proof Entry -/

/-- Loaded `.olean` Phase-A state synchronized 1-to-1 with verified `IxCK.Kernel.Checker.Native`
(`nativeCtx`, `nativeLimit`, `nativeTrie`), exact canonical `ExportNameTable`, and `KeyTrie`! -/
structure OleanLoadResult where
  ok            : Bool := false
  status        : UInt32 := arenaAccept
  regions       : OleanRegionSet := {}
  env           : ConIxEnv := default
  names         : ExportNameTable := default
  keyToCid      : KeyTrie .anon ConstId := KeyTrie.empty
  nativeCtx     : FinalHEnv .anon := emptyFinalHEnv0
  nativeLimit   : Nat := 0
  nativeTrie    : FinalTrie .anon := KeyTrie.empty
  taskLpOff     : Array UInt32 := #[]
  taskLpLen     : Array UInt32 := #[]
  taskLpPool    : Array UInt32 := #[]
  taskInertMask : Array UInt32 := #[]
  taskTyH       : Array (HExpr .anon) := #[]
  taskValH      : Array (HExpr .anon) := #[]
  perm          : Array UInt32 := #[]
  deriving Inhabited

def mkOleanFailRes (status : UInt32) (rs : OleanRegionSet) : OleanLoadResult :=
  ⟨false, status, rs, default, default, KeyTrie.empty, emptyFinalHEnv0, 0, KeyTrie.empty,
   #[], #[], #[], #[], #[], #[], #[]⟩

/-- Parsed single `ConstantInfo` metadata record from one `.olean` module's `ciPtrs`. -/
structure OleanParsedCI where
  tag       : UInt8 := 0
  valPtr    : UInt64 := 0
  nmSlot    : UInt32 := 0
  lpSlots   : Array UInt32 := emptyU32 0
  tyPtr     : UInt64 := 0
  allHead   : UInt32 := notFound32   -- `Induct`/`Rec`: `all[0]`; `Ctor`: `induct`
  deriving Inhabited

def oleanParseHints (bs : Array UInt8) (rs : OleanRegionSet) (ptr : UInt64) :
    Bool × ReducibilityHint × UInt32 × UInt32 :=
  let (isSc, sc) := unboxLeanScalar ptr
  if isSc then
    if sc == (0 : UInt64) then (true, .opaque, hintOpaque, 0)
    else if sc == (1 : UInt64) then (true, .abbrev, hintAbbrev, 0)
    else (false, .opaque, 0, 0)
  else
    let h := oleanReadHdr bs rs ptr
    if !h.ok || h.tag != (2 : UInt8) then (false, .opaque, 0, 0)
    else
      let (okH, hv) := bsReadU32LE bs h.relEnd (h.absOff + 8 + h.other.toNat * 8)
      if !okH then (false, .opaque, 0, 0)
      else (true, .regular hv.toNat, hintRegular, hv)

/-- Parse one `.olean` `ConstantInfo` pointer (header validation, exact canonical `Name`
interning, duplicate-name rejection, and owning-inductive head extraction). -/
def parseOneOleanCIBase (bs : Array UInt8) (rs : OleanRegionSet) (cp : UInt64)
    (nt : ExportNameTable) (seen : KeyTrie .anon UInt32) (accSize : Nat) :
    Option (ExportNameTable × KeyTrie .anon UInt32 × OleanParsedCI) :=
  let ch := oleanReadHdr bs rs cp
  if !ch.ok || Nat.blt 7 ch.tag.toNat then none
  else
    let (okV, valPtr) := oleanCtorField bs ch 0
    let vh := if okV then oleanReadHdr bs rs valPtr else {}
    let (okCV, cvPtr) := if vh.ok then oleanCtorField bs vh 0 else (false, 0)
    let cvh := if okCV then oleanReadHdr bs rs cvPtr else {}
    if !cvh.ok || cvh.tag != (0 : UInt8) || Nat.blt cvh.other.toNat 3 then none
    else
      let (okN, nmPtr) := oleanCtorField bs cvh 0
      let (okL, lpPtr) := oleanCtorField bs cvh 1
      let (okT, tyPtr) := oleanCtorField bs cvh 2
      if !okN || !okL || !okT then none
      else
        let (okNm, nt1, nmSl) := oleanInternName bs rs nmPtr nt
        let (okLpP, lpPtrs) := oleanReadListPtrsLoop bs rs 64 lpPtr (emptyU64 4)
        let (okLps, nt2, lpSlots) :=
          if okLpP then oleanInternNameListLoop bs rs lpPtrs lpPtrs.size 0 nt1 (emptyU32 lpPtrs.size)
          else (false, nt1, emptyU32 0)
        if !okNm || nmSl == (0 : UInt32) || !okLps then none
        else
          let key := nt2.keyOfSlot nmSl.toNat
          if (seen.find? key).isSome then none
          else
            let seen1 := seen.insert key (UInt32.ofNat accSize)
            let (okH, nt3, headSl) : Bool × ExportNameTable × UInt32 :=
              if ch.tag == (5 : UInt8) then
                let (okA, allPtr) := oleanCtorField bs vh 3
                let (okAL, allPtrs) := if okA then oleanReadListPtrsLoop bs rs 64 allPtr (emptyU64 4) else (false, emptyU64 0)
                if !okAL || Nat.beq allPtrs.size 0 then (false, nt2, notFound32)
                else oleanInternName bs rs (allPtrs.getD 0 0) nt2
              else if ch.tag == (6 : UInt8) then
                let (okI, indPtr) := oleanCtorField bs vh 1
                if !okI then (false, nt2, notFound32)
                else oleanInternName bs rs indPtr nt2
              else if ch.tag == (7 : UInt8) then
                let (okA, allPtr) := oleanCtorField bs vh 1
                let (okAL, allPtrs) := if okA then oleanReadListPtrsLoop bs rs 64 allPtr (emptyU64 4) else (false, emptyU64 0)
                if !okAL || Nat.beq allPtrs.size 0 then (false, nt2, notFound32)
                else oleanInternName bs rs (allPtrs.getD 0 0) nt2
              else (true, nt2, notFound32)
            if !okH then none
            else some (nt3, seen1, ⟨ch.tag, valPtr, nmSl, lpSlots, tyPtr, headSl⟩)

/-- Parse and validate one `.olean` `ConstantInfo` pointer, strictly enforcing
`levelParams.Nodup` (`P1-3`) at the outer boundary. -/
def parseOneOleanCI (bs : Array UInt8) (rs : OleanRegionSet) (cp : UInt64)
    (nt : ExportNameTable) (seen : KeyTrie .anon UInt32) (accSize : Nat) :
    Option (ExportNameTable × KeyTrie .anon UInt32 × OleanParsedCI) :=
  match parseOneOleanCIBase bs rs cp nt seen accSize with
  | none => none
  | some (nt', seen', item) =>
    if u32ArrNodupLoop item.lpSlots item.lpSlots.size 0 then some (nt', seen', item)
    else none

/-- Pass 1 over a module's `ciPtrs`: validate headers, intern exact canonical `Name`s,
enforce `levelParams.Nodup` (`P1-3`), reject duplicate constant names, and extract `allHead`. -/
def parseOleanModuleCIsLoop (bs : Array UInt8) (rs : OleanRegionSet) (ciPtrs : Array UInt64) :
    Nat → Nat → ExportNameTable → KeyTrie .anon UInt32 → Array OleanParsedCI →
    UInt32 × ExportNameTable × KeyTrie .anon UInt32 × Array OleanParsedCI
  | 0, _, nt, seen, acc => (arenaAccept, nt, seen, acc)
  | rem + 1, i, nt, seen, acc =>
    if Nat.ble ciPtrs.size i then (arenaAccept, nt, seen, acc)
    else match parseOneOleanCI bs rs (ciPtrs.getD i 0) nt seen acc.size with
    | none => (arenaReject, nt, seen, acc)
    | some (nt', seen', item) =>
      parseOleanModuleCIsLoop bs rs ciPtrs rem (i + 1) nt' seen' (acc.push item)

/-- Collect all constant keys referenced by an `.olean` `Expr` (pointer-memoized) to check
whether every in-module dependency is already installed in `nativeCtx`. -/
def oleanExprRefsReadyGo (bs : Array UInt8) (rs : OleanRegionSet) (nt : ExportNameTable)
    (modKeys : KeyTrie .anon UInt32) (nativeCtx : FinalHEnv .anon) (nativeLimit : Nat)
    (selfKeys : Array (Key .anon)) :
    Nat → UInt64 → EnvHashMap64 → Bool × EnvHashMap64
  | 0, _, seen => (true, seen)
  | fuel + 1, ptr, seen =>
    let pKey0 := (ptr >>> (3 : UInt64)) &&& keyMask63
    let pKey := if pKey0 == (0 : UInt64) || pKey0 == emptyKey64 then (1 : UInt64) else pKey0
    if seen.getRaw pKey != notFound32 then (true, seen)
    else
      let seen1 := seen.insert pKey 1
      let h := oleanReadHdr bs rs ptr
      if !h.ok then (true, seen1)
      else if h.tag == (4 : UInt8) then
        let (ok0, nmPtr) := oleanCtorField bs h 0
        if !ok0 then (true, seen1)
        else
          let (okN, nmSl) := oleanLookupName bs rs nt nmPtr
          if !okN then (true, seen1)
          else
            let key := nt.keyOfSlot nmSl.toNat
            let inSelf :=
              let rec chk : Nat → Nat → Bool
                | 0, _ => false
                | r + 1, j =>
                  if Nat.ble selfKeys.size j then false
                  else if keyEqArr (selfKeys.getD j (.id conIxZeroAddr)) key then true
                  else chk r (j + 1)
              chk selfKeys.size 0
            if !inSelf && (modKeys.find? key).isSome &&
               (nativeCtx.indexedFind? nativeLimit key).isNone &&
               !keyEqArr key sorryAxName then
              (false, seen1)
            else (true, seen1)
      else if h.tag == (5 : UInt8) then
        let (ok0, fPtr) := oleanCtorField bs h 0
        let (ok1, aPtr) := oleanCtorField bs h 1
        if !ok0 || !ok1 then (true, seen1)
        else
          let (r1, s1) := oleanExprRefsReadyGo bs rs nt modKeys nativeCtx nativeLimit selfKeys fuel fPtr seen1
          if !r1 then (false, s1)
          else oleanExprRefsReadyGo bs rs nt modKeys nativeCtx nativeLimit selfKeys fuel aPtr s1
      else if h.tag == (6 : UInt8) || h.tag == (7 : UInt8) then
        let (ok1, tyPtr) := oleanCtorField bs h 1
        let (ok2, bdPtr) := oleanCtorField bs h 2
        if !ok1 || !ok2 then (true, seen1)
        else
          let (r1, s1) := oleanExprRefsReadyGo bs rs nt modKeys nativeCtx nativeLimit selfKeys fuel tyPtr seen1
          if !r1 then (false, s1)
          else oleanExprRefsReadyGo bs rs nt modKeys nativeCtx nativeLimit selfKeys fuel bdPtr s1
      else if h.tag == (8 : UInt8) then
        let (ok1, tyPtr) := oleanCtorField bs h 1
        let (ok2, vlPtr) := oleanCtorField bs h 2
        let (ok3, bdPtr) := oleanCtorField bs h 3
        if !ok1 || !ok2 || !ok3 then (true, seen1)
        else
          let (r1, s1) := oleanExprRefsReadyGo bs rs nt modKeys nativeCtx nativeLimit selfKeys fuel tyPtr seen1
          if !r1 then (false, s1)
          else
            let (r2, s2) := oleanExprRefsReadyGo bs rs nt modKeys nativeCtx nativeLimit selfKeys fuel vlPtr s1
            if !r2 then (false, s2)
            else oleanExprRefsReadyGo bs rs nt modKeys nativeCtx nativeLimit selfKeys fuel bdPtr s2
      else if h.tag == (10 : UInt8) then
        let (ok1, ePtr) := oleanCtorField bs h 1
        if !ok1 then (true, seen1)
        else oleanExprRefsReadyGo bs rs nt modKeys nativeCtx nativeLimit selfKeys fuel ePtr seen1
      else if h.tag == (11 : UInt8) then
        let (ok0, tPtr) := oleanCtorField bs h 0
        let (ok2, sPtr) := oleanCtorField bs h 2
        if !ok0 || !ok2 then (true, seen1)
        else
          let (okN, tSl) := oleanLookupName bs rs nt tPtr
          let readyT :=
            if !okN then true
            else
              let key := nt.keyOfSlot tSl.toNat
              !((modKeys.find? key).isSome && (nativeCtx.indexedFind? nativeLimit key).isNone)
          if !readyT then (false, seen1)
          else oleanExprRefsReadyGo bs rs nt modKeys nativeCtx nativeLimit selfKeys fuel sPtr seen1
      else (true, seen1)

/-- Decode one `.olean` `RecursorRule` list (`List RecursorRule`) into `(rulesPin, rulesChk)`. -/
def oleanDecodeRecRulesLoop (bs : Array UInt8) (rs : OleanRegionSet) (rulePtrs : Array UInt64)
    (lps lpNums : Array UInt32) (inertMask : UInt32) (isK : Bool) :
    Nat → Nat → ExportNameTable → List (Ix.Kernel.RecRule .anon) → List (Ix.Kernel.RecRule .anon) →
    UInt32 × ExportNameTable × List (Ix.Kernel.RecRule .anon) × List (Ix.Kernel.RecRule .anon)
  | 0, _, nt, accPin, accChk => (arenaAccept, nt, accPin.reverse, accChk.reverse)
  | rem + 1, i, nt, accPin, accChk =>
    if Nat.ble rulePtrs.size i then (arenaAccept, nt, accPin.reverse, accChk.reverse)
    else
      let rh := oleanReadHdr bs rs (rulePtrs.getD i 0)
      if !rh.ok || rh.tag != (0 : UInt8) || Nat.blt rh.other.toNat 3 then
        (arenaReject, nt, [], [])
      else
        let (okC, cPtr) := oleanCtorField bs rh 0
        let (okNF, nfPtr) := oleanCtorField bs rh 1
        let (okRhs, rhsPtr) := oleanCtorField bs rh 2
        if !okC || !okNF || !okRhs then (arenaReject, nt, [], [])
        else
          let (okCN, nt1, cSl) := oleanInternName bs rs cPtr nt
          let (okN, isMpz, nf) := oleanDecodeNat bs rs nfPtr
          if !okCN || !okN then (if isMpz then arenaDecline else arenaReject, nt1, [], [])
          else
            let (stR, nt2, rhsE, _) := oleanDecodeExprToEH bs rs lps lpNums inertMask rhsPtr nt1
            if stR != arenaAccept then (stR, nt2, [], [])
            else
              let ck := nt2.keyOfSlot cSl.toNat
              let rlPin : Ix.Kernel.RecRule .anon := ⟨ck, nf, 0, .inert, rhsE, false, false, false⟩
              let rlChk : Ix.Kernel.RecRule .anon := ⟨ck, nf, 0, .inert, rhsE, isK, false, false⟩
              oleanDecodeRecRulesLoop bs rs rulePtrs lps lpNums inertMask isK rem (i + 1) nt2
                (rlPin :: accPin) (rlChk :: accChk)

/-- Certify & install a grouped `.olean` inductive block (`indIdxs`, `ctorIdxs`, `recIdxs`)
synchronously in Phase A via `Export.certifyParsedIndBlock` (`IxCK.Kernel.Checker.Native`!).
Zero `hasVal = false` tasks ever reach Phase B (`P0-1`)! -/
def oleanFindIndBySlot (cis : Array OleanParsedCI) (indIdxs : Array UInt32) (target : UInt32) :
    Nat → Nat → Option OleanParsedCI
  | 0, _ => none
  | r + 1, j =>
    if Nat.ble indIdxs.size j then none
    else
      let ci := cis.getD (indIdxs.getD j 0).toNat default
      if ci.nmSlot == target then some ci
      else oleanFindIndBySlot cis indIdxs target r (j + 1)

def oleanParseIndTysLoop (bs : Array UInt8) (rs : OleanRegionSet) (cis : Array OleanParsedCI)
    (indIdxs allSlots0 : Array UInt32) (inertMask : UInt32) :
    Nat → Nat → Array UInt32 → ExportNameTable → Array ParsedIndType →
    UInt32 × ExportNameTable × Array ParsedIndType
  | 0, _, _, nt, acc => (arenaAccept, nt, acc)
  | r + 1, i, ty0Lps, nt, acc =>
    if Nat.ble allSlots0.size i then (arenaAccept, nt, acc)
    else match oleanFindIndBySlot cis indIdxs (allSlots0.getD i 0) indIdxs.size 0 with
    | none => (arenaReject, nt, acc)
    | some ci =>
      let vh := oleanReadHdr bs rs ci.valPtr
      if !vh.ok || Nat.blt vh.other.toNat 6 then (arenaReject, nt, acc)
      else
        let (okNP, npPtr) := oleanCtorField bs vh 1
        let (okAll, allP) := oleanCtorField bs vh 3
        let (okCts, ctsP) := oleanCtorField bs vh 4
        let (okNN, nnPtr) := oleanCtorField bs vh 5
        let (okU, isUnsB) := oleanCtorScalarU8 bs vh 1
        let (okNPV, isMpz1, nP) := if okNP then oleanDecodeNat bs rs npPtr else (false, false, 0)
        let (okNNV, isMpz2, nNest) := if okNN then oleanDecodeNat bs rs nnPtr else (false, false, 0)
        let (okAL, aPtrs) := if okAll then oleanReadListPtrsLoop bs rs 64 allP (emptyU64 4) else (false, emptyU64 0)
        let (okCL, cPtrs) := if okCts then oleanReadListPtrsLoop bs rs 256 ctsP (emptyU64 8) else (false, emptyU64 0)
        if !okNPV || !okNNV || !okAL || !okCL || !okU then
          (if isMpz1 || isMpz2 then arenaDecline else arenaReject, nt, acc)
        else if isUnsB != (0 : UInt8) then (arenaDecline, nt, acc)
        else
          let (okA, nt1, aSl) := oleanInternNameListLoop bs rs aPtrs aPtrs.size 0 nt (emptyU32 aPtrs.size)
          let (okC, nt2, cSl) := if okA then oleanInternNameListLoop bs rs cPtrs cPtrs.size 0 nt1 (emptyU32 cPtrs.size)
            else (false, nt1, emptyU32 0)
          if !okC || !u32ArrEq aSl allSlots0 then (arenaReject, nt2, acc)
          else
            let baseLps := if Nat.beq i 0 then ci.lpSlots else ty0Lps
            let lpNums := mapIndLvlParamNums baseLps ci.lpSlots
            let (stE, nt3, tyE, _) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums inertMask ci.tyPtr nt2
            if stE != arenaAccept then (stE, nt3, acc)
            else
              let pt : ParsedIndType := ⟨ci.nmSlot, ci.lpSlots, lpNums, tyE, nP, nNest, aSl, cSl,
                false, false, false, false, false, false⟩
              oleanParseIndTysLoop bs rs cis indIdxs allSlots0 inertMask r (i + 1) baseLps nt3 (acc.push pt)

def oleanParseIndCtorsLoop (bs : Array UInt8) (rs : OleanRegionSet) (cis : Array OleanParsedCI)
    (ctorIdxs t0Lps : Array UInt32) (inertMask : UInt32) :
    Nat → Nat → ExportNameTable → Array ParsedIndCtor →
    UInt32 × ExportNameTable × Array ParsedIndCtor
  | 0, _, nt, acc => (arenaAccept, nt, acc)
  | r + 1, i, nt, acc =>
    if Nat.ble ctorIdxs.size i then (arenaAccept, nt, acc)
    else
      let ci := cis.getD (ctorIdxs.getD i 0).toNat default
      let vh := oleanReadHdr bs rs ci.valPtr
      if !vh.ok || Nat.blt vh.other.toNat 5 then (arenaReject, nt, acc)
      else
        let (okI, indP) := oleanCtorField bs vh 1
        let (okCi, ciP) := oleanCtorField bs vh 2
        let (okNP, npP) := oleanCtorField bs vh 3
        let (okNF, nfP) := oleanCtorField bs vh 4
        let (okU, isUnsB) := oleanCtorScalarU8 bs vh 0
        let (okIN, ntA, indSl) := if okI then oleanInternName bs rs indP nt else (false, nt, notFound32)
        let (okCiV, m1, cidx) := if okCi then oleanDecodeNat bs rs ciP else (false, false, 0)
        let (okNPV, m2, nP) := if okNP then oleanDecodeNat bs rs npP else (false, false, 0)
        let (okNFV, m3, nF) := if okNF then oleanDecodeNat bs rs nfP else (false, false, 0)
        if !okIN || !okCiV || !okNPV || !okNFV || !okU then
          (if m1 || m2 || m3 then arenaDecline else arenaReject, ntA, acc)
        else if isUnsB != (0 : UInt8) then (arenaDecline, ntA, acc)
        else
          let lpNums := mapIndLvlParamNums t0Lps ci.lpSlots
          let (stE, ntB, tyE, _) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums inertMask ci.tyPtr ntA
          if stE != arenaAccept then (stE, ntB, acc)
          else
            let pc : ParsedIndCtor := ⟨ci.nmSlot, ci.lpSlots, lpNums, tyE, nP, nF, some cidx, some indSl⟩
            oleanParseIndCtorsLoop bs rs cis ctorIdxs t0Lps inertMask r (i + 1) ntB (acc.push pc)

def oleanParseIndRecsLoop (bs : Array UInt8) (rs : OleanRegionSet) (cis : Array OleanParsedCI)
    (recIdxs allSlots0 t0Lps : Array UInt32) (inertMask : UInt32) :
    Nat → Nat → ExportNameTable → Array ParsedIndRec →
    UInt32 × ExportNameTable × Array ParsedIndRec
  | 0, _, nt, acc => (arenaAccept, nt, acc)
  | r + 1, i, nt, acc =>
    if Nat.ble recIdxs.size i then (arenaAccept, nt, acc)
    else
      let ci := cis.getD (recIdxs.getD i 0).toNat default
      let vh := oleanReadHdr bs rs ci.valPtr
      if !vh.ok || Nat.blt vh.other.toNat 7 then (arenaReject, nt, acc)
      else
        let (okAll, allP) := oleanCtorField bs vh 1
        let (okNP, npP) := oleanCtorField bs vh 2
        let (okNI, niP) := oleanCtorField bs vh 3
        let (okNMo, nmoP) := oleanCtorField bs vh 4
        let (okNMi, nmiP) := oleanCtorField bs vh 5
        let (okRls, rlsP) := oleanCtorField bs vh 6
        let (okK, kB) := oleanCtorScalarU8 bs vh 0
        let (okU, uB) := oleanCtorScalarU8 bs vh 1
        let (okAL, aPtrs) := if okAll then oleanReadListPtrsLoop bs rs 64 allP (emptyU64 4) else (false, emptyU64 0)
        let (okRL, rPtrs) := if okRls then oleanReadListPtrsLoop bs rs 256 rlsP (emptyU64 8) else (false, emptyU64 0)
        let (okNPV, m1, nP) := if okNP then oleanDecodeNat bs rs npP else (false, false, 0)
        let (okNIV, m2, nIx) := if okNI then oleanDecodeNat bs rs niP else (false, false, 0)
        let (okNMoV, m3, nMo) := if okNMo then oleanDecodeNat bs rs nmoP else (false, false, 0)
        let (okNMiV, m4, nMi) := if okNMi then oleanDecodeNat bs rs nmiP else (false, false, 0)
        if !okAL || !okRL || !okNPV || !okNIV || !okNMoV || !okNMiV || !okK || !okU then
          (if m1 || m2 || m3 || m4 then arenaDecline else arenaReject, nt, acc)
        else if uB != (0 : UInt8) then (arenaDecline, nt, acc)
        else
          let (okAS, ntA, aSl) := oleanInternNameListLoop bs rs aPtrs aPtrs.size 0 nt (emptyU32 aPtrs.size)
          if !okAS || !u32ArrEq aSl allSlots0 then (arenaReject, ntA, acc)
          else
            let isK := kB != (0 : UInt8)
            let lpNums := mapIndLvlParamNums t0Lps ci.lpSlots
            let (stE, ntB, tyE, _) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums inertMask ci.tyPtr ntA
            if stE != arenaAccept then (stE, ntB, acc)
            else
              let (stRs, ntC, rlsPin, rlsChk) :=
                oleanDecodeRecRulesLoop bs rs rPtrs ci.lpSlots lpNums inertMask isK rPtrs.size 0 ntB [] []
              if stRs != arenaAccept then (stRs, ntC, acc)
              else
                let pr : ParsedIndRec := ⟨ci.nmSlot, ci.lpSlots, lpNums, tyE, nP, nMo, nMi, nIx, isK, rlsPin, rlsChk⟩
                oleanParseIndRecsLoop bs rs cis recIdxs allSlots0 t0Lps inertMask r (i + 1) ntC (acc.push pr)

def oleanOrderCtorsLoop (tys : Array ParsedIndType) (ctsRaw : Array ParsedIndCtor) (nPd : Nat) :
    Nat → Nat → Array ParsedIndCtor → Bool × Array ParsedIndCtor
  | 0, _, acc => (true, acc)
  | r + 1, i, acc =>
    if Nat.ble tys.size i then (true, acc)
    else
      let t := tys.getD i default
      let rec inner : Nat → Nat → Array ParsedIndCtor → Bool × Array ParsedIndCtor
        | 0, _, a => (true, a)
        | r2 + 1, j, a =>
          if Nat.ble t.ctorSlots.size j then (true, a)
          else match findCtorBySlotLoop ctsRaw (t.ctorSlots.getD j 0) ctsRaw.size 0 with
          | none => (false, a)
          | some c =>
            let okCidx := match c.cidxOpt with | none => true | some ci => Nat.beq ci j
            let okInd := match c.inductOpt with | none => true | some iw => iw == t.nameSlot
            let okF := Nat.beq (nPd + c.numFields) (indPiTeleLen c.typeExpr)
            if !okCidx || !okInd || !okF then (false, a)
            else inner r2 (j + 1) (a.push c)
      let (okIn, acc1) := inner t.ctorSlots.size 0 acc
      if !okIn then (false, acc1) else oleanOrderCtorsLoop tys ctsRaw nPd r (i + 1) acc1

def processOleanIndBlock (bs : Array UInt8) (rs : OleanRegionSet) (cis : Array OleanParsedCI)
    (indIdxs ctorIdxs recIdxs : Array UInt32) (st : ExportLoadState) : ExportLoadState :=
  if Nat.beq indIdxs.size 0 then rejectSt st
  else
    let ind0 := cis.getD (indIdxs.getD 0 0).toNat default
    let vh0 := oleanReadHdr bs rs ind0.valPtr
    let (okAll0, allPtr0) := if vh0.ok then oleanCtorField bs vh0 3 else (false, 0)
    let (okAL0, allPtrs0) := if okAll0 then oleanReadListPtrsLoop bs rs 64 allPtr0 (emptyU64 4) else (false, emptyU64 0)
    let (okAllS, nt0, allSlots0) :=
      if okAL0 then oleanInternNameListLoop bs rs allPtrs0 allPtrs0.size 0 st.names (emptyU32 allPtrs0.size)
      else (false, st.names, emptyU32 0)
    if !okAllS || !Nat.beq allSlots0.size indIdxs.size then rejectSt st
    else
      let (stT, nt1, tys) := oleanParseIndTysLoop bs rs cis indIdxs allSlots0 st.inertDeclMask allSlots0.size 0 (emptyU32 0) nt0 #[]
      if stT == arenaReject then rejectSt st
      else if stT == arenaDecline then markPhaseADeclined (setStNames st nt1)
      else
        let t0 := tys.getD 0 default
        let nPd := t0.numParams
        let rec checkTys : Nat → Nat → Bool × Bool
          | 0, _ => (true, false)
          | r + 1, i =>
            if Nat.ble tys.size i then (true, false)
            else
              let t := tys.getD i default
              let (okNP, anyN) := checkTys r (i + 1)
              (okNP && Nat.beq t.numParams nPd, anyN || !Nat.beq t.numNested 0)
        let (npsAgree, isNested) := checkTys tys.size 0
        if !npsAgree then markPhaseADeclined (setStNames st nt1)
        else
          let (stC, nt2, ctsRaw) := oleanParseIndCtorsLoop bs rs cis ctorIdxs t0.lps st.inertDeclMask ctorIdxs.size 0 nt1 #[]
          if stC == arenaReject then rejectSt st
          else if stC == arenaDecline then markPhaseADeclined (setStNames st nt2)
          else
            let rec gatherCtorSlots : Nat → Nat → Array UInt32 → Array UInt32
              | 0, _, acc => acc
              | r + 1, i, acc =>
                if Nat.ble tys.size i then acc
                else
                  let cs := (tys.getD i default).ctorSlots
                  gatherCtorSlots r (i + 1) (appendU32SliceLoop cs cs.size 0 acc)
            let flatCtors := gatherCtorSlots tys.size 0 (emptyU32 ctsRaw.size)
            if !u32ArrNodupLoop flatCtors flatCtors.size 0 || !Nat.beq flatCtors.size ctsRaw.size then
              rejectSt st
            else
              let (okOrd, ctsOrd) := oleanOrderCtorsLoop tys ctsRaw nPd tys.size 0 #[]
              if !okOrd then rejectSt st
              else
                let (stR, nt3, rcsRaw) := oleanParseIndRecsLoop bs rs cis recIdxs allSlots0 t0.lps st.inertDeclMask recIdxs.size 0 nt2 #[]
                if stR == arenaReject then rejectSt st
                else if stR == arenaDecline then markPhaseADeclined (setStNames st nt3)
                else certifyParsedIndBlock (setStNames st nt3) tys ctsOrd rcsRaw isNested false

/-- Process one non-inductive `.olean` `ConstantInfo` (`Axiom=0`, `Defn=1`, `Thm=2`, `Opaque=3`, `Quot=4`)
synchronously through verified `IxCK.Kernel.Checker.Native` (`P0-1` + `P1-3`):
* `Axiom`/`Quot` certified synchronously in Phase A (ZERO `hasVal = false` tasks!).
* `Defn`/`Thm`/`Opaque` validated with `isReservedNonDefKey`/`declAnchorOkFO`/`hConstsResolveAtC`/
  `annotateCached` (plus `certifyNatEqsCached` for `natOpNames`), keeping `.thm`/`.opaq` proof bodies
  lazy for Phase B (`hasVal = true` tasks ONLY!). -/
def processOleanAxiomCI (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : ExportLoadState :=
  let (okU, uB) := oleanCtorScalarU8 bs vh 0
  if !okU then rejectSt st
  else if uB != (0 : UInt8) then markPhaseADeclined st
  else if keyListContainsFO natOpNames key || keyListContainsFO natDivModNames key ||
          keyIsCompilerTrustOpaqueFO key then
    rejectSt st
  else
    let (stT, nt1, tyE, _) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums st.inertDeclMask ci.tyPtr st.names
    let st0 := setStNames st nt1
    if stT == arenaReject then rejectSt st0
    else if stT == arenaDecline then markPhaseADeclined st0
    else certifyExportAxiomCore st0 key lpList tyE ng true

def processOleanQuotCI (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : ExportLoadState :=
      -- `QuotVal` (scalar 0 = `kind : QuotKind`)
      let (okQ, qB) := oleanCtorScalarU8 bs vh 0
      if !okQ then rejectSt st
      else match ixeQuotKindOfU32 qB.toUInt32 with
      | none => rejectSt st
      | some qk =>
        let (stT, nt1, tyE, _) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums st.inertDeclMask ci.tyPtr st.names
        let st0 := setStNames st nt1
        if stT == arenaReject then rejectSt st0
        else if stT == arenaDecline then markPhaseADeclined st0
        else
          let cv : ConstantVal .anon := ⟨key, lpList, tyE⟩
          if !quotPinHitFO qk cv then rejectSt st0
          else match qk with
          | .type =>
            if !hOptIsEqA (st0.nativeCtx.indexedFind? st0.nativeLimit eqName) then
              markPhaseADeclined st0
            else
              installBasisAndMirror st0 .quotK st0.nativeCache st0.nativeLC st0.declSeq ng
          | .ctor | .lift | .ind | .sound => st0

def processOleanDefnNatOp (key : Key .anon) (cvRaw : ConstantVal .anon)
    (valE : Expr .anon) (valH : HExpr .anon) (hintK : ReducibilityHint) (ng : UInt32)
    (st0 : ExportLoadState) : ExportLoadState :=
  processExportDefNatOp st0 key cvRaw valE valH hintK ng

def processOleanDefnOrdinary (ci : OleanParsedCI) (key : Key .anon) (lpList : List Nat)
    (tyE valE : Expr .anon) (tyH valH : HExpr .anon)
    (hintK : ReducibilityHint) (hKind hHeight ng : UInt32) (bodyPtr : UInt64)
    (st0 : ExportLoadState) : ExportLoadState :=
  processExportDefOrdinary st0 key ci.lpSlots lpList tyE valE tyH valH hintK hKind hHeight ng
    bodyPtr.toUInt32 (bodyPtr >>> (32 : UInt64)).toUInt32 taskFlagSrcOlean

def processOleanDefnCIBody (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : ExportLoadState :=
      let (okB, bodyPtr) := oleanCtorField bs vh 1
      let (okHPtr, hPtr) := oleanCtorField bs vh 2
      let (okSaf, safB) := oleanCtorScalarU8 bs vh 0
      if !okB || !okHPtr || !okSaf then rejectSt st
      else if safB != (1 : UInt8) then markPhaseADeclined st
      else
        let (okH, hintK, hKind, hHeight) := oleanParseHints bs rs hPtr
        if !okH then rejectSt st
        else if keyIsCompilerTrustFO key || keyEqArr key sorryAxName ||
                (st.nativeCtx.indexedFind? st.nativeLimit key).isSome ||
                keyListContainsFO reservedBasisNames key ||
                keyIsProjFnShapeFO key then
          rejectSt st
        else
          let (stT, nt1, tyE, tyH) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums st.inertDeclMask ci.tyPtr st.names
          if stT == arenaReject then rejectSt st
          else if stT == arenaDecline then markPhaseADeclined (setStNames st nt1)
          else
            let (stV, nt2, valE, valH) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums st.inertDeclMask bodyPtr nt1
            let st0 := setStNames st nt2
            if stV == arenaReject then rejectSt st0
            else if stV == arenaDecline then markPhaseADeclined st0
            else
              let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
              let d : Declaration .anon := .defnDecl cvRaw valE hintK
              if !declAnchorOkFO d then
                match checkConstantValCached exportPhaseAFuel false st0.nativeCtx st0.nativeLimit
                    cvRaw st0.nativeCache st0.nativeLC st0.nativeUC with
                | .error _ => rejectSt st0
                | .ok _ => markPhaseADeclined st0
              else if keyListContainsFO natOpNames key then
                processOleanDefnNatOp key cvRaw valE valH hintK ng st0
              else
                processOleanDefnOrdinary ci key lpList tyE valE tyH valH hintK hKind hHeight ng bodyPtr st0

def processOleanDefnCIGo (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : Nat → ExportLoadState
  | 0 => processOleanDefnCIBody bs rs ci vh key lpNums lpList ng st
  | r + 1 => processOleanDefnCIGo bs rs ci vh key lpNums lpList ng st r

@[inline] def processOleanDefnCI (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : ExportLoadState :=
  processOleanDefnCIGo bs rs ci vh key lpNums lpList ng st 0

def processOleanThmCIBody (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : ExportLoadState :=
  let (okB, bodyPtr) := oleanCtorField bs vh 1
  if !okB then rejectSt st
  else if isReservedNonDefKey key ||
          (st.nativeCtx.indexedFind? st.nativeLimit key).isSome ||
          keyListContainsFO reservedBasisNames key ||
          keyIsProjFnShapeFO key then
    rejectSt st
  else
    let (stT, nt1, tyE, tyH) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums st.inertDeclMask ci.tyPtr st.names
    let st0 := setStNames st nt1
    if stT == arenaReject then rejectSt st0
    else if stT == arenaDecline then markPhaseADeclined st0
    else
      certifyExportThmCore st0 key ci.lpSlots lpList tyE tyH ng
        bodyPtr.toUInt32 (bodyPtr >>> (32 : UInt64)).toUInt32 taskFlagSrcOlean

def processOleanThmCIGo (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : Nat → ExportLoadState
  | 0 => processOleanThmCIBody bs rs ci vh key lpNums lpList ng st
  | r + 1 => processOleanThmCIGo bs rs ci vh key lpNums lpList ng st r

@[inline] def processOleanThmCI (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : ExportLoadState :=
  processOleanThmCIGo bs rs ci vh key lpNums lpList ng st 0

def processOleanOpaqueTrust (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (cvRaw : ConstantVal .anon)
    (ng : UInt32) (bodyPtr : UInt64) (st0 : ExportLoadState) : ExportLoadState :=
  if (anchorMismatch?FO cvRaw).isSome then markPhaseADeclined st0
  else if (st0.nativeCtx.indexedFind? st0.nativeLimit key).isSome then
    rejectSt st0
  else
    let (stV, nt2, _, valH) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums st0.inertDeclMask bodyPtr st0.names
    let stA := setStNames st0 nt2
    if stV == arenaReject then rejectSt stA
    else if stV == arenaDecline then markPhaseADeclined stA
    else certifyExportOpaqueTrustCore stA key lpList cvRaw valH ng

def processOleanOpaqueOrdinary (ci : OleanParsedCI) (key : Key .anon) (lpList : List Nat)
    (cvRaw : ConstantVal .anon) (tyE : Expr .anon) (tyH : HExpr .anon) (ng : UInt32)
    (bodyPtr : UInt64) (st0 : ExportLoadState) : ExportLoadState :=
  certifyExportOpaqueOrdinaryCore st0 key ci.lpSlots lpList cvRaw tyE tyH ng
    bodyPtr.toUInt32 (bodyPtr >>> (32 : UInt64)).toUInt32 taskFlagSrcOlean

def processOleanOpaqueCIBody (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : ExportLoadState :=
      let (okB, bodyPtr) := oleanCtorField bs vh 1
      let (okU, uB) := oleanCtorScalarU8 bs vh 0
      if !okB || !okU then rejectSt st
      else if uB != (0 : UInt8) then markPhaseADeclined st
      else if keyIsCompilerTrustAxiomFO key || keyEqArr key sorryAxName ||
              keyListContainsFO natOpNames key || keyListContainsFO natDivModNames key then
        rejectSt st
      else
        let (stT, nt1, tyE, tyH) := oleanDecodeExprToEH bs rs ci.lpSlots lpNums st.inertDeclMask ci.tyPtr st.names
        let st0 := setStNames st nt1
        if stT == arenaReject then rejectSt st0
        else if stT == arenaDecline then markPhaseADeclined st0
        else
          let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
          if keyIsCompilerTrustOpaqueFO key then
            processOleanOpaqueTrust bs rs ci key lpNums lpList cvRaw ng bodyPtr st0
          else
            processOleanOpaqueOrdinary ci key lpList cvRaw tyE tyH ng bodyPtr st0

def processOleanOpaqueCIGo (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : Nat → ExportLoadState
  | 0 => processOleanOpaqueCIBody bs rs ci vh key lpNums lpList ng st
  | r + 1 => processOleanOpaqueCIGo bs rs ci vh key lpNums lpList ng st r

@[inline] def processOleanOpaqueCI (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (vh : LeanObjHdr) (key : Key .anon) (lpNums : Array UInt32) (lpList : List Nat) (ng : UInt32)
    (st : ExportLoadState) : ExportLoadState :=
  processOleanOpaqueCIGo bs rs ci vh key lpNums lpList ng st 0

def processOleanSingleCI (bs : Array UInt8) (rs : OleanRegionSet) (ci : OleanParsedCI)
    (st : ExportLoadState) : ExportLoadState :=
  if ci.tag == (5 : UInt8) || ci.tag == (6 : UInt8) || ci.tag == (7 : UInt8) then
    rejectSt st
  else
  let vh := oleanReadHdr bs rs ci.valPtr
  if !vh.ok then rejectSt st
  else
    let key := st.names.keyOfSlot ci.nmSlot.toNat
    let lpNums := mkSeqU32Loop ci.lpSlots.size 0 (emptyU32 ci.lpSlots.size)
    let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
    let ng := st.names.nsGroup.getD ci.nmSlot.toNat 1
    if Nat.beq ci.tag.toNat 0 then processOleanAxiomCI bs rs ci vh key lpNums lpList ng st
    else if Nat.beq ci.tag.toNat 4 then processOleanQuotCI bs rs ci vh key lpNums lpList ng st
    else if Nat.beq ci.tag.toNat 1 then processOleanDefnCI bs rs ci vh key lpNums lpList ng st
    else if Nat.beq ci.tag.toNat 2 then processOleanThmCI bs rs ci vh key lpNums lpList ng st
    else if Nat.beq ci.tag.toNat 3 then processOleanOpaqueCI bs rs ci vh key lpNums lpList ng st
    else
      -- Tags 5/6/7 MUST be processed via `processOleanIndBlock`; never standalone!
      rejectSt st

/-- Grouped work item for dependency-ordered Phase-A installation of one `.olean` module. -/
inductive OleanModWorkItem where
  | single (ciIdx : UInt32)
  | indBlock (indIdxs ctorIdxs recIdxs : Array UInt32)
  deriving Inhabited

/-- Group `Induct (5)`, `Ctor (6)`, `Rec (7)` by their inductive block head (`all[0]`),
strictly REJECTING any orphan `Ctor` or `Rec` without an owning `Induct` in the module! -/
def groupOleanModuleItems (cis : Array OleanParsedCI) : Bool × Array OleanModWorkItem :=
  -- Map each `Induct` `nmSlot` → block index, and track block head `allHead` → block index
  let rec collectInds : Nat → Nat → EnvHashMap64 → EnvHashMap64 →
      Array (Array UInt32 × Array UInt32 × Array UInt32) →
      EnvHashMap64 × EnvHashMap64 × Array (Array UInt32 × Array UInt32 × Array UInt32)
    | 0, _, headMap, memMap, blks => (headMap, memMap, blks)
    | r + 1, i, headMap, memMap, blks =>
      if Nat.ble cis.size i then (headMap, memMap, blks)
      else
        let ci := cis.getD i default
        if ci.tag == (5 : UInt8) then
          let hk := UInt64.ofNat (ci.allHead.toNat + 1)
          let mk := UInt64.ofNat (ci.nmSlot.toNat + 1)
          let hit := headMap.getRaw hk
          if hit != notFound32 then
            let bi := hit.toNat
            let (is0, cs0, rs0) := blks.getD bi (#[], #[], #[])
            let blks1 := blks.setIfInBounds bi (is0.push (UInt32.ofNat i), cs0, rs0)
            collectInds r (i + 1) headMap (memMap.insert mk hit) blks1
          else
            let bi := UInt32.ofNat blks.size
            let blks1 := blks.push (#[UInt32.ofNat i], #[], #[])
            collectInds r (i + 1) (headMap.insert hk bi) (memMap.insert mk bi) blks1
        else collectInds r (i + 1) headMap memMap blks
  let (headMap, memMap, blks0) := collectInds cis.size 0 (EnvHashMap64.empty 64) (EnvHashMap64.empty 64) #[]
  -- Attach `Ctor (6)` and `Rec (7)` to their owning block; reject orphans immediately (`P0-1`)!
  let rec attachCR : Nat → Nat → Array (Array UInt32 × Array UInt32 × Array UInt32) →
      Bool × Array (Array UInt32 × Array UInt32 × Array UInt32)
    | 0, _, blks => (true, blks)
    | r + 1, i, blks =>
      if Nat.ble cis.size i then (true, blks)
      else
        let ci := cis.getD i default
        if ci.tag == (6 : UInt8) then
          let mk := UInt64.ofNat (ci.allHead.toNat + 1)
          let hit := memMap.getRaw mk
          if hit == notFound32 then (false, blks)  -- ORPHAN CTOR → HARD REJECT (`P0-1`)!
          else
            let bi := hit.toNat
            let (is0, cs0, rs0) := blks.getD bi (#[], #[], #[])
            attachCR r (i + 1) (blks.setIfInBounds bi (is0, cs0.push (UInt32.ofNat i), rs0))
        else if ci.tag == (7 : UInt8) then
          let hk := UInt64.ofNat (ci.allHead.toNat + 1)
          let hit := headMap.getRaw hk
          if hit == notFound32 then (false, blks)  -- ORPHAN REC → HARD REJECT (`P0-1`)!
          else
            let bi := hit.toNat
            let (is0, cs0, rs0) := blks.getD bi (#[], #[], #[])
            attachCR r (i + 1) (blks.setIfInBounds bi (is0, cs0, rs0.push (UInt32.ofNat i)))
        else attachCR r (i + 1) blks
  let (okCR, blks1) := attachCR cis.size 0 blks0
  if !okCR then (false, #[])
  else
    -- Emit inductive blocks first (in discovery order), followed by non-inductive singletons
    let rec pushBlks : Nat → Nat → Array OleanModWorkItem → Array OleanModWorkItem
      | 0, _, acc => acc
      | r + 1, i, acc =>
        if Nat.ble blks1.size i then acc
        else
          let (is0, cs0, rs0) := blks1.getD i (#[], #[], #[])
          pushBlks r (i + 1) (acc.push (.indBlock is0 cs0 rs0))
    let rec pushSingles : Nat → Nat → Array OleanModWorkItem → Array OleanModWorkItem
      | 0, _, acc => acc
      | r + 1, i, acc =>
        if Nat.ble cis.size i then acc
        else
          let ci := cis.getD i default
          if ci.tag == (5 : UInt8) || ci.tag == (6 : UInt8) || ci.tag == (7 : UInt8) then
            pushSingles r (i + 1) acc
          else pushSingles r (i + 1) (acc.push (.single (UInt32.ofNat i)))
    let w1 := pushBlks blks1.size 0 #[]
    (true, pushSingles cis.size 0 w1)

def oleanWorkItemReady (bs : Array UInt8) (rs : OleanRegionSet) (cis : Array OleanParsedCI)
    (modKeys : KeyTrie .anon UInt32) (st : ExportLoadState) (it : OleanModWorkItem) : Bool :=
  match it with
  | .single idx =>
    let ci := cis.getD idx.toNat default
    let selfKey := st.names.keyOfSlot ci.nmSlot.toNat
    let (rTy, s1) := oleanExprRefsReadyGo bs rs st.names modKeys st.nativeCtx st.nativeLimit #[selfKey]
      4096 ci.tyPtr (EnvHashMap64.empty 32)
    if !rTy then false
    else if ci.tag == (1 : UInt8) then
      -- For `def`, body is also annotated in Phase A
      let vh := oleanReadHdr bs rs ci.valPtr
      let (okB, bodyPtr) := if vh.ok then oleanCtorField bs vh 1 else (false, 0)
      if !okB then true
      else (oleanExprRefsReadyGo bs rs st.names modKeys st.nativeCtx st.nativeLimit #[selfKey]
        4096 bodyPtr s1).1
    else true
  | .indBlock indIdxs ctorIdxs _ =>
    let rec collectSelf : Array UInt32 → Nat → Nat → Array (Key .anon) → Array (Key .anon)
      | _, 0, _, acc => acc
      | arr, r + 1, i, acc =>
        if Nat.ble arr.size i then acc
        else
          let ci := cis.getD (arr.getD i 0).toNat default
          collectSelf arr r (i + 1) (acc.push (st.names.keyOfSlot ci.nmSlot.toNat))
    let sk0 := collectSelf indIdxs indIdxs.size 0 #[]
    let selfKeys := collectSelf ctorIdxs ctorIdxs.size 0 sk0
    let rec chkArr : Array UInt32 → Nat → Nat → EnvHashMap64 → Bool × EnvHashMap64
      | _, 0, _, seen => (true, seen)
      | arr, r + 1, i, seen =>
        if Nat.ble arr.size i then (true, seen)
        else
          let ci := cis.getD (arr.getD i 0).toNat default
          let (ok, s1) := oleanExprRefsReadyGo bs rs st.names modKeys st.nativeCtx st.nativeLimit selfKeys
            4096 ci.tyPtr seen
          if !ok then (false, s1) else chkArr arr r (i + 1) s1
    let (okI, s1) := chkArr indIdxs indIdxs.size 0 (EnvHashMap64.empty 32)
    if !okI then false
    else (chkArr ctorIdxs ctorIdxs.size 0 s1).1

def runOleanWorkItem (bs : Array UInt8) (rs : OleanRegionSet) (cis : Array OleanParsedCI)
    (st : ExportLoadState) (it : OleanModWorkItem) : ExportLoadState :=
  match it with
  | .single idx => processOleanSingleCI bs rs (cis.getD idx.toNat default) st
  | .indBlock indIdxs ctorIdxs recIdxs => processOleanIndBlock bs rs cis indIdxs ctorIdxs recIdxs st

def drainOleanItemsLoop (bs : Array UInt8) (rs : OleanRegionSet) (cis : Array OleanParsedCI)
    (items : Array OleanModWorkItem) : Nat → Nat → ExportLoadState → ExportLoadState
  | 0, _, s => s
  | r + 1, i, s =>
    if !Nat.beq s.status.toNat 0 || Nat.ble items.size i then s
    else drainOleanItemsLoop bs rs cis items r (i + 1) (runOleanWorkItem bs rs cis s (items.getD i default))

def passOleanItemsLoop (bs : Array UInt8) (rs : OleanRegionSet) (cis : Array OleanParsedCI)
    (modKeys : KeyTrie .anon UInt32) (items : Array OleanModWorkItem) :
    Nat → Nat → Array OleanModWorkItem → Bool → ExportLoadState →
    Array OleanModWorkItem × Bool × ExportLoadState
  | 0, _, remItems, prog, s => (remItems, prog, s)
  | r + 1, i, remItems, prog, s =>
    if !Nat.beq s.status.toNat 0 || Nat.ble items.size i then (remItems, prog, s)
    else
      let it := items.getD i default
      if oleanWorkItemReady bs rs cis modKeys s it then
        passOleanItemsLoop bs rs cis modKeys items r (i + 1) remItems true (runOleanWorkItem bs rs cis s it)
      else
        passOleanItemsLoop bs rs cis modKeys items r (i + 1) (remItems.push it) prog s

/-- Install all work items of one `.olean` module in dependency-ready rounds (handling Lean's
hash-bucket ordering inside `ModuleData.constants` cleanly!). -/
def installOleanWorkItemsLoop (bs : Array UInt8) (rs : OleanRegionSet) (cis : Array OleanParsedCI)
    (modKeys : KeyTrie .anon UInt32) :
    Nat → Array OleanModWorkItem → ExportLoadState → ExportLoadState
  | 0, items, st => drainOleanItemsLoop bs rs cis items items.size 0 st
  | fl + 1, items, st =>
    if !Nat.beq st.status.toNat 0 || Nat.beq items.size 0 then st
    else
      let (deferred, madeProg, st1) := passOleanItemsLoop bs rs cis modKeys items items.size 0 #[] false st
      if !Nat.beq st1.status.toNat 0 || Nat.beq deferred.size 0 then st1
      else if !madeProg then drainOleanItemsLoop bs rs cis deferred deferred.size 0 st1
      else installOleanWorkItemsLoop bs rs cis modKeys fl deferred st1

def loadOleanModsLoop (bs : Array UInt8) (rs : OleanRegionSet) :
    Nat → Nat → ExportLoadState → ExportLoadState
  | 0, _, st => st
  | rem + 1, mi, st =>
    if !Nat.beq st.status.toNat 0 || Nat.ble rs.regions.size mi then st
    else
      let desc := rs.regions.getD mi {}
      let rh := oleanReadHdr bs rs desc.rootPtr
      if !rh.ok || !Nat.beq rh.tag.toNat 0 || Nat.blt rh.other.toNat 5 then
        rejectSt st
      else
        let (okCI, ciArrPtr) := oleanCtorField bs rh 2
        let (okPtrs, ciPtrs) := if okCI then oleanReadArrayPtrs bs rs ciArrPtr else (false, emptyU64 0)
        if !okPtrs then rejectSt st
        else
          let (stP, nt1, modKeys, cis) :=
            parseOleanModuleCIsLoop bs rs ciPtrs ciPtrs.size 0 st.names KeyTrie.empty #[]
          if !Nat.beq stP.toNat 0 then setStStatus (setStNames st nt1) stP
          else
            let (okGrp, items) := groupOleanModuleItems cis
            if !okGrp then rejectSt (setStNames st nt1)
            else
              let st1 := installOleanWorkItemsLoop bs rs cis modKeys items.size items (setStNames st nt1)
              if !Nat.beq st1.status.toNat 0 then st1
              else loadOleanModsLoop bs rs rem (mi + 1) st1

/-- Load one or more `.olean` `v1`–`v4` regions into synchronized `ConIxEnv` + verified
`IxCK.Kernel.Checker.Native` `FinalHEnv` (`PhaseA`), certifying ALL `Induct`/`Ctor`/`Rec`/
`Quot`/`Axiom`/`natOp` blocks synchronously (`P0-1`), enforcing `levelParams.Nodup` & exact
canonical `Name` interning (`P1-3`), and keeping `.thm`/`.opaq` proof bodies lazy for Phase B! -/
def loadOleanBytesBody (bs : Array UInt8) (allowAxioms : Bool := false) : OleanLoadResult :=
  let rs := parseOleanRegionSet bs
  if !rs.ok || Nat.beq rs.regions.size 0 then mkOleanFailRes arenaReject rs
  else
    let st0 := ExportLoadState.mkInit allowAxioms (Nat.blt bs.size 4096)
    let stFin := loadOleanModsLoop bs rs rs.regions.size 0 st0
    if !Nat.beq stFin.status.toNat 0 then
      mkOleanFailRes stFin.status rs
    else if stFin.phaseADeclined then
      if Nat.beq stFin.env.tasks.size 0 then
        mkOleanFailRes arenaDecline rs
      else
        let tasks' := stFin.env.tasks.pushTask 0 stFin.declSeq stFin.curCaps taskFlagPhaseADecline 0 0
        let permId := mkSeqU32Loop tasks'.size 0 (emptyU32 tasks'.size)
        ⟨true, arenaAccept, rs, { stFin.env with tasks := tasks' }, stFin.names, stFin.keyToCid,
         stFin.nativeCtx, stFin.nativeLimit, stFin.nativeTrie,
         stFin.taskLpsOff, stFin.taskLpsLen, stFin.taskLpsPool, stFin.taskInertMask,
         stFin.taskTyH, stFin.taskValH, permId⟩
    else
      let permId := mkSeqU32Loop stFin.env.tasks.size 0 (emptyU32 stFin.env.tasks.size)
      ⟨true, arenaAccept, rs, stFin.env, stFin.names, stFin.keyToCid,
       stFin.nativeCtx, stFin.nativeLimit, stFin.nativeTrie,
       stFin.taskLpsOff, stFin.taskLpsLen, stFin.taskLpsPool, stFin.taskInertMask,
       stFin.taskTyH, stFin.taskValH, permId⟩

def loadOleanBytesGo (bs : Array UInt8) (allowAxioms : Bool) : Nat → OleanLoadResult
  | 0 => loadOleanBytesBody bs allowAxioms
  | r + 1 => loadOleanBytesGo bs allowAxioms r

@[inline] def loadOleanBytes (bs : Array UInt8) (allowAxioms : Bool := false) : OleanLoadResult :=
  loadOleanBytesGo bs allowAxioms 0

def gatherOleanTaskLps (ol : OleanLoadResult) (origTaskIdx : Nat) : Array UInt32 :=
  let lo := (ol.taskLpOff.getD origTaskIdx 0).toNat
  let ln := (ol.taskLpLen.getD origTaskIdx 0).toNat
  let rec go : Nat → Nat → Array UInt32 → Array UInt32
    | 0, _, acc => acc
    | r + 1, j, acc => go r (j + 1) (acc.push (ol.taskLpPool.getD (lo + j) 0))
  go ln 0 (emptyU32 ln)

/-- Phase-B lazy `.thm`/`.opaq` proof decoder for `.olean` tasks into worker-local `ScratchExprSoA`
using exact canonical `ExportNameTable` + `KeyTrie` (`0=ok`, `1=fallback`, `2=decline`, `3=reject`). -/
def decodeOleanTaskProofToScratch3 (bs : Array UInt8) (ol : OleanLoadResult) (origTaskIdx : Nat)
    (ptrLo ptrHi : UInt32) (a : ConIxArena) (epoch : UInt32) : UInt32 × ConIxArena × ExprId :=
  let bodyPtr : UInt64 := ptrLo.toUInt64 ||| (ptrHi.toUInt64 <<< (32 : UInt64))
  if bodyPtr == (0 : UInt64) then (3, a, nullHandle)
  else
    let lpSlots := gatherOleanTaskLps ol origTaskIdx
    let im := ol.taskInertMask.getD origTaskIdx 0
    let memo0 := EpochMap64.empty 256 8
    let (code, a1, _, eid) :=
      oleanDecodeExprToScratch bs ol.regions ol.names ol.keyToCid lpSlots im epoch 4096 bodyPtr a memo0
    (code, a1, eid)

/-- Compatibility wrapper returning `Bool × ConIxArena × ExprId`. -/
def decodeOleanTaskProofToScratch (bs : Array UInt8) (ol : OleanLoadResult) (origTaskIdx : Nat)
    (ptrLo ptrHi : UInt32) (a : ConIxArena) (epoch : UInt32) : Bool × ConIxArena × ExprId :=
  let (code, a1, eid) := decodeOleanTaskProofToScratch3 bs ol origTaskIdx ptrLo ptrHi a epoch
  (code == (0 : UInt32), a1, eid)

/-- Phase-B `O(DAG)`-memoized lazy `.olean` `.thm`/`.opaq` proof decoder directly to `HExpr .anon`
for O(1)-setup `checkTaskFastWithNativeCtx` fallback! -/
def decodeOleanTaskValHExpr (bs : Array UInt8) (ol : OleanLoadResult) (origTaskIdx : Nat)
    (ptrLo ptrHi : UInt32) : UInt32 × HExpr .anon :=
  let bodyPtr : UInt64 := ptrLo.toUInt64 ||| (ptrHi.toUInt64 <<< (32 : UInt64))
  if bodyPtr == (0 : UInt64) then (arenaReject, HExpr.dummy)
  else
    let lpSlots := gatherOleanTaskLps ol origTaskIdx
    let lpNums := mkSeqU32Loop lpSlots.size 0 (emptyU32 lpSlots.size)
    let im := ol.taskInertMask.getD origTaskIdx 0
    let (st, _, _, valH) :=
      oleanDecodeExprToEH bs ol.regions lpSlots lpNums im bodyPtr ol.names
    (st, valH)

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

/-- **Pass-4 `P0-1` Adversarial `.olean` 2-Declaration Counterexample (`mkOleanEvilCtorTestBytes`):**
* Constant 0: `ConstantInfo.ctorInfo` (`tag = 6`) named `"evilCtor"` with `type = ∀ (P : Prop), P`.
* Constant 1: `ConstantInfo.thmInfo` (`tag = 2`) named `"proveFalse"` with `type = ∀ (P : Prop), P`
  and `value = Expr.const "evilCtor" []`.
MUST REJECT (`status = arenaReject`, `0` false accepts!) with `allowAxioms = false`! -/
def mkOleanEvilCtorTestBytes (fmtVer : UInt8) : Array UInt8 :=
  let baseAddr : UInt64 := 0x0000100000000000
  let isV4 := Nat.ble 4 fmtVer.toNat
  let dataOff : Nat := if isV4 then 104 else 96
  let h0 : Array UInt8 := #[0x6F, 0x6C, 0x65, 0x61, 0x6E, fmtVer, 0]
  let verBytes : Array UInt8 :=
    if isV4 then #[0x34, 0x2E, 0x33, 0x37, 0x2E, 0x31] else #[0x34, 0x2E, 0x33, 0x34, 0x2E, 0x31]
  let h1 := appendU8ArrLoop verBytes verBytes.size 0 h0
  let h2 := appendU8ArrLoop (mkFillU8 (33 - verBytes.size) 0) (33 - verBytes.size) 0 h1
  let h3 := appendU8ArrLoop (mkFillU8 40 0x30) 40 0 h2
  let h4 := pushU64LEBytes h3 baseAddr
  let b0 := appendU8ArrLoop (mkFillU8 (dataOff - h4.size) 0) (dataOff - h4.size) 0 h4
  let scalarZero : UInt64 := 1
  -- Names: `"evilCtor"`, `"evilInd"`, `"proveFalse"`
  let (b1, sEvil) := oleanPushString b0 baseAddr #[0x65, 0x76, 0x69, 0x6C, 0x43, 0x74, 0x6F, 0x72]
  let (b2, nmEvil) := oleanPushCtor b1 baseAddr 1 #[scalarZero, sEvil]
  let (b3, sInd) := oleanPushString b2 baseAddr #[0x65, 0x76, 0x69, 0x6C, 0x49, 0x6E, 0x64]
  let (b4, nmInd) := oleanPushCtor b3 baseAddr 1 #[scalarZero, sInd]
  let (b5, sPrv) := oleanPushString b4 baseAddr #[0x70, 0x72, 0x6F, 0x76, 0x65, 0x46, 0x61, 0x6C, 0x73, 0x65]
  let (b6, nmPrv) := oleanPushCtor b5 baseAddr 1 #[scalarZero, sPrv]
  -- `ty = ∀ (P : Prop), P` (`ForallE _ (Sort 0) (BVar 0)`)
  let (b7, eProp) := oleanPushCtor b6 baseAddr 3 #[scalarZero]
  let (b8, eBv0) := oleanPushCtor b7 baseAddr 0 #[scalarZero]
  let (b9, tyFalse) := oleanPushCtor b8 baseAddr 7 #[scalarZero, eProp, eBv0]
  -- `val = Const "evilCtor" []`
  let (b10, valEvil) := oleanPushCtor b9 baseAddr 4 #[nmEvil, scalarZero]
  -- Constant 0: `ConstructorVal` (`ConstantVal`, `induct`, `cidx=0`, `numParams=0`, `numFields=0`, scalar `isUnsafe=0`)
  let (b11, cv0) := oleanPushCtor b10 baseAddr 0 #[nmEvil, scalarZero, tyFalse]
  let (b12a, ctorValPtr) := oleanPushCtor b11 baseAddr 0 #[cv0, nmInd, scalarZero, scalarZero, scalarZero]
  let b12 := appendU8ArrLoop (mkFillU8 8 0) 8 0 b12a  -- 8B scalar tail (`isUnsafe = 0`)
  let (b13, ci0) := oleanPushCtor b12 baseAddr 6 #[ctorValPtr]
  -- Constant 1: `TheoremVal` (`ConstantVal`, `value = valEvil`, `all = nil`)
  let (b14, cv1) := oleanPushCtor b13 baseAddr 0 #[nmPrv, scalarZero, tyFalse]
  let (b15, thmValPtr) := oleanPushCtor b14 baseAddr 0 #[cv1, valEvil, scalarZero]
  let (b16, ci1) := oleanPushCtor b15 baseAddr 2 #[thmValPtr]
  let (b17, emptyArr) := oleanPushArray b16 baseAddr #[]
  let (b18, cnArr) := oleanPushArray b17 baseAddr #[nmEvil, nmPrv]
  let (b19, ciArr) := oleanPushArray b18 baseAddr #[ci0, ci1]
  let modFields : Array UInt64 :=
    if isV4 then #[emptyArr, cnArr, ciArr, emptyArr, emptyArr, emptyArr, emptyArr]
    else #[emptyArr, cnArr, ciArr, emptyArr, emptyArr]
  let (b20, rootPtr) := oleanPushCtor b19 baseAddr 0 modFields
  let regSz : UInt64 := UInt64.ofNat (b20.size - dataOff)
  let patchU64 := fun (arr : Array UInt8) (off : Nat) (v : UInt64) =>
    let w := pushU64LEBytes (emptyU8 8) v
    let rec go : Nat → Nat → Array UInt8 → Array UInt8
      | 0, _, a => a
      | r + 1, j, a => go r (j + 1) (a.setIfInBounds (off + j) (w.getD j 0))
    go 8 0 arr
  if isV4 then patchU64 (patchU64 b20 88 regSz) 96 rootPtr else patchU64 b20 88 rootPtr

/-- **Pass-4 `P1-3` Adversarial `.olean` Duplicate Universe-Parameter Counterexample:**
`theorem dup.{u, u} : ∀ (A : Prop), A → A := λ A x, x`.
MUST REJECT (`u32ArrNodupLoop` rejects duplicate `u` in `levelParams`)! -/
def mkOleanDupLvlParamTestBytes (fmtVer : UInt8) : Array UInt8 :=
  let baseAddr : UInt64 := 0x0000100000000000
  let isV4 := Nat.ble 4 fmtVer.toNat
  let dataOff : Nat := if isV4 then 104 else 96
  let h0 : Array UInt8 := #[0x6F, 0x6C, 0x65, 0x61, 0x6E, fmtVer, 0]
  let verBytes : Array UInt8 :=
    if isV4 then #[0x34, 0x2E, 0x33, 0x37, 0x2E, 0x31] else #[0x34, 0x2E, 0x33, 0x34, 0x2E, 0x31]
  let h1 := appendU8ArrLoop verBytes verBytes.size 0 h0
  let h2 := appendU8ArrLoop (mkFillU8 (33 - verBytes.size) 0) (33 - verBytes.size) 0 h1
  let h3 := appendU8ArrLoop (mkFillU8 40 0x30) 40 0 h2
  let h4 := pushU64LEBytes h3 baseAddr
  let b0 := appendU8ArrLoop (mkFillU8 (dataOff - h4.size) 0) (dataOff - h4.size) 0 h4
  let scalarZero : UInt64 := 1
  let scalarOne  : UInt64 := 3
  let (b1, sDup) := oleanPushString b0 baseAddr #[0x64, 0x75, 0x70]
  let (b2, nmDup) := oleanPushCtor b1 baseAddr 1 #[scalarZero, sDup]
  let (b3, sU) := oleanPushString b2 baseAddr #[0x75]
  let (b4, nmU) := oleanPushCtor b3 baseAddr 1 #[scalarZero, sU]
  -- `levelParams = [u, u]` (List.cons u (List.cons u List.nil))
  let (b5, lp1) := oleanPushCtor b4 baseAddr 1 #[nmU, scalarZero]
  let (b6, lp2) := oleanPushCtor b5 baseAddr 1 #[nmU, lp1]
  let (b7, eProp) := oleanPushCtor b6 baseAddr 3 #[scalarZero]
  let (b8, eBv0) := oleanPushCtor b7 baseAddr 0 #[scalarZero]
  let (b9, eBv1) := oleanPushCtor b8 baseAddr 0 #[scalarOne]
  let (b10, tyIn) := oleanPushCtor b9 baseAddr 7 #[scalarZero, eBv0, eBv1]
  let (b11, tyOut) := oleanPushCtor b10 baseAddr 7 #[scalarZero, eProp, tyIn]
  let (b12, vlIn) := oleanPushCtor b11 baseAddr 6 #[scalarZero, eBv0, eBv0]
  let (b13, vlOut) := oleanPushCtor b12 baseAddr 6 #[scalarZero, eProp, vlIn]
  let (b14, cvPtr) := oleanPushCtor b13 baseAddr 0 #[nmDup, lp2, tyOut]
  let (b15, thmPtr) := oleanPushCtor b14 baseAddr 0 #[cvPtr, vlOut, scalarZero]
  let (b16, ciPtr) := oleanPushCtor b15 baseAddr 2 #[thmPtr]
  let (b17, emptyArr) := oleanPushArray b16 baseAddr #[]
  let (b18, cnArr) := oleanPushArray b17 baseAddr #[nmDup]
  let (b19, ciArr) := oleanPushArray b18 baseAddr #[ciPtr]
  let modFields : Array UInt64 :=
    if isV4 then #[emptyArr, cnArr, ciArr, emptyArr, emptyArr, emptyArr, emptyArr]
    else #[emptyArr, cnArr, ciArr, emptyArr, emptyArr]
  let (b20, rootPtr) := oleanPushCtor b19 baseAddr 0 modFields
  let regSz : UInt64 := UInt64.ofNat (b20.size - dataOff)
  let patchU64 := fun (arr : Array UInt8) (off : Nat) (v : UInt64) =>
    let w := pushU64LEBytes (emptyU8 8) v
    let rec go : Nat → Nat → Array UInt8 → Array UInt8
      | 0, _, a => a
      | r + 1, j, a => go r (j + 1) (a.setIfInBounds (off + j) (w.getD j 0))
    go 8 0 arr
  if isV4 then patchU64 (patchU64 b20 88 regSz) 96 rootPtr else patchU64 b20 88 rootPtr

end Ix.ConIx
