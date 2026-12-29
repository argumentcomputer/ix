module

public import IxCK.ConIx.Ingress.NdjsonFast

@[expose] public section

/-!
# Streaming Chunked `ByteArray` `lean4export 3.1/3.2` Parser & Linear Table Builder (`IxCK.ConIx.Ingress.NdjsonStream`)

Track 3 Streaming Layer of the `Ix 0.7` `con-ix` Arena-Parity Initiative:
* **Incremental chunked / line-by-line streaming (`ndStreamFeedChunk` / `ndStreamFinish`):**
  - Keeps ONLY a single incomplete trailing line fragment in `carry : ByteArray` across chunk
    boundaries (`1 B`, `64 KiB` stdin pipe, `1 MiB` `ConIxNativeElf` frame, or `4 MiB` reads),
    guaranteeing tiny Peak RSS even on multi-gigabyte `Mathlib.ndjson` streams!
  - Handles LF (`\n`) and CRLF (`\r\n`) across arbitrary chunk splits, including splits
    between `\r` and `\n`, mid-token, or mid-UTF-8 multibyte sequence.
  - Provably chunk-invariant (`ndParseChunks chunks` agrees identically with
    `ndParseByteArray (ndConcatBytes chunks)` on `(status, hasMeta, lineCount, tables)`).
* **Flat linear (`rc = 0`) paged `Array` tables (`NdNameTable`, `NdLevelTable`, `NdExprTable`, `NdDeclTable`):**
  - Fixed-size `2^18`-entry (`262,144`) pages eliminate doubling copy storms on `100M+`-node streams.
  - Single-check O(1) sequential dense-ID fast path (`extId == denseSize && isDenseOnly`) with
    sparse `EnvHashMap64` overflow for out-of-order or gapped export IDs (`{"in":99,...}`).
  - Strict fail-closed enforcement: rejects duplicate table index rebindings, forward/undefined
    references across `in`/`il`/`ie`/declarations, blank lines, missing/duplicate `meta`, and
    unsupported `format.version` (`ndDecline = 2`).
* **100% pure total `IxCC --nat-cells`-safe Lean** (zero `String` literals, zero `USize`,
  zero `Std.HashMap`, zero `partial`/`unsafe`).
-/

set_option autoImplicit false

namespace Ix.ConIx.Ndjson

open Ix.ConIx

local instance (priority := high) instBEqU8NdS : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NdS : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NdS : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatNdS : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolNdS : BEq Bool := ⟨beqBool⟩

/-! ## Paged Linear Export-ID Map (`NdIdMap`, Single-Check Dense Fast Path) -/

def ndPageShift : Nat := 18
def ndPageSize  : Nat := 262144
def ndPageMask  : Nat := 0x3FFFF

/-- Paged `extId ↦ denseSlot` map supporting both O(1) sequential streams and arbitrary
sparse / gapped external IDs with strict duplicate-rebind rejection and `rc = 0` linearity. -/
structure NdIdMap where
  densePages : Array (Array UInt32)
  emptyPage  : Array UInt32
  denseSize  : Nat
  sparse     : EnvHashMap64
  bigK       : Array Nat
  bigV       : Array UInt32
  deriving Inhabited

namespace NdIdMap

def empty (cap : Nat := 128) : NdIdMap :=
  let c := natMin cap ndPageSize
  { densePages := (Array.emptyWithCapacity 16).push (envEmptyU32 c)
    emptyPage  := envEmptyU32 0
    denseSize  := 0
    sparse     := EnvHashMap64.empty 16
    bigK       := envEmptyNat 4 0
    bigV       := envEmptyU32 4 }

def singletonZero (cap : Nat := 128) : NdIdMap :=
  let c := natMin cap ndPageSize
  { densePages := (Array.emptyWithCapacity 16).push ((envEmptyU32 c).push 0)
    emptyPage  := envEmptyU32 0
    denseSize  := 1
    sparse     := EnvHashMap64.empty 16
    bigK       := envEmptyNat 4 0
    bigV       := envEmptyU32 4 }

@[inline] def isDenseOnly (m : NdIdMap) : Bool :=
  m.sparse.len == (0 : UInt32) && Nat.beq m.bigK.size 0

def findBigLoop (ks : Array Nat) (vs : Array UInt32) (target : Nat) : Nat → Nat → UInt32
  | 0, _ => notFound32
  | rem + 1, i =>
    if Nat.ble ks.size i then notFound32
    else if Nat.beq (ks.getD i 0) target then vs.getD i notFound32
    else findBigLoop ks vs target rem (i + 1)

@[inline] def lookupSparse (m : NdIdMap) (extId : Nat) : UInt32 :=
  if Nat.blt extId 0x7FFFFFFFFFFFFFFE then
    m.sparse.getRaw (UInt64.ofNat extId)
  else
    findBigLoop m.bigK m.bigV extId m.bigK.size 0

@[inline] def getSlot (m : NdIdMap) (extId : Nat) : UInt32 :=
  if Nat.blt extId m.denseSize then
    let pg := m.densePages.getD (extId >>> ndPageShift) m.emptyPage
    let v := (pg.getD (extId &&& ndPageMask) notFound32) ||| (0 : UInt32)
    if v != notFound32 then v
    else if m.isDenseOnly then notFound32
    else m.lookupSparse extId
  else if m.isDenseOnly then notFound32
  else m.lookupSparse extId

/-- Insert `extId ↦ slot` linearly (`rc = 0`).
Fast path: sequential `extId == denseSize && isDenseOnly` skips redundant lookup completely!
Rejects sentinel `slot == notFound32` and any duplicate rebinding (`getSlot extId != notFound32`). -/
def insertSlot (m : NdIdMap) (extId : Nat) (slot : UInt32) : Bool × NdIdMap :=
  let slot := slot ||| (0 : UInt32)
  if slot == notFound32 then (false, m)
  else
  let ⟨densePages, emptyPage, denseSize, sparse, bigK, bigV⟩ := m
  let denseOnly := sparse.len == (0 : UInt32) && Nat.beq bigK.size 0
  if Nat.beq extId denseSize && denseOnly then
    let pgIdx := extId >>> ndPageShift
    if Nat.blt pgIdx densePages.size then
      let pg := densePages.getD pgIdx emptyPage
      let cleared := densePages.setIfInBounds pgIdx emptyPage
      let pg' := pg.push slot
      (true, ⟨cleared.setIfInBounds pgIdx pg', emptyPage, denseSize + 1, sparse, bigK, bigV⟩)
    else
      let pgNew := (envEmptyU32 1024).push slot
      (true, ⟨densePages.push pgNew, emptyPage, denseSize + 1, sparse, bigK, bigV⟩)
  else
    let m0 : NdIdMap := ⟨densePages, emptyPage, denseSize, sparse, bigK, bigV⟩
    if m0.getSlot extId != notFound32 then (false, m0)
    else
      let ⟨dp, ep, ds, sp, bk, bv⟩ := m0
      if Nat.beq extId ds then
        let pgIdx := extId >>> ndPageShift
        if Nat.blt pgIdx dp.size then
          let pg := dp.getD pgIdx ep
          let cleared := dp.setIfInBounds pgIdx ep
          let pg' := pg.push slot
          (true, ⟨cleared.setIfInBounds pgIdx pg', ep, ds + 1, sp, bk, bv⟩)
        else
          let pgNew := (envEmptyU32 1024).push slot
          (true, ⟨dp.push pgNew, ep, ds + 1, sp, bk, bv⟩)
      else if Nat.blt extId ds then
        let pgIdx := extId >>> ndPageShift
        let off := extId &&& ndPageMask
        let pg := dp.getD pgIdx ep
        let cleared := dp.setIfInBounds pgIdx ep
        let pg' := pg.setIfInBounds off slot
        (true, ⟨cleared.setIfInBounds pgIdx pg', ep, ds, sp, bk, bv⟩)
      else if Nat.blt extId 0x7FFFFFFFFFFFFFFE then
        (true, ⟨dp, ep, ds, sp.insert (UInt64.ofNat extId) slot, bk, bv⟩)
      else
        (true, ⟨dp, ep, ds, sp, bk.push extId, bv.push slot⟩)

end NdIdMap

/-! ## Flat Linear `Name` / `Level` / `Expr` / `Decl` Tables (`NdTables`) -/

/-- Flat linear Name table (`kind`: `0 = anon`, `1 = str`, `2 = num`). -/
structure NdNameTable where
  kind   : Array UInt8
  parent : Array UInt32
  strOff : Array UInt32
  strLen : Array UInt32
  strBuf : Array UInt8
  numVal : Array Nat
  idMap  : NdIdMap
  deriving Inhabited

namespace NdNameTable

def empty (cap : Nat := 256) : NdNameTable :=
  { kind   := (envEmptyU8 cap).push 0
    parent := (envEmptyU32 cap).push 0
    strOff := (envEmptyU32 cap).push 0
    strLen := (envEmptyU32 cap).push 0
    strBuf := envEmptyU8 (cap * 6)
    numVal := (envEmptyNat cap 0).push 0
    idMap  := NdIdMap.singletonZero cap }

@[inline] def size (t : NdNameTable) : Nat := t.kind.size

def appendStrVal (bs : ByteArray) (sv : NdStrVal) (buf : Array UInt8) : Array UInt8 :=
  match sv with
  | .slice off len => ndCopySliceToArrLoop bs off len len 0 buf
  | .owned arr =>
    let rec go : Nat → Nat → Array UInt8 → Array UInt8
      | 0, _, acc => acc
      | rem + 1, i, acc =>
        if Nat.ble arr.size i then acc
        else go rem (i + 1) (acc.push (arr.getD i (0 : UInt8)))
    go arr.size 0 buf

def bindStr (t : NdNameTable) (extId preExt : Nat) (bs : ByteArray) (sv : NdStrVal) :
    Bool × NdNameTable :=
  let ⟨kind, parent, strOff, strLen, strBuf, numVal, idMap⟩ := t
  let preSl := idMap.getSlot preExt
  let len := sv.byteLen
  if preSl == notFound32 || !Nat.blt kind.size ndMaxU32Slot ||
     !Nat.blt (strBuf.size + len) ndMaxU32Slot then
    (false, ⟨kind, parent, strOff, strLen, strBuf, numVal, idMap⟩)
  else
    let newSlot := UInt32.ofNat kind.size
    let (okM, im') := idMap.insertSlot extId newSlot
    if !okM then
      (false, ⟨kind, parent, strOff, strLen, strBuf, numVal, im'⟩)
    else
      let off := strBuf.size
      (true,
       ⟨kind.push 1,
        parent.push preSl,
        strOff.push (UInt32.ofNat off),
        strLen.push (UInt32.ofNat len),
        appendStrVal bs sv strBuf,
        numVal.push 0,
        im'⟩)

def bindNum (t : NdNameTable) (extId preExt nv : Nat) : Bool × NdNameTable :=
  let ⟨kind, parent, strOff, strLen, strBuf, numVal, idMap⟩ := t
  let preSl := idMap.getSlot preExt
  if preSl == notFound32 || !Nat.blt kind.size ndMaxU32Slot then
    (false, ⟨kind, parent, strOff, strLen, strBuf, numVal, idMap⟩)
  else
    let newSlot := UInt32.ofNat kind.size
    let (okM, im') := idMap.insertSlot extId newSlot
    if !okM then
      (false, ⟨kind, parent, strOff, strLen, strBuf, numVal, im'⟩)
    else
      (true,
       ⟨kind.push 2,
        parent.push preSl,
        strOff.push 0,
        strLen.push 0,
        strBuf,
        numVal.push nv,
        im'⟩)

end NdNameTable

/-- Flat linear Level table (`tag`: `0 = zero`, `1 = succ`, `2 = max`, `3 = imax`, `4 = param`). -/
structure NdLevelTable where
  tag   : Array UInt8
  op0   : Array UInt32
  op1   : Array UInt32
  idMap : NdIdMap
  deriving Inhabited

namespace NdLevelTable

def empty (cap : Nat := 128) : NdLevelTable :=
  { tag   := (envEmptyU8 cap).push 0
    op0   := (envEmptyU32 cap).push 0
    op1   := (envEmptyU32 cap).push 0
    idMap := NdIdMap.singletonZero cap }

@[inline] def size (t : NdLevelTable) : Nat := t.tag.size

def bindLevel (t : NdLevelTable) (extId : Nat) (tg : UInt8) (a b : UInt32) :
    Bool × NdLevelTable :=
  let ⟨tag, op0, op1, idMap⟩ := t
  if !Nat.blt tag.size ndMaxU32Slot then (false, ⟨tag, op0, op1, idMap⟩)
  else
    let slot := UInt32.ofNat tag.size
    let (okM, im') := idMap.insertSlot extId slot
    if !okM then (false, ⟨tag, op0, op1, im'⟩)
    else (true, ⟨tag.push tg, op0.push (a ||| (0 : UInt32)), op1.push (b ||| (0 : UInt32)), im'⟩)

end NdLevelTable

/-- One `2^18`-entry page of flat `Expr` nodes (`12 B/node`). -/
structure NdExprPage where
  tag : Array UInt8
  op0 : Array UInt32
  op1 : Array UInt32
  deriving Inhabited

namespace NdExprPage

def empty (cap : Nat := 256) : NdExprPage :=
  { tag := envEmptyU8 cap
    op0 := envEmptyU32 cap
    op1 := envEmptyU32 cap }

@[inline] def push (pg : NdExprPage) (tg : UInt8) (a b : UInt32) : NdExprPage :=
  let ⟨t, x0, x1⟩ := pg
  ⟨t.push tg, x0.push (a ||| (0 : UInt32)), x1.push (b ||| (0 : UInt32))⟩

end NdExprPage

/-- Flat paged linear `Expr` table (`tag`: `0=bvar`, `1=sort`, `2=const`, `3=app`, `4=lam`,
`5=forallE`, `6=letE`, `7=proj`, `8=natVal`, `9=strVal`, `10=mdata`, `11=byteArrayVal`). -/
structure NdExprTable where
  pages     : Array NdExprPage
  emptyPg   : NdExprPage
  totalSize : Nat
  extra0    : Array UInt32
  extra1    : Array UInt32
  lvlArgs   : Array UInt32
  natPool   : Array Nat
  strOff    : Array UInt32
  strLen    : Array UInt32
  strBuf    : Array UInt8
  idMap     : NdIdMap
  deriving Inhabited

namespace NdExprTable

def empty (cap : Nat := 256) : NdExprTable :=
  let c := natMin cap ndPageSize
  { pages     := (Array.emptyWithCapacity 16).push (NdExprPage.empty c)
    emptyPg   := NdExprPage.empty 0
    totalSize := 0
    extra0    := envEmptyU32 32
    extra1    := envEmptyU32 32
    lvlArgs   := envEmptyU32 64
    natPool   := envEmptyNat 16 cap
    strOff    := envEmptyU32 16
    strLen    := envEmptyU32 16
    strBuf    := envEmptyU8 64
    idMap     := NdIdMap.empty c }

@[inline] def size (t : NdExprTable) : Nat := t.totalSize

def bindNode (t : NdExprTable) (extId : Nat) (tg : UInt8) (a b : UInt32) :
    Bool × NdExprTable :=
  let ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBuf, idMap⟩ := t
  if !Nat.blt totalSize ndMaxU32Slot then
    (false, ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBuf, idMap⟩)
  else
    let slot := UInt32.ofNat totalSize
    let (okM, im') := idMap.insertSlot extId slot
    if !okM then
      (false, ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBuf, im'⟩)
    else
      let pgIdx := totalSize >>> ndPageShift
      let pages' :=
        if Nat.blt pgIdx pages.size then
          let pg := pages.getD pgIdx emptyPg
          let cleared := pages.setIfInBounds pgIdx emptyPg
          cleared.setIfInBounds pgIdx (pg.push tg a b)
        else
          pages.push ((NdExprPage.empty 1024).push tg a b)
      (true, ⟨pages', emptyPg, totalSize + 1, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBuf, im'⟩)

end NdExprTable

/-- Resolved declaration entry (all external indices validated & converted to dense slots). -/
inductive NdResolvedDecl where
  | defn (nameSlot : UInt32) (lps : Array UInt32) (tySlot valSlot : UInt32)
         (hints : NdHints) (isSafe : Bool)
  | thm (nameSlot : UInt32) (lps : Array UInt32) (tySlot valSlot : UInt32)
  | opaq (nameSlot : UInt32) (lps : Array UInt32) (tySlot valSlot : UInt32) (isUnsafe : Bool)
  | ax (nameSlot : UInt32) (lps : Array UInt32) (tySlot : UInt32) (isUnsafe : Bool)
  | quot (nameSlot : UInt32) (lps : Array UInt32) (tySlot : UInt32) (kind : NdQuotKind)
  | ind (nTypes nCtors nRecs : Nat) (isUnsafe : Bool)
  deriving Inhabited

/-- Complete flat parsed `lean4export 3.1/3.2` tables (names, levels, exprs, decls). -/
structure NdTables where
  names  : NdNameTable
  levels : NdLevelTable
  exprs  : NdExprTable
  decls  : Array NdResolvedDecl
  deriving Inhabited

def NdTables.empty (cap : Nat := 256) : NdTables :=
  { names  := NdNameTable.empty cap
    levels := NdLevelTable.empty (natMax 32 (cap / 2))
    exprs  := NdExprTable.empty cap
    decls  := Array.emptyWithCapacity 64 }

/-! ## Table Application (Strict Fail-Closed Duplicate & Forward-Reference Checks) -/

def resolveSlotArrLoop (m : NdIdMap) (arr : Array Nat) :
    Nat → Nat → Array UInt32 → Bool × Array UInt32
  | 0, _, acc => (true, acc)
  | rem + 1, i, acc =>
    if Nat.ble arr.size i then (true, acc)
    else
      let sl := m.getSlot (arr.getD i 0)
      if sl == notFound32 then (false, acc)
      else resolveSlotArrLoop m arr rem (i + 1) (acc.push sl)

def resolveNatArrSlots (m : NdIdMap) (arr : Array Nat) : Bool × Array UInt32 :=
  resolveSlotArrLoop m arr arr.size 0 (emptyU32 arr.size)

def appendU32ToArrLoop (src : Array UInt32) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if Nat.ble src.size i then dst
    else appendU32ToArrLoop src rem (i + 1) (dst.push ((src.getD i 0) ||| (0 : UInt32)))

def checkIndBlockRefs (t : NdTables) (tys : Array NdIndTypeRec) (cts : Array NdIndCtorRec)
    (rcs : Array NdIndRecRec) : Bool :=
  let rec chkTypes : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
      if Nat.ble tys.size i then true
      else
        let ty := tys.getD i default
        if t.names.idMap.getSlot ty.name == notFound32 ||
           t.exprs.idMap.getSlot ty.type == notFound32 ||
           !(resolveNatArrSlots t.names.idMap ty.levelParams).1 ||
           !(resolveNatArrSlots t.names.idMap ty.all).1 ||
           !(resolveNatArrSlots t.names.idMap ty.ctors).1 then false
        else chkTypes rem (i + 1)
  let rec chkCtors : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
      if Nat.ble cts.size i then true
      else
        let c := cts.getD i default
        let indOk := match c.inductOpt with
          | none => true
          | some iw => t.names.idMap.getSlot iw != notFound32
        if !indOk ||
           t.names.idMap.getSlot c.name == notFound32 ||
           t.exprs.idMap.getSlot c.type == notFound32 ||
           !(resolveNatArrSlots t.names.idMap c.levelParams).1 then false
        else chkCtors rem (i + 1)
  let rec chkRules (rs : Array NdRecRule) : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
      if Nat.ble rs.size i then true
      else
        let rl := rs.getD i default
        if t.names.idMap.getSlot rl.ctor == notFound32 ||
           t.exprs.idMap.getSlot rl.rhs == notFound32 then false
        else chkRules rs rem (i + 1)
  let rec chkRecs : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
      if Nat.ble rcs.size i then true
      else
        let r := rcs.getD i default
        if t.names.idMap.getSlot r.name == notFound32 ||
           t.exprs.idMap.getSlot r.type == notFound32 ||
           !(resolveNatArrSlots t.names.idMap r.levelParams).1 ||
           !(resolveNatArrSlots t.names.idMap r.all).1 ||
           !chkRules r.rules r.rules.size 0 then false
        else chkRecs rem (i + 1)
  !Nat.beq tys.size 0 && chkTypes tys.size 0 && chkCtors cts.size 0 && chkRecs rcs.size 0

def applyNdExprRec (t : NdTables) (extId : Nat) (bs : ByteArray) (er : NdExprRec) :
    UInt32 × NdTables :=
  let ⟨names, levels, exprs, decls⟩ := t
  match er with
  | .bvar idx =>
    let (ok, ex') := exprs.bindNode extId 0 idx 0
    (if ok then ndOk else ndReject, ⟨names, levels, ex', decls⟩)
  | .sort u =>
    let uSl := levels.idMap.getSlot u
    if uSl == notFound32 then (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let (ok, ex') := exprs.bindNode extId 1 uSl 0
      (if ok then ndOk else ndReject, ⟨names, levels, ex', decls⟩)
  | .const nm us =>
    let nmSl := names.idMap.getSlot nm
    if nmSl == notFound32 then (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let (okU, uSlots) := resolveNatArrSlots levels.idMap us
      if !okU then (ndReject, ⟨names, levels, exprs, decls⟩)
      else
        let lSt := exprs.lvlArgs.size
        let okSlice := Nat.blt lSt 0x1000000 && Nat.blt uSlots.size 0x80
        if !okSlice then (ndDecline, ⟨names, levels, exprs, decls⟩)
        else
          let sl : UInt32 := ((UInt32.ofNat lSt) <<< (7 : UInt32)) ||| UInt32.ofNat uSlots.size
          let ⟨pgs, epg, tsz, e0, e1, la, np, so, sln, sb, im⟩ := exprs
          let ex1 : NdExprTable :=
            ⟨pgs, epg, tsz, e0, e1, appendU32ToArrLoop uSlots uSlots.size 0 la, np, so, sln, sb, im⟩
          let (ok, ex2) := ex1.bindNode extId 2 nmSl sl
          (if ok then ndOk else ndReject, ⟨names, levels, ex2, decls⟩)
  | .app fn arg =>
    let fSl := exprs.idMap.getSlot fn
    let aSl := exprs.idMap.getSlot arg
    if fSl == notFound32 || aSl == notFound32 then (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let (ok, ex') := exprs.bindNode extId 3 fSl aSl
      (if ok then ndOk else ndReject, ⟨names, levels, ex', decls⟩)
  | .lam nm _ ty bd =>
    let nmSl := names.idMap.getSlot nm
    let tySl := exprs.idMap.getSlot ty
    let bdSl := exprs.idMap.getSlot bd
    if nmSl == notFound32 || tySl == notFound32 || bdSl == notFound32 then
      (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let (ok, ex') := exprs.bindNode extId 4 tySl bdSl
      (if ok then ndOk else ndReject, ⟨names, levels, ex', decls⟩)
  | .forallE nm _ ty bd =>
    let nmSl := names.idMap.getSlot nm
    let tySl := exprs.idMap.getSlot ty
    let bdSl := exprs.idMap.getSlot bd
    if nmSl == notFound32 || tySl == notFound32 || bdSl == notFound32 then
      (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let (ok, ex') := exprs.bindNode extId 5 tySl bdSl
      (if ok then ndOk else ndReject, ⟨names, levels, ex', decls⟩)
  | .letE nm ty vl bd _ =>
    let nmSl := names.idMap.getSlot nm
    let tySl := exprs.idMap.getSlot ty
    let vlSl := exprs.idMap.getSlot vl
    let bdSl := exprs.idMap.getSlot bd
    if nmSl == notFound32 || tySl == notFound32 || vlSl == notFound32 || bdSl == notFound32 ||
       !Nat.blt exprs.extra0.size ndMaxU32Slot then
      (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let exIdx := exprs.extra0.size
      let ⟨pgs, epg, tsz, e0, e1, la, np, so, sln, sb, im⟩ := exprs
      let ex1 : NdExprTable :=
        ⟨pgs, epg, tsz, e0.push vlSl, e1.push bdSl, la, np, so, sln, sb, im⟩
      let (ok, ex2) := ex1.bindNode extId 6 tySl (UInt32.ofNat exIdx)
      (if ok then ndOk else ndReject, ⟨names, levels, ex2, decls⟩)
  | .proj tnm idx sub =>
    let tnmSl := names.idMap.getSlot tnm
    let subSl := exprs.idMap.getSlot sub
    if tnmSl == notFound32 || subSl == notFound32 || !Nat.blt exprs.extra0.size ndMaxU32Slot then
      (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let exIdx := exprs.extra0.size
      let ⟨pgs, epg, tsz, e0, e1, la, np, so, sln, sb, im⟩ := exprs
      let ex1 : NdExprTable :=
        ⟨pgs, epg, tsz, e0.push subSl, e1.push tnmSl, la, np, so, sln, sb, im⟩
      let (ok, ex2) := ex1.bindNode extId 7 idx (UInt32.ofNat exIdx)
      (if ok then ndOk else ndReject, ⟨names, levels, ex2, decls⟩)
  | .natVal n =>
    if !Nat.blt exprs.natPool.size ndMaxU32Slot then (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let pIdx := exprs.natPool.size
      let ⟨pgs, epg, tsz, e0, e1, la, np, so, sln, sb, im⟩ := exprs
      let ex1 : NdExprTable := ⟨pgs, epg, tsz, e0, e1, la, np.push n, so, sln, sb, im⟩
      let (ok, ex2) := ex1.bindNode extId 8 (UInt32.ofNat pIdx) 0
      (if ok then ndOk else ndReject, ⟨names, levels, ex2, decls⟩)
  | .strVal sv =>
    let sIdx := exprs.strOff.size
    let sOff := exprs.strBuf.size
    let sLen := sv.byteLen
    if !Nat.blt sIdx ndMaxU32Slot || !Nat.blt (sOff + sLen) ndMaxU32Slot then
      (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let ⟨pgs, epg, tsz, e0, e1, la, np, so, sln, sb, im⟩ := exprs
      let ex1 : NdExprTable :=
        ⟨pgs, epg, tsz, e0, e1, la, np, so.push (UInt32.ofNat sOff), sln.push (UInt32.ofNat sLen),
         NdNameTable.appendStrVal bs sv sb, im⟩
      let (ok, ex2) := ex1.bindNode extId 9 (UInt32.ofNat sIdx) 0
      (if ok then ndOk else ndReject, ⟨names, levels, ex2, decls⟩)
  | .mdata sub =>
    let subSl := exprs.idMap.getSlot sub
    if subSl == notFound32 then (ndReject, ⟨names, levels, exprs, decls⟩)
    else
      let (ok, ex') := exprs.bindNode extId 10 subSl 0
      (if ok then ndOk else ndReject, ⟨names, levels, ex', decls⟩)
  | .byteArrayVal _ =>
    let (ok, ex') := exprs.bindNode extId 11 0 0
    (if ok then ndOk else ndReject, ⟨names, levels, ex', decls⟩)

def applyNdDeclRec (t : NdTables) (dr : NdDeclRec) : UInt32 × NdTables :=
  match dr with
  | .defn nm lps ty vl hnt isSafe =>
    let nmSl := t.names.idMap.getSlot nm
    let tySl := t.exprs.idMap.getSlot ty
    let vlSl := t.exprs.idMap.getSlot vl
    let (okL, lpSlots) := resolveNatArrSlots t.names.idMap lps
    if nmSl == notFound32 || tySl == notFound32 || vlSl == notFound32 || !okL then (ndReject, t)
    else
      let ⟨nms, lvs, exs, dcs⟩ := t
      (ndOk, ⟨nms, lvs, exs, dcs.push (.defn nmSl lpSlots tySl vlSl hnt isSafe)⟩)
  | .thm nm lps ty vl =>
    let nmSl := t.names.idMap.getSlot nm
    let tySl := t.exprs.idMap.getSlot ty
    let vlSl := t.exprs.idMap.getSlot vl
    let (okL, lpSlots) := resolveNatArrSlots t.names.idMap lps
    if nmSl == notFound32 || tySl == notFound32 || vlSl == notFound32 || !okL then (ndReject, t)
    else
      let ⟨nms, lvs, exs, dcs⟩ := t
      (ndOk, ⟨nms, lvs, exs, dcs.push (.thm nmSl lpSlots tySl vlSl)⟩)
  | .opaq nm lps ty vl isUns =>
    let nmSl := t.names.idMap.getSlot nm
    let tySl := t.exprs.idMap.getSlot ty
    let vlSl := t.exprs.idMap.getSlot vl
    let (okL, lpSlots) := resolveNatArrSlots t.names.idMap lps
    if nmSl == notFound32 || tySl == notFound32 || vlSl == notFound32 || !okL then (ndReject, t)
    else
      let ⟨nms, lvs, exs, dcs⟩ := t
      (ndOk, ⟨nms, lvs, exs, dcs.push (.opaq nmSl lpSlots tySl vlSl isUns)⟩)
  | .ax nm lps ty isUns =>
    let nmSl := t.names.idMap.getSlot nm
    let tySl := t.exprs.idMap.getSlot ty
    let (okL, lpSlots) := resolveNatArrSlots t.names.idMap lps
    if nmSl == notFound32 || tySl == notFound32 || !okL then (ndReject, t)
    else
      let ⟨nms, lvs, exs, dcs⟩ := t
      (ndOk, ⟨nms, lvs, exs, dcs.push (.ax nmSl lpSlots tySl isUns)⟩)
  | .quot nm lps ty qk =>
    let nmSl := t.names.idMap.getSlot nm
    let tySl := t.exprs.idMap.getSlot ty
    let (okL, lpSlots) := resolveNatArrSlots t.names.idMap lps
    if nmSl == notFound32 || tySl == notFound32 || !okL then (ndReject, t)
    else
      let ⟨nms, lvs, exs, dcs⟩ := t
      (ndOk, ⟨nms, lvs, exs, dcs.push (.quot nmSl lpSlots tySl qk)⟩)
  | .ind tys cts rcs isUns =>
    if !checkIndBlockRefs t tys cts rcs then (ndReject, t)
    else
      let ⟨nms, lvs, exs, dcs⟩ := t
      (ndOk, ⟨nms, lvs, exs, dcs.push (.ind tys.size cts.size rcs.size isUns)⟩)

/-! ## Streaming Chunked State Machine (`NdStreamState`) -/

/-- Incremental streaming parser state. Keeps ONLY the incomplete trailing line fragment in
`carry`, so Peak RSS stays O(tables) with zero raw input accumulation across chunks. -/
structure NdStreamState where
  status      : UInt32
  hasMeta     : Bool
  hasAnyBytes : Bool
  lineCount   : Nat
  carry       : ByteArray
  tables      : NdTables
  deriving Inhabited

def ndStreamInit (cap : Nat := 256) : NdStreamState :=
  { status      := ndOk
    hasMeta     := false
    hasAnyBytes := false
    lineCount   := 0
    carry       := ByteArray.empty
    tables      := NdTables.empty cap }

def ndStreamFail (code : UInt32) (st : NdStreamState) : NdStreamState :=
  let ⟨_, hm, ha, lc, _, tb⟩ := st
  ⟨code, hm, ha, lc, ByteArray.empty, tb⟩

/-- Apply one decoded `NdLineRec` to `NdStreamState` enforcing `meta` first-and-once,
strict duplicate-ID rejection, and strict forward-reference rejection. -/
def ndStreamApplyRec (st : NdStreamState) (bs : ByteArray) (r : NdLineRec) : NdStreamState :=
  let ⟨status, hasMeta, hasAnyBytes, lineCount, carry, tables⟩ := st
  if status != ndOk then ⟨status, hasMeta, hasAnyBytes, lineCount, carry, tables⟩
  else if !hasMeta then
    match r with
    | .metaRec .ok => ⟨ndOk, true, hasAnyBytes, lineCount + 1, carry, tables⟩
    | .metaRec .decline => ⟨ndDecline, false, hasAnyBytes, lineCount, ByteArray.empty, tables⟩
    | _ => ⟨ndReject, false, hasAnyBytes, lineCount, ByteArray.empty, tables⟩
  else
    match r with
    | .metaRec _ => ⟨ndReject, hasMeta, hasAnyBytes, lineCount, ByteArray.empty, tables⟩
    | .name extId nr =>
      let ⟨nms, lvs, exs, dcs⟩ := tables
      let (ok, nms') := match nr with
        | .str pre sv => nms.bindStr extId pre bs sv
        | .num pre nv => nms.bindNum extId pre nv
      if ok then ⟨ndOk, true, hasAnyBytes, lineCount + 1, carry, ⟨nms', lvs, exs, dcs⟩⟩
      else ⟨ndReject, true, hasAnyBytes, lineCount, ByteArray.empty, ⟨nms', lvs, exs, dcs⟩⟩
    | .level extId lr =>
      let ⟨nms, lvs, exs, dcs⟩ := tables
      let (ok, lvs') := match lr with
        | .succ u =>
          let uSl := lvs.idMap.getSlot u
          if uSl == notFound32 then (false, lvs) else lvs.bindLevel extId 1 uSl 0
        | .max a b =>
          let aSl := lvs.idMap.getSlot a
          let bSl := lvs.idMap.getSlot b
          if aSl == notFound32 || bSl == notFound32 then (false, lvs)
          else lvs.bindLevel extId 2 aSl bSl
        | .imax a b =>
          let aSl := lvs.idMap.getSlot a
          let bSl := lvs.idMap.getSlot b
          if aSl == notFound32 || bSl == notFound32 then (false, lvs)
          else lvs.bindLevel extId 3 aSl bSl
        | .param nm =>
          let nmSl := nms.idMap.getSlot nm
          if nmSl == notFound32 then (false, lvs) else lvs.bindLevel extId 4 nmSl 0
      if ok then ⟨ndOk, true, hasAnyBytes, lineCount + 1, carry, ⟨nms, lvs', exs, dcs⟩⟩
      else ⟨ndReject, true, hasAnyBytes, lineCount, ByteArray.empty, ⟨nms, lvs', exs, dcs⟩⟩
    | .expr extId er =>
      let (c, tables') := applyNdExprRec tables extId bs er
      if c == ndOk then ⟨ndOk, true, hasAnyBytes, lineCount + 1, carry, tables'⟩
      else ⟨c, true, hasAnyBytes, lineCount, ByteArray.empty, tables'⟩
    | .decl dr =>
      let (c, tables') := applyNdDeclRec tables dr
      if c == ndOk then ⟨ndOk, true, hasAnyBytes, lineCount + 1, carry, tables'⟩
      else ⟨c, true, hasAnyBytes, lineCount, ByteArray.empty, tables'⟩

/-- Scan and apply one complete line `bs[lineStart .. lineEnd)` (with `\n` already stripped;
a single trailing `\r` is trimmed before dispatch; lines `> ndMaxLineBytes` fail closed). -/
def ndStreamApplyLine (st : NdStreamState) (bs : ByteArray) (lineStart lineEnd : Nat) :
    NdStreamState :=
  if st.status != ndOk then st
  else if Nat.blt ndMaxLineBytes (lineEnd - lineStart) then ndStreamFail ndReject st
  else
    let leTrim :=
      if Nat.blt lineStart lineEnd && ndByteAt bs (lineEnd - 1) == (0x0D : UInt8) then
        lineEnd - 1
      else lineEnd
    let s := ndSkipWs bs leTrim lineStart
    if Nat.ble leTrim s then ndStreamFail ndReject st
    else
      let (ok, recL) := ndScanLine bs s leTrim
      if !ok then ndStreamFail ndReject st
      else ndStreamApplyRec st bs recL

def ndScanNlLoop (bs : ByteArray) (endPos : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | rem + 1, pos =>
    if Nat.ble endPos pos then pos
    else if ndByteAt bs pos == (0x0A : UInt8) then pos
    else ndScanNlLoop bs endPos rem (pos + 1)

def ndAppendSliceBALoop (src : ByteArray) (off len : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if Nat.ble len i then dst
    else ndAppendSliceBALoop src off len rem (i + 1) (dst.push (ndByteAt src (off + i)))

def ndAppendSliceBA (dst : ByteArray) (src : ByteArray) (off len : Nat) : ByteArray :=
  ndAppendSliceBALoop src off len len 0 dst

def ndSliceBA (src : ByteArray) (off len : Nat) : ByteArray :=
  ndAppendSliceBALoop src off len len 0 (ByteArray.emptyWithCapacity len)

def ndFeedChunkLinesLoop (chunk : ByteArray) (cLen : Nat) :
    Nat → Nat → NdStreamState → NdStreamState × ByteArray
  | 0, pos, st =>
    let remLen := cLen - pos
    if Nat.blt ndMaxLineBytes remLen then (ndStreamFail ndReject st, ByteArray.empty)
    else (st, ndSliceBA chunk pos remLen)
  | rem + 1, pos, st =>
    if st.status != ndOk || Nat.ble cLen pos then (st, ByteArray.empty)
    else
      let le := ndScanNlLoop chunk cLen (cLen - pos) pos
      if Nat.ble cLen le then
        let remLen := cLen - pos
        if Nat.blt ndMaxLineBytes remLen then (ndStreamFail ndReject st, ByteArray.empty)
        else (st, ndSliceBA chunk pos remLen)
      else
        let st1 := ndStreamApplyLine st chunk pos le
        ndFeedChunkLinesLoop chunk cLen rem (le + 1) st1

/-- Feed one raw `ByteArray` chunk into the streaming parser (`rc = 0` linear ownership).
Only an incomplete trailing line without `\n` is retained in `st.carry`, strictly capped at
`ndMaxLineBytes` (64 MiB) fail-closed to prevent unbounded OOM DoS on newline-free streams. -/
def ndStreamFeedChunk (st : NdStreamState) (chunk : ByteArray) : NdStreamState :=
  let cLen := chunk.size
  if st.status != ndOk || Nat.beq cLen 0 then st
  else
    let ⟨status, hasMeta, _, lineCount, carry, tables⟩ := st
    let stBase : NdStreamState := ⟨status, hasMeta, true, lineCount, ByteArray.empty, tables⟩
    if Nat.beq carry.size 0 then
      let (st1, carry1) := ndFeedChunkLinesLoop chunk cLen (cLen + 1) 0 stBase
      let ⟨s1, hm1, ha1, lc1, _, tb1⟩ := st1
      ⟨s1, hm1, ha1, lc1, carry1, tb1⟩
    else
      let firstNl := ndScanNlLoop chunk cLen cLen 0
      if Nat.ble cLen firstNl then
        if Nat.blt ndMaxLineBytes (carry.size + cLen) then
          ndStreamFail ndReject stBase
        else
          let carry1 := ndAppendSliceBA carry chunk 0 cLen
          ⟨status, hasMeta, true, lineCount, carry1, tables⟩
      else if Nat.blt ndMaxLineBytes (carry.size + firstNl) then
        ndStreamFail ndReject stBase
      else
        let lineFull := ndAppendSliceBA carry chunk 0 firstNl
        let st1 := ndStreamApplyLine stBase lineFull 0 lineFull.size
        if st1.status != ndOk then st1
        else
          let (st2, carry2) :=
            ndFeedChunkLinesLoop chunk cLen (cLen - firstNl + 1) (firstNl + 1) st1
          let ⟨s2, hm2, ha2, lc2, _, tb2⟩ := st2
          ⟨s2, hm2, ha2, lc2, carry2, tb2⟩

/-- Finalize the stream at EOF: flushes any non-empty trailing line without final `\n` and
enforces `hasMeta = true` for non-empty streams. -/
def ndStreamFinish (st : NdStreamState) : NdStreamState :=
  if st.status != ndOk then st
  else
    let ⟨status, hasMeta, hasAnyBytes, lineCount, carry, tables⟩ := st
    let stCleared : NdStreamState := ⟨status, hasMeta, hasAnyBytes, lineCount, ByteArray.empty, tables⟩
    let st1 :=
      if Nat.beq carry.size 0 then stCleared
      else ndStreamApplyLine stCleared carry 0 carry.size
    if st1.status != ndOk then st1
    else if !st1.hasAnyBytes then st1
    else if !st1.hasMeta then ndStreamFail ndReject st1
    else st1

/-- Parse a complete `ByteArray` in one shot (wholesale entry point). -/
def ndParseByteArray (bs : ByteArray) (cap : Nat := 256) : NdStreamState :=
  ndStreamFinish (ndStreamFeedChunk (ndStreamInit cap) bs)

/-- Parse a list of arbitrary `ByteArray` chunks incrementally (streaming entry point). -/
def ndParseChunks (chunks : List ByteArray) (cap : Nat := 256) : NdStreamState :=
  let rec go (st : NdStreamState) : List ByteArray → NdStreamState
    | [] => ndStreamFinish st
    | c :: cs => go (ndStreamFeedChunk st c) cs
  go (ndStreamInit cap) chunks

/-- Concatenate a list of `ByteArray` chunks (specification reference for chunk invariance). -/
def ndConcatBytes : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | c :: cs =>
    let rec go (acc : ByteArray) : List ByteArray → ByteArray
      | [] => acc
      | x :: xs => go (ndAppendSliceBA acc x 0 x.size) xs
    go (ndAppendSliceBA ByteArray.empty c 0 c.size) cs

end Ix.ConIx.Ndjson
