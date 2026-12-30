module

public import Ix.Ixon
public import Ix.KernelCheck.WholeFast
public import Ix.RoleBinding.Compile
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

/-- Zero-allocation check for `runPut (Serialize.put addr; putTagN 0 0 len)` against
`bytes[start..endIdx)`, falling back to `checkSpan` on any mismatch for exact errors. -/
@[inline] private def checkAddrTag0Span (label : String) (bytes : ByteArray)
    (start endIdx : Nat) (addr : Address) (len : UInt64) : Except String Unit :=
  if addr.hash.size == 64 && Ixon.fragMatchesAt bytes start addr.hash then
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

/-- Output of the fused Header + §1 + §2 + §3 single-pass load. -/
structure FastPrefix (limits : Limits) where
  env : Ixon.Env
  constOrder : Array Address
  store : RecordStore
  litFlags : Array (Address × Bool × Bool)
  hasTier : Bool
  vcMap : Std.HashMap Address (VerifiedConst limits)
  vbMap : Std.HashMap Address VerifiedBlob
  constIssue : Option ConstIssue
  storedRoot : Address
  merkleTask : Task Address
  backing : ByteArray
  s4Start : Nat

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

private structure ConstChunkOut (limits : Limits) where
  consts : Array (Address × LazyConstant)
  skels : Array (Address × Ixon.Constant × (Bool × Bool) × Bool)
  vcs : Array (VerifiedConst limits)
  hasTier : Bool
  issue : Option ConstIssue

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
        if ha : Address.admissionHash bytes == e.addr then
          pure (some { addr := e.addr, bytes, hAuth := (eq_of_beq ha).symm })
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
  let mut vcs : Array (VerifiedConst limits) := if bound then Array.emptyWithCapacity n else #[]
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
      -- Single pure-Lean B2M16 hash check (reused by certified WholeFast!).
      if ha : Address.admissionHash body == e.addr then
        let hAuth : e.addr = Address.admissionHash body := (eq_of_beq ha).symm
        if hsf : scanFails limits body == false then
          let hScan : scanFails limits body = false := eq_of_beq hsf
          if body.size ≤ limits.maxRecordBytes then
            match Ix.KernelCheck.FastCanonical.deConstantFast limits.maxRecordBytes limits.maxRecordUnivNodes body with
            | .ok ⟨constant, hd⟩ =>
              checkAddrTag0Span "§2 const" backing e.eStart e.bodyStart e.addr e.len
              -- `FastCanonical.deConstantFast` proved `Canonical.deConstant ... = .ok constant`
              -- in one zero-allocation pass (`Bounded.deConstant`, `WireCheck.validConstant`,
              -- `serConstant constant = body`, `bindersCanonical`, and `modesCanonical`).
              if he : expandedFails limits constant == false then
                let hExp : expandedFails limits constant = false := eq_of_beq he
                if issue.isNone && !levelsWithin (e.addr, constant) then
                  issue := some (.artifact s!"artifact: limit: the record ({e.addr}) has a member with \
{levelCount constant.info} universe parameters; the strict admission reads at most \
{maxRecordLevelParams}")
                vcs := vcs.push {
                  addr := e.addr, raw := body, const := constant
                  hAuth, hScan, hDec := hd, hExp
                }
                consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
                let isTier := isTierInfo constant.info
                if isTier then hasTier := true
                if buildStore then
                  let lits := literalKinds constant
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
  return { consts, skels, vcs, hasTier, issue }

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

private def parseHeaderAndPrefixIO (bytes : ByteArray) (limits : Limits)
    (workers : Nat) (persistTables : Bool) (phaseLog : Bool)
    (buildStore : Bool := true) :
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
      let blobCs := Nat.max 128 ((blobEntries.size + nW * 4 - 1) / (nW * 4))
      let constCs := Nat.max 128 (Nat.min 512 ((constEntries.size + nW * 8 - 1) / (nW * 8)))
      let nextBlobRef ← IO.mkRef 0
      let nextConstRef ← IO.mkRef 0
      let mut ts := Array.emptyWithCapacity nW
      for _ in [0:nW] do
        ts := ts.push (← IO.asTask (prio := .dedicated) do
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
  let (blobs, vbMap, consts, store, litFlags, hasTier, vcMap, constIssue) ←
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
      let mut vcMap : Std.HashMap Address (VerifiedConst limits) :=
        if hs.bound then Std.HashMap.emptyWithCapacity constEntries.size else {}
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
        for vc in chunk.vcs do vcMap := vcMap.insert vc.addr vc
      pure (blobs, vbMap, consts, store, litFlags, hasTier, vcMap, constIssue)
    else do
      let (blobChunks, constChunks) ←
        if doPersist then do
          let bc ← unsafe Runtime.markPersistent blobChunks
          let cc ← unsafe Runtime.markPersistent constChunks
          pure (bc, cc)
        else pure (blobChunks, constChunks)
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
      let (vcMap, store, litFlags, hasTier, constIssue) ←
        if buildStore then do
          let tVc ← IO.asTask (prio := .default) do
            let mut vcMap : Std.HashMap Address (VerifiedConst limits) :=
              if hs.bound then Std.HashMap.emptyWithCapacity constEntries.size else {}
            if hs.bound then
              for chunk in constChunks do
                for vc in chunk.vcs do vcMap := vcMap.insert vc.addr vc
            if doPersist then unsafe Runtime.markPersistent vcMap else pure vcMap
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
          let vcMap ← IO.ofExcept (← IO.wait tVc)
          pure (vcMap, storeP, litFlagsP, hasTier, constIssue)
        else do
          let mut vcMap : Std.HashMap Address (VerifiedConst limits) :=
            if hs.bound then Std.HashMap.emptyWithCapacity constEntries.size else {}
          let mut hasTier := false
          let mut constIssue : Option ConstIssue := none
          for chunk in constChunks do
            if constIssue.isNone then constIssue := chunk.issue
            if chunk.hasTier then hasTier := true
            if hs.bound then
              for vc in chunk.vcs do vcMap := vcMap.insert vc.addr vc
          let vcMapP ← if doPersist then unsafe Runtime.markPersistent vcMap else pure vcMap
          pure (vcMapP, ({} : RecordStore), #[], hasTier, constIssue)
      let blobs ← IO.ofExcept (← IO.wait tBlobs)
      let vbMap ← IO.ofExcept (← IO.wait tVb)
      let consts ← IO.ofExcept (← IO.wait tConsts)
      pure (blobs, vbMap, consts, store, litFlags, hasTier, vcMap, constIssue)
  let tMaps ← IO.monoMsNow

  let mut env := { hs.env with blobs, consts }

  if let some m := hs.main then
    if !env.consts.contains m then
      return .error s!"Env.get: main {reprStr (toString m)} not present in consts"

  let (anonHints, s4Start) ← match s3Res with
    | .error e => return .error e
    | .ok p => pure p
  env := { env with anonHints }
  if phaseLog then
    IO.eprintln s!"[fast-load]   prefix detail: scan={tScan - t0}ms markSpans={tMark0 - tScan}ms parDecode={tJoin - tMark0}ms maps={tMaps - tJoin}ms"
  return .ok { env, constOrder, store, litFlags, hasTier, vcMap, vbMap, constIssue,
               storedRoot := hs.storedRoot, merkleTask, backing, s4Start }

@[inline] private def checkNameIdxStream (bytes : ByteArray) (idx eEnd nameCount : Nat) : Nat :=
  if idx < eEnd then
    let b := (bytes.get! idx).toNat
    if b < 128 then
      if b < nameCount then idx + 1 else 0
    else if b < 192 then
      if idx + 1 < eEnd then
        let v := 128 + ((b - 128) <<< 8) + (bytes.get! (idx + 1)).toNat
        if v < nameCount then idx + 2 else 0
      else 0
    else
      let (v, nextIdx) := readTag0Stream bytes idx eEnd
      if nextIdx != 0 && v.toNat < nameCount then nextIdx else 0
  else 0

private def checkIdxVecStream (bytes : ByteArray) (idx eEnd nameCount : Nat) : Nat := Id.run do
  let (len, cur0) := readTag0Stream bytes idx eEnd
  if cur0 == 0 then return 0
  let n := len.toNat
  if eEnd - cur0 < n then return 0
  let mut cur := cur0
  for _ in [0:n] do
    cur := checkNameIdxStream bytes cur eEnd nameCount
    if cur == 0 then return 0
  return cur

private def checkTag0VecStream (bytes : ByteArray) (idx eEnd : Nat) : Nat := Id.run do
  let (len, cur0) := readTag0Stream bytes idx eEnd
  if cur0 == 0 then return 0
  let n := len.toNat
  if eEnd - cur0 < n then return 0
  let mut cur := cur0
  for _ in [0:n] do
    cur := skipTag0Stream bytes cur eEnd
    if cur == 0 then return 0
  return cur

private def checkMdataStackStream (bytes : ByteArray) (idx eEnd nameCount : Nat) : Nat := Id.run do
  let (nMaps, cur0) := readTag0Stream bytes idx eEnd
  if cur0 == 0 then return 0
  let nm := nMaps.toNat
  if eEnd - cur0 < nm then return 0
  let mut cur := cur0
  for _ in [0:nm] do
    let (nKvs, cur1) := readTag0Stream bytes cur eEnd
    if cur1 == 0 then return 0
    let nk := nKvs.toNat
    if eEnd - cur1 < nk * 2 then return 0
    cur := cur1
    for _ in [0:nk] do
      cur := checkNameIdxStream bytes cur eEnd nameCount
      if cur == 0 || cur ≥ eEnd then return 0
      let dvTag := bytes.get! cur
      cur := cur + 1
      match dvTag with
      | 0 | 3 | 4 | 5 =>
        if eEnd - cur < 64 then return 0
        cur := cur + 64
      | 1 =>
        if cur ≥ eEnd then return 0
        if bytes.get! cur > 1 then return 0
        cur := cur + 1
      | 2 =>
        cur := checkNameIdxStream bytes cur eEnd nameCount
        if cur == 0 then return 0
      | _ => return 0
  return cur

@[inline] private def readExprMetaDeltaStream (bytes : ByteArray) (idx eEnd i : Nat) : Nat × Nat :=
  if idx < eEnd then
    let b := (bytes.get! idx).toNat
    if b < 128 then
      if b < i then (i - 1 - b, idx + 1) else (0, 0)
    else
      let (d, nextIdx) := readTag0Stream bytes idx eEnd
      if nextIdx != 0 && d.toNat < i then (i - 1 - d.toNat, nextIdx) else (0, 0)
  else (0, 0)

/-- Zero-allocation canonical streaming validator for `ExprMetaArena`, reusing a
single `loBuf : Array Nat` across entries. Returns `(nextIdx, loBuf)` where
`nextIdx == 0` signals invalid/non-canonical bytes (triggering exact fallback). -/
private def checkExprMetaArenaStream (bytes : ByteArray) (idx eEnd nameCount : Nat)
    (loBuf : Array Nat) : Nat × Array Nat := Id.run do
  let (len64, cur0) := readTag0Stream bytes idx eEnd
  if cur0 == 0 then return (0, loBuf)
  let n := len64.toNat
  if eEnd - cur0 < n then return (0, loBuf)
  let mut lo := loBuf.shrink 0
  let mut cur := cur0
  for i in [0:n] do
    if cur ≥ eEnd then return (0, lo)
    let tag := bytes.get! cur
    cur := cur + 1
    let kind := (tag >>> 3).toNat
    let mask := tag &&& 7
    if kind == 0 then
      if mask != 0 then return (0, lo)
      lo := lo.push i
    else if kind == 1 then
      if mask ≥ 4 then return (0, lo)
      let mut f := 0
      if mask &&& 1 == 0 then
        let (c, cNext) := readExprMetaDeltaStream bytes cur eEnd i
        if cNext == 0 then return (0, lo)
        f := c; cur := cNext
      let mut a := 0
      if mask &&& 2 == 0 then
        let (c, cNext) := readExprMetaDeltaStream bytes cur eEnd i
        if cNext == 0 then return (0, lo)
        a := c; cur := cNext
      let top1 ←
        if mask &&& 2 != 0 then
          if i == 0 then return (0, lo)
          pure lo[i - 1]!
        else if i > 0 && a == i - 1 then return (0, lo)
        else pure i
      let top0 ←
        if mask &&& 1 != 0 then
          if top1 == 0 then return (0, lo)
          pure lo[top1 - 1]!
        else if top1 > 0 && f == top1 - 1 then return (0, lo)
        else pure top1
      lo := lo.push top0
    else if kind ≤ 5 then
      if mask ≥ 4 then return (0, lo)
      cur := checkNameIdxStream bytes cur eEnd nameCount
      if cur == 0 then return (0, lo)
      let mut t := 0
      if mask &&& 1 == 0 then
        let (c, cNext) := readExprMetaDeltaStream bytes cur eEnd i
        if cNext == 0 then return (0, lo)
        t := c; cur := cNext
      let mut b := 0
      if mask &&& 2 == 0 then
        let (c, cNext) := readExprMetaDeltaStream bytes cur eEnd i
        if cNext == 0 then return (0, lo)
        b := c; cur := cNext
      let top1 ←
        if mask &&& 2 != 0 then
          if i == 0 then return (0, lo)
          pure lo[i - 1]!
        else if i > 0 && b == i - 1 then return (0, lo)
        else pure i
      let top0 ←
        if mask &&& 1 != 0 then
          if top1 == 0 then return (0, lo)
          pure lo[top1 - 1]!
        else if top1 > 0 && t == top1 - 1 then return (0, lo)
        else pure top1
      lo := lo.push top0
    else if kind == 6 then
      cur := checkNameIdxStream bytes cur eEnd nameCount
      if cur == 0 then return (0, lo)
      let mut t := 0
      if mask &&& 1 == 0 then
        let (c, cNext) := readExprMetaDeltaStream bytes cur eEnd i
        if cNext == 0 then return (0, lo)
        t := c; cur := cNext
      let mut v := 0
      if mask &&& 2 == 0 then
        let (c, cNext) := readExprMetaDeltaStream bytes cur eEnd i
        if cNext == 0 then return (0, lo)
        v := c; cur := cNext
      let mut b := 0
      if mask &&& 4 == 0 then
        let (c, cNext) := readExprMetaDeltaStream bytes cur eEnd i
        if cNext == 0 then return (0, lo)
        b := c; cur := cNext
      let top2 ←
        if mask &&& 4 != 0 then
          if i == 0 then return (0, lo)
          pure lo[i - 1]!
        else if i > 0 && b == i - 1 then return (0, lo)
        else pure i
      let top1 ←
        if mask &&& 2 != 0 then
          if top2 == 0 then return (0, lo)
          pure lo[top2 - 1]!
        else if top2 > 0 && v == top2 - 1 then return (0, lo)
        else pure top2
      let top0 ←
        if mask &&& 1 != 0 then
          if top1 == 0 then return (0, lo)
          pure lo[top1 - 1]!
        else if top1 > 0 && t == top1 - 1 then return (0, lo)
        else pure top1
      lo := lo.push top0
    else if kind == 7 then
      if mask != 0 then return (0, lo)
      cur := checkNameIdxStream bytes cur eEnd nameCount
      if cur == 0 then return (0, lo)
      lo := lo.push i
    else if kind == 8 then
      if mask ≥ 2 then return (0, lo)
      cur := checkNameIdxStream bytes cur eEnd nameCount
      if cur == 0 then return (0, lo)
      let mut c := 0
      if mask &&& 1 == 0 then
        let (cv, cNext) := readExprMetaDeltaStream bytes cur eEnd i
        if cNext == 0 then return (0, lo)
        c := cv; cur := cNext
      let top0 ←
        if mask &&& 1 != 0 then
          if i == 0 then return (0, lo)
          pure lo[i - 1]!
        else if i > 0 && c == i - 1 then return (0, lo)
        else pure i
      lo := lo.push top0
    else if kind == 9 then
      if mask ≥ 2 then return (0, lo)
      cur := checkMdataStackStream bytes cur eEnd nameCount
      if cur == 0 then return (0, lo)
      let mut c := 0
      if mask &&& 1 == 0 then
        let (cv, cNext) := readExprMetaDeltaStream bytes cur eEnd i
        if cNext == 0 then return (0, lo)
        c := cv; cur := cNext
      let top0 ←
        if mask &&& 1 != 0 then
          if i == 0 then return (0, lo)
          pure lo[i - 1]!
        else if i > 0 && c == i - 1 then return (0, lo)
        else pure i
      lo := lo.push top0
    else
      return (0, lo)
  return (cur, lo)

/-- Zero-allocation canonical streaming validator for `Ixon.Univ` (TagN(f=2)),
enforcing compressed `.succ` telescopes (`!allowSucc` after a `.succ` tag) and
zero payloads on `MAX`/`IMAX`. Returns `0` on invalid/non-canonical/wide-8-byte. -/
private def checkUnivStream (bytes : ByteArray) (idx eEnd : Nat) (allowSucc : Bool) :
    Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if idx ≥ eEnd then 0
    else
      let b := (bytes.get! idx).toNat
      let flag := b >>> 6
      let p := b &&& 63
      let nextIdx :=
        if p < 32 then idx + 1
        else if p < 48 then if idx + 1 < eEnd then idx + 2 else 0
        else if p == 48 then if idx + 3 ≤ eEnd then idx + 3 else 0
        else if p == 49 then if idx + 4 ≤ eEnd then idx + 4 else 0
        else if p == 50 then if idx + 5 ≤ eEnd then idx + 5 else 0
        else 0
      if nextIdx == 0 then 0
      else if flag == 0 then
        if p == 0 then nextIdx
        else if !allowSucc then 0
        else checkUnivStream bytes nextIdx eEnd false fuel
      else if flag == 1 || flag == 2 then
        if p != 0 then 0
        else
          let c1 := checkUnivStream bytes nextIdx eEnd true fuel
          if c1 == 0 then 0
          else checkUnivStream bytes c1 eEnd true fuel
      else
        nextIdx

/-- Zero-allocation canonical streaming validator for one `ConstantMeta` in
`bytes[idx..eEnd)` assuming `nameRev` is bijective (`fileNameIdx[nameRev[k]] == k`).
Returns `(nextIdx, loBuf)` where `nextIdx == 0` triggers exact round-trip fallback. -/
private def checkConstantMetaStream (bytes : ByteArray) (idx eEnd nameCount : Nat)
    (loBuf : Array Nat) : Nat × Array Nat := Id.run do
  if idx ≥ eEnd then return (0, loBuf)
  let tag := bytes.get! idx
  let mut cur := idx + 1
  let mut lo := loBuf
  match tag with
  | 255 => pure ()
  | 0 => -- defn: name, lvls, all, ctx, arena, typeRoot, valueRoot
    cur := checkNameIdxStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    let (cA, loA) := checkExprMetaArenaStream bytes cur eEnd nameCount lo
    lo := loA
    if cA == 0 then return (0, lo)
    cur := skipTag0Stream bytes cA eEnd
    if cur == 0 then return (0, lo)
    cur := skipTag0Stream bytes cur eEnd
    if cur == 0 then return (0, lo)
  | 1 | 2 => -- axio / quot: name, lvls, arena, typeRoot
    cur := checkNameIdxStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    let (cA, loA) := checkExprMetaArenaStream bytes cur eEnd nameCount lo
    lo := loA
    if cA == 0 then return (0, lo)
    cur := skipTag0Stream bytes cA eEnd
    if cur == 0 then return (0, lo)
  | 3 => -- indc: name, lvls, ctors, all, ctx, arena, typeRoot
    cur := checkNameIdxStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    let (cA, loA) := checkExprMetaArenaStream bytes cur eEnd nameCount lo
    lo := loA
    if cA == 0 then return (0, lo)
    cur := skipTag0Stream bytes cA eEnd
    if cur == 0 then return (0, lo)
  | 4 => -- ctor: name, lvls, induct, arena, typeRoot
    cur := checkNameIdxStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkNameIdxStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    let (cA, loA) := checkExprMetaArenaStream bytes cur eEnd nameCount lo
    lo := loA
    if cA == 0 then return (0, lo)
    cur := skipTag0Stream bytes cA eEnd
    if cur == 0 then return (0, lo)
  | 5 => -- recr: name, lvls, rules, all, ctx, arena, typeRoot, ruleRoots
    cur := checkNameIdxStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    cur := checkIdxVecStream bytes cur eEnd nameCount
    if cur == 0 then return (0, lo)
    let (cA, loA) := checkExprMetaArenaStream bytes cur eEnd nameCount lo
    lo := loA
    if cA == 0 then return (0, lo)
    cur := skipTag0Stream bytes cA eEnd
    if cur == 0 then return (0, lo)
    cur := checkTag0VecStream bytes cur eEnd
    if cur == 0 then return (0, lo)
  | 6 => -- muts: all (Vec IdxVec), auxLayout
    let (nCls64, c1) := readTag0Stream bytes cur eEnd
    if c1 == 0 then return (0, lo)
    let nCls := nCls64.toNat
    if eEnd - c1 < nCls then return (0, lo)
    cur := c1
    for _ in [0:nCls] do
      cur := checkIdxVecStream bytes cur eEnd nameCount
      if cur == 0 then return (0, lo)
    if cur ≥ eEnd then return (0, lo)
    let auxTag := bytes.get! cur
    cur := cur + 1
    if auxTag == 0 then pure ()
    else if auxTag == 1 then
      let (nPerm64, cP) := readTag0Stream bytes cur eEnd
      if cP == 0 then return (0, lo)
      let nPerm := nPerm64.toNat
      if eEnd - cP < nPerm then return (0, lo)
      cur := cP
      for _ in [0:nPerm] do
        cur := skipTag0Stream bytes cur eEnd
        if cur == 0 then return (0, lo)
      cur := checkTag0VecStream bytes cur eEnd
      if cur == 0 then return (0, lo)
      let (nEvap64, cE) := readTag0Stream bytes cur eEnd
      if cE == 0 then return (0, lo)
      let nEvap := nEvap64.toNat
      -- Writer normalizes empty `evaporated` with non-empty `perm` to zeros!
      if nEvap == 0 && nPerm != 0 then return (0, lo)
      if eEnd - cE < nEvap then return (0, lo)
      cur := cE
      for _ in [0:nEvap] do
        if bytes.get! cur > 1 then return (0, lo)
        cur := cur + 1
    else
      return (0, lo)
  | _ => return (0, lo)
  -- Trailing tables: metaSharing, metaRefs, metaUnivs, univPatches
  let (nSharing, cS) := readTag0Stream bytes cur eEnd
  if cS == 0 || nSharing != 0 then return (0, lo)
  let (nRefs, cR) := readTag0Stream bytes cS eEnd
  if cR == 0 || nRefs.toNat > (eEnd - cR) / 64 then return (0, lo)
  cur := cR + nRefs.toNat * 64
  let (nUnivs64, cU) := readTag0Stream bytes cur eEnd
  if cU == 0 then return (0, lo)
  let nUnivs := nUnivs64.toNat
  if eEnd - cU < nUnivs then return (0, lo)
  cur := cU
  for _ in [0:nUnivs] do
    cur := checkUnivStream bytes cur eEnd true 256
    if cur == 0 then return (0, lo)
  let (nPatches64, cP) := readTag0Stream bytes cur eEnd
  if cP == 0 then return (0, lo)
  let nPatches := nPatches64.toNat
  if eEnd - cP < nPatches * 2 then return (0, lo)
  cur := cP
  for _ in [0:nPatches] do
    cur := skipTag0Stream bytes cur eEnd
    if cur == 0 then return (0, lo)
    cur := checkTag0VecStream bytes cur eEnd
    if cur == 0 then return (0, lo)
  return (cur, lo)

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
    let (cur, lo1) := checkConstantMetaStream backing s.metaOff s.eEnd nameCount loBuf
    if cur == 0 || cur ≥ s.eEnd then (false, lo1)
    else
      let origTag := backing.get! cur
      let cur1 := cur + 1
      if origTag == 0 then
        (cur1 == s.eEnd, lo1)
      else if origTag == 1 then
        if s.eEnd - cur1 < 64 then (false, lo1)
        else
          let (cur2, lo2) := checkConstantMetaStream backing (cur1 + 64) s.eEnd nameCount lo1
          (cur2 == s.eEnd, lo2)
      else (false, lo1)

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
  let mut loBuf : Array Nat := Array.emptyWithCapacity 256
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
  let anonAddr := Ix.Name.mkAnon.getHash
  -- Step 1: §4 framing scan + 256-bucket scatter by byte 0 of `addr`.
  let scanRes : Option (Array Address × ByteArray × Array Nat × Array Nat × Array Nat × Array (Array Nat) × Nat) := Id.run do
    let (numNames64, cur0) := readTag0Stream backing s4Start sz
    if cur0 == 0 then return none
    let nNames := numNames64.toNat
    if nNames == 0 then return none
    let mut cur := cur0
    let mut nameRev : Array Address := Array.emptyWithCapacity nNames
    let mut tags : ByteArray := ByteArray.emptyWithCapacity nNames
    let mut parentOffs : Array Nat := Array.emptyWithCapacity nNames
    let mut payOffs : Array Nat := Array.emptyWithCapacity nNames
    let mut payLens : Array Nat := Array.emptyWithCapacity nNames
    let mut buckets : Array (Array Nat) :=
      Array.replicate 256 (Array.emptyWithCapacity (nNames / 256 + 16))
    for i in [0:nNames] do
      if sz - cur < 65 then return none
      let b0 := (backing.get! cur).toNat
      let addr : Address := ⟨backing.extract cur (cur + 64)⟩
      let tag := backing.get! (cur + 64)
      cur := cur + 65
      nameRev := nameRev.push addr
      tags := tags.push tag
      buckets := buckets.modify b0 (·.push i)
      if tag == 0 then
        if i != 0 || addr != anonAddr then return none
        parentOffs := parentOffs.push 0
        payOffs := payOffs.push 0
        payLens := payLens.push 0
      else if tag == 1 || tag == 2 then
        if i == 0 || sz - cur < 64 then return none
        let pOff := cur
        cur := cur + 64
        let (len64, pStart) := readTag0Stream backing cur sz
        if pStart == 0 then return none
        let ln := len64.toNat
        if sz - pStart < ln then return none
        parentOffs := parentOffs.push pOff
        payOffs := payOffs.push pStart
        payLens := payLens.push ln
        cur := pStart + ln
      else
        return none
    return some (nameRev, tags, parentOffs, payOffs, payLens, buckets, cur)
  let some (nameRev0, tags, parentOffs, payOffs, payLens, buckets, s5Start) := scanRes
    | return ← fallback "step1-scan"
  let nNames := nameRev0.size
  let nameRev ← if persistTables && maxTasks > 1 then
      unsafe Runtime.markPersistent nameRev0
    else pure nameRev0
  let tScan ← IO.monoMsNow
  -- Step 2: 256-bucket parallel radix sort + strict distinctness check.
  let sortBucket (bkt : Array Nat) : Option (Array Nat) := Id.run do
    if bkt.size ≤ 1 then return some bkt
    let s := bkt.qsort fun i j => Ixon.addrLt nameRev[i]! nameRev[j]!
    for k in [1:s.size] do
      if nameRev[s[k - 1]!]! == nameRev[s[k]!]! then return none
    return some s
  let sortedBucketsOpt : Option (Array (Array Nat)) := Id.run do
    if maxTasks == 1 || nNames ≤ 512 then
      let mut out : Array (Array Nat) := Array.emptyWithCapacity 256
      for b in [0:256] do
        match sortBucket buckets[b]! with
        | some sb => out := out.push sb
        | none => return none
      return some out
    else
      let nW := Nat.min maxTasks 16
      let step := (256 + nW - 1) / nW
      let tasks := (Array.range nW).map fun w =>
        let bLo := w * step
        let bHi := Nat.min 256 (bLo + step)
        Task.spawn fun _ => Id.run do
          let mut res : Array (Array Nat) := Array.emptyWithCapacity (bHi - bLo)
          for b in [bLo:bHi] do
            match sortBucket buckets[b]! with
            | some sb => res := res.push sb
            | none => return none
          return some res
      let mut out : Array (Array Nat) := Array.emptyWithCapacity 256
      for t in tasks do
        match t.get with
        | some chunk => out := out ++ chunk
        | none => return none
      return some out
  let some sortedBuckets := sortedBucketsOpt | return ← fallback "step2-radix"
  let tRadix ← IO.monoMsNow
  -- Step 3: Parallel parent binary search + zero-alloc scratch-buffer B2M16 hash verification + UTF-8/Nat decode.
  let verifyNameChunk (lo hi : Nat) : Option (Array (Nat × ParsedNameComp)) := Id.run do
    let mut out : Array (Nat × ParsedNameComp) := Array.emptyWithCapacity (hi - lo)
    let mut scratch := mkZeroBytes 256
    for i in [lo:hi] do
      if i == 0 then
        out := out.push (0, .anon)
      else
        let pOff := parentOffs[i]!
        let b0 := (backing.get! pOff).toNat
        let pIdx := findParentIdxInBucket backing pOff nameRev sortedBuckets[b0]!
        if pIdx ≥ i then return none
        let tag := tags.get! i
        let payOff := payOffs[i]!
        let payLen := payLens[i]!
        let totalLen := 65 + payLen
        let mut computedAddr : Address := default
        if totalLen ≤ 256 then
          scratch := scratch.set! 0 tag
          scratch := ByteArray.copySlice backing pOff scratch 1 64 false
          if payLen > 0 then
            scratch := ByteArray.copySlice backing payOff scratch 65 payLen false
          if hle : 0 + totalLen ≤ scratch.size then
            computedAddr := Ix.Address.B2M16Fast.b2m16SliceFast scratch 0 totalLen hle
          else
            return none
        else
          let mut hbuf := ByteArray.emptyWithCapacity totalLen
          hbuf := hbuf.push tag
          hbuf := ByteArray.copySlice backing pOff hbuf 1 64 false
          if payLen > 0 then
            hbuf := ByteArray.copySlice backing payOff hbuf 65 payLen false
          computedAddr := Address.b2m16 hbuf
        if computedAddr != nameRev[i]! then return none
        if tag == 1 then
          let sBytes := backing.extract payOff (payOff + payLen)
          match String.fromUTF8? sBytes with
          | some s => out := out.push (pIdx, .str s)
          | none => return none
        else
          -- Canonical `Nat.toBytesLE`: `0` is encoded as `#[0]` (1 byte), and any `payLen > 1`
          -- must end with a non-zero MSB.
          if payLen == 0 || (payLen > 1 && backing.get! (payOff + payLen - 1) == 0) then return none
          let n := if payLen == 1 then (backing.get! payOff).toNat
                   else Nat.fromBytesLE (backing.extract payOff (payOff + payLen)).data
          out := out.push (pIdx, .num n)
    return some out
  let compChunksOpt : Option (Array (Array (Nat × ParsedNameComp))) := Id.run do
    if maxTasks == 1 || nNames ≤ 512 then
      match verifyNameChunk 0 nNames with
      | some c => return some #[c]
      | none => return none
    else
      let cs := Nat.max 512 ((nNames + maxTasks - 1) / maxTasks)
      let nc := (nNames + cs - 1) / cs
      let tasks := (Array.range nc).map fun c =>
        let lo := c * cs
        let hi := Nat.min nNames (lo + cs)
        Task.spawn fun _ => verifyNameChunk lo hi
      let mut all : Array (Array (Nat × ParsedNameComp)) := Array.emptyWithCapacity nc
      for t in tasks do
        match t.get with
        | some ch => all := all.push ch
        | none => return none
      return some all
  let some compChunks := compChunksOpt | return ← fallback "step3-hash"
  let tHash ← IO.monoMsNow
  -- Step 4: Linear `nameArr` assembly + dense `visited` DFS verification of `topologicalSortNames`.
  let mut nameArr : Array Ix.Name := Array.emptyWithCapacity nNames
  let mut parentIdxs : Array Nat := Array.emptyWithCapacity nNames
  for ch in compChunks do
    for (pIdx, comp) in ch do
      let i := nameArr.size
      parentIdxs := parentIdxs.push pIdx
      match comp with
      | .anon => nameArr := nameArr.push Ix.Name.mkAnon
      | .str s => nameArr := nameArr.push (.str nameArr[pIdx]! s nameRev[i]!)
      | .num n => nameArr := nameArr.push (.num nameArr[pIdx]! n nameRev[i]!)
  let topoOk : Bool := Id.run do
    let mut visited := mkZeroBytes nNames
    visited := visited.set! 0 1
    let mut emitCursor : Nat := 1
    let mut chain : Array Nat := Array.emptyWithCapacity 32
    for b in [0:256] do
      for startIdx in sortedBuckets[b]! do
        if visited.get! startIdx == 0 then
          chain := chain.shrink 0
          let mut u := startIdx
          while visited.get! u == 0 do
            chain := chain.push u
            let p := parentIdxs[u]!
            if p ≥ u then return false
            u := p
          while !chain.isEmpty do
            let v := chain.back!
            chain := chain.pop
            if v != emitCursor then return false
            visited := visited.set! v 1
            emitCursor := emitCursor + 1
    return emitCursor == nNames
  if !topoOk then return ← fallback "step4-topo"
  let tTopo ← IO.monoMsNow
  -- Step 5: Direct §5 framing scan indexing `nameArr[nameIdx]` directly (zero HashMap lookups!).
  let s5Res : Option (Array NamedRow × Array NamedEntrySpan × Nat) := Id.run do
    let (numNamed64, cur0) := readTag0Stream backing s5Start sz
    if cur0 == 0 then return none
    let nNamed := numNamed64.toNat
    let mut cur := cur0
    let mut namedRows : Array NamedRow := Array.emptyWithCapacity nNamed
    let mut namedSpans : Array NamedEntrySpan := Array.emptyWithCapacity nNamed
    let mut prevHash : Option Address := none
    for _ in [0:nNamed] do
      let eStart := cur
      let (nameIdx, c1) := readTag0Stream backing cur sz
      if c1 == 0 || nameIdx.toNat ≥ nNames then return none
      let (constRank, c2) := readTag0Stream backing c1 sz
      if c2 == 0 || constRank.toNat ≥ constOrder.size then return none
      let (hintVal, c3) := readTag0Stream backing c2 sz
      if c3 == 0 then return none
      let hints : Option Lean.ReducibilityHints ←
        if hintVal == 0 then pure none
        else if hintVal == 1 then pure (some .opaque)
        else if hintVal == 2 then pure (some .abbrev)
        else if hintVal - 3 ≤ (0xFFFFFFFF : UInt64) then pure (some (.regular (hintVal - 3).toUInt32))
        else return none
      let (metaLen64, metaOff) := readTag0Stream backing c3 sz
      if metaOff == 0 then return none
      let metaLen := metaLen64.toNat
      if sz - metaOff < metaLen then return none
      let eEnd := metaOff + metaLen
      cur := eEnd
      let name := nameArr[nameIdx.toNat]!
      let nameHash := nameRev[nameIdx.toNat]!
      if let some prev := prevHash then
        if !Ixon.addrLt prev nameHash then return none
      prevHash := some nameHash
      namedSpans := namedSpans.push { eStart, nameIdx, constRank, hints, metaOff, metaLen, eEnd }
      namedRows := namedRows.push
        { name, nameIdx, constRank, addr := constOrder[constRank.toNat]!, hints, metaOff, metaLen }
    return some (namedRows, namedSpans, cur)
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

/-- Parse and verify §4 + §5 starting from `s4Start`, returning `(meta, s6Start)`. -/
def parseAndVerifyNamesIO (backing : ByteArray) (constOrder : Array Address)
    (s4Start : Nat) (workers : Nat) (persistTables : Bool) (phaseLog : Bool := false) :
    IO (Except String (FastMeta × Nat)) :=
  parseAndVerifyNamesCore backing constOrder s4Start workers persistTables (buildMaps := true) phaseLog

/-- Direct zero-allocation §4+§5 framer matching `skipNamesAndNamedGetM` exactly. -/
private def skipNamesAndNamedFast (bytes : ByteArray) (startIdx : Nat) (constCount : Nat) :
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

def loadVerifiedSplit (bytes : ByteArray) (limits : Limits)
    (workers : Nat) (persistTables : Bool) (phaseLog : Bool := false) :
    IO (Except String (FastLoadedSplit limits)) := do
  let t0 ← IO.monoMsNow
  match ← parseHeaderAndPrefixIO bytes limits workers persistTables phaseLog (buildStore := false) with
  | .error e => return .error e
  | .ok pre =>
    let t1 ← IO.monoMsNow
    -- `pre.env.consts` and `pre.env.blobs` are already persistent and unmodified
    -- by §6/§7 tail verification, so spawn `rawRecords`/`blobs` sorting right now
    -- to overlap with §4/§5 skip + §6/§7 tail + prefixCheck (~60ms saved!).
    let preSorted0 := spawnPreSortedEnv pre.env workers
    -- Fast-skip §4/§5 and verify §6/§7/Merkle/EOF right now so any structural
    -- tail error surfaces immediately, while full §4/§5 verification runs in
    -- parallel in `metaTask`.
    match skipNamesAndNamedFast pre.backing pre.s4Start pre.constOrder.size with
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
        let env' : Ixon.Env := { pre.env with comms }
        let tP0 ← IO.monoMsNow
        let bytes ← if persistTables && workers > 1 then do
            let b ← unsafe Runtime.markPersistent pre.backing
            let _ ← unsafe Runtime.markPersistent env'
            pure b
          else pure pre.backing
        let tP1 ← IO.monoMsNow
        -- `env' = { pre.env with comms }`, so `env'.consts = pre.env.consts` and
        -- `env'.blobs = pre.env.blobs` definitionally!
        let preSorted : PreSortedEnv env' :=
          { rawTask := preSorted0.rawTask
            hRaw := preSorted0.hRaw
            blobsTask := preSorted0.blobsTask
            hBlobs := preSorted0.hBlobs }
        let metaWorkers := Nat.min workers (Nat.min 12 (Nat.max 4 (workers / 2)))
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
        }

end Ix.KernelCheck.FastLoad
