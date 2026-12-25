module

public import Ix.Ixon
public import Ix.KernelCheck.WholeFast
public import Ix.RoleBinding.Compile
public import Ix.Cli.CheckLeanTargets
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
      if !(compare prev e.addr).isLT then
        throw "Env.get: §1 blobs not in strictly ascending address order"
    let hdrFrag := runPut do
      Serialize.put e.addr
      putTagN 0 0 bytes.size.toUInt64
    checkSpan "§1 blob" backing e.eStart e.bodyStart hdrFrag
    if e.bodyStart + bytes.size != e.eEnd then
      throw s!"serde gate (§1 blob): writer produced {hdrFrag.size + bytes.size} bytes for \
the {e.eEnd - e.eStart}-byte span at offset {e.eStart}"
    out := out.push (e.addr, bytes, vb?)
  return out

private def verifyConstRange (backing : ByteArray) (constEntries : Array ConstEntrySpan)
    (limits : Limits) (bound : Bool) (lo hi : Nat) :
    Except String (ConstChunkOut limits) := do
  let n := hi - lo
  let mut consts : Array (Address × LazyConstant) := Array.emptyWithCapacity n
  let mut skels : Array (Address × Ixon.Constant × (Bool × Bool) × Bool) := Array.emptyWithCapacity n
  let mut vcs : Array (VerifiedConst limits) := if bound then Array.emptyWithCapacity n else #[]
  let mut issue : Option ConstIssue := none
  for i in [lo:hi] do
    let e := constEntries[i]!
    let body := backing.extract e.bodyStart e.eEnd
    if i > 0 then
      let prev := constEntries[i - 1]!.addr
      if !(compare prev e.addr).isLT then
        throw "Env.get: §2 constants not in strictly ascending address order"
    if bound then
      -- Single pure-Lean B2M16 hash check (reused by certified WholeFast!).
      if ha : Address.admissionHash body == e.addr then
        let hAuth : e.addr = Address.admissionHash body := (eq_of_beq ha).symm
        if hsf : scanFails limits body == false then
          let hScan : scanFails limits body = false := eq_of_beq hsf
          if body.size ≤ limits.maxRecordBytes then
            match hd : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes body with
            | .ok constant =>
              let hdrFrag := runPut do
                Serialize.put e.addr
                putTagN 0 0 e.len
              checkSpan "§2 const" backing e.eStart e.bodyStart hdrFrag
              -- `Canonical.deConstant` already verified `Bounded.deConstant`,
              -- `WireCheck.validConstant`, `serConstant constant = body`,
              -- `bindersCanonical`, and `modesCanonical` in one shot!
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
                let lits := literalKinds constant
                let isTier := isTierInfo constant.info
                skels := skels.push (e.addr, Benchmarks.Kernel.CheckIxeStream.skeleton constant, lits, isTier)
              else
                if issue.isNone then issue := some (.declined .depth)
                consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
                let lits := literalKinds constant
                let isTier := isTierInfo constant.info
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
                let lits := literalKinds constant
                let isTier := isTierInfo constant.info
                skels := skels.push (e.addr, Benchmarks.Kernel.CheckIxeStream.skeleton constant, lits, isTier)
          else
            -- `body.size > limits.maxRecordBytes`: still run raw `.ixe` wire check first.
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
              if issue.isNone then issue := some (.declined .recordBytes)
              consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
              let lits := literalKinds constant
              let isTier := isTierInfo constant.info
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
        if issue.isNone && !levelsWithin (e.addr, constant) then
          issue := some (.artifact s!"artifact: limit: the record ({e.addr}) has a member with \
{levelCount constant.info} universe parameters; the strict admission reads at most \
{maxRecordLevelParams}")
        consts := consts.push (e.addr, LazyConstant.ofSlice body 0 body.size)
        let lits := literalKinds constant
        let isTier := isTierInfo constant.info
        skels := skels.push (e.addr, Benchmarks.Kernel.CheckIxeStream.skeleton constant, lits, isTier)
  return { consts, skels, vcs, issue }

private def parseHeaderAndPrefix (limits : Limits) (workers : Nat) :
    GetM (FastPrefix limits) := do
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
      if !(compare prev addr).isLT then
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
  let mut env : Ixon.Env := {
    main
    roleBinding
    assumptions := assumptionArr.foldl (·.insert ·) {}
  }
  let backing := (← get).bytes
  let maxTasks := Nat.max 1 workers

  -- Section 1: Blobs
  let s1Start := (← get).idx
  let numBlobs := (← getTagN 0).value
  reserCheck "§1 count" s1Start <| runPut (putTagN 0 0 numBlobs)
  let mut blobEntries : Array BlobEntrySpan := Array.emptyWithCapacity numBlobs.toNat
  for _ in [:numBlobs.toNat] do
    let eStart := (← get).idx
    let addr ← Serialize.get
    let len := (← getTagN 0).value
    let bodyStart ← skipBytes len.toNat
    let eEnd := bodyStart + len.toNat
    blobEntries := blobEntries.push { eStart, addr, len, bodyStart, eEnd }

  -- Section 2: Consts framing scan (done before spawning so §1 and §2 can overlap!)
  let s2Start := (← get).idx
  let numConsts := (← getTagN 0).value
  reserCheck "§2 count" s2Start <| runPut (putTagN 0 0 numConsts)
  let mut constEntries : Array ConstEntrySpan := Array.emptyWithCapacity numConsts.toNat
  let mut constOrder : Array Address := Array.emptyWithCapacity numConsts.toNat
  for _ in [:numConsts.toNat] do
    let eStart := (← get).idx
    let addr ← Serialize.get
    let len := (← getTagN 0).value
    let bodyStart ← skipBytes len.toNat
    let eEnd := bodyStart + len.toNat
    constEntries := constEntries.push { eStart, addr, len, bodyStart, eEnd }
    constOrder := constOrder.push addr

  -- Start Merkle root task immediately while §1 and §2 workers run!
  let merkleTask := Task.spawn fun _ =>
    (Ix.Merkle.merkleRootCanonical constOrder).getD Ix.Merkle.zeroAddress

  -- Spawn §1 + §2 verification tasks TOGETHER with 4× finer load-balanced chunks,
  -- and parse §3 (anon_hints) concurrently on this thread while §1/§2 workers run!
  let blobTasks : Option (Array (Task (Except String (Array (Address × ByteArray × Option VerifiedBlob))))) :=
    if maxTasks == 1 || blobEntries.size ≤ 256 then none
    else
      let target := maxTasks * 2
      let cs := Nat.max 256 ((blobEntries.size + target - 1) / target)
      let nc := (blobEntries.size + cs - 1) / cs
      some <| (Array.range nc).map fun c =>
        let lo := c * cs
        let hi := Nat.min ((c + 1) * cs) blobEntries.size
        Task.spawn fun _ => verifyBlobRange backing blobEntries bound lo hi

  let constTasks : Option (Array (Task (Except String (ConstChunkOut limits)))) :=
    if maxTasks == 1 || constEntries.size ≤ 256 then none
    else
      let target := maxTasks * 4
      let cs := Nat.max 256 ((constEntries.size + target - 1) / target)
      let nc := (constEntries.size + cs - 1) / cs
      some <| (Array.range nc).map fun c =>
        let lo := c * cs
        let hi := Nat.min ((c + 1) * cs) constEntries.size
        Task.spawn fun _ => verifyConstRange backing constEntries limits bound lo hi

  -- Section 3: anon_hints (parsed right here while §1/§2 worker tasks execute!)
  let s3Start := (← get).idx
  let numHints := (← getTagN 0).value
  let s3Res : Except String (Std.HashMap Address Lean.ReducibilityHints × Nat) :=
    let stNow := (← get)
    let checkRes : GetM (Std.HashMap Address Lean.ReducibilityHints) := do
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
        reserCheck "§3 hint" eStart <| runPut do
          putTagN 0 0 delta
          putFusedHint hints
      pure anonHints
    match checkRes.run stNow with
    | .ok ah stAfter => .ok (ah, stAfter.idx)
    | .error e _ => .error e

  -- Join §1 and §2 BEFORE surfacing any §3 error to preserve exact error precedence!
  let blobChunks ← match blobTasks with
    | none => pure #[← liftExcept (verifyBlobRange backing blobEntries bound 0 blobEntries.size)]
    | some tasks => do
      let mut out := Array.emptyWithCapacity tasks.size
      for t in tasks do out := out.push (← liftExcept t.get)
      pure out

  let constChunks ← match constTasks with
    | none => pure #[← liftExcept (verifyConstRange backing constEntries limits bound 0 constEntries.size)]
    | some tasks => do
      let mut out := Array.emptyWithCapacity tasks.size
      for t in tasks do out := out.push (← liftExcept t.get)
      pure out

  -- Build the 5 HashMaps concurrently across worker tasks when parallel!
  -- When `persistTables && maxTasks > 1`, mark `blobs`, `consts`, `store` persistent
  -- inside their own worker tasks so they are thread-safe (zero MT-RC contention) and
  -- skip single-threaded teardown walking on exit.
  let (blobs, vbMap, consts, store, litFlags, hasTier, vcMap, constIssue) :=
    if maxTasks == 1 then
      Id.run do
        let mut blobs : Std.HashMap Address ByteArray := Std.HashMap.emptyWithCapacity blobEntries.size
        let mut vbMap : Std.HashMap Address VerifiedBlob :=
          if bound then Std.HashMap.emptyWithCapacity blobEntries.size else {}
        for chunk in blobChunks do
          for (addr, bytes, vb?) in chunk do
            blobs := blobs.insert addr bytes
            if let some vb := vb? then vbMap := vbMap.insert addr vb
        let mut consts : Std.HashMap Address LazyConstant := Std.HashMap.emptyWithCapacity constEntries.size
        let mut store : RecordStore := Std.HashMap.emptyWithCapacity constEntries.size
        let mut vcMap : Std.HashMap Address (VerifiedConst limits) :=
          if bound then Std.HashMap.emptyWithCapacity constEntries.size else {}
        let mut litFlags : Array (Address × Bool × Bool) := #[]
        let mut hasTier := false
        let mut constIssue : Option ConstIssue := none
        for chunk in constChunks do
          if constIssue.isNone then constIssue := chunk.issue
          for (addr, lc) in chunk.consts do consts := consts.insert addr lc
          for (addr, skel, (nat, str), isTier) in chunk.skels do
            if nat || str then litFlags := litFlags.push (addr, nat, str)
            if isTier then hasTier := true
            store := store.insert addr skel
          for vc in chunk.vcs do vcMap := vcMap.insert vc.addr vc
        return (blobs, vbMap, consts, store, litFlags, hasTier, vcMap, constIssue)
    else
      let tBlobs := Task.spawn fun _ => Id.run do
        let mut blobs : Std.HashMap Address ByteArray := Std.HashMap.emptyWithCapacity blobEntries.size
        for chunk in blobChunks do
          for (addr, bytes, _) in chunk do blobs := blobs.insert addr bytes
        return blobs
      let tVb := Task.spawn fun _ => Id.run do
        let mut vbMap : Std.HashMap Address VerifiedBlob :=
          if bound then Std.HashMap.emptyWithCapacity blobEntries.size else {}
        if bound then
          for chunk in blobChunks do
            for (_, _, vb?) in chunk do
              if let some vb := vb? then vbMap := vbMap.insert vb.addr vb
        return vbMap
      let tConsts := Task.spawn fun _ => Id.run do
        let mut consts : Std.HashMap Address LazyConstant := Std.HashMap.emptyWithCapacity constEntries.size
        for chunk in constChunks do
          for (addr, lc) in chunk.consts do consts := consts.insert addr lc
        return consts
      let tVc := Task.spawn fun _ => Id.run do
        let mut vcMap : Std.HashMap Address (VerifiedConst limits) :=
          if bound then Std.HashMap.emptyWithCapacity constEntries.size else {}
        if bound then
          for chunk in constChunks do
            for vc in chunk.vcs do vcMap := vcMap.insert vc.addr vc
        return vcMap
      let (store, litFlags, hasTier, constIssue) := Id.run do
        let mut store : RecordStore := Std.HashMap.emptyWithCapacity constEntries.size
        let mut litFlags : Array (Address × Bool × Bool) := #[]
        let mut hasTier := false
        let mut constIssue : Option ConstIssue := none
        for chunk in constChunks do
          if constIssue.isNone then constIssue := chunk.issue
          for (addr, skel, (nat, str), isTier) in chunk.skels do
            if nat || str then litFlags := litFlags.push (addr, nat, str)
            if isTier then hasTier := true
            store := store.insert addr skel
        return (store, litFlags, hasTier, constIssue)
      (tBlobs.get, tVb.get, tConsts.get, store, litFlags, hasTier, tVc.get, constIssue)

  env := { env with blobs, consts }

  if let some m := main then
    if !env.consts.contains m then
      throw s!"Env.get: main {reprStr (toString m)} not present in consts"

  let (anonHints, s4Start) ← liftExcept s3Res
  let stEnd ← get
  set { stEnd with idx := s4Start }
  env := { env with anonHints }
  pure { env, constOrder, store, litFlags, hasTier, vcMap, vbMap, constIssue,
         storedRoot, merkleTask, backing, s4Start }

private def verifyNamedRangeWith (backing : ByteArray) (namedSpans : Array NamedEntrySpan)
    (nameRev : NameReverseIndex) (fileNameIdx : NameIndex) (lo hi : Nat) :
    Except String Unit := do
  for i in [lo:hi] do
    let s := namedSpans[i]!
    let metaSlice := backing.extract s.metaOff s.eEnd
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
    let (constMeta, original) ← match parseOne.run { idx := 0, bytes := metaSlice } with
      | .ok pair stAfter =>
        if stAfter.idx != s.metaLen then
          throw s!"Env.get: §5 metadata blob length mismatch (header says \
                   {s.metaLen}, parsed {stAfter.idx}) — possibly a \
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
    let hdrFrag := runPut do
      putTagN 0 0 s.nameIdx
      putTagN 0 0 s.constRank
      putFusedOptHint s.hints
      putTagN 0 0 blob.size.toUInt64
    checkSpan "§5 named" backing s.eStart s.metaOff hdrFrag
    if blob.size != metaSlice.size then
      throw s!"serde gate (§5 named): writer produced {hdrFrag.size + blob.size} bytes for \
the {s.eEnd - s.eStart}-byte span at offset {s.eStart}"
    if !ByteArray.beq blob metaSlice then
      throw s!"serde gate (§5 named): writer bytes differ from input in span \
{s.eStart}..{s.eEnd}"

private def verifyAllNamedSpans (backing : ByteArray) (namedSpans : Array NamedEntrySpan)
    (nameRev : NameReverseIndex) (fileNameIdx : NameIndex) (workers : Nat) :
    Except String Unit := do
  let maxTasks := Nat.max 1 workers
  if maxTasks == 1 || namedSpans.size ≤ 256 then
    verifyNamedRangeWith backing namedSpans nameRev fileNameIdx 0 namedSpans.size
  else
    let namedChunkSize := Nat.max 256 ((namedSpans.size + maxTasks - 1) / maxTasks)
    let numNamedChunks := (namedSpans.size + namedChunkSize - 1) / namedChunkSize
    let namedTasks := (Array.range numNamedChunks).map fun c =>
      let lo := c * namedChunkSize
      let hi := Nat.min ((c + 1) * namedChunkSize) namedSpans.size
      Task.spawn fun _ => verifyNamedRangeWith backing namedSpans nameRev fileNameIdx lo hi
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
  let mut namesLookup : Std.HashMap Address Ix.Name :=
    Std.HashMap.emptyWithCapacity (numNames.toNat + 1)
  let mut names : Std.HashMap Address Ix.Name :=
    Std.HashMap.emptyWithCapacity numNames.toNat
  let mut nameRev : NameReverseIndex := Array.emptyWithCapacity numNames.toNat
  namesLookup := namesLookup.insert Ix.Name.mkAnon.getHash Ix.Name.mkAnon
  for _ in [:numNames.toNat] do
    let eStart := (← get).idx
    let addr ← Serialize.get
    let name ← Env.getNameComponent namesLookup
    nameRev := nameRev.push addr
    namesLookup := namesLookup.insert addr name
    names := names.insert addr name
    reserCheck "§4 name" eStart <| runPut do
      Serialize.put addr
      Env.putNameComponent name
  let (sortedNames, _) := Env.topologicalSortNames names
  if sortedNames.map (·.1) != nameRev then
    throw "serde gate (§4): name order differs from the writer's \
           topological sort of the same name set"

  let fileNameIdx : NameIndex := nameRev.zipIdx.foldl
    (fun acc (addr, i) => acc.insert addr i.toUInt64)
    (Std.HashMap.emptyWithCapacity nameRev.size)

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
    let name ← match namesLookup.get? nameAddr with
      | some name => pure name
      | none =>
        throw s!"getEnv: named entry references unknown name address {reprStr (toString nameAddr)}"
    if let some prev := prevName then
      if !(compare prev name).isLT then
        throw "serde gate (§5): named entries not in ascending name order"
    prevName := some name
    namedSpans := namedSpans.push { eStart, nameIdx, constRank, hints, metaOff, metaLen, eEnd }
    rowIdx := rowIdx.insert name namedRows.size
    namedRows := namedRows.push
      { name, nameIdx, constRank, addr := constAddr, hints, metaOff, metaLen }
    addrToName := addrToName.insert constAddr name
  pure ({ names, addrToName, namedRows, rowIdx, nameRev }, namedSpans, fileNameIdx)

/-- Parse and verify §4 + §5 starting from `s4Start`, returning `(meta, s6Start)`. -/
def parseAndVerifyNamesIO (backing : ByteArray) (constOrder : Array Address)
    (s4Start : Nat) (workers : Nat) (persistTables : Bool) :
    IO (Except String (FastMeta × Nat)) := do
  match (parseNamesAndNamedPre constOrder).run { idx := s4Start, bytes := backing } with
  | .error e _ => return .error e
  | .ok (fm, namedSpans, fileNameIdx) st =>
    let maxTasks := Nat.max 1 workers
    let (nameRev, fileNameIdx) ←
      if persistTables && maxTasks > 1 && namedSpans.size > 256 then do
        let nr ← unsafe Runtime.markPersistent fm.nameRev
        let fni ← unsafe Runtime.markPersistent fileNameIdx
        pure (nr, fni)
      else pure (fm.nameRev, fileNameIdx)
    match verifyAllNamedSpans backing namedSpans nameRev fileNameIdx maxTasks with
    | .error e => return .error e
    | .ok () => return .ok ({ fm with nameRev }, st.idx)

private def skipNamesAndNamedGetM (constCount : Nat) : GetM Unit := do
  -- Skip Section 4 (Names)
  let numNames := (← getTagN 0).value
  for _ in [:numNames.toNat] do
    let _ ← skipBytes 64
    let tag ← getU8
    match tag with
    | 0 => pure ()
    | 1 | 2 =>
      let _ ← skipBytes 64
      let len := (← getTagN 0).value
      let _ ← skipBytes len.toNat
    | t => throw s!"getNameComponent: invalid tag {t}"
  -- Skip Section 5 (Named)
  let numNamed := (← getTagN 0).value
  for _ in [:numNamed.toNat] do
    let nameIdx := (← getTagN 0).value
    if nameIdx.toNat ≥ numNames.toNat then
      throw s!"Env.get: §5 name index {nameIdx} out of range \
               ({numNames} names) — possibly a pre-compact-keys .ixe; \
               recompile it"
    let constRank := (← getTagN 0).value
    if constRank.toNat ≥ constCount then
      throw s!"Env.get: §5 constant index {constRank} out of range \
               ({constCount} consts) — possibly a pre-compact-keys \
               .ixe; recompile it"
    let _ ← getFusedOptHint
    let metaLen := (← getTagN 0).value
    let _ ← skipBytes metaLen.toNat

private def verifyTailGetM (env : Ixon.Env) (storedRoot : Address)
    (merkleTask : Task Address) : GetM (Ixon.Env × Option CircuitMeta) := do
  let mut env := env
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
      if !(compare prev addr).isLT then
        throw "Env.get: §6 comms not in strictly ascending address order"
    prevCommAddr := some addr
    env := { env with comms := env.comms.insert addr comm }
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

  pure (env, circuitMeta)

/-- Load and verify an `.ixe` in a single fused pass (synchronous). -/
def loadVerifiedSync (bytes : ByteArray) (limits : Limits)
    (needNames : Bool) (workers : Nat) (persistTables : Bool)
    (phaseLog : Bool := false) : IO (Except String (FastLoaded limits)) := do
  let t0 ← IO.monoMsNow
  match (parseHeaderAndPrefix limits workers).run { idx := 0, bytes } with
  | .error e _ => return .error e
  | .ok pre _ =>
    let t1 ← IO.monoMsNow
    if !needNames then
      match (skipNamesAndNamedGetM pre.constOrder.size).run { idx := pre.s4Start, bytes } with
      | .error e _ => return .error e
      | .ok () st6 =>
        match (verifyTailGetM pre.env pre.storedRoot pre.merkleTask).run st6 with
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
      match ← parseAndVerifyNamesIO bytes pre.constOrder pre.s4Start workers persistTables with
      | .error e => return .error e
      | .ok (fm, s6Start) =>
        let t2 ← IO.monoMsNow
        let envWithNames := { pre.env with names := fm.names, addrToName := fm.addrToName }
        match (verifyTailGetM envWithNames pre.storedRoot pre.merkleTask).run
            { idx := s6Start, bytes } with
        | .error e _ => return .error e
        | .ok (env', circuitMeta) _ =>
          if phaseLog then
            IO.eprintln s!"[fast-load] prefix={t1 - t0}ms names+named={t2 - t1}ms tail={(← IO.monoMsNow) - t2}ms"
          return .ok {
            parts := { env := env', namedRows := fm.namedRows, rowIdx := fm.rowIdx,
                       nameRev := fm.nameRev, backing := bytes, circuitMeta }
            store := pre.store, litFlags := pre.litFlags, hasTier := pre.hasTier
            vcMap := pre.vcMap, vbMap := pre.vbMap, constIssue := pre.constIssue
          }

/-- Split-mode load: verifies Header + §1 + §2 + §3 + §4/§5 framing + §6 + §7 +
Merkle + EOF immediately (~400ms @ 32T), while running full §4/§5 parsing &
serde verification (`parseAndVerifyNamesIO`) concurrently in `metaTask` so
whole-artifact checking overlaps with §4/§5 verification! -/
structure FastLoadedSplit (limits : Limits) where
  env : Ixon.Env
  circuitMeta : Option CircuitMeta
  store : RecordStore
  litFlags : Array (Address × Bool × Bool)
  hasTier : Bool
  vcMap : Std.HashMap Address (VerifiedConst limits)
  vbMap : Std.HashMap Address VerifiedBlob
  constIssue : Option ConstIssue
  backing : ByteArray
  metaTask : Task (Except IO.Error (Except String (FastMeta × Nat)))

def loadVerifiedSplit (bytes : ByteArray) (limits : Limits)
    (workers : Nat) (persistTables : Bool) (phaseLog : Bool := false) :
    IO (Except String (FastLoadedSplit limits)) := do
  let t0 ← IO.monoMsNow
  match (parseHeaderAndPrefix limits workers).run { idx := 0, bytes } with
  | .error e _ => return .error e
  | .ok pre _ =>
    let t1 ← IO.monoMsNow
    -- Fast-skip §4/§5 (~10ms) and verify §6/§7/Merkle/EOF right now so any
    -- structural tail error surfaces immediately, while full §4/§5 verification
    -- runs in parallel on the remaining cores!
    match (skipNamesAndNamedGetM pre.constOrder.size).run { idx := pre.s4Start, bytes } with
    | .error e _ => return .error e
    | .ok () st6 =>
      match (verifyTailGetM pre.env pre.storedRoot pre.merkleTask).run st6 with
      | .error e _ => return .error e
      | .ok (env', circuitMeta) _ =>
        -- Mark the read-only prefix tables (`bytes`, `env'`) persistent BEFORE
        -- spawning `metaTask`/`certifyFastIO` (100% single-threaded here -> zero
        -- data race!). `pre.store` is only used by `prepTask` and is marked there.
        let tP0 ← IO.monoMsNow
        let (bytes, env') ← if persistTables && workers > 1 then do
            let b ← unsafe Runtime.markPersistent bytes
            let e ← unsafe Runtime.markPersistent env'
            pure (b, e)
          else pure (bytes, env')
        let tP1 ← IO.monoMsNow
        let metaWorkers := Nat.max 1 (workers / 2)
        let metaTask ← IO.asTask (prio := .dedicated)
          (parseAndVerifyNamesIO bytes pre.constOrder pre.s4Start metaWorkers persistTables)
        if phaseLog then
          IO.eprintln s!"[fast-load-split] prefix={t1 - t0}ms skip+tail={tP0 - t1}ms markP={tP1 - tP0}ms (metaTask spawned w={metaWorkers})"
        return .ok {
          env := env', circuitMeta, store := pre.store, litFlags := pre.litFlags
          hasTier := pre.hasTier, vcMap := pre.vcMap, vbMap := pre.vbMap
          constIssue := pre.constIssue, backing := bytes, metaTask
        }

end Ix.KernelCheck.FastLoad
