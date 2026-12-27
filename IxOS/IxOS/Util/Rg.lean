import IxOS.Util.Common

/-!
# `IxOS.Util.Rg` — Pure-Ix Capability-Scoped Recursive Multi-File Grep (`ix-rg`)

Capability-scoped, read-only recursive multi-file line-numbered pattern search utility
(`capFsActorDyn`, `ConsoleFsStep` / `ConsoleFsEvent`, `ch0 = DirCap.reqChan` (`FsReq`),
`ch1 = DirCap.respChan` (`FsResp`)) that traverses an attenuated `DirCap` (host `--ro`/`--rw`
mount or in-memory `--mock` MockFS) via deterministic DFS, streams every file chunk-by-chunk
in `maxChunkBytes` (`4,093`B) `PF_R` slabs, and emits matching lines formatted as
`"<relPath>:<lineNo>:<line>\n"` to stdout via `ConsoleFsStep.consoleWrite` (`tag 11`).

## Design & Machine-Checked Guarantees
- **Zero ambient authority & O(1) `PF_R` arenas:** Startup copies `needle` into owned
  `List UInt8` cells, `readdir` parses `FsResp.okBytes` immediately into owned `RgEntry` /
  `List UInt8` values, and file `read` steps `rgStepChunk` immediately over `data.data.toList`
  so zero `PF_R` `ByteArray` or `String` references ever cross a `recv 1` boundary.
- **Fail-closed startup (`runFsRgDyn_rejects_bad_cfg`):** Expects
  `ConsoleFsEvent.okCfg (StreamConfig.pattern needle) _` with non-empty `needle`; any other
  event, non-`.pattern` config, or empty needle fails closed immediately with
  `ConsoleFsStep.exit errInval` (`22`) and zero FS RPCs.
- **Bounded deterministic DFS, no-aliasing ASCII path safety & slab safety:**
  - `maxRgDepth = 16`, `maxRgDirs = 128`, `maxRgFiles = 256`, `maxRgPathBytes = 249`,
    `maxRgLineBytes = 65536`.
  - Parses `\n`-delimited `"<F|D> <size> <name>"` without stripping trailing `\r` (`13`),
    skipping blank, malformed, `"."`, `".."`, and any entry name containing control bytes
    `< 32` (including `\r` `13`, `\n` `10`, NUL `0`), `≥ 127` (including non-ASCII `≥ 128`),
    `'\\'`, or `'/'`, and sorts deterministically with files first then directories, ascending
    `bytesLexLt` on `name`.
  - Enforces non-wrapping `pathBytesExceed maxRgPathBytes` AND `pathHasUnsafeByte` before
    every `FsReq.readdir` and `FsReq.read` (`runFsRgDyn_path_bounded`, `runFsRgDyn_path_safe`),
    guaranteeing lossless `strOfBytes` ASCII roundtrip (zero path aliasing, zero NUL truncation)
    even on arbitrary states, while skipping entries exceeding any cap cleanly.
  - Guards `< 2^63` via pre-addition `u64AddChecked63 f.off got` and `u64Fits63 totalSize`,
    failing closed with `log 709 errInval 0` -> `exit 22` (`runFsRgDyn_u63_overflow_fails_closed`)
    instead of silently treating overflow as EOF; terminates file reads cleanly when `got = 0`.
  - Caps single-line `carry` at `maxRgLineBytes = 65536` (`64 KiB`), failing closed cleanly
    with `log 709 errNoMem 0` -> `exit 12` (`runFsRgDyn_carry_cap_fails_closed`) on runaway
    newline-free files instead of OOMing.
  - Lazily slices all stdout output through `IxOS.Util.splitBytesSlice maxChunkBytes` +
    `strOfBytes`, proving `text.toByteArray.size ≤ maxChunkBytes.toNat` (`4,093`B)
    unconditionally across all states and events (`runFsRgDyn_consoleWrite_bounded`).
- **Chunk-boundary invariant streaming grep (`rgStepChunk_append`, `rgAll_chunk_invariant`):**
  Matches lines with `IxOS.Stream.listContains needle line`, tracks 1-indexed `lineNo`
  starting at `1` per file, appends `\n` when flushing a matching trailing partial line
  lacking `\n`, and produces identical `(outBytes, totalMatches)` across any chunk split
  `c1 ++ c2`.
- **Fail-closed error handling (`runFsRgDyn_root_err_fails_closed`):**
  - Root `"."` `FsResp.err e` emits no stdout, logs `tag=709 v0=e v1=0`, and exits `e`.
  - Per-subdir or per-file `FsResp.err _` skips that entry cleanly and continues remaining work.
  - On empty worklist, logs `tag=725 v0=totalMatches v1=filesSearched` and exits `0`.
  - Exits `32` (`EPIPE`) on FS IPC channel errors and `91` on unexpected `FsResp` variants,
    unexpected events, or `consoleWrite` failure.
- **Zero-`NatLib`, `Init`-only pure Lean 4:** Zero `sorry`, `axiom`, `native_decide`,
  `bv_decide`, `partial`, or `unsafe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Rg

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Traversal Caps & Data Types -/

/-- Maximum recursive subdirectory depth (`0..16` scanned; depth `16` files searched without
descending into depth `17` subdirectories). -/
def maxRgDepth : UInt64 := 16

/-- Maximum total `readdir` RPCs (including root `"."`) permitted in a single `ix-rg` run. -/
def maxRgDirs : UInt64 := 128

/-- Maximum total regular-file search attempts permitted in a single `ix-rg` run. -/
def maxRgFiles : UInt64 := 256

/-- Maximum relative path byte length sent in `FsReq.readdir` or `FsReq.read` (`249` bytes,
strictly `< 250` matching `linux_fs_sip`'s `rlen >= 250` guard). -/
def maxRgPathBytes : UInt64 := maxSafeFsPathBytes

/-- Maximum buffered single-line carry byte length (`65,536` bytes = 64 KiB); runaway
newline-free files exceeding this cap fail closed cleanly with `errNoMem` (`12`). -/
def maxRgLineBytes : UInt64 := 65536

/-- Parsed directory entry from an `FsReq.readdir` response line `"<F|D> <size> <name>"`. -/
structure RgEntry where
  isDir : Bool
  name  : List UInt8
  deriving BEq, Repr

/-- Result of stepping `rgStepChunk` over one byte chunk. -/
structure RgChunkRes where
  out        : List UInt8
  carry      : List UInt8
  lineNo     : UInt64
  matchCount : UInt64
  deriving BEq, Repr

/-- Deterministic DFS worklist item. -/
inductive RgWork where
  | searchFile (relPath : List UInt8)
  | scanDir    (depth : UInt64) (relPath : List UInt8)
  deriving BEq, Repr

/-- Owned traversal context (zero `PF_R` `ByteArray` or `String` references). -/
structure RgCtx where
  needle        : List UInt8
  dirsVisited   : UInt64
  filesVisited  : UInt64
  filesSearched : UInt64
  totalMatches  : UInt64
  work          : List RgWork

/-- Owned per-file streaming cursor (zero `PF_R` `ByteArray` or `String` references). -/
structure RgFile where
  relPath : List UInt8
  off     : UInt64
  lineNo  : UInt64
  carry   : List UInt8
  started : Bool

/-- Continuation executed once a lazily sliced `consoleWrite` output buffer drains. -/
inductive RgWriteCont where
  | continueRead (ctx : RgCtx) (file : RgFile)
  | finishFile   (ctx : RgCtx)

/-- State machine for `runFsRgDyn` (`init` MUST remain nullary constructor 0 / tag 0 so
`ctor0Word 0 = 1` matches `tender.c` `ixos_actor_entry`). -/
inductive RgState where
  | init
  | waitDirSend  (ctx : RgCtx) (depth : UInt64) (isRoot : Bool) (dirPath : List UInt8)
  | waitDirResp  (ctx : RgCtx) (depth : UInt64) (isRoot : Bool) (dirPath : List UInt8)
  | waitReadSend (ctx : RgCtx) (file : RgFile)
  | waitReadResp (ctx : RgCtx) (file : RgFile)
  | afterWrite   (pending : List UInt8) (cont : RgWriteCont)
  | done         (code : UInt64)

/-! ## 2. Pure `IxCC`-Safe Helpers (`pathBytesExceed`, `readdir` Parser, Sorter, Path Joiner) -/

/-- Tail-recursive, structurally recursive O(`cap`) check returning `true` iff
`bs.length > cap.toNat` (zero `NatLib`, zero `UInt64` wraparound). -/
def pathBytesExceed (cap : UInt64) : List UInt8 → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq cap 0 then true
    else pathBytesExceed (cap - 1) rest

/-- Return `true` iff `b` is unsafe inside a relative path (`< 32`, `≥ 127`, or `'\\'` = `92`).
Permits printable ASCII (`32..126`, including space `' '` and `'/'` separator) except `'\\'`.
Zero `NatLib`. -/
def isUnsafePathByte (b : UInt8) : Bool :=
  let v := b.toUInt64
  u64Lt v 32 || !u64Lt v 127 || u8Eq b 92

/-- Tail-recursive check returning `true` iff any byte in `bs` is unsafe in a relative path
(`< 32`, `≥ 127`, or `'\\'` = `92`). Zero `NatLib`. -/
def pathHasUnsafeByte : List UInt8 → Bool
  | [] => false
  | b :: rest =>
    if isUnsafePathByte b then true
    else pathHasUnsafeByte rest

/-- Return `true` iff `b` is unsafe inside a single `readdir` entry name
(`< 32`, `≥ 127`, `'\\'` = `92`, or `'/'` = `47`). Zero `NatLib`. -/
def isUnsafeNameByte (b : UInt8) : Bool :=
  isUnsafePathByte b || u8Eq b 47

/-- Tail-recursive check returning `true` iff any byte in `bs` is unsafe in a single
`readdir` entry name (`< 32`, `≥ 127`, `'\\'` = `92`, or `'/'` = `47`). Zero `NatLib`. -/
def nameHasUnsafeByte : List UInt8 → Bool
  | [] => false
  | b :: rest =>
    if isUnsafeNameByte b then true
    else nameHasUnsafeByte rest

private def splitAtSpaceRev (acc : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 32 then some (revAcc [] acc, rest)
    else splitAtSpaceRev (b :: acc) rest

/-- Parse a single `\n`-delimited `FsReq.readdir` line `"<F|D> <size> <name>"`.
Does NOT strip trailing `\r` (`13`) because `tender.c` formats `readdir` entries with `\n` only.
Fails closed (`none`) on empty lines, unknown kind bytes (anything other than `'D'` = 68 or
`'F'` = 70), missing spaces, empty size or name fields, `"."` / `".."` entries, and any
`name` containing bytes `< 32` (including `\r` `13`, `\n` `10`, NUL `0`), `≥ 127` (including
non-ASCII `≥ 128`), `'\\'` (`92`), or `'/'` (`47`) so `strOfBytes` never aliases or truncates
child paths. -/
def parseReaddirLine (line : List UInt8) : Option RgEntry :=
  match line with
  | kind :: sp1 :: rest1 =>
    if !u8Eq sp1 32 then none
    else
      let isDirOpt : Option Bool :=
        if u8Eq kind 68 then some true
        else if u8Eq kind 70 then some false
        else none
      match isDirOpt with
      | none => none
      | some isDir =>
        match splitAtSpaceRev [] rest1 with
        | none => none
        | some (szBytes, nameBytes) =>
          match szBytes, nameBytes with
          | [], _ => none
          | _, [] => none
          | _ :: _, _ :: _ =>
            if bytesEq nameBytes [46] || bytesEq nameBytes [46, 46] ||
               nameHasUnsafeByte nameBytes then none
            else some { isDir := isDir, name := nameBytes }
  | _ => none

private def parseReaddirPayloadGo (curRev : List UInt8) (acc : List RgEntry) :
    List UInt8 → List RgEntry
  | [] =>
    let acc' :=
      match curRev with
      | [] => acc
      | _ :: _ =>
        match parseReaddirLine (revAcc [] curRev) with
        | some e => e :: acc
        | none => acc
    revAcc [] acc'
  | b :: rest =>
    if u8Eq b 10 then
      let acc' :=
        match parseReaddirLine (revAcc [] curRev) with
        | some e => e :: acc
        | none => acc
      parseReaddirPayloadGo [] acc' rest
    else
      parseReaddirPayloadGo (b :: curRev) acc rest

/-- Tail-recursive O(1)-stack parser for an entire `\n`-delimited `FsReq.readdir` payload
(also handling a final line without trailing `\n`, skipping blank/malformed/`"."`/`".."` lines). -/
def parseReaddirPayload (bs : List UInt8) : List RgEntry :=
  parseReaddirPayloadGo [] [] bs

/-- Deterministic entry ordering for `ix-rg`: regular files before directories,
then ascending lexicographical byte order (`IxOS.Util.bytesLexLt`) on `name`. -/
def rgEntryLt (a b : RgEntry) : Bool :=
  match a.isDir, b.isDir with
  | false, true => true
  | true, false => false
  | _, _ => bytesLexLt a.name b.name

private def insertRgEntryRev (x : RgEntry) (preRev : List RgEntry) :
    List RgEntry → List RgEntry
  | [] => revAcc [x] preRev
  | y :: ys =>
    if rgEntryLt x y then revAcc (x :: y :: ys) preRev
    else insertRgEntryRev x (y :: preRev) ys

/-- Tail-recursive O(1)-stack insertion of `x` into a sorted `List RgEntry`. -/
def insertRgEntry (x : RgEntry) (xs : List RgEntry) : List RgEntry :=
  insertRgEntryRev x [] xs

private def sortRgEntriesGo (acc : List RgEntry) : List RgEntry → List RgEntry
  | [] => acc
  | x :: xs => sortRgEntriesGo (insertRgEntry x acc) xs

/-- Tail-recursive O(1)-stack deterministic insertion sort on `List RgEntry`
(files first, then directories; ascending `IxOS.Util.bytesLexLt` on `name`). -/
def sortRgEntries (es : List RgEntry) : List RgEntry :=
  sortRgEntriesGo [] es

/-- Join a relative directory path and child entry name (`""` or `"."` collapses to `name`;
otherwise `dir ++ "/" ++ name`). -/
def joinRelPath (dir name : List UInt8) : List UInt8 :=
  match dir with
  | [] => name
  | _ :: _ =>
    if bytesEq dir [46] then name
    else listApp dir (47 :: name)

/-! ## 3. Pure Chunk-Invariant Line-Numbered `ix-rg` Matcher (`rgStepChunk`, `rgFlushCarry`, `rgAll`) -/

/-- Format the `ix-rg` match prefix `"<relPath>:<lineNo>:"` as raw bytes (`':'` = `58`,
zero `NatLib`). -/
def rgPrefix (pathBytes : List UInt8) (lineNo : UInt64) : List UInt8 :=
  listApp pathBytes (58 :: listApp (u64ToDecBytes lineNo) [58])

private def rgStepRev (pathBytes needle : List UInt8) (lineNo matchCount : UInt64)
    (outRev lineRev : List UInt8) : List UInt8 → RgChunkRes
  | [] =>
    { out        := revAcc [] outRev
      carry      := revAcc [] lineRev
      lineNo     := lineNo
      matchCount := matchCount }
  | b :: rest =>
    let lineRev' := b :: lineRev
    if isNewlineByte b then
      let line := revAcc [] lineRev'
      if listContains needle line then
        let outRev' := revAcc (revAcc outRev (rgPrefix pathBytes lineNo)) line
        rgStepRev pathBytes needle (lineNo + 1) (matchCount + 1) outRev' [] rest
      else
        rgStepRev pathBytes needle (lineNo + 1) matchCount outRev [] rest
    else
      rgStepRev pathBytes needle lineNo matchCount outRev lineRev' rest

/-- Tail-recursive O(1)-stack streaming `ix-rg` line matcher over one chunk:
processes `chunk` continuing from 1-indexed `lineNo` and partial line `carry`, returning
`{ out, carry, lineNo, matchCount }`.
- Every `\n`-terminated line `carry ++ ... ++ [10]` is tested with `IxOS.Stream.listContains`.
- Matching lines are emitted as `"<pathBytes>:<lineNo>:<line>"` (already `\n`-terminated) and
  increment `matchCount` by `1`.
- `lineNo` increments by `1` on every `\n` byte regardless of match status. -/
def rgStepChunk (pathBytes needle carry : List UInt8) (lineNo : UInt64)
    (chunk : List UInt8) : RgChunkRes :=
  rgStepRev pathBytes needle lineNo 0 [] (revAcc [] carry) chunk

/-- Flush any trailing partial line remaining in `carry` at file EOF: if `carry` is non-empty
and matches `needle`, emits `("<pathBytes>:<lineNo>:<carry>\n", 1)` (appending `\n` = `10`
since `carry` lacks a trailing newline); otherwise emits `([], 0)`. -/
def rgFlushCarry (pathBytes needle carry : List UInt8) (lineNo : UInt64) :
    List UInt8 × UInt64 :=
  match carry with
  | [] => ([], 0)
  | _ :: _ =>
    if listContains needle carry then
      (listApp (rgPrefix pathBytes lineNo) (listApp carry [10]), 1)
    else
      ([], 0)

/-- Single-pass full-file `ix-rg` specification: runs `rgStepChunk` from `lineNo = 1` and
empty `carry`, then flushes any trailing partial line at EOF via `rgFlushCarry`, returning
`(outBytes, totalMatches)`. -/
def rgAll (pathBytes needle bs : List UInt8) : List UInt8 × UInt64 :=
  let r := rgStepChunk pathBytes needle [] 1 bs
  let (flushed, fMatches) := rgFlushCarry pathBytes needle r.carry r.lineNo
  (listApp r.out flushed, r.matchCount + fMatches)

/-! ## 4. Bounded DFS Worklist & `runFsRgDyn` Actor Driver (`ix-rg`) -/

private def buildWorkRev (childDepth : UInt64) (canDescend : Bool)
    (dirPath : List UInt8) (accRev : List RgWork) :
    List RgEntry → List RgWork
  | [] => accRev
  | e :: rest =>
    let childPath := joinRelPath dirPath e.name
    let acc' :=
      if pathBytesExceed maxRgPathBytes childPath || pathHasUnsafeByte childPath then
        accRev
      else if e.isDir then
        if canDescend then RgWork.scanDir childDepth childPath :: accRev
        else accRev
      else
        RgWork.searchFile childPath :: accRev
    buildWorkRev childDepth canDescend dirPath acc' rest

/-- Prepend sorted directory entries onto `work` in deterministic DFS order (tail-recursive):
files first, then subdirectories (ascending `bytesLexLt` within each group). Skips entries
whose joined path exceeds `maxRgPathBytes` (`255`B) or contains unsafe bytes, and only
enqueues `RgWork.scanDir` when `depth < maxRgDepth` (`16`). -/
def prependDirWork (depth : UInt64) (dirPath : List UInt8)
    (entries : List RgEntry) (work : List RgWork) : List RgWork :=
  let canDescend := u64Fits63 depth && u64Lt depth maxRgDepth
  revAcc work (buildWorkRev (depth + 1) canDescend dirPath [] entries)

private def nextActionableWork (dirsVisited filesVisited : UInt64) :
    List RgWork → List RgWork
  | [] => []
  | item :: rest =>
    match item with
    | RgWork.scanDir depth relPath =>
      if u64Fits63 dirsVisited && u64Lt dirsVisited maxRgDirs &&
         u64Fits63 filesVisited && u64Lt filesVisited maxRgFiles &&
         u64Fits63 depth && !u64Lt maxRgDepth depth &&
         !pathBytesExceed maxRgPathBytes relPath &&
         !pathHasUnsafeByte relPath then
        item :: rest
      else
        nextActionableWork dirsVisited filesVisited rest
    | RgWork.searchFile relPath =>
      if u64Fits63 filesVisited && u64Lt filesVisited maxRgFiles &&
         !pathBytesExceed maxRgPathBytes relPath &&
         !pathHasUnsafeByte relPath then
        item :: rest
      else
        nextActionableWork dirsVisited filesVisited rest

private def emitSlice (bytes : List UInt8) (cont : RgWriteCont) : ConsoleFsStep RgState :=
  let (head, tail) := splitBytesSlice maxChunkBytes bytes
  ConsoleFsStep.consoleWrite (strOfBytes head) (RgState.afterWrite tail cont)

private def stepWork (ctx : RgCtx) : ConsoleFsStep RgState :=
  match nextActionableWork ctx.dirsVisited ctx.filesVisited ctx.work with
  | [] =>
    ConsoleFsStep.log 725 ctx.totalMatches ctx.filesSearched (RgState.done 0)
  | RgWork.scanDir depth relPath :: rest =>
    let ctx' := { ctx with dirsVisited := ctx.dirsVisited + 1, work := rest }
    ConsoleFsStep.sendFrozen 0 (DirCap.readdirReq (strOfBytes relPath))
      (RgState.waitDirSend ctx' depth false relPath)
  | RgWork.searchFile relPath :: rest =>
    let ctx' := { ctx with filesVisited := ctx.filesVisited + 1, work := rest }
    let f : RgFile := { relPath := relPath, off := 0, lineNo := 1, carry := [], started := false }
    ConsoleFsStep.sendFrozen 0 (DirCap.readReq (strOfBytes relPath) 0 maxChunkBytes)
      (RgState.waitReadSend ctx' f)

private def issueRead (ctx : RgCtx) (f : RgFile) : ConsoleFsStep RgState :=
  if pathBytesExceed maxRgPathBytes f.relPath || pathHasUnsafeByte f.relPath then
    stepWork ctx
  else
    ConsoleFsStep.sendFrozen 0 (DirCap.readReq (strOfBytes f.relPath) f.off maxChunkBytes)
      (RgState.waitReadSend ctx f)

/-- Pure-Ix **`ix-rg` Capability-Scoped Recursive Multi-File Grep** actor driver
(`capFsActorDyn`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Starts on `ConsoleFsEvent.okCfg (StreamConfig.pattern needle) _` with non-empty `needle`;
  any non-`okCfg`, non-`.pattern`, or empty `needle` exits immediately with `errInval` (`22`)
  and zero FS RPCs.
- Queries root `"."` at depth `0`: root `FsResp.err e` emits no stdout, logs `tag=709 v0=e v1=0`,
  and exits `e`.
- Traverses directories in deterministic DFS order (files first then directories, ascending
  `bytesLexLt`), enforcing `maxRgDepth = 16`, `maxRgDirs = 128`, `maxRgFiles = 256`, and
  `maxRgPathBytes = 255`.
- Streams every file chunk-by-chunk via `DirCap.readReq (strOfBytes relPath) off maxChunkBytes`,
  guarding `< 2^63` before `u64Lt off' totalSize` and stopping when `got = 0`.
- Emits every match as `"<relPath>:<lineNo>:<line>\n"` via lazily sliced
  `splitBytesSlice maxChunkBytes` + `strOfBytes` (`≤ 4,093`B per `consoleWrite`).
- Skips per-file or per-subdir `FsResp.err _` cleanly and continues remaining work.
- On completion, logs `tag=725 v0=totalMatches v1=filesSearched` and exits `0`.
- Exits `32` (`EPIPE`) on FS IPC channel errors and `91` on unexpected `FsResp` variants,
  unexpected events, or `consoleWrite` failure. -/
def runFsRgDyn (st : RgState) (ev : ConsoleFsEvent) : ConsoleFsStep RgState :=
  match st with
  | RgState.init =>
    match ev with
    | ConsoleFsEvent.okCfg (StreamConfig.pattern needleStr) _ =>
      let needle := needleStr.toByteArray.data.toList
      match needle with
      | [] => ConsoleFsStep.exit errInval
      | _ :: _ =>
        let ctx : RgCtx :=
          { needle := needle
            dirsVisited := 1
            filesVisited := 0
            filesSearched := 0
            totalMatches := 0
            work := [] }
        ConsoleFsStep.sendFrozen 0 (DirCap.readdirReq ".")
          (RgState.waitDirSend ctx 0 true [46])
    | _ => ConsoleFsStep.exit errInval
  | RgState.waitDirSend ctx depth isRoot dirPath =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (RgState.waitDirResp ctx depth isRoot dirPath)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RgState.waitDirResp ctx depth isRoot dirPath =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes _ _ data =>
        let entries := sortRgEntries (parseReaddirPayload data.data.toList)
        let work' := prependDirWork depth dirPath entries ctx.work
        stepWork { ctx with work := work' }
      | FsResp.err e =>
        if isRoot then
          ConsoleFsStep.log 709 e 0 (RgState.done e)
        else
          stepWork ctx
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RgState.waitReadSend ctx f =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (RgState.waitReadResp ctx f)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RgState.waitReadResp ctx f =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes totalSize _ data =>
        if !u64Fits63 totalSize then
          ConsoleFsStep.log 709 errInval 0 (RgState.done errInval)
        else
          let ctx1 :=
            if f.started then ctx
            else { ctx with filesSearched := ctx.filesSearched + 1 }
          let got := byteArrayLenU64 data
          if u64Eq got 0 then
            if pathBytesExceed maxRgLineBytes f.carry then
              ConsoleFsStep.log 709 errNoMem 0 (RgState.done errNoMem)
            else
              let (flushed, fMatches) := rgFlushCarry f.relPath ctx1.needle f.carry f.lineNo
              let ctx2 := { ctx1 with totalMatches := ctx1.totalMatches + fMatches }
              match flushed with
              | [] => stepWork ctx2
              | _ :: _ => emitSlice flushed (RgWriteCont.finishFile ctx2)
          else
            match u64AddChecked63 f.off got with
            | none =>
              ConsoleFsStep.log 709 errInval 0 (RgState.done errInval)
            | some off' =>
              let r := rgStepChunk f.relPath ctx1.needle f.carry f.lineNo data.data.toList
              if pathBytesExceed maxRgLineBytes r.carry then
                ConsoleFsStep.log 709 errNoMem 0 (RgState.done errNoMem)
              else if u64Lt off' totalSize then
                let ctx2 := { ctx1 with totalMatches := ctx1.totalMatches + r.matchCount }
                let f' : RgFile :=
                  { relPath := f.relPath
                    off := off'
                    lineNo := r.lineNo
                    carry := r.carry
                    started := true }
                match r.out with
                | [] => issueRead ctx2 f'
                | _ :: _ => emitSlice r.out (RgWriteCont.continueRead ctx2 f')
              else
                let (flushed, fMatches) := rgFlushCarry f.relPath ctx1.needle r.carry r.lineNo
                let ctx2 := { ctx1 with totalMatches := ctx1.totalMatches + r.matchCount + fMatches }
                let outAll := listApp r.out flushed
                match outAll with
                | [] => stepWork ctx2
                | _ :: _ => emitSlice outAll (RgWriteCont.finishFile ctx2)
      | FsResp.err _ =>
        stepWork ctx
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RgState.afterWrite pending cont =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | [] =>
        match cont with
        | RgWriteCont.continueRead ctx f => issueRead ctx f
        | RgWriteCont.finishFile ctx => stepWork ctx
      | _ :: _ =>
        emitSlice pending cont
    | _ => ConsoleFsStep.exit 91
  | RgState.done code =>
    ConsoleFsStep.exit code

/-! ## 5. Machine-Checked Soundness, Chunk-Invariance, Bounds & Fail-Closed Proofs -/

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    have hz : (a ^^^ a).toNat = 0 := by
      rw [UInt64.toNat_xor]
      apply Nat.eq_of_testBit_eq
      intro i
      simp
    simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hz]
      rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ _ => simp [h]

private theorem strOfBytes_size (bs : List UInt8) :
    (strOfBytes bs).toByteArray.size = bs.length := by
  have h := congrArg List.length (strOfBytes_toByteArray bs)
  rw [Array.length_toList, sanitizeAscii_length] at h
  exact h

/-- **Exact non-wrapping length bound:** `pathBytesExceed cap bs = false` iff
`bs.length ≤ cap.toNat`. -/
theorem pathBytesExceed_false_iff (cap : UInt64) (bs : List UInt8) :
    pathBytesExceed cap bs = false ↔ bs.length ≤ cap.toNat := by
  induction bs generalizing cap with
  | nil =>
    simp [pathBytesExceed]
  | cons _ rest ih =>
    unfold pathBytesExceed
    rw [u64Eq_eq_decide]
    by_cases hz : cap = 0
    · subst hz
      simp
    · have hpos : 0 < cap.toNat := by
        cases h : cap.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hz
        | succ _ => omega
      have hsub : (cap - 1).toNat = cap.toNat - 1 := by
        have hle : (1 : UInt64) ≤ cap := UInt64.le_iff_toNat_le.mpr hpos
        rw [UInt64.toNat_sub_of_le cap 1 hle]
        rfl
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ih (cap - 1), hsub]
      omega

private theorem isUnsafePathByte_false_iff (b : UInt8) :
    isUnsafePathByte b = false ↔ 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have hlt32 : u64Lt b.toUInt64 32 = decide (b.toNat < 32) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  have hlt127 : u64Lt b.toUInt64 127 = decide (b.toNat < 127) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  unfold isUnsafePathByte
  dsimp only
  rw [hlt32, hlt127, u8Eq_eq_decide]
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
    decide_eq_true_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by omega, h2, h3⟩,
         fun ⟨h1, h2, h3⟩ => ⟨⟨by omega, h2⟩, h3⟩⟩

/-- **Exact specification of `pathHasUnsafeByte`:** returns `false` iff every byte in `bs`
is printable ASCII (`32 ≤ b < 127`) and not `'\\'` (`92`) (forbidding NUL `0`, all control
bytes `< 32`, DEL `127`, all non-ASCII `≥ 128`, and `'\\'`, while permitting `'/'`). -/
theorem pathHasUnsafeByte_false_iff (bs : List UInt8) :
    pathHasUnsafeByte bs = false ↔
      ∀ b ∈ bs, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 := by
  induction bs with
  | nil => simp [pathHasUnsafeByte]
  | cons b rest ih =>
    unfold pathHasUnsafeByte
    cases hu : isUnsafePathByte b with
    | true =>
      simp only [↓reduceIte, Bool.true_eq_false, false_iff]
      intro hall
      have hf := (isUnsafePathByte_false_iff b).mpr (hall b (List.mem_cons_self ..))
      rw [hu] at hf; cases hf
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      have hb := (isUnsafePathByte_false_iff b).mp hu
      constructor
      · intro hrest x hx
        cases hx with
        | head => exact hb
        | tail _ hm => exact hrest x hm
      · intro hall x hx
        exact hall x (List.mem_cons_of_mem b hx)

private theorem isUnsafeNameByte_false_iff (b : UInt8) :
    isUnsafeNameByte b = false ↔ 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 ∧ b ≠ 47 := by
  unfold isUnsafeNameByte
  rw [Bool.or_eq_false_iff, isUnsafePathByte_false_iff, u8Eq_eq_decide, decide_eq_false_iff_not]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩

/-- **Exact specification of `nameHasUnsafeByte`:** returns `false` iff every byte in `bs`
is printable ASCII (`32 ≤ b < 127`) and neither `'\\'` (`92`) nor `'/'` (`47`). -/
theorem nameHasUnsafeByte_false_iff (bs : List UInt8) :
    nameHasUnsafeByte bs = false ↔
      ∀ b ∈ bs, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 ∧ b ≠ 47 := by
  induction bs with
  | nil => simp [nameHasUnsafeByte]
  | cons b rest ih =>
    unfold nameHasUnsafeByte
    cases hu : isUnsafeNameByte b with
    | true =>
      simp only [↓reduceIte, Bool.true_eq_false, false_iff]
      intro hall
      have hf := (isUnsafeNameByte_false_iff b).mpr (hall b (List.mem_cons_self ..))
      rw [hu] at hf; cases hf
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      have hb := (isUnsafeNameByte_false_iff b).mp hu
      constructor
      · intro hrest x hx
        cases hx with
        | head => exact hb
        | tail _ hm => exact hrest x hm
      · intro hall x hx
        exact hall x (List.mem_cons_of_mem b hx)

/-- **Lossless `strOfBytes` ASCII roundtrip:** whenever `pathHasUnsafeByte bs = false`,
every byte is `< 127 < 128`, so `strOfBytes bs` preserves every byte verbatim without
rewriting any byte to `'?'` (zero path aliasing). -/
theorem strOfBytes_lossless_of_safe (bs : List UInt8)
    (h : pathHasUnsafeByte bs = false) :
    (strOfBytes bs).toByteArray.data.toList = bs := by
  rw [strOfBytes_toByteArray, sanitizeAscii_eq]
  have hsafe := (pathHasUnsafeByte_false_iff bs).mp h
  have hmap : bs.map sanitizeAsciiByte = bs.map id :=
    List.map_congr_left fun b hb =>
      sanitizeAsciiByte_ascii (Nat.lt_trans (hsafe b hb).2.1 (by decide))
  simpa using hmap

private theorem splitAtSpaceRev_spec (acc sz rest : List UInt8)
    (hNoSp : ∀ b ∈ sz, b ≠ 32) :
    some (acc.reverse ++ sz, rest) = splitAtSpaceRev acc (sz ++ 32 :: rest) := by
  induction sz generalizing acc with
  | nil =>
    simp [splitAtSpaceRev, u8Eq_eq_decide, revAcc_eq]
  | cons b bs ih =>
    have hb : b ≠ 32 := hNoSp b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, x ≠ 32 := fun x hx => hNoSp x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, splitAtSpaceRev, u8Eq_eq_decide, hb, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [← ih (b :: acc) hbs]
    simp [List.reverse_cons, List.append_assoc]

/-- Empty `readdir` line parses to `none`. -/
theorem parseReaddirLine_nil : parseReaddirLine [] = none := rfl

/-- Fail-closed kind validation: any line starting with a byte other than `'D'` (`68`) or
`'F'` (`70`) parses to `none`. -/
theorem parseReaddirLine_invalid_kind (k : UInt8) (rest : List UInt8)
    (hNotD : k ≠ 68) (hNotF : k ≠ 70) :
    parseReaddirLine (k :: rest) = none := by
  unfold parseReaddirLine
  cases rest with
  | nil => rfl
  | cons sp1 rest1 =>
    simp [u8Eq_eq_decide, hNotD, hNotF]

/-- Exact roundtrip specification on valid directory `readdir` lines `"D <sz> <name>"`. -/
theorem parseReaddirLine_dir (sz name : List UInt8)
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hnameNe : name ≠ [])
    (hnameSafe : ∀ b ∈ name, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 ∧ b ≠ 47)
    (hNotDot : name ≠ [46]) (hNotDotDot : name ≠ [46, 46]) :
    parseReaddirLine (68 :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := true, name := name } := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: name) = some (sz, name) := by
    simpa using (splitAtSpaceRev_spec [] sz name hszNoSp).symm
  have hnd1 : bytesEq name [46] = false := by
    cases h : bytesEq name [46] with
    | false => rfl
    | true => exact absurd ((bytesEq_iff name [46]).mp h) hNotDot
  have hnd2 : bytesEq name [46, 46] = false := by
    cases h : bytesEq name [46, 46] with
    | false => rfl
    | true => exact absurd ((bytesEq_iff name [46, 46]).mp h) hNotDotDot
  have hsafe : nameHasUnsafeByte name = false :=
    (nameHasUnsafeByte_false_iff name).mpr hnameSafe
  unfold parseReaddirLine
  cases sz with
  | nil => exact absurd rfl hszNe
  | cons _ _ =>
    cases name with
    | nil => exact absurd rfl hnameNe
    | cons _ _ =>
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hsp, hnd1, hnd2, hsafe, Bool.or_false]

/-- Exact roundtrip specification on valid file `readdir` lines `"F <sz> <name>"`. -/
theorem parseReaddirLine_file (sz name : List UInt8)
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hnameNe : name ≠ [])
    (hnameSafe : ∀ b ∈ name, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 ∧ b ≠ 47)
    (hNotDot : name ≠ [46]) (hNotDotDot : name ≠ [46, 46]) :
    parseReaddirLine (70 :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := false, name := name } := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: name) = some (sz, name) := by
    simpa using (splitAtSpaceRev_spec [] sz name hszNoSp).symm
  have hnd1 : bytesEq name [46] = false := by
    cases h : bytesEq name [46] with
    | false => rfl
    | true => exact absurd ((bytesEq_iff name [46]).mp h) hNotDot
  have hnd2 : bytesEq name [46, 46] = false := by
    cases h : bytesEq name [46, 46] with
    | false => rfl
    | true => exact absurd ((bytesEq_iff name [46, 46]).mp h) hNotDotDot
  have hsafe : nameHasUnsafeByte name = false :=
    (nameHasUnsafeByte_false_iff name).mpr hnameSafe
  unfold parseReaddirLine
  cases sz with
  | nil => exact absurd rfl hszNe
  | cons _ _ =>
    cases name with
    | nil => exact absurd rfl hnameNe
    | cons _ _ =>
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp, hnd1, hnd2, hsafe, Bool.or_false]

/-- **ASCII & path-separator safety of `parseReaddirLine`:** every entry `e` accepted by
`parseReaddirLine line` has `∀ b ∈ e.name, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 ∧ b ≠ 47`
(forbidding NUL `0`, control bytes `< 32` including `\r` `13`, DEL `127`, non-ASCII `≥ 128`,
`'\\'`, and `'/'`). -/
theorem parseReaddirLine_ascii (line : List UInt8) (e : RgEntry)
    (h : parseReaddirLine line = some e) :
    ∀ b ∈ e.name, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 ∧ b ≠ 47 := by
  unfold parseReaddirLine at h
  cases line with
  | nil => cases h
  | cons kind tl =>
    cases tl with
    | nil => cases h
    | cons sp1 rest1 =>
      dsimp only at h
      split at h
      · cases h
      · cases hisDir : (if u8Eq kind 68 then some true else if u8Eq kind 70 then some false else none) with
        | none => rw [hisDir] at h; cases h
        | some isDir =>
          rw [hisDir] at h
          cases hsp : splitAtSpaceRev [] rest1 with
          | none => rw [hsp] at h; cases h
          | some pair =>
            rw [hsp] at h
            rcases pair with ⟨szBytes, nameBytes⟩
            cases szBytes with
            | nil => cases h
            | cons _ _ =>
              cases nameBytes with
              | nil => cases h
              | cons n0 nrest =>
                dsimp only at h
                cases hbad : (bytesEq (n0 :: nrest) [46] || bytesEq (n0 :: nrest) [46, 46] ||
                    nameHasUnsafeByte (n0 :: nrest)) with
                | true => rw [hbad] at h; simp at h
                | false =>
                  rw [hbad] at h
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp only [Bool.or_eq_false_iff] at hbad
                  exact (nameHasUnsafeByte_false_iff (n0 :: nrest)).mp hbad.2

/-- **Explicit rejection of unsafe entry names (including `\r` `13`, NUL `0`, control, `≥ 128`,
`'/'`, `'\\'` — ZERO `b ≠ 13` carve-out):** any `readdir` line `"<k> <sz> <name>"` whose
`name` contains any byte `< 32` (including `\r` `13` and NUL `0`), `≥ 127` (including
non-ASCII `≥ 128`), `'\\'` (`92`), or `'/'` (`47`) parses to `none`. -/
theorem parseReaddirLine_rejects_unsafe_name (k : UInt8) (sz name : List UInt8)
    (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hUnsafe : ∃ b ∈ name, b.toNat < 32 ∨ 127 ≤ b.toNat ∨ b = 92 ∨ b = 47) :
    parseReaddirLine (k :: 32 :: (sz ++ 32 :: name)) = none := by
  cases hname : name with
  | nil =>
    rcases hUnsafe with ⟨_, hmem, _⟩
    rw [hname] at hmem
    cases hmem
  | cons n0 nrest =>
    have hsp : splitAtSpaceRev [] (sz ++ 32 :: name) = some (sz, name) := by
      simpa using (splitAtSpaceRev_spec [] sz name hszNoSp).symm
    have hunsafeBool : nameHasUnsafeByte name = true := by
      cases hu : nameHasUnsafeByte name with
      | true => rfl
      | false =>
        have hall := (nameHasUnsafeByte_false_iff name).mp hu
        rcases hUnsafe with ⟨b, hb, hbad⟩
        have ⟨hlo, hhi, h92, h47⟩ := hall b hb
        rcases hbad with h1 | h2 | h3 | h4
        · omega
        · omega
        · exact absurd h3 h92
        · exact absurd h4 h47
    rw [← hname]
    unfold parseReaddirLine
    by_cases hD : k = 68
    · subst hD
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ =>
        rw [hname] at hunsafeBool ⊢
        simp [hunsafeBool]
    · by_cases hF : k = 70
      · subst hF
        simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
        cases sz with
        | nil => rfl
        | cons _ _ =>
          rw [hname] at hunsafeBool ⊢
          simp [hunsafeBool]
      · simp [u8Eq_eq_decide, hD, hF]

/-- Defensively skips `"."` directory self-entries. -/
theorem parseReaddirLine_dot (k : UInt8) (sz : List UInt8)
    (hszNoSp : ∀ b ∈ sz, b ≠ 32) :
    parseReaddirLine (k :: 32 :: (sz ++ 32 :: [46])) = none := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: [46]) = some (sz, [46]) := by
    simpa using (splitAtSpaceRev_spec [] sz [46] hszNoSp).symm
  unfold parseReaddirLine
  by_cases hD : k = 68
  · subst hD
    simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp]
    cases sz with
    | nil => rfl
    | cons _ _ => simp [bytesEq, u8Eq_eq_decide]
  · by_cases hF : k = 70
    · subst hF
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ => simp [bytesEq, u8Eq_eq_decide]
    · simp [u8Eq_eq_decide, hD, hF]

/-- Defensively skips `".."` parent-directory entries. -/
theorem parseReaddirLine_dotdot (k : UInt8) (sz : List UInt8)
    (hszNoSp : ∀ b ∈ sz, b ≠ 32) :
    parseReaddirLine (k :: 32 :: (sz ++ 32 :: [46, 46])) = none := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: [46, 46]) = some (sz, [46, 46]) := by
    simpa using (splitAtSpaceRev_spec [] sz [46, 46] hszNoSp).symm
  unfold parseReaddirLine
  by_cases hD : k = 68
  · subst hD
    simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp]
    cases sz with
    | nil => rfl
    | cons _ _ => simp [bytesEq, u8Eq_eq_decide]
  · by_cases hF : k = 70
    · subst hF
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ => simp [bytesEq, u8Eq_eq_decide]
    · simp [u8Eq_eq_decide, hD, hF]

/-- Empty `readdir` payload parses to `[]`. -/
theorem parseReaddirPayload_nil : parseReaddirPayload [] = [] := rfl

private theorem insertRgEntryRev_length (x : RgEntry) (preRev ys : List RgEntry) :
    (insertRgEntryRev x preRev ys).length = preRev.length + ys.length + 1 := by
  induction ys generalizing preRev with
  | nil => simp [insertRgEntryRev, revAcc_eq]
  | cons y ys ih =>
    unfold insertRgEntryRev
    split
    · simp [revAcc_eq]; omega
    · rw [ih (y :: preRev)]; simp; omega

private theorem sortRgEntriesGo_length (acc es : List RgEntry) :
    (sortRgEntriesGo acc es).length = acc.length + es.length := by
  induction es generalizing acc with
  | nil => simp [sortRgEntriesGo]
  | cons x xs ih =>
    simp only [sortRgEntriesGo, List.length_cons]
    rw [ih (insertRgEntry x acc)]
    have hlen := insertRgEntryRev_length x [] acc
    simp only [insertRgEntry, List.length_nil, Nat.zero_add] at hlen ⊢
    omega

/-- **Length preservation of `sortRgEntries`:** sorting never drops or duplicates entries. -/
theorem sortRgEntries_length (es : List RgEntry) :
    (sortRgEntries es).length = es.length := by
  simpa [sortRgEntries] using sortRgEntriesGo_length [] es

private theorem mem_insertRgEntryRev (e x : RgEntry) (preRev ys : List RgEntry) :
    e ∈ insertRgEntryRev x preRev ys ↔ e = x ∨ e ∈ preRev ∨ e ∈ ys := by
  induction ys generalizing preRev with
  | nil =>
    simp [insertRgEntryRev, revAcc_eq, or_comm]
  | cons y ys ih =>
    unfold insertRgEntryRev
    split
    · simp only [revAcc_eq, List.mem_append, List.mem_reverse, List.mem_cons]
      constructor
      · intro h
        rcases h with h1 | h2 | h3 | h4
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
      · intro h
        rcases h with h1 | h2 | h3 | h4
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
    · rw [ih (y :: preRev)]
      simp only [List.mem_cons]
      constructor
      · intro h
        rcases h with h1 | (h2 | h3) | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (Or.inr h4))
      · intro h
        rcases h with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inr (Or.inl (Or.inl h3))
        · exact Or.inr (Or.inr h4)

private theorem mem_sortRgEntriesGo (e : RgEntry) (acc es : List RgEntry) :
    e ∈ sortRgEntriesGo acc es ↔ e ∈ acc ∨ e ∈ es := by
  induction es generalizing acc with
  | nil => simp [sortRgEntriesGo]
  | cons x xs ih =>
    simp only [sortRgEntriesGo]
    rw [ih (insertRgEntry x acc)]
    unfold insertRgEntry
    rw [mem_insertRgEntryRev]
    simp only [List.not_mem_nil, false_or, List.mem_cons]
    constructor
    · intro h
      rcases h with (h1 | h2) | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)
    · intro h
      rcases h with h1 | h2 | h3
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h2)
      · exact Or.inr h3

/-- **Membership preservation of `sortRgEntries`:** sorting preserves the exact set of entries. -/
theorem mem_sortRgEntries (e : RgEntry) (es : List RgEntry) :
    e ∈ sortRgEntries es ↔ e ∈ es := by
  simpa [sortRgEntries] using mem_sortRgEntriesGo e [] es

private theorem bytesLexLt_asymm (xs ys : List UInt8) :
    bytesLexLt xs ys = true → bytesLexLt ys xs = false := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro h; cases h
    | cons _ _ => intro _; rfl
  | cons a as ih =>
    cases ys with
    | nil => intro h; cases h
    | cons b bs =>
      unfold bytesLexLt
      have ha : a.toUInt64.toNat < 2 ^ 63 := by
        rw [UInt8.toNat_toUInt64]; have hlt : a.toNat < 256 := a.toBitVec.isLt; omega
      have hb : b.toUInt64.toNat < 2 ^ 63 := by
        rw [UInt8.toNat_toUInt64]; have hlt : b.toNat < 256 := b.toBitVec.isLt; omega
      by_cases hab : a = b
      · subst hab
        simp only [u8Eq_eq_decide, decide_true, ↓reduceIte]
        exact ih bs
      · have hba : b ≠ a := Ne.symm hab
        simp only [u8Eq_eq_decide, hab, hba, decide_false, Bool.false_eq_true, ↓reduceIte,
          u64Lt_eq_decide ha hb, u64Lt_eq_decide hb ha, UInt8.toNat_toUInt64]
        intro hlt
        have hltNat : a.toNat < b.toNat := of_decide_eq_true hlt
        exact decide_eq_false (by omega)

private theorem bytesLexLt_neg_trans (xs ys zs : List UInt8) :
    bytesLexLt xs ys = false → bytesLexLt ys zs = false → bytesLexLt xs zs = false := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => intro _ h2; exact h2
    | cons _ _ => intro h1; cases h1
  | cons a as ih =>
    cases ys with
    | nil =>
      cases zs with
      | nil => intro _ _; rfl
      | cons _ _ => intro _ h2; cases h2
    | cons b bs =>
      cases zs with
      | nil => intro _ _; rfl
      | cons c cs =>
        unfold bytesLexLt
        have ha : a.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; have hlt : a.toNat < 256 := a.toBitVec.isLt; omega
        have hb : b.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; have hlt : b.toNat < 256 := b.toBitVec.isLt; omega
        have hc : c.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; have hlt : c.toNat < 256 := c.toBitVec.isLt; omega
        by_cases hab : a = b
        · subst hab
          simp only [u8Eq_eq_decide, decide_true, ↓reduceIte]
          by_cases hbc : a = c
          · subst hbc
            simp only [decide_true, ↓reduceIte]
            exact ih bs cs
          · simp only [hbc, decide_false, Bool.false_eq_true, ↓reduceIte]
            intro _ h2; exact h2
        · by_cases hbc : b = c
          · subst hbc
            simp only [u8Eq_eq_decide, hab, decide_false, Bool.false_eq_true, ↓reduceIte,
              decide_true]
            intro h1 _; exact h1
          · simp only [u8Eq_eq_decide, hab, hbc, decide_false, Bool.false_eq_true, ↓reduceIte,
              u64Lt_eq_decide ha hb, u64Lt_eq_decide hb hc, UInt8.toNat_toUInt64]
            intro h1 h2
            have h1' : ¬ a.toNat < b.toNat := of_decide_eq_false h1
            have h2' : ¬ b.toNat < c.toNat := of_decide_eq_false h2
            have hne1 : a.toNat ≠ b.toNat := fun h => hab (UInt8.toNat_inj.mp h)
            have hne2 : b.toNat ≠ c.toNat := fun h => hbc (UInt8.toNat_inj.mp h)
            have hgt : c.toNat < a.toNat := by omega
            have hac : a ≠ c := fun h => by subst h; omega
            simp only [hac, decide_false, Bool.false_eq_true, ↓reduceIte,
              u64Lt_eq_decide ha hc, UInt8.toNat_toUInt64]
            exact decide_eq_false (by omega)

private theorem rgEntryLt_asymm (a b : RgEntry) :
    rgEntryLt a b = true → rgEntryLt b a = false := by
  unfold rgEntryLt
  cases a.isDir <;> cases b.isDir
  · exact bytesLexLt_asymm a.name b.name
  · intro _; rfl
  · intro h; cases h
  · exact bytesLexLt_asymm a.name b.name

private theorem rgEntryLt_neg_trans (a b c : RgEntry) :
    rgEntryLt a b = false → rgEntryLt b c = false → rgEntryLt a c = false := by
  unfold rgEntryLt
  cases a.isDir <;> cases b.isDir <;> cases c.isDir
  · exact bytesLexLt_neg_trans a.name b.name c.name
  · intro _ h2; cases h2
  · intro h1 _; cases h1
  · intro h1 _; cases h1
  · intro _ _; rfl
  · intro _ h2; cases h2
  · intro _ _; rfl
  · exact bytesLexLt_neg_trans a.name b.name c.name

private theorem insertRgEntryRev_pairwise (x : RgEntry) (preRev ys : List RgEntry)
    (hSorted : List.Pairwise (fun a b => rgEntryLt b a = false) (preRev.reverse ++ ys))
    (hPre : ∀ p ∈ preRev, rgEntryLt x p = false) :
    List.Pairwise (fun a b => rgEntryLt b a = false) (insertRgEntryRev x preRev ys) := by
  induction ys generalizing preRev with
  | nil =>
    simp only [insertRgEntryRev, revAcc_eq, List.append_nil] at hSorted ⊢
    rw [List.pairwise_append]
    refine ⟨hSorted, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_reverse] at ha
    rw [List.mem_singleton] at hb
    subst hb
    exact hPre a ha
  | cons y ys ih =>
    unfold insertRgEntryRev
    by_cases hxy : rgEntryLt x y = true
    · simp only [hxy, ↓reduceIte, revAcc_eq]
      rw [List.pairwise_append] at hSorted ⊢
      rcases hSorted with ⟨hP, hY, hPY⟩
      refine ⟨hP, ?_, ?_⟩
      · rw [List.pairwise_cons] at hY ⊢
        rcases hY with ⟨hYrel, hYs⟩
        refine ⟨?_, List.pairwise_cons.mpr ⟨hYrel, hYs⟩⟩
        intro z hz
        cases hz with
        | head => exact rgEntryLt_asymm x y hxy
        | tail _ hzm =>
          exact rgEntryLt_neg_trans z y x (hYrel z hzm) (rgEntryLt_asymm x y hxy)
      · intro a ha b hb
        rw [List.mem_reverse] at ha
        cases hb with
        | head => exact hPre a ha
        | tail _ hbm => exact hPY a (List.mem_reverse.mpr ha) b hbm
    · simp only [hxy]
      have hxyF : rgEntryLt x y = false := Bool.eq_false_iff.mpr hxy
      apply ih (y :: preRev)
      · simpa [List.reverse_cons, List.append_assoc] using hSorted
      · intro p hp
        cases hp with
        | head => exact hxyF
        | tail _ hpm => exact hPre p hpm

private theorem sortRgEntriesGo_pairwise (acc es : List RgEntry)
    (hAcc : List.Pairwise (fun a b => rgEntryLt b a = false) acc) :
    List.Pairwise (fun a b => rgEntryLt b a = false) (sortRgEntriesGo acc es) := by
  induction es generalizing acc with
  | nil => exact hAcc
  | cons x xs ih =>
    apply ih
    exact insertRgEntryRev_pairwise x [] acc hAcc (fun _ h => nomatch h)

/-- **Deterministic sorting soundness:** `sortRgEntries` outputs entries pairwise sorted under
`rgEntryLt` (files first then directories, ascending `bytesLexLt` on `name`). -/
theorem sortRgEntries_sorted (es : List RgEntry) :
    List.Pairwise (fun a b => rgEntryLt b a = false) (sortRgEntries es) :=
  sortRgEntriesGo_pairwise [] es List.Pairwise.nil

private theorem buildWorkRev_no_scanDir (childDepth : UInt64) (dirPath : List UInt8)
    (accRev : List RgWork) (entries : List RgEntry)
    (hacc : ∀ w ∈ accRev, ∀ d p, w ≠ RgWork.scanDir d p) :
    ∀ w ∈ buildWorkRev childDepth false dirPath accRev entries,
      ∀ d p, w ≠ RgWork.scanDir d p := by
  induction entries generalizing accRev with
  | nil => exact hacc
  | cons e rest ih =>
    unfold buildWorkRev
    apply ih
    intro w hw d p
    by_cases hex : (pathBytesExceed maxRgPathBytes (joinRelPath dirPath e.name) ||
        pathHasUnsafeByte (joinRelPath dirPath e.name)) = true
    · simp only [hex, ↓reduceIte] at hw
      exact hacc w hw d p
    · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hw
      cases hd : e.isDir with
      | true =>
        simp only [hd, ↓reduceIte] at hw
        exact hacc w hw d p
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hw
        cases hw with
        | head => intro h; cases h
        | tail _ hm => exact hacc w hm d p

/-- **Depth-cap guarantee:** at `depth = maxRgDepth`, `prependDirWork` enqueues zero new
`RgWork.scanDir` items (still allowing direct files at depth `maxRgDepth` to be searched). -/
theorem prependDirWork_depthCap (dirPath : List UInt8)
    (entries : List RgEntry) (work : List RgWork)
    (hwork : ∀ w ∈ work, ∀ d p, w ≠ RgWork.scanDir d p) :
    ∀ w ∈ prependDirWork maxRgDepth dirPath entries work,
      ∀ d p, w ≠ RgWork.scanDir d p := by
  dsimp only [prependDirWork]
  have hlt : u64Lt maxRgDepth maxRgDepth = false := by
    rw [u64Lt_eq_decide (by decide) (by decide)]
    decide
  simp only [hlt, Bool.and_false, revAcc_eq]
  intro w hw d p
  rw [List.mem_append, List.mem_reverse] at hw
  rcases hw with h1 | h2
  · exact buildWorkRev_no_scanDir (maxRgDepth + 1) dirPath [] entries
      (fun _ h => nomatch h) w h1 d p
  · exact hwork w h2 d p

/-- Flushing an empty trailing carry always emits `([], 0)`. -/
theorem rgFlushCarry_nil (pathBytes needle : List UInt8) (lineNo : UInt64) :
    rgFlushCarry pathBytes needle [] lineNo = ([], 0) := rfl

/-- Flushing a non-empty trailing carry containing `needle` emits
`(rgPrefix pathBytes lineNo ++ carry ++ [10], 1)`. -/
theorem rgFlushCarry_match (pathBytes needle carry : List UInt8) (lineNo : UInt64)
    (hNe : carry ≠ []) (hMatch : ∃ pre suf, carry = pre ++ needle ++ suf) :
    rgFlushCarry pathBytes needle carry lineNo =
      (rgPrefix pathBytes lineNo ++ carry ++ [10], 1) := by
  cases carry with
  | nil => exact absurd rfl hNe
  | cons b bs =>
    have hc : listContains needle (b :: bs) = true :=
      (listContains_iff needle (b :: bs)).mpr hMatch
    simp [rgFlushCarry, hc, listApp_eq, List.append_assoc]

/-- Flushing a trailing carry not containing `needle` emits `([], 0)`. -/
theorem rgFlushCarry_nomatch (pathBytes needle carry : List UInt8) (lineNo : UInt64)
    (hNoMatch : ¬ ∃ pre suf, carry = pre ++ needle ++ suf) :
    rgFlushCarry pathBytes needle carry lineNo = ([], 0) := by
  cases carry with
  | nil => rfl
  | cons b bs =>
    have hc : listContains needle (b :: bs) = false := by
      cases h : listContains needle (b :: bs) with
      | false => rfl
      | true => exact absurd ((listContains_iff needle _).mp h) hNoMatch
    simp [rgFlushCarry, hc]

private theorem rgStepRev_acc (pathBytes needle : List UInt8)
    (lineNo matchCount : UInt64) (outRev lineRev chunk : List UInt8) :
    (let r := rgStepRev pathBytes needle lineNo 0 [] lineRev chunk
     RgChunkRes.mk (outRev.reverse ++ r.out) r.carry r.lineNo (matchCount + r.matchCount)) =
      rgStepRev pathBytes needle lineNo matchCount outRev lineRev chunk := by
  induction chunk generalizing lineNo matchCount outRev lineRev with
  | nil =>
    simp [rgStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold rgStepRev
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      cases hmatch : listContains needle (revAcc [] (b :: lineRev)) with
      | true =>
        simp only [↓reduceIte]
        rw [← ih (lineNo + 1) (matchCount + 1)
          (revAcc (revAcc outRev (rgPrefix pathBytes lineNo)) (revAcc [] (b :: lineRev))) []]
        rw [← ih (lineNo + 1) (0 + 1)
          (revAcc (revAcc [] (rgPrefix pathBytes lineNo)) (revAcc [] (b :: lineRev))) []]
        have h01 : (0 : UInt64) + 1 = 1 := rfl
        rw [h01]
        simp [revAcc_eq, List.append_assoc, UInt64.add_assoc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (lineNo + 1) matchCount outRev []
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih lineNo matchCount outRev (b :: lineRev)

private theorem rgStepRev_append (pathBytes needle : List UInt8)
    (lineNo matchCount : UInt64) (outRev lineRev c1 c2 : List UInt8) :
    let r1 := rgStepRev pathBytes needle lineNo matchCount outRev lineRev c1
    let r2 := rgStepChunk pathBytes needle r1.carry r1.lineNo c2
    RgChunkRes.mk (r1.out ++ r2.out) r2.carry r2.lineNo (r1.matchCount + r2.matchCount) =
      rgStepRev pathBytes needle lineNo matchCount outRev lineRev (c1 ++ c2) := by
  induction c1 generalizing lineNo matchCount outRev lineRev with
  | nil =>
    simp only [List.nil_append, rgStepRev, rgStepChunk, revAcc_eq,
      List.append_nil, List.reverse_reverse]
    exact rgStepRev_acc pathBytes needle lineNo matchCount outRev lineRev c2
  | cons b rest ih =>
    simp only [List.cons_append, rgStepRev]
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      cases hmatch : listContains needle (revAcc [] (b :: lineRev)) with
      | true =>
        simp only [↓reduceIte]
        exact ih (lineNo + 1) (matchCount + 1)
          (revAcc (revAcc outRev (rgPrefix pathBytes lineNo)) (revAcc [] (b :: lineRev))) []
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (lineNo + 1) matchCount outRev []
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih lineNo matchCount outRev (b :: lineRev)

/-- **Chunk-boundary invariance of `rgStepChunk`:** streaming `rgStepChunk` across ANY
chunk split `c1 ++ c2` yields the exact same `(out, carry, lineNo, matchCount)` as stepping
over `c1 ++ c2` at once. -/
theorem rgStepChunk_append (pathBytes needle carry c1 c2 : List UInt8) (lineNo : UInt64) :
    let r1 := rgStepChunk pathBytes needle carry lineNo c1
    let r2 := rgStepChunk pathBytes needle r1.carry r1.lineNo c2
    RgChunkRes.mk (r1.out ++ r2.out) r2.carry r2.lineNo (r1.matchCount + r2.matchCount) =
      rgStepChunk pathBytes needle carry lineNo (c1 ++ c2) := by
  simpa [rgStepChunk] using
    rgStepRev_append pathBytes needle lineNo 0 [] (revAcc [] carry) c1 c2

/-- **End-to-end 2-chunk streaming invariance (`rgAll_chunk_invariant`):** streaming `c1` then
`c2` with `rgStepChunk` and flushing the final carry with `rgFlushCarry` yields the exact same
`(outBytes, totalMatches)` as `rgAll pathBytes needle (c1 ++ c2)`. -/
theorem rgAll_chunk_invariant (pathBytes needle c1 c2 : List UInt8) :
    let r1 := rgStepChunk pathBytes needle [] 1 c1
    let r2 := rgStepChunk pathBytes needle r1.carry r1.lineNo c2
    let (flushed, fMatches) := rgFlushCarry pathBytes needle r2.carry r2.lineNo
    (r1.out ++ r2.out ++ flushed, r1.matchCount + r2.matchCount + fMatches) =
      rgAll pathBytes needle (c1 ++ c2) := by
  have h := rgStepChunk_append pathBytes needle [] c1 c2 1
  dsimp only [rgAll] at h ⊢
  rw [← h, listApp_eq]

private theorem rgStepRev_no_newline_append (pathBytes needle : List UInt8)
    (lineNo matchCount : UInt64) (outRev lineRev body rest : List UInt8)
    (hNoNl : ∀ b ∈ body, isNewlineByte b = false) :
    rgStepRev pathBytes needle lineNo matchCount outRev (body.reverse ++ lineRev) rest =
      rgStepRev pathBytes needle lineNo matchCount outRev lineRev (body ++ rest) := by
  induction body generalizing lineRev with
  | nil => rfl
  | cons b bs ih =>
    have hb : isNewlineByte b = false := hNoNl b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, isNewlineByte x = false :=
      fun x hx => hNoNl x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, rgStepRev, hb, Bool.false_eq_true, ↓reduceIte,
      List.reverse_cons, List.append_assoc]
    exact ih (b :: lineRev) hbs

/-- **Single `\n`-terminated line exactness:** stepping `rgStepChunk` across a newline-free
`body ++ [10]` emits `{ out := rgPrefix pathBytes lineNo ++ line, carry := [],
lineNo := lineNo + 1, matchCount := 1 }` iff `needle` occurs contiguously in
`line := carry ++ body ++ [10]`, and `{ out := [], carry := [], lineNo := lineNo + 1,
matchCount := 0 }` otherwise. -/
theorem rgStepChunk_line (pathBytes needle carry body : List UInt8) (lineNo : UInt64)
    (hNoNl : ∀ b ∈ body, isNewlineByte b = false) :
    let line := carry ++ body ++ [10]
    ((∃ pre suf, line = pre ++ needle ++ suf) →
      rgStepChunk pathBytes needle carry lineNo (body ++ [10]) =
        { out := rgPrefix pathBytes lineNo ++ line
          carry := []
          lineNo := lineNo + 1
          matchCount := 1 }) ∧
    ((¬ ∃ pre suf, line = pre ++ needle ++ suf) →
      rgStepChunk pathBytes needle carry lineNo (body ++ [10]) =
        { out := []
          carry := []
          lineNo := lineNo + 1
          matchCount := 0 }) := by
  dsimp only
  have hstep :
      rgStepChunk pathBytes needle carry lineNo (body ++ [10]) =
        rgStepRev pathBytes needle lineNo 0 [] (body.reverse ++ carry.reverse) [10] := by
    unfold rgStepChunk
    rw [← rgStepRev_no_newline_append pathBytes needle lineNo 0 [] (revAcc [] carry) body [10] hNoNl,
      revAcc_eq, List.append_nil]
  have hlineEq : revAcc [] ((10 : UInt8) :: (body.reverse ++ carry.reverse)) =
      carry ++ body ++ [10] := by
    simp [revAcc_eq, List.append_assoc]
  have hnl10 : isNewlineByte 10 = true := rfl
  constructor
  · intro hMatch
    have hc : listContains needle (carry ++ body ++ [10]) = true :=
      (listContains_iff needle (carry ++ body ++ [10])).mpr hMatch
    rw [hstep]
    unfold rgStepRev
    simp only [hnl10, ↓reduceIte, hlineEq, hc]
    simp [rgStepRev, revAcc_eq, List.append_assoc]
  · intro hNoMatch
    have hc : listContains needle (carry ++ body ++ [10]) = false := by
      cases h : listContains needle (carry ++ body ++ [10]) with
      | false => rfl
      | true => exact absurd ((listContains_iff needle _).mp h) hNoMatch
    rw [hstep]
    unfold rgStepRev
    simp only [hnl10, ↓reduceIte, hlineEq, hc, Bool.false_eq_true]
    simp [rgStepRev, revAcc_eq]

private theorem nextActionableWork_head_scanDir_path
    (dirsVisited filesVisited depth : UInt64) (relPath : List UInt8)
    (work rest : List RgWork)
    (h : nextActionableWork dirsVisited filesVisited work =
      RgWork.scanDir depth relPath :: rest) :
    pathBytesExceed maxRgPathBytes relPath = false ∧ pathHasUnsafeByte relPath = false := by
  induction work with
  | nil =>
    simp [nextActionableWork] at h
  | cons item tl ih =>
    unfold nextActionableWork at h
    cases item with
    | scanDir d p =>
      dsimp only at h
      split at h
      · rename_i hcond
        injection h with hEq _
        injection hEq with _ hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact ⟨hcond.1.2, hcond.2⟩
      · exact ih h
    | searchFile p =>
      dsimp only at h
      split at h
      · cases h
      · exact ih h

private theorem nextActionableWork_head_searchFile_path
    (dirsVisited filesVisited : UInt64) (relPath : List UInt8)
    (work rest : List RgWork)
    (h : nextActionableWork dirsVisited filesVisited work =
      RgWork.searchFile relPath :: rest) :
    pathBytesExceed maxRgPathBytes relPath = false ∧ pathHasUnsafeByte relPath = false := by
  induction work with
  | nil =>
    simp [nextActionableWork] at h
  | cons item tl ih =>
    unfold nextActionableWork at h
    cases item with
    | scanDir d p =>
      dsimp only at h
      split at h
      · cases h
      · exact ih h
    | searchFile p =>
      dsimp only at h
      split at h
      · rename_i hcond
        injection h with hEq _
        injection hEq with hp
        subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact ⟨hcond.1.2, hcond.2⟩
      · exact ih h

private theorem nextActionableWork_filesCap (dirsVisited : UInt64) (work : List RgWork) :
    nextActionableWork dirsVisited maxRgFiles work = [] := by
  have hlt : u64Lt maxRgFiles maxRgFiles = false := by
    rw [u64Lt_eq_decide (by decide) (by decide)]
    decide
  induction work with
  | nil => rfl
  | cons item tl ih =>
    unfold nextActionableWork
    cases item with
    | scanDir _ _ =>
      simp only [hlt, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | searchFile _ =>
      simp only [hlt, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem nextActionableWork_dirsCap (filesVisited : UInt64) (work : List RgWork) :
    ∀ d p rest, nextActionableWork maxRgDirs filesVisited work ≠ RgWork.scanDir d p :: rest := by
  have hlt : u64Lt maxRgDirs maxRgDirs = false := by
    rw [u64Lt_eq_decide (by decide) (by decide)]
    decide
  induction work with
  | nil =>
    intro d p rest h
    cases h
  | cons item tl ih =>
    intro d p rest h
    unfold nextActionableWork at h
    cases item with
    | scanDir _ _ =>
      simp only [hlt, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      exact ih d p rest h
    | searchFile _ =>
      dsimp only at h
      split at h
      · cases h
      · exact ih d p rest h

private theorem emitSlice_consoleWrite_bounded (bytes : List UInt8) (cont : RgWriteCont)
    (text : String) (next : RgState)
    (h : emitSlice bytes cont = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitSlice at h
  injection h with htext _
  subst htext
  rw [strOfBytes_size]
  exact splitBytesSlice_fst_length_le maxChunkBytes bytes

private theorem stepWork_ne_consoleWrite (ctx : RgCtx) (text : String) (next : RgState) :
    stepWork ctx ≠ ConsoleFsStep.consoleWrite text next := by
  unfold stepWork
  cases nextActionableWork ctx.dirsVisited ctx.filesVisited ctx.work with
  | nil => intro h; cases h
  | cons item _ =>
    cases item <;> (intro h; cases h)

private theorem issueRead_ne_consoleWrite (ctx : RgCtx) (f : RgFile)
    (text : String) (next : RgState) :
    issueRead ctx f ≠ ConsoleFsStep.consoleWrite text next := by
  unfold issueRead
  split
  · exact stepWork_ne_consoleWrite ctx text next
  · intro h; cases h

/-- **Bounded `consoleWrite` invariant on the executed `runFsRgDyn`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsRgDyn` across all states and events
satisfies `text.toByteArray.size ≤ maxChunkBytes.toNat` (`4,093` bytes), unconditionally
preventing both `IxCC` class-58 slab OOM and `tender.c`'s buffer truncation. -/
theorem runFsRgDyn_consoleWrite_bounded (st : RgState) (ev : ConsoleFsEvent)
    (text : String) (next : RgState)
    (h : runFsRgDyn st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg _ =>
      cases cfg with
      | pattern needleStr =>
        dsimp only [runFsRgDyn] at h
        cases hnd : needleStr.toByteArray.data.toList with
        | nil => rw [hnd] at h; cases h
        | cons _ _ => rw [hnd] at h; cases h
      | _ => simp [runFsRgDyn] at h
    | _ => simp [runFsRgDyn] at h
  | waitDirSend _ _ _ _ =>
    cases ev <;> simp [runFsRgDyn] at h
  | waitDirResp ctx depth isRoot dirPath =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes _ _ _ =>
        dsimp only [runFsRgDyn] at h
        exact absurd h (stepWork_ne_consoleWrite _ text next)
      | err _ =>
        dsimp only [runFsRgDyn] at h
        cases isRoot with
        | true => cases h
        | false => exact absurd h (stepWork_ne_consoleWrite ctx text next)
      | _ => simp [runFsRgDyn] at h
    | _ => simp [runFsRgDyn] at h
  | waitReadSend _ _ =>
    cases ev <;> simp [runFsRgDyn] at h
  | waitReadResp ctx f =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes totalSize _ data =>
        dsimp only [runFsRgDyn] at h
        split at h
        · cases h
        · generalize (if f.started then ctx else { ctx with filesSearched := ctx.filesSearched + 1 }) = ctx1 at h
          split at h
          · split at h
            · cases h
            · split at h
              · exact absurd h (stepWork_ne_consoleWrite _ text next)
              · exact emitSlice_consoleWrite_bounded _ _ text next h
          · cases hadd : u64AddChecked63 f.off (byteArrayLenU64 data) with
            | none => rw [hadd] at h; cases h
            | some off' =>
              rw [hadd] at h
              dsimp only at h
              split at h
              · cases h
              · split at h
                · split at h
                  · exact absurd h (issueRead_ne_consoleWrite _ _ text next)
                  · exact emitSlice_consoleWrite_bounded _ _ text next h
                · split at h
                  · exact absurd h (stepWork_ne_consoleWrite _ text next)
                  · exact emitSlice_consoleWrite_bounded _ _ text next h
      | err _ =>
        dsimp only [runFsRgDyn] at h
        exact absurd h (stepWork_ne_consoleWrite ctx text next)
      | _ => simp [runFsRgDyn] at h
    | _ => simp [runFsRgDyn] at h
  | afterWrite pending cont =>
    cases ev with
    | okWord _ =>
      dsimp only [runFsRgDyn] at h
      cases pending with
      | nil =>
        cases cont with
        | continueRead ctx f =>
          exact absurd h (issueRead_ne_consoleWrite ctx f text next)
        | finishFile ctx =>
          exact absurd h (stepWork_ne_consoleWrite ctx text next)
      | cons b rest =>
        exact emitSlice_consoleWrite_bounded (b :: rest) cont text next h
    | _ => simp [runFsRgDyn] at h
  | done _ =>
    simp [runFsRgDyn] at h

/-- **Fail-closed startup:** `runFsRgDyn` rejects every non-`okCfg` event, every non-`.pattern`
`StreamConfig`, and every empty `needle` immediately with `ConsoleFsStep.exit errInval` (`22`)
and zero FS RPCs. -/
theorem runFsRgDyn_rejects_bad_cfg (ev : ConsoleFsEvent)
    (hBad : ∀ needle info,
      ev = ConsoleFsEvent.okCfg (StreamConfig.pattern needle) info →
      needle.toByteArray.data.toList = []) :
    runFsRgDyn RgState.init ev = ConsoleFsStep.exit errInval := by
  cases ev with
  | init | okWord _ | okObj _ _ | err _ | okReply _ _ => rfl
  | okCfg cfg info =>
    cases cfg with
    | file _ | pair _ _ => rfl
    | pattern needle =>
      have hempty := hBad needle info rfl
      simp [runFsRgDyn, hempty]

/-- **Root error fail-closed propagation:** if root `"."` fails with `FsResp.err e`, `runFsRgDyn`
emits no stdout, logs `tag=709 v0=e v1=0` into `RgState.done e`, and exits `e` on the next
step. -/
theorem runFsRgDyn_root_err_fails_closed
    (ctx : RgCtx) (depth e info : UInt64) (dirPath : List UInt8)
    (evAfterLog : ConsoleFsEvent) :
    runFsRgDyn (RgState.waitDirResp ctx depth true dirPath)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (RgState.done e) ∧
    runFsRgDyn (RgState.done e) evAfterLog = ConsoleFsStep.exit e :=
  ⟨rfl, rfl⟩

private theorem stepWork_path_bounded (ctx : RgCtx) (ch : UInt64) (req : FsReq)
    (next : RgState)
    (h : stepWork ctx = ConsoleFsStep.sendFrozen ch req next) :
    (∀ path, req = FsReq.readdir path → path.toByteArray.size ≤ maxRgPathBytes.toNat) ∧
    (∀ path off len, req = FsReq.read path off len →
      path.toByteArray.size ≤ maxRgPathBytes.toNat ∧ len = maxChunkBytes) := by
  unfold stepWork at h
  cases hnext : nextActionableWork ctx.dirsVisited ctx.filesVisited ctx.work with
  | nil =>
    rw [hnext] at h
    cases h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | scanDir depth relPath =>
      dsimp only [DirCap.readdirReq] at h
      injection h with _ hreq _
      subst hreq
      refine ⟨?_, fun _ _ _ hc => nomatch hc⟩
      intro path hp
      injection hp with hpEq
      subst hpEq
      rw [strOfBytes_size]
      exact (pathBytesExceed_false_iff maxRgPathBytes relPath).mp
        (nextActionableWork_head_scanDir_path ctx.dirsVisited ctx.filesVisited
          depth relPath ctx.work rest hnext).1
    | searchFile relPath =>
      dsimp only [DirCap.readReq] at h
      injection h with _ hreq _
      subst hreq
      refine ⟨(fun _ hc => nomatch hc), ?_⟩
      intro path off len hp
      injection hp with hpEq _ hlen
      subst hpEq
      subst hlen
      refine ⟨?_, rfl⟩
      rw [strOfBytes_size]
      exact (pathBytesExceed_false_iff maxRgPathBytes relPath).mp
        (nextActionableWork_head_searchFile_path ctx.dirsVisited ctx.filesVisited
          relPath ctx.work rest hnext).1

private theorem issueRead_path_bounded (ctx : RgCtx) (f : RgFile)
    (ch : UInt64) (req : FsReq) (next : RgState)
    (h : issueRead ctx f = ConsoleFsStep.sendFrozen ch req next) :
    (∀ path, req = FsReq.readdir path → path.toByteArray.size ≤ maxRgPathBytes.toNat) ∧
    (∀ path off len, req = FsReq.read path off len →
      path.toByteArray.size ≤ maxRgPathBytes.toNat ∧ len = maxChunkBytes) := by
  unfold issueRead at h
  cases hbad : (pathBytesExceed maxRgPathBytes f.relPath || pathHasUnsafeByte f.relPath) with
  | true =>
    simp only [hbad, ↓reduceIte] at h
    exact stepWork_path_bounded ctx ch req next h
  | false =>
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, DirCap.readReq] at h
    injection h with _ hreq _
    subst hreq
    refine ⟨(fun _ hc => nomatch hc), ?_⟩
    intro path off len hp
    injection hp with hpEq _ hlen
    subst hpEq
    subst hlen
    simp only [Bool.or_eq_false_iff] at hbad
    refine ⟨?_, rfl⟩
    rw [strOfBytes_size]
    exact (pathBytesExceed_false_iff maxRgPathBytes f.relPath).mp hbad.1

/-- **Bounded `readdir` & `read` path invariant on the executed `runFsRgDyn`:** every
`FsReq.readdir path` and `FsReq.read path off len` emitted by `runFsRgDyn` (across all states
and events) satisfies `path.toByteArray.size ≤ maxRgPathBytes.toNat` (`255` bytes), and every
`FsReq.read` requests exactly `len = maxChunkBytes` (`4,093` bytes). -/
theorem runFsRgDyn_path_bounded (st : RgState) (ev : ConsoleFsEvent)
    (ch : UInt64) (req : FsReq) (next : RgState)
    (h : runFsRgDyn st ev = ConsoleFsStep.sendFrozen ch req next) :
    (∀ path, req = FsReq.readdir path → path.toByteArray.size ≤ maxRgPathBytes.toNat) ∧
    (∀ path off len, req = FsReq.read path off len →
      path.toByteArray.size ≤ maxRgPathBytes.toNat ∧ len = maxChunkBytes) := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg _ =>
      cases cfg with
      | pattern needleStr =>
        dsimp only [runFsRgDyn] at h
        cases hnd : needleStr.toByteArray.data.toList with
        | nil =>
          rw [hnd] at h; cases h
        | cons _ _ =>
          rw [hnd] at h
          dsimp only [DirCap.readdirReq] at h
          injection h with _ hreq _
          subst hreq
          refine ⟨?_, fun _ _ _ hc => nomatch hc⟩
          intro path hp
          injection hp with hpEq
          subst hpEq
          decide
      | _ => simp [runFsRgDyn] at h
    | _ => simp [runFsRgDyn] at h
  | waitDirSend _ _ _ _ =>
    cases ev <;> simp [runFsRgDyn] at h
  | waitDirResp ctx depth isRoot dirPath =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes _ _ _ =>
        dsimp only [runFsRgDyn] at h
        exact stepWork_path_bounded _ ch req next h
      | err _ =>
        dsimp only [runFsRgDyn] at h
        cases isRoot with
        | true => cases h
        | false => exact stepWork_path_bounded ctx ch req next h
      | _ => simp [runFsRgDyn] at h
    | _ => simp [runFsRgDyn] at h
  | waitReadSend _ _ =>
    cases ev <;> simp [runFsRgDyn] at h
  | waitReadResp ctx f =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes totalSize _ data =>
        dsimp only [runFsRgDyn] at h
        split at h
        · cases h
        · generalize (if f.started then ctx else { ctx with filesSearched := ctx.filesSearched + 1 }) = ctx1 at h
          split at h
          · split at h
            · cases h
            · split at h
              · exact stepWork_path_bounded _ ch req next h
              · simp [emitSlice] at h
          · cases hadd : u64AddChecked63 f.off (byteArrayLenU64 data) with
            | none => rw [hadd] at h; cases h
            | some off' =>
              rw [hadd] at h
              dsimp only at h
              split at h
              · cases h
              · split at h
                · split at h
                  · exact issueRead_path_bounded _ _ ch req next h
                  · simp [emitSlice] at h
                · split at h
                  · exact stepWork_path_bounded _ ch req next h
                  · simp [emitSlice] at h
      | err _ =>
        dsimp only [runFsRgDyn] at h
        exact stepWork_path_bounded ctx ch req next h
      | _ => simp [runFsRgDyn] at h
    | _ => simp [runFsRgDyn] at h
  | afterWrite pending cont =>
    cases ev with
    | okWord _ =>
      dsimp only [runFsRgDyn] at h
      cases pending with
      | nil =>
        cases cont with
        | continueRead ctx f =>
          exact issueRead_path_bounded ctx f ch req next h
        | finishFile ctx =>
          exact stepWork_path_bounded ctx ch req next h
      | cons _ _ =>
        simp [emitSlice] at h
    | _ => simp [runFsRgDyn] at h
  | done _ =>
    simp [runFsRgDyn] at h

private theorem dot_eq_strOfBytes : "." = strOfBytes [46] := by
  apply String.ext
  decide

private theorem stepWork_path_safe (ctx : RgCtx) (ch : UInt64) (req : FsReq)
    (next : RgState)
    (h : stepWork ctx = ConsoleFsStep.sendFrozen ch req next) :
    (∀ path, req = FsReq.readdir path →
      (∃ relPath, path = strOfBytes relPath ∧
        (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
      (∀ b ∈ path.toByteArray.data.toList, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92)) ∧
    (∀ path off len, req = FsReq.read path off len →
      (∃ relPath, path = strOfBytes relPath ∧
        (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
      (∀ b ∈ path.toByteArray.data.toList, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92)) := by
  unfold stepWork at h
  cases hnext : nextActionableWork ctx.dirsVisited ctx.filesVisited ctx.work with
  | nil =>
    rw [hnext] at h; cases h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | scanDir depth relPath =>
      dsimp only [DirCap.readdirReq] at h
      injection h with _ hreq _
      subst hreq
      have hsafe :=
        (nextActionableWork_head_scanDir_path ctx.dirsVisited ctx.filesVisited
          depth relPath ctx.work rest hnext).2
      have hrt := strOfBytes_lossless_of_safe relPath hsafe
      refine ⟨?_, fun _ _ _ hc => nomatch hc⟩
      intro path hp
      injection hp with hpEq
      subst hpEq
      refine ⟨⟨relPath, rfl, hrt⟩, ?_⟩
      rw [hrt]
      exact (pathHasUnsafeByte_false_iff relPath).mp hsafe
    | searchFile relPath =>
      dsimp only [DirCap.readReq] at h
      injection h with _ hreq _
      subst hreq
      have hsafe :=
        (nextActionableWork_head_searchFile_path ctx.dirsVisited ctx.filesVisited
          relPath ctx.work rest hnext).2
      have hrt := strOfBytes_lossless_of_safe relPath hsafe
      refine ⟨(fun _ hc => nomatch hc), ?_⟩
      intro path off len hp
      injection hp with hpEq _ _
      subst hpEq
      refine ⟨⟨relPath, rfl, hrt⟩, ?_⟩
      rw [hrt]
      exact (pathHasUnsafeByte_false_iff relPath).mp hsafe

private theorem issueRead_path_safe (ctx : RgCtx) (f : RgFile)
    (ch : UInt64) (req : FsReq) (next : RgState)
    (h : issueRead ctx f = ConsoleFsStep.sendFrozen ch req next) :
    (∀ path, req = FsReq.readdir path →
      (∃ relPath, path = strOfBytes relPath ∧
        (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
      (∀ b ∈ path.toByteArray.data.toList, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92)) ∧
    (∀ path off len, req = FsReq.read path off len →
      (∃ relPath, path = strOfBytes relPath ∧
        (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
      (∀ b ∈ path.toByteArray.data.toList, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92)) := by
  unfold issueRead at h
  cases hbad : (pathBytesExceed maxRgPathBytes f.relPath || pathHasUnsafeByte f.relPath) with
  | true =>
    simp only [hbad, ↓reduceIte] at h
    exact stepWork_path_safe ctx ch req next h
  | false =>
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, DirCap.readReq] at h
    injection h with _ hreq _
    subst hreq
    simp only [Bool.or_eq_false_iff] at hbad
    have hrt := strOfBytes_lossless_of_safe f.relPath hbad.2
    refine ⟨(fun _ hc => nomatch hc), ?_⟩
    intro path off len hp
    injection hp with hpEq _ _
    subst hpEq
    refine ⟨⟨f.relPath, rfl, hrt⟩, ?_⟩
    rw [hrt]
    exact (pathHasUnsafeByte_false_iff f.relPath).mp hbad.2

/-- **No-aliasing ASCII path safety on the executed `runFsRgDyn`:** for EVERY
`FsReq.readdir path` and `FsReq.read path off len` emitted by `runFsRgDyn` (across all states
and events, even unreachable ones):
1. There exists `relPath : List UInt8` with `path = strOfBytes relPath` and exact lossless
   byte roundtrip `(strOfBytes relPath).toByteArray.data.toList = relPath` (preventing
   `strOfBytes` from rewriting non-ASCII bytes to `'?'` and aliasing distinct paths).
2. Every byte `b ∈ path.toByteArray.data.toList` satisfies
   `32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92` (zero NUL `0` bytes, zero non-ASCII `≥ 128` bytes,
   zero control or backslash bytes). -/
theorem runFsRgDyn_path_safe (st : RgState) (ev : ConsoleFsEvent)
    (ch : UInt64) (req : FsReq) (next : RgState)
    (h : runFsRgDyn st ev = ConsoleFsStep.sendFrozen ch req next) :
    (∀ path, req = FsReq.readdir path →
      (∃ relPath, path = strOfBytes relPath ∧
        (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
      (∀ b ∈ path.toByteArray.data.toList, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92)) ∧
    (∀ path off len, req = FsReq.read path off len →
      (∃ relPath, path = strOfBytes relPath ∧
        (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
      (∀ b ∈ path.toByteArray.data.toList, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92)) := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg _ =>
      cases cfg with
      | pattern needleStr =>
        dsimp only [runFsRgDyn] at h
        cases hnd : needleStr.toByteArray.data.toList with
        | nil =>
          rw [hnd] at h; cases h
        | cons _ _ =>
          rw [hnd] at h
          dsimp only [DirCap.readdirReq] at h
          injection h with _ hreq _
          subst hreq
          refine ⟨?_, fun _ _ _ hc => nomatch hc⟩
          intro path hp
          injection hp with hpEq
          subst hpEq
          have hdot : (strOfBytes [46]).toByteArray.data.toList = [46] :=
            strOfBytes_lossless_of_safe [46] (by decide)
          refine ⟨⟨[46], dot_eq_strOfBytes, hdot⟩, ?_⟩
          rw [dot_eq_strOfBytes, hdot]
          intro b hb
          simp only [List.mem_singleton] at hb
          subst hb
          decide
      | _ => simp [runFsRgDyn] at h
    | _ => simp [runFsRgDyn] at h
  | waitDirSend _ _ _ _ =>
    cases ev <;> simp [runFsRgDyn] at h
  | waitDirResp ctx depth isRoot dirPath =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes _ _ _ =>
        dsimp only [runFsRgDyn] at h
        exact stepWork_path_safe _ ch req next h
      | err _ =>
        dsimp only [runFsRgDyn] at h
        cases isRoot with
        | true => cases h
        | false => exact stepWork_path_safe ctx ch req next h
      | _ => simp [runFsRgDyn] at h
    | _ => simp [runFsRgDyn] at h
  | waitReadSend _ _ =>
    cases ev <;> simp [runFsRgDyn] at h
  | waitReadResp ctx f =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes totalSize _ data =>
        dsimp only [runFsRgDyn] at h
        split at h
        · cases h
        · generalize (if f.started then ctx else { ctx with filesSearched := ctx.filesSearched + 1 }) = ctx1 at h
          split at h
          · split at h
            · cases h
            · split at h
              · exact stepWork_path_safe _ ch req next h
              · simp [emitSlice] at h
          · cases hadd : u64AddChecked63 f.off (byteArrayLenU64 data) with
            | none => rw [hadd] at h; cases h
            | some off' =>
              rw [hadd] at h
              dsimp only at h
              split at h
              · cases h
              · split at h
                · split at h
                  · exact issueRead_path_safe _ _ ch req next h
                  · simp [emitSlice] at h
                · split at h
                  · exact stepWork_path_safe _ ch req next h
                  · simp [emitSlice] at h
      | err _ =>
        dsimp only [runFsRgDyn] at h
        exact stepWork_path_safe ctx ch req next h
      | _ => simp [runFsRgDyn] at h
    | _ => simp [runFsRgDyn] at h
  | afterWrite pending cont =>
    cases ev with
    | okWord _ =>
      dsimp only [runFsRgDyn] at h
      cases pending with
      | nil =>
        cases cont with
        | continueRead ctx f =>
          exact issueRead_path_safe ctx f ch req next h
        | finishFile ctx =>
          exact stepWork_path_safe ctx ch req next h
      | cons _ _ =>
        simp [emitSlice] at h
    | _ => simp [runFsRgDyn] at h
  | done _ =>
    simp [runFsRgDyn] at h

/-- **File-cap & dir-cap enforcement on the executed `runFsRgDyn`:**
1. Once `filesVisited = maxRgFiles` (`256`), finishing a file write never issues another
   `sendFrozen` RPC and immediately logs `tag=725` into `RgState.done 0`.
2. Once `dirsVisited = maxRgDirs` (`128`), finishing a file write never issues another
   `FsReq.readdir` RPC. -/
theorem runFsRgDyn_caps_enforced (ctx : RgCtx) (w ch : UInt64)
    (path : String) (next : RgState) :
    (ctx.filesVisited = maxRgFiles →
      runFsRgDyn (RgState.afterWrite [] (RgWriteCont.finishFile ctx))
        (ConsoleFsEvent.okWord w) =
      ConsoleFsStep.log 725 ctx.totalMatches ctx.filesSearched (RgState.done 0)) ∧
    (ctx.dirsVisited = maxRgDirs →
      runFsRgDyn (RgState.afterWrite [] (RgWriteCont.finishFile ctx))
        (ConsoleFsEvent.okWord w) ≠
      ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) := by
  constructor
  · intro hf
    dsimp only [runFsRgDyn, stepWork]
    rw [hf, nextActionableWork_filesCap]
  · intro hd h
    dsimp only [runFsRgDyn, stepWork] at h
    rw [hd] at h
    cases hnext : nextActionableWork maxRgDirs ctx.filesVisited ctx.work with
    | nil =>
      rw [hnext] at h; cases h
    | cons item rest =>
      rw [hnext] at h
      cases item with
      | scanDir d p =>
        exact nextActionableWork_dirsCap ctx.filesVisited ctx.work d p rest hnext
      | searchFile _ =>
        cases h

/-- **Pre-addition `< 2^63` overflow fail-closed theorem (`runFsRgDyn_u63_overflow_fails_closed`):**
1. Any `FsResp.okBytes` with `totalSize ≥ 2^63` fails closed immediately with
   `log 709 errInval 0 (RgState.done errInval)` (NOT silent EOF!).
2. Any non-empty `FsResp.okBytes` whose `f.off + got ≥ 2^63` fails closed BEFORE adding via
   `u64AddChecked63`, returning `log 709 errInval 0 (RgState.done errInval)`. -/
theorem runFsRgDyn_u63_overflow_fails_closed (ctx : RgCtx) (f : RgFile)
    (totalSize mtime info : UInt64) (data : ByteArray) :
    (2 ^ 63 ≤ totalSize.toNat →
      runFsRgDyn (RgState.waitReadResp ctx f)
        (ConsoleFsEvent.okReply (FsResp.okBytes totalSize mtime data) info) =
        ConsoleFsStep.log 709 errInval 0 (RgState.done errInval)) ∧
    (u64Eq (byteArrayLenU64 data) 0 = false →
      2 ^ 63 ≤ f.off.toNat + (byteArrayLenU64 data).toNat →
      runFsRgDyn (RgState.waitReadResp ctx f)
        (ConsoleFsEvent.okReply (FsResp.okBytes totalSize mtime data) info) =
        ConsoleFsStep.log 709 errInval 0 (RgState.done errInval)) := by
  constructor
  · intro hge
    have hf : u64Fits63 totalSize = false := by
      cases h : u64Fits63 totalSize with
      | false => rfl
      | true => have hlt := (u64Fits63_iff totalSize).mp h; omega
    simp [runFsRgDyn, hf]
  · intro hnz hsum
    have hnone := u64AddChecked63_eq_none_of_ge f.off (byteArrayLenU64 data) hsum
    cases hf : u64Fits63 totalSize with
    | false => simp [runFsRgDyn, hf]
    | true => simp [runFsRgDyn, hf, hnz, hnone]

/-- **Single-line carry-cap fail-closed theorem (`runFsRgDyn_carry_cap_fails_closed`):**
whenever a runaway newline-free line pushes `carry.length > maxRgLineBytes.toNat` (`65,536`B),
`runFsRgDyn` fails closed cleanly with `log 709 errNoMem 0 (RgState.done errNoMem)` (`exit 12`)
instead of growing memory unboundedly. -/
theorem runFsRgDyn_carry_cap_fails_closed (ctx : RgCtx) (f : RgFile)
    (totalSize mtime info : UInt64) (data : ByteArray)
    (hTot : totalSize.toNat < 2 ^ 63)
    (hNz : u64Eq (byteArrayLenU64 data) 0 = false)
    (hOff : f.off.toNat + (byteArrayLenU64 data).toNat < 2 ^ 63)
    (hCarry : maxRgLineBytes.toNat <
      (rgStepChunk f.relPath ctx.needle f.carry f.lineNo data.data.toList).carry.length) :
    runFsRgDyn (RgState.waitReadResp ctx f)
      (ConsoleFsEvent.okReply (FsResp.okBytes totalSize mtime data) info) =
      ConsoleFsStep.log 709 errNoMem 0 (RgState.done errNoMem) := by
  have hfit : u64Fits63 totalSize = true := (u64Fits63_iff totalSize).mpr hTot
  have hadd : ∃ off', u64AddChecked63 f.off (byteArrayLenU64 data) = some off' := by
    cases h : u64AddChecked63 f.off (byteArrayLenU64 data) with
    | some off' => exact ⟨off', rfl⟩
    | none =>
      unfold u64AddChecked63 at h
      have hf1 : u64Fits63 f.off = true := (u64Fits63_iff f.off).mpr (by omega)
      have hf2 : u64Fits63 (byteArrayLenU64 data) = true :=
        (u64Fits63_iff (byteArrayLenU64 data)).mpr (by omega)
      simp only [hf1, hf2, Bool.and_self, ↓reduceIte] at h
      have hmax : maxU63.toNat = 2 ^ 63 - 1 := by decide
      have hle : f.off ≤ maxU63 := UInt64.le_iff_toNat_le.mpr (by omega)
      have hsub : (maxU63 - f.off).toNat = maxU63.toNat - f.off.toNat :=
        UInt64.toNat_sub_of_le maxU63 f.off hle
      have hlt : u64Lt (maxU63 - f.off) (byteArrayLenU64 data) = false := by
        rw [u64Lt_eq_decide (by omega) (by omega)]
        exact decide_eq_false (by omega)
      simp [hlt] at h
  rcases hadd with ⟨off', haddEq⟩
  have hex : pathBytesExceed maxRgLineBytes
      (rgStepChunk f.relPath ctx.needle f.carry f.lineNo data.data.toList).carry = true := by
    cases h : pathBytesExceed maxRgLineBytes
        (rgStepChunk f.relPath ctx.needle f.carry f.lineNo data.data.toList).carry with
    | true => rfl
    | false =>
      have hle := (pathBytesExceed_false_iff maxRgLineBytes _).mp h
      omega
  have hctx1Needle : (if f.started then ctx else { ctx with filesSearched := ctx.filesSearched + 1 }).needle =
      ctx.needle := by
    cases f.started <;> rfl
  dsimp only [runFsRgDyn]
  simp only [hfit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNz, haddEq, hctx1Needle, hex]

end IxOS.Util.Rg
