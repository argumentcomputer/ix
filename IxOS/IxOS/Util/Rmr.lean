import IxOS.Util.Common

/-!
# `IxOS.Util.Rmr` — Pure-Ix Capability-Scoped Bounded Recursive Delete (`ix-rmr`)

Capability-scoped, bounded, deterministic post-order recursive deletion utility
(`capFsActorDyn`, `ch0 = DirCap.reqChan` (`FsReq`), `ch1 = DirCap.respChan` (`FsResp`)) that
removes a single file or recursively deletes a relative subdirectory tree strictly beneath an
attenuated `DirCap`, printing `"removed <filesDel> files, <dirsDel> dirs: <path>\n"` to stdout
via bounded `ConsoleFsStep.consoleWrite` (`tag 11`).

## Security, Bounds & Machine-Checked Guarantees
- **Strict fail-closed target path validation (`validRmrPath`,
  `validRmrPath_strOfBytes_exact`, `runFsRmrDyn_rejects_root_and_bad_cfg`):**
  Startup expects `ConsoleFsEvent.okCfg (StreamConfig.pattern path) _`. Immediately fails
  closed with `ConsoleFsStep.exit errInval` (`22`) and **zero FS RPCs** on any non-`okCfg`
  event, non-`.pattern` `StreamConfig`, empty `""`, length `> 249` bytes (O(249) structurally
  recursive budget check, zero `UInt64` wraparound), leading `/`, trailing `/`, `//`, any
  `"."` or `".."` path component (preventing deletion of root `"."` or parent escapes),
  backslash `\`, ASCII control bytes (`< 32` or `127`), or non-ASCII bytes (`≥ 128`).
  Requiring printable ASCII (`32..126`, excluding `\`) for both targets and `readdir` child
  names guarantees `IxOS.Util.strOfBytes` is 100% lossless with zero `'?'` path aliasing.
- **Stat-first kind discrimination (`runFsRmrDyn_unknown_kind_fails_closed`):**
  Queries `DirCap.statReq path`:
  - `kindFile` (`1`): issues `DirCap.unlinkFileReq path`, prints
    `"removed 1 files, 0 dirs: <path>\n"`, logs `tag=721 v0=1 v1=0`, exits `0`.
  - `kindDir` (`2`): starts the bounded post-order worklist `[RmrItem.expandDir 0 pathBytes]`
    with `nodesVisited = 1`, `filesDel = 0`, `dirsDel = 0`.
  - Any other/unknown `kind` (e.g. `0`): fails closed `log 709 errInval 0` -> `exit 22`.
- **Fail-closed strict `readdir` parsing & deterministic post-order deletion
  (`runFsRmrDyn_malformed_readdir_fails_closed`, `sortRmrEntries_sorted`,
  `buildPostOrderItems_ends_with_delDir`):**
  Each `\n`-delimited directory `readdir` response (`tender.c` emits `\n` only, NEVER `\r\n`)
  is parsed strictly (`"<F|D> <size> <name>"`, skipping empty lines and `"D <sz> ."` /
  `"D <sz> .."`), failing closed (`log 709 errInval 0`, `exit 22`, zero partial deletions) on
  ANY malformed line, unknown kind byte, or unsafe child name (including trailing `\r` (`13`),
  NUL, control bytes, non-ASCII `≥ 128`, `/`, `\`). The node cap (`maxRmrNodes = 256`,
  wraparound-free) and path cap (`maxRmrPathBytes = 249`) are checked BEFORE
  `sortRmrEntries` (files before directories, ascending `IxOS.Util.bytesLexLt` on `name`),
  then expanded into `[delFile f1, ..., expandDir (depth+1) d1, ..., delDir dirPath] ++ restWork`
  so all descendants are removed strictly before `DirCap.rmdirReq dirPath`.
  Note: `linux_fs_sip` responds to `FsReq.unlink` (both files and directories) with
  `FsResp.okUnit 0`; `runFsRmrDyn` accepts both `FsResp.okUnit _` and `FsResp.okWrite _`
  while failing closed on `FsResp.err e` (`log 709 e 0`, `exit e`) and rejecting unexpected
  reply variants (`exit 91`).
- **Hard depth, node, path, and slab bounds (`runFsRmrDyn_depth_cap_fails_closed`,
  `runFsRmrDyn_node_cap_fails_closed`, `runFsRmrDyn_fs_err_fails_closed`,
  `runFsRmrDyn_consoleWrite_bounded`):**
  - `maxRmrDepth = 16`: any `expandDir` at `depth ≥ 16` fails closed `log 709 errNoMem 0` -> `exit 12`.
  - `maxRmrNodes = 256`: exceeding `256` total nodes fails closed `log 709 errNoMem 0` -> `exit 12`.
  - `maxRmrPathBytes = 249`: any oversized or invalid child path fails closed `log 709 errInval 0` -> `exit 22`.
  - Every `consoleWrite` passes through lazy `IxOS.Util.splitBytesSlice maxChunkBytes` +
    `IxOS.Util.strOfBytes`, unconditionally guaranteeing `text.toByteArray.size ≤ maxChunkBytes.toNat`
    (4,093 bytes).
- **Zero-`NatLib`, `Init`-only pure Lean 4:** Uses `IxOS.Fs.{u8Eq, u64Eq, u64Lt, maxChunkBytes,
  kindFile, kindDir, errNoMem, errInval}` and `IxOS.Util.{revAcc, listApp, listLenU64, bytesEq,
  bytesLexLt, u64ToDecBytes, splitBytesSlice, strOfBytes}`, with zero `sorry`, `axiom`,
  `native_decide`, `bv_decide`, `partial`, or `unsafe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Rmr

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Traversal Caps & Data Types -/

/-- Maximum recursive directory depth (`0..15` expanded; `depth ≥ 16` fails closed with
`errNoMem = 12`). -/
def maxRmrDepth : UInt64 := 16

/-- Maximum total nodes (target root + discovered children) permitted in a single `ix-rmr` run
(exceeding `256` fails closed with `errNoMem = 12`). -/
def maxRmrNodes : UInt64 := 256

/-- Maximum target/child path byte length (`249` bytes; strictly `< 250` matching
`linux_fs_sip`'s `rlen >= 250` guard and a single `IxCC` class-57 slab). -/
def maxRmrPathBytes : UInt64 := maxSafeFsPathBytes

/-- Parsed directory entry from an `FsReq.readdir` response line `"<F|D> <size> <name>"`. -/
structure RmrEntry where
  isDir : Bool
  name  : List UInt8
  deriving BEq, Repr

/-- Strict result of parsing one `\n`-delimited `FsReq.readdir` line:
- `skip`: empty line or benign `"D <sz> ."` / `"D <sz> .."` entry,
- `entry e`: valid `'D'` or `'F'` entry with printable-ASCII `validChildName`,
- `malformed`: unknown kind byte, bad syntax, or unsafe name (including trailing `\r` (`13`),
  NUL, control bytes, non-ASCII `≥ 128`, `/`, `\`) -> caller fails closed with `errInval`. -/
inductive ReaddirLineRes where
  | skip
  | entry (e : RmrEntry)
  | malformed
  deriving BEq, Repr

/-- Post-order recursive deletion worklist item. -/
inductive RmrItem where
  | expandDir (depth : UInt64) (dirPath : List UInt8)
  | delFile   (filePath : List UInt8)
  | delDir    (dirPath : List UInt8)
  deriving BEq, Repr

/-- State machine for `runFsRmrDyn` (`init` MUST remain nullary constructor 0 / tag 0
so `ctor0Word 0 = 1` matches `tender.c` `ixos_actor_entry`). -/
inductive RmrState where
  | init
  | waitStatSend         (pathBytes : List UInt8)
  | waitStatResp         (pathBytes : List UInt8)
  | waitSingleUnlinkSend (rootPath : List UInt8)
  | waitSingleUnlinkResp (rootPath : List UInt8)
  | waitReaddirSend      (rootPath : List UInt8) (depth : UInt64) (dirPath : List UInt8)
                         (nodesVisited filesDel dirsDel : UInt64) (work : List RmrItem)
  | waitReaddirResp      (rootPath : List UInt8) (depth : UInt64) (dirPath : List UInt8)
                         (nodesVisited filesDel dirsDel : UInt64) (work : List RmrItem)
  | waitDelFileSend      (rootPath : List UInt8)
                         (nodesVisited filesDel dirsDel : UInt64) (work : List RmrItem)
  | waitDelFileResp      (rootPath : List UInt8)
                         (nodesVisited filesDel dirsDel : UInt64) (work : List RmrItem)
  | waitDelDirSend       (rootPath : List UInt8)
                         (nodesVisited filesDel dirsDel : UInt64) (work : List RmrItem)
  | waitDelDirResp       (rootPath : List UInt8)
                         (nodesVisited filesDel dirsDel : UInt64) (work : List RmrItem)
  | afterWrite           (pending : List UInt8) (filesDel dirsDel : UInt64)
  | done                 (code : UInt64)

/-! ## 2. Pure `IxCC`-Safe Bounds Checks, Path Validator, `readdir` Parser & Sorter -/

/-- Exact unsigned `<` against a `< 2^63` cap for ALL `UInt64` values `x` (zero `NatLib`). -/
def u64LtCap (x cap : UInt64) : Bool :=
  u64Eq (x >>> 63) 0 && u64Lt x cap

/-- Exact unsigned `≤` against a `< 2^63` cap for ALL `UInt64` values `x` (zero `NatLib`). -/
def u64LeCap (x cap : UInt64) : Bool :=
  u64Eq x cap || u64LtCap x cap

/-- Tail-recursive, structurally recursive O(`cap`) check returning `true` iff
`xs.length > cap.toNat` (zero `NatLib`, zero `UInt64` wraparound). -/
def listLenExceed {α : Type} (cap : UInt64) : List α → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq cap 0 then true
    else listLenExceed (cap - 1) rest

/-- Component-level DFA state for `validRmrPath` (O(1) stack, zero heap allocation). -/
private inductive PathCompState where
  | empty
  | oneDot
  | twoDot
  | other

/-- Returns `true` iff `b` is a forbidden path byte: ASCII control byte (`< 32`), DEL (`127`),
non-ASCII byte (`≥ 128`), or backslash `\` (`92`). Only printable ASCII (`32..126`, excluding
`\`) is permitted so `strOfBytes` is provably lossless (`validRmrPath_strOfBytes_exact`). -/
def isForbiddenPathByte (b : UInt8) : Bool :=
  u64Lt b.toUInt64 32 || !u64Lt b.toUInt64 127 || u8Eq b 92

private def validRmrPathGo (rem : UInt64) (cs : PathCompState) : List UInt8 → Bool
  | [] =>
    match cs with
    | PathCompState.other => true
    | _ => false
  | b :: rest =>
    if u64Eq rem 0 then false
    else if isForbiddenPathByte b then false
    else if u8Eq b 47 then
      match cs with
      | PathCompState.other => validRmrPathGo (rem - 1) PathCompState.empty rest
      | _ => false
    else if u8Eq b 46 then
      let cs' :=
        match cs with
        | PathCompState.empty  => PathCompState.oneDot
        | PathCompState.oneDot => PathCompState.twoDot
        | PathCompState.twoDot => PathCompState.other
        | PathCompState.other  => PathCompState.other
      validRmrPathGo (rem - 1) cs' rest
    else
      validRmrPathGo (rem - 1) PathCompState.other rest

/-- Strict path safety validator for `ix-rmr` (O(`maxRmrPathBytes`) structurally recursive,
zero `NatLib`, zero `UInt64` wraparound). Requires printable ASCII (`32..126`, excluding `\`)
and rejects empty `""`, length `> 255B`, leading `/`, trailing `/`, `//`, any `"."` or `".."`
component, backslash `\`, control bytes (`< 32` or `127`), and non-ASCII bytes (`≥ 128`). -/
def validRmrPath (bs : List UInt8) : Bool :=
  validRmrPathGo maxRmrPathBytes PathCompState.empty bs

private def validChildNameBytes : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if isForbiddenPathByte b || u8Eq b 47 then false
    else validChildNameBytes rest

/-- Validate a single child filename parsed from `readdir` (non-empty, not `.`/`..`,
printable ASCII `32..126` only, no `/`, `\`, control bytes `< 32`/`127`, or non-ASCII `≥ 128`). -/
def validChildName (name : List UInt8) : Bool :=
  match name with
  | [] => false
  | _ :: _ =>
    if bytesEq name [46] || bytesEq name [46, 46] then false
    else validChildNameBytes name

private def splitAtSpaceRev (acc : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 32 then some (revAcc [] acc, rest)
    else splitAtSpaceRev (b :: acc) rest

/-- Strictly parse a single `\n`-delimited `FsReq.readdir` line `"<F|D> <size> <name>"`.
Does NOT strip trailing `\r` (`13`) because `tender.c` formats `readdir` entries with `\n`
only; any trailing `\r` remains in `nameBytes` and is rejected fail-closed as `malformed` by
`validChildName` (preventing `"secret\r"` from aliasing `"secret"`). Unknown kind bytes,
missing fields, and non-ASCII/control/`/`/`\` child names all return `ReaddirLineRes.malformed`
so `ix-rmr` never silently drops entries and leaves a half-deleted directory. -/
def parseReaddirLineStrict (line : List UInt8) : ReaddirLineRes :=
  match line with
  | [] => ReaddirLineRes.skip
  | kind :: sp1 :: rest1 =>
    if !u8Eq sp1 32 then ReaddirLineRes.malformed
    else
      let isDirOpt : Option Bool :=
        if u8Eq kind 68 then some true
        else if u8Eq kind 70 then some false
        else none
      match isDirOpt with
      | none => ReaddirLineRes.malformed
      | some isDir =>
        match splitAtSpaceRev [] rest1 with
        | none => ReaddirLineRes.malformed
        | some (szBytes, nameBytes) =>
          match szBytes, nameBytes with
          | [], _ => ReaddirLineRes.malformed
          | _, [] => ReaddirLineRes.malformed
          | _ :: _, _ :: _ =>
            if isDir && (bytesEq nameBytes [46] || bytesEq nameBytes [46, 46]) then
              ReaddirLineRes.skip
            else if !validChildName nameBytes then
              ReaddirLineRes.malformed
            else
              ReaddirLineRes.entry { isDir := isDir, name := nameBytes }
  | _ => ReaddirLineRes.malformed

/-- Convenience wrapper returning `some e` iff `parseReaddirLineStrict line = .entry e`. -/
def parseReaddirLine (line : List UInt8) : Option RmrEntry :=
  match parseReaddirLineStrict line with
  | ReaddirLineRes.entry e => some e
  | _ => none

private def parseReaddirPayloadStrictGo (curRev : List UInt8) (acc : List RmrEntry) :
    List UInt8 → Option (List RmrEntry)
  | [] =>
    match curRev with
    | [] => some (revAcc [] acc)
    | _ :: _ =>
      match parseReaddirLineStrict (revAcc [] curRev) with
      | ReaddirLineRes.skip => some (revAcc [] acc)
      | ReaddirLineRes.entry e => some (revAcc [] (e :: acc))
      | ReaddirLineRes.malformed => none
  | b :: rest =>
    if u8Eq b 10 then
      match parseReaddirLineStrict (revAcc [] curRev) with
      | ReaddirLineRes.skip => parseReaddirPayloadStrictGo [] acc rest
      | ReaddirLineRes.entry e => parseReaddirPayloadStrictGo [] (e :: acc) rest
      | ReaddirLineRes.malformed => none
    else
      parseReaddirPayloadStrictGo (b :: curRev) acc rest

/-- Tail-recursive O(1)-stack fail-closed parser for an entire `\n`-delimited `FsReq.readdir`
payload. Returns `none` on ANY malformed/unknown-kind/unsafe line (including trailing `\r`)
so `ix-rmr` aborts with `errInval` before unlinking any entry in that directory. -/
def parseReaddirPayloadStrict (bs : List UInt8) : Option (List RmrEntry) :=
  parseReaddirPayloadStrictGo [] [] bs

/-- Convenience wrapper returning the parsed entries (or `[]` if malformed). -/
def parseReaddirPayload (bs : List UInt8) : List RmrEntry :=
  match parseReaddirPayloadStrict bs with
  | some es => es
  | none => []

/-- Deterministic ordering for `ix-rmr`: files before directories, then ascending
lexicographical byte order (`IxOS.Util.bytesLexLt`) on `name`. -/
def rmrEntryLt (a b : RmrEntry) : Bool :=
  match a.isDir, b.isDir with
  | false, true => true
  | true, false => false
  | _, _ => bytesLexLt a.name b.name

private def insertRmrEntryRev (x : RmrEntry) (preRev : List RmrEntry) :
    List RmrEntry → List RmrEntry
  | [] => revAcc [x] preRev
  | y :: ys =>
    if rmrEntryLt x y then revAcc (x :: y :: ys) preRev
    else insertRmrEntryRev x (y :: preRev) ys

/-- Tail-recursive O(1)-stack insertion of `x` into a sorted `List RmrEntry`. -/
def insertRmrEntry (x : RmrEntry) (xs : List RmrEntry) : List RmrEntry :=
  insertRmrEntryRev x [] xs

private def sortRmrEntriesGo (acc : List RmrEntry) : List RmrEntry → List RmrEntry
  | [] => acc
  | x :: xs => sortRmrEntriesGo (insertRmrEntry x acc) xs

/-- Tail-recursive O(1)-stack deterministic insertion sort on `List RmrEntry`
(files before directories, ascending `IxOS.Util.bytesLexLt` on `name`). -/
def sortRmrEntries (es : List RmrEntry) : List RmrEntry :=
  sortRmrEntriesGo [] es

/-- Join a non-empty relative directory path and child entry name with `'/'` (`47`). -/
def joinChildPath (dir name : List UInt8) : List UInt8 :=
  listApp dir (47 :: name)

/-- Verify every child entry in `entries` has a valid single-component name and that its
joined path `dirPath ++ "/" ++ e.name` fits within `maxRmrPathBytes` (`255` bytes). -/
def allChildPathsValid (dirPath : List UInt8) : List RmrEntry → Bool
  | [] => true
  | e :: rest =>
    if validChildName e.name && !listLenExceed maxRmrPathBytes (joinChildPath dirPath e.name) then
      allChildPathsValid dirPath rest
    else false

/-- Convert one parsed `RmrEntry` into its post-order worklist item (`delFile` for files,
`expandDir childDepth` for subdirectories). -/
def entryToRmrItem (childDepth : UInt64) (dirPath : List UInt8) (e : RmrEntry) : RmrItem :=
  let childPath := joinChildPath dirPath e.name
  if e.isDir then RmrItem.expandDir childDepth childPath
  else RmrItem.delFile childPath

private def buildPostOrderRev (childDepth : UInt64) (dirPath : List UInt8)
    (accRev : List RmrItem) : List RmrEntry → List RmrItem
  | [] => accRev
  | e :: rest =>
    buildPostOrderRev childDepth dirPath (entryToRmrItem childDepth dirPath e :: accRev) rest

/-- Tail-recursive O(1)-stack post-order worklist builder: prepends all child items
(`delFile` for files, `expandDir childDepth` for subdirectories) followed strictly by
`RmrItem.delDir dirPath`, ahead of `restWork`. -/
def buildPostOrderItems (childDepth : UInt64) (dirPath : List UInt8)
    (entries : List RmrEntry) (restWork : List RmrItem) : List RmrItem :=
  revAcc (RmrItem.delDir dirPath :: restWork)
    (buildPostOrderRev childDepth dirPath [] entries)

/-- Format `"removed <filesDel> files, <dirsDel> dirs: <path>\n"` as raw bytes (zero `NatLib`). -/
def formatRemovedLine (filesDel dirsDel : UInt64) (rootPath : List UInt8) : List UInt8 :=
  listApp [114, 101, 109, 111, 118, 101, 100, 32]
    (listApp (u64ToDecBytes filesDel)
      (listApp [32, 102, 105, 108, 101, 115, 44, 32]
        (listApp (u64ToDecBytes dirsDel)
          (listApp [32, 100, 105, 114, 115, 58, 32]
            (listApp rootPath [10])))))

private def emitOutput (bytes : List UInt8) (filesDel dirsDel : UInt64) :
    ConsoleFsStep RmrState :=
  let (head, tail) := splitBytesSlice maxChunkBytes bytes
  ConsoleFsStep.consoleWrite (strOfBytes head) (RmrState.afterWrite tail filesDel dirsDel)

/-! ## 3. Bounded Post-Order Worklist & Native `IxCC` Actor Driver (`runFsRmrDyn`) -/

private def stepWork (rootPath : List UInt8) (nodesVisited filesDel dirsDel : UInt64)
    (work : List RmrItem) : ConsoleFsStep RmrState :=
  match work with
  | [] =>
    emitOutput (formatRemovedLine filesDel dirsDel rootPath) filesDel dirsDel
  | RmrItem.expandDir depth dirPath :: rest =>
    if !u64LtCap depth maxRmrDepth then
      ConsoleFsStep.log 709 errNoMem 0 (RmrState.done errNoMem)
    else
      ConsoleFsStep.sendFrozen 0 (DirCap.readdirReq (strOfBytes dirPath))
        (RmrState.waitReaddirSend rootPath depth dirPath nodesVisited filesDel dirsDel rest)
  | RmrItem.delFile filePath :: rest =>
    ConsoleFsStep.sendFrozen 0 (DirCap.unlinkFileReq (strOfBytes filePath))
      (RmrState.waitDelFileSend rootPath nodesVisited filesDel dirsDel rest)
  | RmrItem.delDir dirPath :: rest =>
    ConsoleFsStep.sendFrozen 0 (DirCap.rmdirReq (strOfBytes dirPath))
      (RmrState.waitDelDirSend rootPath nodesVisited filesDel dirsDel rest)

/-- Pure-Ix **`ix-rmr` Capability-Scoped Bounded Recursive Delete** actor driver
(`capFsActorDyn`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Starts on `ConsoleFsEvent.okCfg (StreamConfig.pattern path) _`, strictly validating `path`
  with `validRmrPath` (requiring printable ASCII `32..126` excluding `\`, rejecting non-`okCfg`,
  non-`.pattern`, `""`, `> 255B`, leading/trailing `/`, `//`, `"."`/`".."` components, `\`,
  control bytes `< 32`/`127`, and non-ASCII bytes `≥ 128` with immediate `exit errInval` and
  zero FS RPCs).
- Stats `strOfBytes pathBytes`, deletes single files directly or expands directories in bounded
  deterministic post-order (`maxRmrDepth = 16`, `maxRmrNodes = 256`, `maxRmrPathBytes = 255`),
  fails closed on any `FsResp.err e` (`log 709 e 0`, `exit e`) or unknown `stat` kind
  (`log 709 22 0`, `exit 22`), emits `"removed <filesDel> files, <dirsDel> dirs: <path>\n"`
  lazily via `splitBytesSlice maxChunkBytes` + `strOfBytes`, logs `tag=721 (filesDel, dirsDel)`,
  and exits `0`. Exits `32` (`EPIPE`) on FS IPC errors and `91` on unexpected events, reply
  variants, or `consoleWrite` errors. -/
def runFsRmrDyn (st : RmrState) (ev : ConsoleFsEvent) : ConsoleFsStep RmrState :=
  match st with
  | RmrState.init =>
    match ev with
    | ConsoleFsEvent.okCfg (StreamConfig.pattern path) _ =>
      let pathBytes := path.toByteArray.data.toList
      if !validRmrPath pathBytes then
        ConsoleFsStep.exit errInval
      else
        ConsoleFsStep.sendFrozen 0 (DirCap.statReq (strOfBytes pathBytes))
          (RmrState.waitStatSend pathBytes)
    | _ => ConsoleFsStep.exit errInval
  | RmrState.waitStatSend pathBytes =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (RmrState.waitStatResp pathBytes)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.waitStatResp pathBytes =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okStat kind _ _ =>
        if u64Eq kind kindFile then
          ConsoleFsStep.sendFrozen 0 (DirCap.unlinkFileReq (strOfBytes pathBytes))
            (RmrState.waitSingleUnlinkSend pathBytes)
        else if u64Eq kind kindDir then
          stepWork pathBytes 1 0 0 [RmrItem.expandDir 0 pathBytes]
        else
          ConsoleFsStep.log 709 errInval 0 (RmrState.done errInval)
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (RmrState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.waitSingleUnlinkSend rootPath =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (RmrState.waitSingleUnlinkResp rootPath)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.waitSingleUnlinkResp rootPath =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okUnit _ | FsResp.okWrite _ =>
        emitOutput (formatRemovedLine 1 0 rootPath) 1 0
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (RmrState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.waitReaddirSend rootPath depth dirPath nodesVisited filesDel dirsDel work =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1
        (RmrState.waitReaddirResp rootPath depth dirPath nodesVisited filesDel dirsDel work)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.waitReaddirResp rootPath depth dirPath nodesVisited filesDel dirsDel work =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes _ _ data =>
        match parseReaddirPayloadStrict data.data.toList with
        | none =>
          ConsoleFsStep.log 709 errInval 0 (RmrState.done errInval)
        | some rawEntries =>
          if !u64LeCap nodesVisited maxRmrNodes then
            ConsoleFsStep.log 709 errNoMem 0 (RmrState.done errNoMem)
          else
            let remNodes := maxRmrNodes - nodesVisited
            if listLenExceed remNodes rawEntries then
              ConsoleFsStep.log 709 errNoMem 0 (RmrState.done errNoMem)
            else if !allChildPathsValid dirPath rawEntries then
              ConsoleFsStep.log 709 errInval 0 (RmrState.done errInval)
            else
              let entries := sortRmrEntries rawEntries
              let nodesVisited' := nodesVisited + listLenU64 entries
              let work' := buildPostOrderItems (depth + 1) dirPath entries work
              stepWork rootPath nodesVisited' filesDel dirsDel work'
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (RmrState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.waitDelFileSend rootPath nodesVisited filesDel dirsDel work =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1
        (RmrState.waitDelFileResp rootPath nodesVisited filesDel dirsDel work)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.waitDelFileResp rootPath nodesVisited filesDel dirsDel work =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okUnit _ | FsResp.okWrite _ =>
        stepWork rootPath nodesVisited (filesDel + 1) dirsDel work
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (RmrState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.waitDelDirSend rootPath nodesVisited filesDel dirsDel work =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1
        (RmrState.waitDelDirResp rootPath nodesVisited filesDel dirsDel work)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.waitDelDirResp rootPath nodesVisited filesDel dirsDel work =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okUnit _ | FsResp.okWrite _ =>
        stepWork rootPath nodesVisited filesDel (dirsDel + 1) work
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (RmrState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | RmrState.afterWrite pending filesDel dirsDel =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | [] => ConsoleFsStep.log 721 filesDel dirsDel (RmrState.done 0)
      | _ :: _ => emitOutput pending filesDel dirsDel
    | _ => ConsoleFsStep.exit 91
  | RmrState.done code =>
    ConsoleFsStep.exit code

/-! ## 4. Machine-Checked Soundness, Bounds & Fail-Closed Proofs -/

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

private theorem u64LtCap_eq_decide (x cap : UInt64) (hcap : cap.toNat < 2 ^ 63) :
    u64LtCap x cap = decide (x.toNat < cap.toNat) := by
  unfold u64LtCap
  rw [u64Eq_eq_decide]
  have hshift : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  by_cases hx : x.toNat < 2 ^ 63
  · have hdiv : (x >>> 63).toNat = 0 := by
      rw [hshift]; exact Nat.div_eq_of_lt hx
    have hz : x >>> 63 = 0 := UInt64.toNat_inj.mp hdiv
    simp [hz, u64Lt_eq_decide hx hcap]
  · have hxge : 2 ^ 63 ≤ x.toNat := by omega
    have hdiv : 1 ≤ (x >>> 63).toNat := by
      rw [hshift]
      exact Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63) |>.mpr (by omega)
    have hnz : x >>> 63 ≠ 0 := fun hz => by rw [hz] at hdiv; cases hdiv
    have hnotlt : ¬ x.toNat < cap.toNat := by omega
    simp [hnz, hnotlt]

private theorem u64LeCap_eq_decide (x cap : UInt64) (hcap : cap.toNat < 2 ^ 63) :
    u64LeCap x cap = decide (x.toNat ≤ cap.toNat) := by
  unfold u64LeCap
  rw [u64Eq_eq_decide, u64LtCap_eq_decide x cap hcap]
  by_cases he : x = cap
  · subst he; simp
  · have hne : x.toNat ≠ cap.toNat := fun h => he (UInt64.toNat_inj.mp h)
    by_cases hlt : x.toNat < cap.toNat
    · have hle : x.toNat ≤ cap.toNat := Nat.le_of_lt hlt
      simp [he, hlt, hle]
    · have hnle : ¬ x.toNat ≤ cap.toNat := by omega
      simp [he, hlt, hnle]

private theorem strOfBytes_size (bs : List UInt8) :
    (strOfBytes bs).toByteArray.size = bs.length := by
  have h := congrArg List.length (strOfBytes_toByteArray bs)
  rw [Array.length_toList, sanitizeAscii_length] at h
  exact h

/-- Exact specification of `listLenExceed`: returns `true` iff `cap.toNat < xs.length`
(holds for all list lengths with zero `UInt64` wraparound). -/
theorem listLenExceed_iff {α : Type} (cap : UInt64) (xs : List α) :
    listLenExceed cap xs = true ↔ cap.toNat < xs.length := by
  induction xs generalizing cap with
  | nil =>
    simp [listLenExceed]
  | cons _ rest ih =>
    unfold listLenExceed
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
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, ih (cap - 1),
        hsub, List.length_cons]
      omega

private theorem validRmrPathGo_length_le (rem : UInt64) (cs : PathCompState) (bs : List UInt8)
    (h : validRmrPathGo rem cs bs = true) : bs.length ≤ rem.toNat := by
  induction bs generalizing rem cs with
  | nil => simp
  | cons b rest ih =>
    unfold validRmrPathGo at h
    by_cases h0 : u64Eq rem 0 = true
    · simp [h0] at h
    · have hremNe : rem ≠ 0 := fun hz => h0 (by rw [u64Eq_eq_decide, hz]; rfl)
      have hremPos : 0 < rem.toNat := by
        cases hr : rem.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp hr) hremNe
        | succ _ => omega
      have hsub : (rem - 1).toNat = rem.toNat - 1 := by
        have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hremPos
        rw [UInt64.toNat_sub_of_le rem 1 hle]
        rfl
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · cases cs <;> simp at h
          have hrec := ih (rem - 1) PathCompState.empty h
          simp only [List.length_cons, hsub] at hrec ⊢
          omega
        · split at h
          · have hrec := ih (rem - 1) _ h
            simp only [List.length_cons, hsub] at hrec ⊢
            omega
          · have hrec := ih (rem - 1) PathCompState.other h
            simp only [List.length_cons, hsub] at hrec ⊢
            omega

private theorem isForbiddenPathByte_false_iff (b : UInt8) :
    isForbiddenPathByte b = false → 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b.toNat ≠ 92 := by
  unfold isForbiddenPathByte
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h127 : (127 : UInt64).toNat = 127 := rfl
  rw [u64Lt_eq_decide (by omega) (by decide), u64Lt_eq_decide (by omega) (by decide),
    hb64, h32, h127, u8Eq_eq_decide]
  intro h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨hge, hlt⟩, h92⟩
  refine ⟨by omega, hlt, ?_⟩
  intro heq; apply h92; exact UInt8.toNat_inj.mp heq

private theorem validRmrPathGo_no_forbidden (rem : UInt64) (cs : PathCompState) (bs : List UInt8)
    (h : validRmrPathGo rem cs bs = true) :
    ∀ b ∈ bs, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b.toNat ≠ 92 := by
  induction bs generalizing rem cs with
  | nil =>
    intro _ hb; cases hb
  | cons b rest ih =>
    unfold validRmrPathGo at h
    by_cases h0 : u64Eq rem 0 = true
    · simp [h0] at h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      cases hforb : isForbiddenPathByte b with
      | true => simp [hforb] at h
      | false =>
        simp only [hforb, Bool.false_eq_true, ↓reduceIte] at h
        have hbOk := isForbiddenPathByte_false_iff b hforb
        have hrestOk : ∀ x ∈ rest, 32 ≤ x.toNat ∧ x.toNat < 127 ∧ x.toNat ≠ 92 := by
          split at h
          · cases cs <;> simp at h
            exact ih (rem - 1) PathCompState.empty h
          · split at h
            · exact ih (rem - 1) _ h
            · exact ih (rem - 1) PathCompState.other h
        intro x hx
        cases hx with
        | head => exact hbOk
        | tail _ hm => exact hrestOk x hm

private theorem validRmrPathGo_after_slash_false (bad : List UInt8)
    (hbad : ∀ r, validRmrPathGo r PathCompState.empty bad = false)
    (rem : UInt64) (cs : PathCompState) (pre : List UInt8) :
    validRmrPathGo rem cs (pre ++ 47 :: bad) = false := by
  induction pre generalizing rem cs with
  | nil =>
    simp only [List.nil_append]
    unfold validRmrPathGo
    by_cases h0 : u64Eq rem 0 = true
    · simp [h0]
    · have hforb47 : isForbiddenPathByte 47 = false := by decide
      have heq47 : u8Eq 47 47 = true := by decide
      simp only [h0, hforb47, heq47, Bool.false_eq_true, ↓reduceIte]
      cases cs <;> simp [hbad]
  | cons b rest ih =>
    simp only [List.cons_append]
    unfold validRmrPathGo
    split
    · rfl
    · split
      · rfl
      · split
        · cases cs
          · rfl
          · rfl
          · rfl
          · exact ih (rem - 1) PathCompState.empty
        · split
          · exact ih (rem - 1) _
          · exact ih (rem - 1) PathCompState.other

private theorem validRmrPathGo_empty_nil (r : UInt64) :
    validRmrPathGo r PathCompState.empty [] = false := rfl

private theorem validRmrPathGo_empty_slash (suf : List UInt8) (r : UInt64) :
    validRmrPathGo r PathCompState.empty (47 :: suf) = false := by
  unfold validRmrPathGo
  split
  · rfl
  · have hforb47 : isForbiddenPathByte 47 = false := by decide
    have heq47 : u8Eq 47 47 = true := by decide
    simp [hforb47, heq47]

private theorem validRmrPathGo_empty_dot (r : UInt64) :
    validRmrPathGo r PathCompState.empty [46] = false := by
  unfold validRmrPathGo
  split
  · rfl
  · have hforb46 : isForbiddenPathByte 46 = false := by decide
    have hne47 : u8Eq 46 47 = false := by decide
    have heq46 : u8Eq 46 46 = true := by decide
    simp only [hforb46, hne47, heq46, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem validRmrPathGo_empty_dotdot (r : UInt64) :
    validRmrPathGo r PathCompState.empty [46, 46] = false := by
  unfold validRmrPathGo
  split
  · rfl
  · have hforb46 : isForbiddenPathByte 46 = false := by decide
    have hne47 : u8Eq 46 47 = false := by decide
    have heq46 : u8Eq 46 46 = true := by decide
    simp only [hforb46, hne47, heq46, Bool.false_eq_true, ↓reduceIte]
    unfold validRmrPathGo
    split
    · rfl
    · simp only [hforb46, hne47, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem validRmrPathGo_empty_dot_slash (suf : List UInt8) (r : UInt64) :
    validRmrPathGo r PathCompState.empty (46 :: 47 :: suf) = false := by
  unfold validRmrPathGo
  split
  · rfl
  · have hforb46 : isForbiddenPathByte 46 = false := by decide
    have hne47 : u8Eq 46 47 = false := by decide
    have heq46 : u8Eq 46 46 = true := by decide
    simp only [hforb46, hne47, heq46, Bool.false_eq_true, ↓reduceIte]
    unfold validRmrPathGo
    split
    · rfl
    · have hforb47 : isForbiddenPathByte 47 = false := by decide
      have heq47 : u8Eq 47 47 = true := by decide
      simp [hforb47, heq47]

private theorem validRmrPathGo_empty_dotdot_slash (suf : List UInt8) (r : UInt64) :
    validRmrPathGo r PathCompState.empty (46 :: 46 :: 47 :: suf) = false := by
  unfold validRmrPathGo
  split
  · rfl
  · have hforb46 : isForbiddenPathByte 46 = false := by decide
    have hne47 : u8Eq 46 47 = false := by decide
    have heq46 : u8Eq 46 46 = true := by decide
    simp only [hforb46, hne47, heq46, Bool.false_eq_true, ↓reduceIte]
    unfold validRmrPathGo
    split
    · rfl
    · simp only [hforb46, hne47, Bool.false_eq_true, ↓reduceIte]
      unfold validRmrPathGo
      split
      · rfl
      · have hforb47 : isForbiddenPathByte 47 = false := by decide
        have heq47 : u8Eq 47 47 = true := by decide
        simp [hforb47, heq47]

/-- `validRmrPath` rejects empty paths. -/
theorem validRmrPath_nil : validRmrPath [] = false := rfl

/-- `validRmrPath` rejects root `"."`. -/
theorem validRmrPath_dot : validRmrPath [46] = false := rfl

/-- `validRmrPath` rejects parent `".."`. -/
theorem validRmrPath_dotdot : validRmrPath [46, 46] = false := rfl

/-- `validRmrPath` rejects any path with leading `'/'`. -/
theorem validRmrPath_leading_slash (rest : List UInt8) :
    validRmrPath (47 :: rest) = false :=
  validRmrPathGo_empty_slash rest maxRmrPathBytes

/-- `validRmrPath` rejects any path with trailing `'/'`. -/
theorem validRmrPath_trailing_slash (pre : List UInt8) :
    validRmrPath (pre ++ [47]) = false :=
  validRmrPathGo_after_slash_false [] validRmrPathGo_empty_nil maxRmrPathBytes PathCompState.empty pre

/-- `validRmrPath` rejects any path containing `"//"`. -/
theorem validRmrPath_double_slash (pre suf : List UInt8) :
    validRmrPath (pre ++ 47 :: 47 :: suf) = false :=
  validRmrPathGo_after_slash_false (47 :: suf) (validRmrPathGo_empty_slash suf)
    maxRmrPathBytes PathCompState.empty pre

/-- `validRmrPath` rejects any path starting with `"./"`. -/
theorem validRmrPath_dot_prefix (suf : List UInt8) :
    validRmrPath (46 :: 47 :: suf) = false :=
  validRmrPathGo_empty_dot_slash suf maxRmrPathBytes

/-- `validRmrPath` rejects any path starting with `"../"`. -/
theorem validRmrPath_dotdot_prefix (suf : List UInt8) :
    validRmrPath (46 :: 46 :: 47 :: suf) = false :=
  validRmrPathGo_empty_dotdot_slash suf maxRmrPathBytes

/-- `validRmrPath` rejects any path ending with `"/."`. -/
theorem validRmrPath_slash_dot_end (pre : List UInt8) :
    validRmrPath (pre ++ [47, 46]) = false :=
  validRmrPathGo_after_slash_false [46] validRmrPathGo_empty_dot
    maxRmrPathBytes PathCompState.empty pre

/-- `validRmrPath` rejects any path ending with `"/.."`. -/
theorem validRmrPath_slash_dotdot_end (pre : List UInt8) :
    validRmrPath (pre ++ [47, 46, 46]) = false :=
  validRmrPathGo_after_slash_false [46, 46] validRmrPathGo_empty_dotdot
    maxRmrPathBytes PathCompState.empty pre

/-- `validRmrPath` rejects any path containing `"/./"`. -/
theorem validRmrPath_slash_dot_slash (pre suf : List UInt8) :
    validRmrPath (pre ++ 47 :: 46 :: 47 :: suf) = false :=
  validRmrPathGo_after_slash_false (46 :: 47 :: suf) (validRmrPathGo_empty_dot_slash suf)
    maxRmrPathBytes PathCompState.empty pre

/-- `validRmrPath` rejects any path containing `"/../"`. -/
theorem validRmrPath_slash_dotdot_slash (pre suf : List UInt8) :
    validRmrPath (pre ++ 47 :: 46 :: 46 :: 47 :: suf) = false :=
  validRmrPathGo_after_slash_false (46 :: 46 :: 47 :: suf) (validRmrPathGo_empty_dotdot_slash suf)
    maxRmrPathBytes PathCompState.empty pre

/-- Every accepted `validRmrPath` has length `≤ maxRmrPathBytes` (`255` bytes). -/
theorem validRmrPath_length_le (bs : List UInt8) (h : validRmrPath bs = true) :
    bs.length ≤ maxRmrPathBytes.toNat :=
  validRmrPathGo_length_le maxRmrPathBytes PathCompState.empty bs h

/-- Every path exceeding `maxRmrPathBytes` (`255` bytes) is rejected by `validRmrPath`. -/
theorem validRmrPath_too_long (bs : List UInt8) (h : maxRmrPathBytes.toNat < bs.length) :
    validRmrPath bs = false := by
  cases hv : validRmrPath bs with
  | false => rfl
  | true =>
    have hle := validRmrPath_length_le bs hv
    omega

/-- Every byte in an accepted `validRmrPath` is printable ASCII (`32 ≤ b < 127`) and not `\` (`92`). -/
theorem validRmrPath_no_forbidden (bs : List UInt8) (h : validRmrPath bs = true) :
    ∀ b ∈ bs, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b.toNat ≠ 92 :=
  validRmrPathGo_no_forbidden maxRmrPathBytes PathCompState.empty bs h

/-- `validRmrPath` rejects any path containing DEL (`127`) or a non-ASCII byte (`≥ 128`). -/
theorem validRmrPath_rejects_non_ascii (bs : List UInt8)
    (h : ∃ b ∈ bs, 127 ≤ b.toNat) :
    validRmrPath bs = false := by
  cases hv : validRmrPath bs with
  | false => rfl
  | true =>
    rcases h with ⟨b, hb, hge⟩
    have ⟨_, hlt, _⟩ := validRmrPath_no_forbidden bs hv b hb
    omega

private theorem validChildNameBytes_no_forbidden (bs : List UInt8)
    (h : validChildNameBytes bs = true) :
    ∀ b ∈ bs, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b.toNat ≠ 92 ∧ b.toNat ≠ 47 := by
  induction bs with
  | nil => intro _ hb; cases hb
  | cons b rest ih =>
    unfold validChildNameBytes at h
    cases hbad : (isForbiddenPathByte b || u8Eq b 47) with
    | true => simp [hbad] at h
    | false =>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, u8Eq_eq_decide, decide_eq_false_iff_not] at hbad
      rcases hbad with ⟨hforb, hne47⟩
      have ⟨hge, hlt, h92⟩ := isForbiddenPathByte_false_iff b hforb
      have h47 : b.toNat ≠ 47 := fun heq => hne47 (UInt8.toNat_inj.mp heq)
      intro x hx
      cases hx with
      | head => exact ⟨hge, hlt, h92, h47⟩
      | tail _ hm => exact ih h x hm

/-- Every byte in an accepted `validChildName` is printable ASCII (`32 ≤ b < 127`),
not `\` (`92`), and not `/` (`47`). -/
theorem validChildName_no_forbidden (name : List UInt8) (h : validChildName name = true) :
    ∀ b ∈ name, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b.toNat ≠ 92 ∧ b.toNat ≠ 47 := by
  cases name with
  | nil => simp [validChildName] at h
  | cons b rest =>
    unfold validChildName at h
    dsimp only at h
    split at h
    · cases h
    · exact validChildNameBytes_no_forbidden (b :: rest) h

private theorem strOfBytes_exact_of_ascii (bs : List UInt8)
    (h : ∀ b ∈ bs, b.toNat < 128) :
    (strOfBytes bs).toByteArray.data.toList = bs := by
  rw [strOfBytes_toByteArray, sanitizeAscii_eq]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, sanitizeAsciiByte_ascii (h b (List.mem_cons_self ..)),
      ih (fun x hx => h x (List.mem_cons_of_mem b hx))]

/-- **Lossless `strOfBytes` roundtrip on validated paths (`validRmrPath_strOfBytes_exact`):**
every path accepted by `validRmrPath` contains only printable ASCII (`32..126`), so
`strOfBytes` preserves every byte verbatim with zero `'?'` aliasing. -/
theorem validRmrPath_strOfBytes_exact (bs : List UInt8) (h : validRmrPath bs = true) :
    (strOfBytes bs).toByteArray.data.toList = bs :=
  strOfBytes_exact_of_ascii bs fun b hb => by
    have ⟨_, hlt, _⟩ := validRmrPath_no_forbidden bs h b hb
    omega

/-- **Lossless `strOfBytes` roundtrip on validated child names (`validChildName_strOfBytes_exact`):**
every child name accepted by `validChildName` contains only printable ASCII (`32..126`), so
`strOfBytes` preserves every byte verbatim with zero `'?'` aliasing. -/
theorem validChildName_strOfBytes_exact (name : List UInt8) (h : validChildName name = true) :
    (strOfBytes name).toByteArray.data.toList = name :=
  strOfBytes_exact_of_ascii name fun b hb => by
    have ⟨_, hlt, _, _⟩ := validChildName_no_forbidden name h b hb
    omega

/-- **Lossless `strOfBytes` roundtrip on validated joined child paths:** joining a validated
directory path and validated child name with `'/'` (`47`) preserves every byte verbatim
through `strOfBytes` (zero `'?'` aliasing across directory recursion). -/
theorem joinChildPath_strOfBytes_exact (dir name : List UInt8)
    (hDir : validRmrPath dir = true) (hName : validChildName name = true) :
    (strOfBytes (joinChildPath dir name)).toByteArray.data.toList = dir ++ 47 :: name := by
  have hjoin : joinChildPath dir name = dir ++ 47 :: name := listApp_eq dir (47 :: name)
  rw [hjoin]
  apply strOfBytes_exact_of_ascii
  intro b hb
  rw [List.mem_append, List.mem_cons] at hb
  rcases hb with h1 | rfl | h2
  · have ⟨_, hlt, _⟩ := validRmrPath_no_forbidden dir hDir b h1; omega
  · decide
  · have ⟨_, hlt, _, _⟩ := validChildName_no_forbidden name hName b h2; omega

/-! ### Deterministic Sorting Proofs (`sortRmrEntries`) -/

private theorem insertRmrEntryRev_length (x : RmrEntry) (preRev ys : List RmrEntry) :
    (insertRmrEntryRev x preRev ys).length = preRev.length + ys.length + 1 := by
  induction ys generalizing preRev with
  | nil =>
    simp [insertRmrEntryRev, revAcc_eq]
  | cons y ys ih =>
    unfold insertRmrEntryRev
    split
    · simp [revAcc_eq]; omega
    · rw [ih (y :: preRev)]; simp; omega

private theorem insertRmrEntry_length (x : RmrEntry) (xs : List RmrEntry) :
    (insertRmrEntry x xs).length = xs.length + 1 := by
  simpa [insertRmrEntry] using insertRmrEntryRev_length x [] xs

private theorem sortRmrEntriesGo_length (acc es : List RmrEntry) :
    (sortRmrEntriesGo acc es).length = acc.length + es.length := by
  induction es generalizing acc with
  | nil => simp [sortRmrEntriesGo]
  | cons x xs ih =>
    simp only [sortRmrEntriesGo]
    rw [ih (insertRmrEntry x acc), insertRmrEntry_length]
    simp
    omega

/-- **Exact length preservation of `sortRmrEntries`:** sorting never drops or duplicates entries. -/
theorem sortRmrEntries_length (es : List RmrEntry) :
    (sortRmrEntries es).length = es.length := by
  simpa [sortRmrEntries] using sortRmrEntriesGo_length [] es

private theorem mem_insertRmrEntryRev (e x : RmrEntry) (preRev ys : List RmrEntry) :
    e ∈ insertRmrEntryRev x preRev ys ↔ e = x ∨ e ∈ preRev ∨ e ∈ ys := by
  induction ys generalizing preRev with
  | nil =>
    simp [insertRmrEntryRev, revAcc_eq, or_comm]
  | cons y ys ih =>
    unfold insertRmrEntryRev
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

private theorem mem_sortRmrEntriesGo (e : RmrEntry) (acc es : List RmrEntry) :
    e ∈ sortRmrEntriesGo acc es ↔ e ∈ acc ∨ e ∈ es := by
  induction es generalizing acc with
  | nil => simp [sortRmrEntriesGo]
  | cons x xs ih =>
    simp only [sortRmrEntriesGo]
    rw [ih (insertRmrEntry x acc)]
    unfold insertRmrEntry
    rw [mem_insertRmrEntryRev]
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

/-- **Exact membership preservation of `sortRmrEntries`:** sorting preserves the exact set of entries. -/
theorem mem_sortRmrEntries (e : RmrEntry) (es : List RmrEntry) :
    e ∈ sortRmrEntries es ↔ e ∈ es := by
  simpa [sortRmrEntries] using mem_sortRmrEntriesGo e [] es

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

/-- Strict asymmetry of `rmrEntryLt`. -/
theorem rmrEntryLt_asymm (a b : RmrEntry) :
    rmrEntryLt a b = true → rmrEntryLt b a = false := by
  unfold rmrEntryLt
  cases a.isDir <;> cases b.isDir
  · exact bytesLexLt_asymm a.name b.name
  · intro _; rfl
  · intro h; cases h
  · exact bytesLexLt_asymm a.name b.name

private theorem rmrEntryLt_neg_trans (a b c : RmrEntry) :
    rmrEntryLt a b = false → rmrEntryLt b c = false → rmrEntryLt a c = false := by
  unfold rmrEntryLt
  cases a.isDir <;> cases b.isDir <;> cases c.isDir
  · exact bytesLexLt_neg_trans a.name b.name c.name
  · intro _ h2; cases h2
  · intro h1 _; cases h1
  · intro h1 _; cases h1
  · intro _ _; rfl
  · intro _ h2; cases h2
  · intro _ _; rfl
  · exact bytesLexLt_neg_trans a.name b.name c.name

private theorem insertRmrEntryRev_pairwise (x : RmrEntry) (preRev ys : List RmrEntry)
    (hSorted : List.Pairwise (fun a b => rmrEntryLt b a = false) (preRev.reverse ++ ys))
    (hPre : ∀ p ∈ preRev, rmrEntryLt x p = false) :
    List.Pairwise (fun a b => rmrEntryLt b a = false) (insertRmrEntryRev x preRev ys) := by
  induction ys generalizing preRev with
  | nil =>
    simp only [insertRmrEntryRev, revAcc_eq, List.append_nil] at hSorted ⊢
    rw [List.pairwise_append]
    refine ⟨hSorted, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_reverse] at ha
    rw [List.mem_singleton] at hb
    subst hb
    exact hPre a ha
  | cons y ys ih =>
    unfold insertRmrEntryRev
    by_cases hxy : rmrEntryLt x y = true
    · simp only [hxy, ↓reduceIte, revAcc_eq]
      rw [List.pairwise_append] at hSorted ⊢
      rcases hSorted with ⟨hP, hY, hPY⟩
      refine ⟨hP, ?_, ?_⟩
      · rw [List.pairwise_cons] at hY ⊢
        rcases hY with ⟨hYrel, hYs⟩
        refine ⟨?_, List.pairwise_cons.mpr ⟨hYrel, hYs⟩⟩
        intro z hz
        cases hz with
        | head => exact rmrEntryLt_asymm x y hxy
        | tail _ hzm =>
          exact rmrEntryLt_neg_trans z y x (hYrel z hzm) (rmrEntryLt_asymm x y hxy)
      · intro a ha b hb
        rw [List.mem_reverse] at ha
        cases hb with
        | head => exact hPre a ha
        | tail _ hbm => exact hPY a (List.mem_reverse.mpr ha) b hbm
    · simp only [hxy]
      have hxyF : rmrEntryLt x y = false := Bool.eq_false_iff.mpr hxy
      apply ih (y :: preRev)
      · simpa [List.reverse_cons, List.append_assoc] using hSorted
      · intro p hp
        cases hp with
        | head => exact hxyF
        | tail _ hpm => exact hPre p hpm

private theorem sortRmrEntriesGo_pairwise (acc es : List RmrEntry)
    (hAcc : List.Pairwise (fun a b => rmrEntryLt b a = false) acc) :
    List.Pairwise (fun a b => rmrEntryLt b a = false) (sortRmrEntriesGo acc es) := by
  induction es generalizing acc with
  | nil => exact hAcc
  | cons x xs ih =>
    apply ih
    exact insertRmrEntryRev_pairwise x [] acc hAcc (fun _ h => nomatch h)

/-- **Full sorting soundness of `sortRmrEntries`:** output is pairwise ordered under
`rmrEntryLt` (files before directories, ascending `bytesLexLt` on `name`). -/
theorem sortRmrEntries_sorted (es : List RmrEntry) :
    List.Pairwise (fun a b => rmrEntryLt b a = false) (sortRmrEntries es) :=
  sortRmrEntriesGo_pairwise [] es List.Pairwise.nil

/-! ### Post-Order Worklist Soundness (`buildPostOrderItems_ends_with_delDir`) -/

private theorem buildPostOrderRev_spec (childDepth : UInt64) (dirPath : List UInt8)
    (accRev : List RmrItem) (entries : List RmrEntry) :
    (entries.map (entryToRmrItem childDepth dirPath)).reverse ++ accRev =
      buildPostOrderRev childDepth dirPath accRev entries := by
  induction entries generalizing accRev with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (entryToRmrItem childDepth dirPath e :: accRev)

private theorem buildPostOrderItems_spec (childDepth : UInt64) (dirPath : List UInt8)
    (entries : List RmrEntry) (restWork : List RmrItem) :
    entries.map (entryToRmrItem childDepth dirPath) ++ RmrItem.delDir dirPath :: restWork =
      buildPostOrderItems childDepth dirPath entries restWork := by
  unfold buildPostOrderItems
  rw [revAcc_eq, ← buildPostOrderRev_spec childDepth dirPath [] entries]
  simp

/-- **Post-order invariant (`buildPostOrderItems_ends_with_delDir`):** expanding `dirPath`
always places `RmrItem.delDir dirPath` strictly AFTER every child `delFile`/`expandDir` item
and strictly BEFORE `restWork`. -/
theorem buildPostOrderItems_ends_with_delDir (childDepth : UInt64) (dirPath : List UInt8)
    (entries : List RmrEntry) (restWork : List RmrItem) :
    ∃ childItems,
      buildPostOrderItems childDepth dirPath entries restWork =
        childItems ++ RmrItem.delDir dirPath :: restWork ∧
      childItems.length = entries.length ∧
      ∀ w ∈ childItems,
        (∃ p, w = RmrItem.delFile p) ∨ (∃ p, w = RmrItem.expandDir childDepth p) := by
  refine ⟨entries.map (entryToRmrItem childDepth dirPath),
    (buildPostOrderItems_spec childDepth dirPath entries restWork).symm,
    List.length_map _, ?_⟩
  intro w hw
  rw [List.mem_map] at hw
  rcases hw with ⟨e, _, rfl⟩
  unfold entryToRmrItem
  cases e.isDir
  · exact Or.inl ⟨joinChildPath dirPath e.name, rfl⟩
  · exact Or.inr ⟨joinChildPath dirPath e.name, rfl⟩

/-! ### Executed Actor Soundness, Slab Safety & Fail-Closed Theorems (`runFsRmrDyn`) -/

private theorem emitOutput_consoleWrite_bounded (bytes : List UInt8) (filesDel dirsDel : UInt64)
    (text : String) (next : RmrState)
    (h : emitOutput bytes filesDel dirsDel = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitOutput at h
  injection h with htext _
  subst htext
  rw [strOfBytes_size]
  exact splitBytesSlice_fst_length_le maxChunkBytes bytes

private theorem stepWork_consoleWrite_bounded (rootPath : List UInt8)
    (nodesVisited filesDel dirsDel : UInt64) (work : List RmrItem)
    (text : String) (next : RmrState)
    (h : stepWork rootPath nodesVisited filesDel dirsDel work = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold stepWork at h
  cases work with
  | nil =>
    exact emitOutput_consoleWrite_bounded _ filesDel dirsDel text next h
  | cons item rest =>
    cases item with
    | expandDir depth dirPath =>
      dsimp only at h
      split at h <;> cases h
    | delFile filePath => cases h
    | delDir dirPath => cases h

/-- **Bounded `consoleWrite` invariant on the executed `runFsRmrDyn`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsRmrDyn` across all states and events
satisfies `text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093 bytes), unconditionally
preventing `IxCC` class-58 slab OOM and `tender.c` buffer truncation. -/
theorem runFsRmrDyn_consoleWrite_bounded (st : RmrState) (ev : ConsoleFsEvent)
    (text : String) (next : RmrState)
    (h : runFsRmrDyn st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | pattern p =>
        dsimp only [runFsRmrDyn] at h
        split at h <;> cases h
      | _ => simp [runFsRmrDyn] at h
    | _ => simp [runFsRmrDyn] at h
  | waitStatSend pathBytes =>
    cases ev <;> simp [runFsRmrDyn] at h
  | waitStatResp pathBytes =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okStat kind sz mtime =>
        dsimp only [runFsRmrDyn] at h
        split at h
        · cases h
        · split at h
          · exact stepWork_consoleWrite_bounded _ _ _ _ _ text next h
          · cases h
      | _ => simp [runFsRmrDyn] at h
    | _ => simp [runFsRmrDyn] at h
  | waitSingleUnlinkSend rootPath =>
    cases ev <;> simp [runFsRmrDyn] at h
  | waitSingleUnlinkResp rootPath =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okWrite _ =>
        dsimp only [runFsRmrDyn] at h
        exact emitOutput_consoleWrite_bounded _ 1 0 text next h
      | okUnit _ =>
        dsimp only [runFsRmrDyn] at h
        exact emitOutput_consoleWrite_bounded _ 1 0 text next h
      | _ => simp [runFsRmrDyn] at h
    | _ => simp [runFsRmrDyn] at h
  | waitReaddirSend rootPath depth dirPath nodesVisited filesDel dirsDel work =>
    cases ev <;> simp [runFsRmrDyn] at h
  | waitReaddirResp rootPath depth dirPath nodesVisited filesDel dirsDel work =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes sz mtime data =>
        dsimp only [runFsRmrDyn] at h
        cases hp : parseReaddirPayloadStrict data.data.toList with
        | none => rw [hp] at h; cases h
        | some rawEntries =>
          rw [hp] at h
          dsimp only at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · exact stepWork_consoleWrite_bounded _ _ _ _ _ text next h
      | _ => simp [runFsRmrDyn] at h
    | _ => simp [runFsRmrDyn] at h
  | waitDelFileSend rootPath nodesVisited filesDel dirsDel work =>
    cases ev <;> simp [runFsRmrDyn] at h
  | waitDelFileResp rootPath nodesVisited filesDel dirsDel work =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okWrite _ =>
        dsimp only [runFsRmrDyn] at h
        exact stepWork_consoleWrite_bounded _ _ _ _ _ text next h
      | okUnit _ =>
        dsimp only [runFsRmrDyn] at h
        exact stepWork_consoleWrite_bounded _ _ _ _ _ text next h
      | _ => simp [runFsRmrDyn] at h
    | _ => simp [runFsRmrDyn] at h
  | waitDelDirSend rootPath nodesVisited filesDel dirsDel work =>
    cases ev <;> simp [runFsRmrDyn] at h
  | waitDelDirResp rootPath nodesVisited filesDel dirsDel work =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okWrite _ =>
        dsimp only [runFsRmrDyn] at h
        exact stepWork_consoleWrite_bounded _ _ _ _ _ text next h
      | okUnit _ =>
        dsimp only [runFsRmrDyn] at h
        exact stepWork_consoleWrite_bounded _ _ _ _ _ text next h
      | _ => simp [runFsRmrDyn] at h
    | _ => simp [runFsRmrDyn] at h
  | afterWrite pending filesDel dirsDel =>
    cases ev with
    | okWord _ =>
      cases pending with
      | nil => simp [runFsRmrDyn] at h
      | cons b rest =>
        exact emitOutput_consoleWrite_bounded (b :: rest) filesDel dirsDel text next h
    | _ => simp [runFsRmrDyn] at h
  | done code =>
    simp [runFsRmrDyn] at h

/-- **General invalid-path startup rejection:** any path failing `validRmrPath` exits
immediately with `errInval` (`22`) and zero FS RPCs. -/
theorem runFsRmrDyn_rejects_invalid_path (path : String) (info : UInt64)
    (hInv : validRmrPath path.toByteArray.data.toList = false) :
    runFsRmrDyn RmrState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern path) info) =
      ConsoleFsStep.exit errInval := by
  simp [runFsRmrDyn, hInv]

/-- **Fail-closed startup & root protection (`runFsRmrDyn_rejects_root_and_bad_cfg`):**
rejects non-`okCfg` events, non-`.pattern` configs (`.file`/`.pair`), `""`, `"."`, `".."`,
any leading-`/` path, any path `> 255` bytes, and any path containing DEL (`127`) or
non-ASCII bytes (`≥ 128`) with immediate `ConsoleFsStep.exit errInval` (`22`) and zero FS RPCs. -/
theorem runFsRmrDyn_rejects_root_and_bad_cfg (info : UInt64) :
    (∀ ev, (∀ p i, ev ≠ ConsoleFsEvent.okCfg (StreamConfig.pattern p) i) →
      runFsRmrDyn RmrState.init ev = ConsoleFsStep.exit errInval) ∧
    (∀ p, runFsRmrDyn RmrState.init (ConsoleFsEvent.okCfg (StreamConfig.file p) info) =
      ConsoleFsStep.exit errInval) ∧
    (∀ a b, runFsRmrDyn RmrState.init (ConsoleFsEvent.okCfg (StreamConfig.pair a b) info) =
      ConsoleFsStep.exit errInval) ∧
    runFsRmrDyn RmrState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern "") info) =
      ConsoleFsStep.exit errInval ∧
    runFsRmrDyn RmrState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern ".") info) =
      ConsoleFsStep.exit errInval ∧
    runFsRmrDyn RmrState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern "..") info) =
      ConsoleFsStep.exit errInval ∧
    (∀ p, (∃ rest, p.toByteArray.data.toList = 47 :: rest) →
      runFsRmrDyn RmrState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern p) info) =
        ConsoleFsStep.exit errInval) ∧
    (∀ p, maxRmrPathBytes.toNat < p.toByteArray.size →
      runFsRmrDyn RmrState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern p) info) =
        ConsoleFsStep.exit errInval) ∧
    (∀ p, (∃ b ∈ p.toByteArray.data.toList, 127 ≤ b.toNat) →
      runFsRmrDyn RmrState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern p) info) =
        ConsoleFsStep.exit errInval) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ev hne
    cases ev with
    | init => rfl
    | okWord _ => rfl
    | okObj _ _ => rfl
    | err _ => rfl
    | okReply _ _ => rfl
    | okCfg cfg i =>
      cases cfg with
      | file _ => rfl
      | pair _ _ => rfl
      | pattern p => exact absurd rfl (hne p i)
  · intro _; rfl
  · intro _ _; rfl
  · exact runFsRmrDyn_rejects_invalid_path "" info (by decide)
  · exact runFsRmrDyn_rejects_invalid_path "." info (by decide)
  · exact runFsRmrDyn_rejects_invalid_path ".." info (by decide)
  · intro p ⟨rest, hlead⟩
    apply runFsRmrDyn_rejects_invalid_path
    rw [hlead]
    exact validRmrPath_leading_slash rest
  · intro p hgt
    apply runFsRmrDyn_rejects_invalid_path
    apply validRmrPath_too_long
    rw [Array.length_toList]
    exact hgt
  · intro p hNonAscii
    apply runFsRmrDyn_rejects_invalid_path
    exact validRmrPath_rejects_non_ascii p.toByteArray.data.toList hNonAscii

/-- **Depth-cap fail-closed theorem (`runFsRmrDyn_depth_cap_fails_closed`):** whenever the next
worklist item is `RmrItem.expandDir depth dirPath` with `depth ≥ maxRmrDepth` (`16`),
`runFsRmrDyn` immediately logs `tag=709 v0=errNoMem v1=0` and transitions to
`RmrState.done errNoMem` (which exits `errNoMem = 12`), for all `UInt64` depths (zero
`< 2^63` assumption needed). -/
theorem runFsRmrDyn_depth_cap_fails_closed (rootPath dirPath : List UInt8)
    (depth nodesVisited filesDel dirsDel n info : UInt64) (rest : List RmrItem)
    (hDepth : maxRmrDepth.toNat ≤ depth.toNat) :
    runFsRmrDyn
      (RmrState.waitDelFileResp rootPath nodesVisited filesDel dirsDel
        (RmrItem.expandDir depth dirPath :: rest))
      (ConsoleFsEvent.okReply (FsResp.okUnit n) info) =
        ConsoleFsStep.log 709 errNoMem 0 (RmrState.done errNoMem) ∧
    runFsRmrDyn
      (RmrState.waitDelFileResp rootPath nodesVisited filesDel dirsDel
        (RmrItem.expandDir depth dirPath :: rest))
      (ConsoleFsEvent.okReply (FsResp.okWrite n) info) =
        ConsoleFsStep.log 709 errNoMem 0 (RmrState.done errNoMem) ∧
    runFsRmrDyn
      (RmrState.waitDelDirResp rootPath nodesVisited filesDel dirsDel
        (RmrItem.expandDir depth dirPath :: rest))
      (ConsoleFsEvent.okReply (FsResp.okUnit n) info) =
        ConsoleFsStep.log 709 errNoMem 0 (RmrState.done errNoMem) ∧
    runFsRmrDyn
      (RmrState.waitDelDirResp rootPath nodesVisited filesDel dirsDel
        (RmrItem.expandDir depth dirPath :: rest))
      (ConsoleFsEvent.okReply (FsResp.okWrite n) info) =
        ConsoleFsStep.log 709 errNoMem 0 (RmrState.done errNoMem) ∧
    (∀ ev, runFsRmrDyn (RmrState.done errNoMem) ev = ConsoleFsStep.exit errNoMem) := by
  have hlt : u64LtCap depth maxRmrDepth = false := by
    rw [u64LtCap_eq_decide depth maxRmrDepth (by decide)]
    exact decide_eq_false (by omega)
  refine ⟨?_, ?_, ?_, ?_, fun _ => rfl⟩ <;>
    simp [runFsRmrDyn, stepWork, hlt]

/-- **Strict `\r` & unsafe-name rejection (`parseReaddirLineStrict_rejects_unsafe`):**
any `readdir` line `"<k> <sz> <name>"` whose `name` contains a forbidden byte (`< 32` including
`\r` = `13` and NUL `0`, `≥ 127` including non-ASCII, `'\\'` = `92`, or `'/'` = `47`) returns
`ReaddirLineRes.malformed` (never silently stripped or aliased). -/
theorem parseReaddirLineStrict_rejects_unsafe (k : UInt8) (sz name : List UInt8)
    (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hUnsafe : ∃ b ∈ name, b.toNat < 32 ∨ 127 ≤ b.toNat ∨ b.toNat = 92 ∨ b.toNat = 47) :
    parseReaddirLineStrict (k :: 32 :: (sz ++ 32 :: name)) = ReaddirLineRes.malformed := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: name) = some (sz, name) := by
    have haux : ∀ (acc s : List UInt8), (∀ b ∈ s, b ≠ 32) →
        splitAtSpaceRev acc (s ++ 32 :: name) = some (acc.reverse ++ s, name) := by
      intro acc s hs
      induction s generalizing acc with
      | nil => simp [splitAtSpaceRev, u8Eq_eq_decide, revAcc_eq]
      | cons b bs ih =>
        have hb : b ≠ 32 := hs b (List.mem_cons_self ..)
        have hbs : ∀ x ∈ bs, x ≠ 32 := fun x hx => hs x (List.mem_cons_of_mem b hx)
        simp only [List.cons_append, splitAtSpaceRev, u8Eq_eq_decide, hb, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [ih (b :: acc) hbs]
        simp [List.reverse_cons, List.append_assoc]
    simpa using haux [] sz hszNoSp
  have hNotDot : bytesEq name [46] = false := by
    cases h : bytesEq name [46] with
    | false => rfl
    | true =>
      have heq := (bytesEq_iff name [46]).mp h
      subst heq
      rcases hUnsafe with ⟨b, hb, hbad⟩
      simp only [List.mem_singleton] at hb
      subst hb
      have h46 : (46 : UInt8).toNat = 46 := rfl
      rcases hbad with h1 | h2 | h3 | h4 <;> omega
  have hNotDotDot : bytesEq name [46, 46] = false := by
    cases h : bytesEq name [46, 46] with
    | false => rfl
    | true =>
      have heq := (bytesEq_iff name [46, 46]).mp h
      subst heq
      rcases hUnsafe with ⟨b, hb, hbad⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      have h46 : (46 : UInt8).toNat = 46 := rfl
      rcases hb with rfl | rfl <;> (rcases hbad with h1 | h2 | h3 | h4 <;> omega)
  have hInv : validChildName name = false := by
    cases hv : validChildName name with
    | false => rfl
    | true =>
      rcases hUnsafe with ⟨b, hb, hbad⟩
      have ⟨hlo, hhi, h92, h47⟩ := validChildName_no_forbidden name hv b hb
      rcases hbad with h1 | h2 | h3 | h4 <;> omega
  unfold parseReaddirLineStrict
  by_cases hD : k = 68
  · subst hD
    simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp]
    cases sz with
    | nil => rfl
    | cons _ _ =>
      cases name with
      | nil => rfl
      | cons _ _ => simp [hNotDot, hNotDotDot, hInv]
  · by_cases hF : k = 70
    · subst hF
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ =>
        cases name with
        | nil => rfl
        | cons _ _ => simp [hInv]
    · simp [u8Eq_eq_decide, hD, hF]

/-- **Malformed `readdir` fail-closed theorem (`runFsRmrDyn_malformed_readdir_fails_closed`):**
if ANY line in a `readdir` response is malformed (unknown kind, bad syntax, trailing `\r`,
or unsafe child name), `parseReaddirPayloadStrict` returns `none` and `runFsRmrDyn` fails
closed immediately with `log 709 errInval 0 (RmrState.done errInval)` without unlinking any
file or directory in that listing. -/
theorem runFsRmrDyn_malformed_readdir_fails_closed (rootPath dirPath : List UInt8)
    (depth nodesVisited filesDel dirsDel sz mtime info : UInt64)
    (data : ByteArray) (work : List RmrItem)
    (hBad : parseReaddirPayloadStrict data.data.toList = none) :
    runFsRmrDyn
      (RmrState.waitReaddirResp rootPath depth dirPath nodesVisited filesDel dirsDel work)
      (ConsoleFsEvent.okReply (FsResp.okBytes sz mtime data) info) =
        ConsoleFsStep.log 709 errInval 0 (RmrState.done errInval) := by
  simp [runFsRmrDyn, hBad]

/-- **Node-cap fail-closed theorem (`runFsRmrDyn_node_cap_fails_closed`):** whenever a strictly
parsed `readdir` response would push `nodesVisited + rawEntries.length > maxRmrNodes` (`256`),
`runFsRmrDyn` immediately fails closed BEFORE sorting with
`log 709 errNoMem 0 (RmrState.done errNoMem)` (zero `UInt64` overflow/wraparound). -/
theorem runFsRmrDyn_node_cap_fails_closed (rootPath dirPath : List UInt8)
    (depth nodesVisited filesDel dirsDel sz mtime info : UInt64)
    (data : ByteArray) (work : List RmrItem) (rawEntries : List RmrEntry)
    (hParsed : parseReaddirPayloadStrict data.data.toList = some rawEntries)
    (hExceed : maxRmrNodes.toNat < nodesVisited.toNat + rawEntries.length) :
    runFsRmrDyn
      (RmrState.waitReaddirResp rootPath depth dirPath nodesVisited filesDel dirsDel work)
      (ConsoleFsEvent.okReply (FsResp.okBytes sz mtime data) info) =
        ConsoleFsStep.log 709 errNoMem 0 (RmrState.done errNoMem) := by
  dsimp only [runFsRmrDyn]
  rw [hParsed]
  dsimp only
  rw [u64LeCap_eq_decide nodesVisited maxRmrNodes (by decide)]
  by_cases hle : nodesVisited.toNat ≤ maxRmrNodes.toNat
  · simp only [hle, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hle64 : nodesVisited ≤ maxRmrNodes := UInt64.le_iff_toNat_le.mpr hle
    have hrem : (maxRmrNodes - nodesVisited).toNat = maxRmrNodes.toNat - nodesVisited.toNat :=
      UInt64.toNat_sub_of_le maxRmrNodes nodesVisited hle64
    have hex : listLenExceed (maxRmrNodes - nodesVisited) rawEntries = true := by
      rw [listLenExceed_iff, hrem]
      omega
    simp [hex]
  · simp [hle]

/-- **FS error fail-closed theorem (`runFsRmrDyn_fs_err_fails_closed`):** receiving
`FsResp.err e` (e.g. `EACCES = 13` on a read-only `DirCap`, or `ENOENT = 2`) in ANY
response-awaiting state immediately logs `tag=709 v0=e v1=0` and transitions to
`RmrState.done e`, which exits `e`. -/
theorem runFsRmrDyn_fs_err_fails_closed (pathBytes rootPath dirPath : List UInt8)
    (depth nodesVisited filesDel dirsDel e info : UInt64) (work : List RmrItem) :
    runFsRmrDyn (RmrState.waitStatResp pathBytes)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
        ConsoleFsStep.log 709 e 0 (RmrState.done e) ∧
    runFsRmrDyn (RmrState.waitSingleUnlinkResp rootPath)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
        ConsoleFsStep.log 709 e 0 (RmrState.done e) ∧
    runFsRmrDyn (RmrState.waitReaddirResp rootPath depth dirPath nodesVisited filesDel dirsDel work)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
        ConsoleFsStep.log 709 e 0 (RmrState.done e) ∧
    runFsRmrDyn (RmrState.waitDelFileResp rootPath nodesVisited filesDel dirsDel work)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
        ConsoleFsStep.log 709 e 0 (RmrState.done e) ∧
    runFsRmrDyn (RmrState.waitDelDirResp rootPath nodesVisited filesDel dirsDel work)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
        ConsoleFsStep.log 709 e 0 (RmrState.done e) ∧
    (∀ ev, runFsRmrDyn (RmrState.done e) ev = ConsoleFsStep.exit e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **Unknown `stat` kind fail-closed theorem (`runFsRmrDyn_unknown_kind_fails_closed`):**
if `stat` returns any `kind` other than `kindFile` (`1`) or `kindDir` (`2`) (such as `0`
for symlinks/special nodes), `runFsRmrDyn` logs `tag=709 v0=errInval v1=0` and transitions to
`RmrState.done errInval` (exiting `22`) without issuing any unlink/rmdir/readdir RPC. -/
theorem runFsRmrDyn_unknown_kind_fails_closed (pathBytes : List UInt8)
    (kind sz mtime info : UInt64)
    (hNotFile : kind ≠ kindFile) (hNotDir : kind ≠ kindDir) :
    runFsRmrDyn (RmrState.waitStatResp pathBytes)
      (ConsoleFsEvent.okReply (FsResp.okStat kind sz mtime) info) =
        ConsoleFsStep.log 709 errInval 0 (RmrState.done errInval) ∧
    (∀ ev, runFsRmrDyn (RmrState.done errInval) ev = ConsoleFsStep.exit errInval) := by
  have hf : u64Eq kind kindFile = false := by rw [u64Eq_eq_decide]; simp [hNotFile]
  have hd : u64Eq kind kindDir = false := by rw [u64Eq_eq_decide]; simp [hNotDir]
  exact ⟨by simp [runFsRmrDyn, hf, hd], fun _ => rfl⟩

end IxOS.Util.Rmr
