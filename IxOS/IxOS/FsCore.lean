import IxOS.FsAbi

/-!
# `IxOS.FsCore` — Pure-Ix Path Confinement, Capability Mount Table, Page Cache & In-Memory VFS

Provides the verified pure-functional core shared by all 100% pure-Ix IxOS filesystem actors
(`IxOS.FsServer`) and formally certified by `IxOS.FsProof`:

1. **Strict Path Validation & Prefix Confinement (`isValidRelBytes`, `resolveUnderPrefix`):**
   Exact byte-for-byte parity with `fs_resolve_under_prefix` in `IxOS/demos/linux_fs_sip.c`.
   Rejects empty/dot/dot-dot components, leading/trailing `'/'`, `"//"`, `'\\'`, control bytes
   (`< 0x20`), non-ASCII bytes (`>= 128`), and oversized paths (`> 250` relative / `>= 256` total).
2. **Capability Mount Table (`MountCap`, `mintAttenuatedCap`):**
   Bounded 32-slot capability table enforcing monotonic RO/RW attenuation (`canMutate`),
   root-only shutdown (`canQuit`), non-root child minting (`isRoot := false`), and strict
   subtree prefix confinement.
3. **Bounded Zero-Copy `PF_R` Page Cache (`PageCacheEntry`, `lookupCache`, `insertCache`):**
   Bounded 16-entry cache keyed by `(hostPath, offset, reqLen, fileSize, mtime)` with exact
   path invalidation (`invalidatePath`) and full flush (`invalidateAll`).
4. **Pure-Ix In-Memory Capability VFS (`MemFsTree`, `memFsDispatch`):**
   Complete zero-syscall POSIX-like in-memory tree supporting `stat`, `read`, `write`
   (atomic, truncate, create, and positional `pwrite` splicing), deterministic lexicographically
   sorted `readdir`, `mkdir`, `unlink`/`rmdir`, and `rename` (including subtree prefix rewrite).

All runtime definitions stay strictly inside the zero-`NatLib` `IxCC` pure-`Init` subset
(`UInt64`, `UInt8`, `u8Eq`, `u64Eq`, `u64Lt`, `bytesEq`, `bytesLt`, `strEq`, and structural
recursion on `List`).
-/

set_option autoImplicit false

namespace IxOS.FsCore

open IxOS.Fs IxOS.Abi IxOS.FsAbi

/-! ## 1. Strict Path Validation & Prefix Confinement -/

/-- Printable ASCII path byte predicate: rejects control bytes (`< 0x20`, including NUL),
backslash `'\\'` (`0x5C`), and non-ASCII bytes (`>= 128`, guaranteeing `strOfBytes` is an exact
identity on validated paths). -/
def isAllowedPathByte (b : UInt8) : Bool :=
  !u64Lt b.toUInt64 0x20 && !u8Eq b 0x5C && u64Lt b.toUInt64 128

/-- Validate a single reversed path component: rejects empty `""`, `"."`, and `".."`. -/
def checkCompBytes (compRev : List UInt8) : Bool :=
  match compRev with
  | [] => false
  | [b0] => !u8Eq b0 46
  | [b0, b1] => !(u8Eq b0 46 && u8Eq b1 46)
  | _ => true

/-- Tail-recursive validator scanning relative path bytes with a `UInt64` length counter. -/
def isValidRelBytesGo (len : UInt64) (compRev : List UInt8) : List UInt8 → Bool
  | [] => checkCompBytes compRev
  | b :: rest =>
    if !u64Lt len 250 || !isAllowedPathByte b then
      false
    else if u8Eq b 47 then
      if checkCompBytes compRev then
        isValidRelBytesGo (len + 1) [] rest
      else
        false
    else
      isValidRelBytesGo (len + 1) (b :: compRev) rest

/-- Validate a non-trivial relative path byte sequence: rejects empty `[]`, leading `'/'`,
trailing `'/'`, `"//"`, `"."` or `".."` components, disallowed bytes, and lengths exceeding
250 bytes (exact parity with `fs_resolve_under_prefix` in `linux_fs_sip.c`). -/
def isValidRelBytes (rel : List UInt8) : Bool :=
  isValidRelBytesGo 0 [] rel

/-- Check whether a byte list is empty `[]` or `"."` `[46]`. -/
def isEmptyOrDotBytes (bs : List UInt8) : Bool :=
  match bs with
  | [] => true
  | [b] => u8Eq b 46
  | _ => false

/-- Strictly validate `relBytes` and resolve it beneath `prefixBytes`.
- Empty `[]` or `"."` `[46]` resolves to `"[46]"` (`"."`) when `prefixBytes` is empty, or
  `prefixBytes` itself when non-empty and `< 256` bytes.
- Any other `relBytes` must satisfy `isValidRelBytes` and fit within `< 256` total bytes
  (`prefixBytes` joined by `'/'` when `prefixBytes` is non-empty). -/
def resolveUnderPrefixBytes (prefixBytes relBytes : List UInt8) : Option (List UInt8) :=
  if isEmptyOrDotBytes relBytes then
    match prefixBytes with
    | [] => some [46]
    | _ :: _ =>
      if u64Lt (listLenU64 prefixBytes) 256 then some prefixBytes else none
  else if !isValidRelBytes relBytes then
    none
  else
    match prefixBytes with
    | [] =>
      if u64Lt (listLenU64 relBytes) 256 then some relBytes else none
    | _ :: _ =>
      let plen := listLenU64 prefixBytes
      let rlen := listLenU64 relBytes
      if u64Lt plen 256 && u64Lt (plen + 1 + rlen) 256 then
        some (listApp prefixBytes (47 :: relBytes))
      else
        none

/-- Strictly validate and resolve `relStr` beneath capability prefix `prefixStr`. -/
def resolveUnderPrefix (prefixStr relStr : String) : Option String :=
  match resolveUnderPrefixBytes (bytesOfStr prefixStr) (bytesOfStr relStr) with
  | none => none
  | some bs => some (strOfBytes bs)

/-- Normalize a resolved host path into a stored `MountCap.prefix` (`"."` becomes `""`). -/
def normalizePrefix (hostPath : String) : String :=
  if strEq hostPath "." then "" else hostPath

/-! ## 2. Capability Mount Table (`MountCap`) & Monotonic Attenuation -/

/-- Maximum number of simultaneously active client `MountCap` handles. -/
def maxMountCaps : UInt64 := 32

/-- Per-client attenuated directory capability tracked by the FS SIP. -/
structure MountCap where
  reqCid   : UInt64
  respCid  : UInt64
  writable : Bool
  isRoot   : Bool
  «prefix» : String

/-- Construct the initial root `MountCap` spanning the entire mount (`prefix = ""`). -/
def rootMountCap (reqCid respCid : UInt64) (writable : Bool := true) : MountCap :=
  { reqCid := reqCid, respCid := respCid, writable := writable, isRoot := true, «prefix» := "" }

/-- Look up an active `MountCap` by its request channel ID. -/
def findCapByReq (caps : List MountCap) (reqCid : UInt64) : Option MountCap :=
  match caps with
  | [] => none
  | c :: rest =>
    if u64Eq c.reqCid reqCid then some c
    else findCapByReq rest reqCid

/-- Remove every `MountCap` matching `reqCid` (e.g. on peer EOF `-104`). -/
def removeCapByReq (caps : List MountCap) (reqCid : UInt64) : List MountCap :=
  match caps with
  | [] => []
  | c :: rest =>
    if u64Eq c.reqCid reqCid then removeCapByReq rest reqCid
    else c :: removeCapByReq rest reqCid

/-- Extract the active request channel IDs for `FsServerStep.recvAnyChan`. -/
def watchCids : List MountCap → List UInt64
  | [] => []
  | c :: rest => c.reqCid :: watchCids rest

/-- Whether `cap` authorizes mutating filesystem operations (`write`, `mkdir`, `unlink`, `rename`). -/
def canMutate (cap : MountCap) : Bool :=
  cap.writable

/-- Whether `cap` authorizes shutting down the FS SIP (`FsReq.quit`). -/
def canQuit (cap : MountCap) : Bool :=
  cap.isRoot

/-- Mint an attenuated child `MountCap` beneath `parent` for `relPath`:
- Enforces monotonic RO/RW attenuation (read-only parent cannot mint writable child: `errAcces`).
- Enforces bounded table capacity (`< maxMountCaps`, else `errMFile`).
- Enforces strict subtree prefix confinement via `resolveUnderPrefix` (else `errAcces`).
- Always marks the child `isRoot := false`. -/
def mintAttenuatedCap (caps : List MountCap) (parent : MountCap) (relPath : String)
    (wantWritable : Bool) (subReqCid subRespCid : UInt64) : Except UInt64 MountCap :=
  if wantWritable && !parent.writable then
    Except.error errAcces
  else if !(u64Lt (listLenU64 caps) maxMountCaps) then
    Except.error errMFile
  else
    match resolveUnderPrefix parent.prefix relPath with
    | none => Except.error errAcces
    | some hpath =>
      Except.ok
        { reqCid   := subReqCid
          respCid  := subRespCid
          writable := wantWritable
          isRoot   := false
          «prefix» := normalizePrefix hpath }

/-- Prepend a newly minted `MountCap` to the active capability table. -/
def addCap (caps : List MountCap) (cap : MountCap) : List MountCap :=
  cap :: caps

/-! ## 3. Bounded Zero-Copy `PF_R` Page Cache (`PageCacheEntry`) -/

/-- Maximum number of cached `PF_R` `FsResp` entries held by the FS SIP. -/
def maxPageCache : UInt64 := 16

/-- Cached `PF_R` read response keyed by canonical host path, range, file size, and mtime. -/
structure PageCacheEntry where
  hostPath : String
  offset   : UInt64
  reqLen   : UInt64
  fileSize : UInt64
  mtime    : UInt64
  resp     : FsResp

/-- Exact cache key match against `(hostPath, offset, reqLen, fileSize, mtime)`. -/
def entryMatches (e : PageCacheEntry) (hostPath : String)
    (offset reqLen fileSize mtime : UInt64) : Bool :=
  u64Eq e.offset offset &&
  u64Eq e.reqLen reqLen &&
  u64Eq e.fileSize fileSize &&
  u64Eq e.mtime mtime &&
  strEq e.hostPath hostPath

/-- Look up a matching `PF_R` cached response. -/
def lookupCache (cache : List PageCacheEntry) (hostPath : String)
    (offset reqLen fileSize mtime : UInt64) : Option FsResp :=
  match cache with
  | [] => none
  | e :: rest =>
    if entryMatches e hostPath offset reqLen fileSize mtime then
      some e.resp
    else
      lookupCache rest hostPath offset reqLen fileSize mtime

/-- Tail-recursive reverse-take of at most `n` elements using a `UInt64` counter (zero `NatLib`). -/
def takeU64Rev {α : Type} (n : UInt64) (acc : List α) : List α → List α
  | [] => acc
  | x :: xs =>
    if u64Eq n 0 then acc
    else takeU64Rev (n - 1) (x :: acc) xs

/-- Take at most `n` leading elements of `xs` (O(N) tail-recursive, zero `NatLib`). -/
def takeU64 {α : Type} (n : UInt64) (xs : List α) : List α :=
  revAcc [] (takeU64Rev n [] xs)

/-- Drop up to `n` leading elements of `xs` (O(N) tail-recursive, zero `NatLib`). -/
def dropU64 {α : Type} (n : UInt64) : List α → List α
  | [] => []
  | x :: xs =>
    if u64Eq n 0 then x :: xs
    else dropU64 (n - 1) xs

/-- Insert `entry` at the head of `cache` and bound length to at most `maxCap` entries. -/
def insertCache (maxCap : UInt64) (cache : List PageCacheEntry)
    (entry : PageCacheEntry) : List PageCacheEntry :=
  takeU64 maxCap (entry :: cache)

/-- Invalidate every cached entry whose `hostPath` matches `hostPath`. -/
def invalidatePath (cache : List PageCacheEntry) (hostPath : String) : List PageCacheEntry :=
  match cache with
  | [] => []
  | e :: rest =>
    if strEq e.hostPath hostPath then invalidatePath rest hostPath
    else e :: invalidatePath rest hostPath

/-- Drop all entries from the page cache. -/
def invalidateAll (_cache : List PageCacheEntry) : List PageCacheEntry :=
  []

/-! ## 4. Full Pure-Ix In-Memory Capability VFS (`MemFsTree`) -/

/-- Node stored inside the pure-Ix in-memory capability VFS. -/
inductive MemNode where
  | file (mtime : UInt64) (data : ByteArray)
  | dir  (mtime : UInt64)

/-- Named entry in `MemFsTree` (`path` is relative to root, without leading/trailing `'/'`). -/
structure MemEntry where
  path : String
  node : MemNode

/-- Pure-Ix in-memory capability filesystem state.
Root `"."` is an implicit directory (`mtime = 1`). -/
structure MemFsTree where
  nextTick : UInt64
  entries  : List MemEntry

/-- Empty in-memory VFS containing only the implicit root directory `"."`. -/
def emptyMemTree : MemFsTree :=
  { nextTick := 2, entries := [] }

/-- Default overlay/mock tree matching `mock_fs_main` in `linux_fs_demo_sips.c`
(`hello.txt` = `"from-overlay-mock-fs!"`, `mtime = 1`). -/
def initialMockTree : MemFsTree :=
  { nextTick := 2
    entries  := [{ path := "hello.txt"
                   node := MemNode.file 1 "from-overlay-mock-fs!".toByteArray }] }

/-- Scan reversed path bytes for the last `'/'` (`47`), returning `(parentBytes, childBytes)`. -/
def splitLastSlashRev (childAcc : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 47 then some (listRev rest, childAcc)
    else splitLastSlashRev (b :: childAcc) rest

/-- Split a normalized host path into `(parentDir, childName)`.
`"hello.txt"` yields `(".", "hello.txt")`; `"alice/src/hello.txt"` yields
`("alice/src", "hello.txt")`. -/
def splitParentChild (hostPath : String) : String × String :=
  match splitLastSlashRev [] (listRev (bytesOfStr hostPath)) with
  | none => (".", hostPath)
  | some (parentBytes, childBytes) =>
    match parentBytes with
    | [] => (".", strOfBytes childBytes)
    | _ :: _ => (strOfBytes parentBytes, strOfBytes childBytes)

/-- Test whether `target` byte occurs in a byte list (zero `NatLib`). -/
def containsByte (target : UInt8) : List UInt8 → Bool
  | [] => false
  | b :: rest => if u8Eq b target then true else containsByte target rest

/-- Strip byte prefix `pfx` from `bs`, returning the remaining suffix if `pfx` matches. -/
def stripPrefixBytes : List UInt8 → List UInt8 → Option (List UInt8)
  | [], ys => some ys
  | _ :: _, [] => none
  | a :: xs, b :: ys =>
    if u8Eq a b then stripPrefixBytes xs ys else none

/-- Return `some childName` iff `entryPath` is a direct child of `dirPath`
(for `dirPath = "."`, any non-empty `entryPath` containing no `'/'`; for `dirPath = "a/b"`,
any `entryPath = "a/b/" ++ name` where `name` is non-empty and contains no `'/'`). -/
def hasDirectParent (dirPath entryPath : String) : Option String :=
  let eb := bytesOfStr entryPath
  if strEq dirPath "." then
    match eb with
    | [] => none
    | _ :: _ =>
      if containsByte 47 eb then none
      else some entryPath
  else
    match stripPrefixBytes (bytesOfStr dirPath) eb with
    | some (b :: rest) =>
      if u8Eq b 47 then
        match rest with
        | [] => none
        | _ :: _ =>
          if containsByte 47 rest then none
          else some (strOfBytes rest)
      else
        none
    | _ => none

/-- True iff `entryPath` starts with `dirPath ++ "/"`. -/
def isStrictSubpathOf (dirPath entryPath : String) : Bool :=
  match stripPrefixBytes (bytesOfStr dirPath) (bytesOfStr entryPath) with
  | some (b :: _) => u8Eq b 47
  | _ => false

/-- Look up a node by exact host path in `entries`. -/
def findMemEntry (entries : List MemEntry) (hostPath : String) : Option MemNode :=
  match entries with
  | [] => none
  | e :: rest =>
    if strEq e.path hostPath then some e.node
    else findMemEntry rest hostPath

/-- Remove all entries matching `hostPath`. -/
def removeMemEntry (entries : List MemEntry) (hostPath : String) : List MemEntry :=
  match entries with
  | [] => []
  | e :: rest =>
    if strEq e.path hostPath then removeMemEntry rest hostPath
    else e :: removeMemEntry rest hostPath

/-- Insert or replace the entry at `hostPath` without creating duplicates. -/
def upsertMemEntry (entries : List MemEntry) (hostPath : String) (node : MemNode) : List MemEntry :=
  { path := hostPath, node := node } :: removeMemEntry entries hostPath

/-- Verify that the parent directory of `hostPath` exists and is a directory;
returns `none` on success or `some errNoEnt` / `some errNotDir` on failure. -/
def checkParentDir (tree : MemFsTree) (hostPath : String) : Option UInt64 :=
  let (parentPath, _) := splitParentChild hostPath
  if strEq parentPath "." then
    none
  else
    match findMemEntry tree.entries parentPath with
    | none => some errNoEnt
    | some (MemNode.dir _) => none
    | some (MemNode.file _ _) => some errNotDir

/-- Tail-recursive zero-byte generator using `u64_sub_one_lt` (zero `NatLib`). -/
def repeatZeroBytesGo (rem : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 => repeatZeroBytesGo (rem - 1) (0 :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Generate `n` zero bytes (`0x00`) for sparse/offset write padding. -/
def repeatZeroBytes (n : UInt64) : List UInt8 :=
  repeatZeroBytesGo n []

/-- Splice `newBytes` into `oldBytes` at byte `offset`, zero-padding any gap when
`offset > oldBytes.length` and preserving trailing bytes past `offset + newBytes.length`. -/
def spliceBytes (oldBytes newBytes : List UInt8) (offset : UInt64) : List UInt8 :=
  let oldLen := listLenU64 oldBytes
  if u64Lt oldLen offset then
    listApp oldBytes (listApp (repeatZeroBytes (offset - oldLen)) newBytes)
  else
    let newLen := listLenU64 newBytes
    let prefixPart := takeU64 offset oldBytes
    let suffixPart := dropU64 newLen (dropU64 offset oldBytes)
    listApp prefixPart (listApp newBytes suffixPart)

/-- Stat a host path in `MemFsTree` (implicit root `"."` is a dir with `mtime = 1`). -/
def memStat (tree : MemFsTree) (hostPath : String) : FsResp :=
  if strEq hostPath "." then
    FsResp.okStat kindDir 0 1
  else
    match findMemEntry tree.entries hostPath with
    | none => FsResp.err errNoEnt
    | some (MemNode.dir mtime) => FsResp.okStat kindDir 0 mtime
    | some (MemNode.file mtime data) => FsResp.okStat kindFile (byteArrayLenU64 data) mtime

/-- Read slice `[offset .. offset + want)` from a file in `MemFsTree`, clamping `want` to
`maxChunkBytes` when `len == 0` or `len > maxChunkBytes`. -/
def memRead (tree : MemFsTree) (hostPath : String) (offset len : UInt64) : FsResp :=
  if strEq hostPath "." then
    FsResp.err errIsDir
  else
    match findMemEntry tree.entries hostPath with
    | none => FsResp.err errNoEnt
    | some (MemNode.dir _) => FsResp.err errIsDir
    | some (MemNode.file mtime data) =>
      let rawBytes := listOfByteArray data
      let totalSize := listLenU64 rawBytes
      let want :=
        if u64Eq len 0 || u64Lt maxChunkBytes len then maxChunkBytes else len
      let slice := takeU64 want (dropU64 offset rawBytes)
      FsResp.okBytes totalSize mtime (byteArrayOfList slice)

/-- Write `data` to `hostPath` in `MemFsTree` honoring `openAtomic`, `openTrunc`, `openCreate`,
and positional `pwrite` splicing. Updates `mtime := tree.nextTick` and increments `nextTick`. -/
def memWrite (tree : MemFsTree) (hostPath : String) (offset flags : UInt64)
    (data : ByteArray) : MemFsTree × FsResp :=
  if strEq hostPath "." then
    (tree, FsResp.err errIsDir)
  else
    match checkParentDir tree hostPath with
    | some e => (tree, FsResp.err e)
    | none =>
      let existing := findMemEntry tree.entries hostPath
      match existing with
      | some (MemNode.dir _) => (tree, FsResp.err errIsDir)
      | _ =>
        let isAtomic := !u64Eq (flags &&& openAtomic) 0
        let isTrunc := !u64Eq (flags &&& openTrunc) 0
        let isCreate := !u64Eq (flags &&& openCreate) 0
        let written := byteArrayLenU64 data
        let mkUpdated (finalBA : ByteArray) : MemFsTree × FsResp :=
          let entries' := upsertMemEntry tree.entries hostPath (MemNode.file tree.nextTick finalBA)
          ({ nextTick := tree.nextTick + 1, entries := entries' }, FsResp.okWrite written)
        if isAtomic then
          mkUpdated data
        else if isTrunc then
          if u64Eq offset 0 then
            mkUpdated data
          else
            mkUpdated (byteArrayOfList (listApp (repeatZeroBytes offset) (listOfByteArray data)))
        else
          match existing with
          | none =>
            if isCreate then
              if u64Eq offset 0 then
                mkUpdated data
              else
                mkUpdated (byteArrayOfList (listApp (repeatZeroBytes offset) (listOfByteArray data)))
            else
              (tree, FsResp.err errNoEnt)
          | some (MemNode.file _ oldData) =>
            let spliced := spliceBytes (listOfByteArray oldData) (listOfByteArray data) offset
            mkUpdated (byteArrayOfList spliced)
          | some (MemNode.dir _) =>
            (tree, FsResp.err errIsDir)

/-- Direct child entry collected for deterministic `memReaddir` sorting & formatting. -/
structure DirListingItem where
  kindByte  : UInt8
  size      : UInt64
  nameBytes : List UInt8

/-- Insert one directory listing entry into a `bytesLt`-sorted list. -/
def insertDirEntry (item : DirListingItem) : List DirListingItem → List DirListingItem
  | [] => [item]
  | x :: xs =>
    if bytesLt item.nameBytes x.nameBytes then
      item :: x :: xs
    else
      x :: insertDirEntry item xs

/-- Deterministically sort directory entries in ascending lexicographic byte order (`bytesLt`). -/
def sortDirEntries : List DirListingItem → List DirListingItem
  | [] => []
  | x :: xs => insertDirEntry x (sortDirEntries xs)

/-- Collect direct children of `dirPath` from `entries`. -/
def collectDirEntries (dirPath : String) : List MemEntry → List DirListingItem
  | [] => []
  | e :: rest =>
    match hasDirectParent dirPath e.path with
    | none => collectDirEntries dirPath rest
    | some childName =>
      let item : DirListingItem :=
        match e.node with
        | MemNode.dir _ =>
          { kindByte := 68, size := 0, nameBytes := bytesOfStr childName }
        | MemNode.file _ data =>
          { kindByte := 70, size := byteArrayLenU64 data, nameBytes := bytesOfStr childName }
      item :: collectDirEntries dirPath rest

/-- Format one directory entry line as `"<F|D> <decSize> <name>\n"`. -/
def formatDirEntry (item : DirListingItem) : List UInt8 :=
  item.kindByte :: 32 :: listApp (u64ToDecBytes item.size) (32 :: listApp item.nameBytes [10])

/-- Tail-recursive concatenation of formatted directory entry lines. -/
def formatDirEntriesRev (acc : List UInt8) : List DirListingItem → List UInt8
  | [] => revAcc [] acc
  | item :: rest =>
    formatDirEntriesRev (revAcc acc (formatDirEntry item)) rest

/-- Format a sorted directory listing into raw bytes. -/
def formatDirEntries (items : List DirListingItem) : List UInt8 :=
  formatDirEntriesRev [] items

/-- Read a deterministically sorted directory listing from `MemFsTree`. -/
def memReaddir (tree : MemFsTree) (hostPath : String) : FsResp :=
  let dirErr : Option UInt64 :=
    if strEq hostPath "." then
      none
    else
      match findMemEntry tree.entries hostPath with
      | none => some errNoEnt
      | some (MemNode.dir _) => none
      | some (MemNode.file _ _) => some errNotDir
  match dirErr with
  | some e => FsResp.err e
  | none =>
    let items := sortDirEntries (collectDirEntries hostPath tree.entries)
    let formatted := formatDirEntries items
    FsResp.okBytes (listLenU64 formatted) 0 (byteArrayOfList formatted)

/-- Create a new directory at `hostPath` in `MemFsTree`. -/
def memMkdir (tree : MemFsTree) (hostPath : String) : MemFsTree × FsResp :=
  if strEq hostPath "." then
    (tree, FsResp.err errExist)
  else
    match findMemEntry tree.entries hostPath with
    | some _ => (tree, FsResp.err errExist)
    | none =>
      match checkParentDir tree hostPath with
      | some e => (tree, FsResp.err e)
      | none =>
        let entries' := upsertMemEntry tree.entries hostPath (MemNode.dir tree.nextTick)
        ({ nextTick := tree.nextTick + 1, entries := entries' }, FsResp.okUnit 0)

/-- Test whether any entry in `entries` is a strict subpath beneath `dirPath`. -/
def hasAnySubpath (dirPath : String) : List MemEntry → Bool
  | [] => false
  | e :: rest =>
    if isStrictSubpathOf dirPath e.path then true
    else hasAnySubpath dirPath rest

/-- Unlink a file (`isDir == 0`) or remove an empty directory (`isDir != 0`) in `MemFsTree`. -/
def memUnlink (tree : MemFsTree) (hostPath : String) (isDir : UInt64) : MemFsTree × FsResp :=
  if strEq hostPath "." then
    (tree, FsResp.err errInval)
  else
    match findMemEntry tree.entries hostPath with
    | none => (tree, FsResp.err errNoEnt)
    | some (MemNode.file _ _) =>
      if u64Eq isDir 0 then
        let entries' := removeMemEntry tree.entries hostPath
        ({ nextTick := tree.nextTick + 1, entries := entries' }, FsResp.okUnit 0)
      else
        (tree, FsResp.err errNotDir)
    | some (MemNode.dir _) =>
      if u64Eq isDir 0 then
        (tree, FsResp.err errIsDir)
      else if hasAnySubpath hostPath tree.entries then
        (tree, FsResp.err errNotEmpty)
      else
        let entries' := removeMemEntry tree.entries hostPath
        ({ nextTick := tree.nextTick + 1, entries := entries' }, FsResp.okUnit 0)

/-- Rewrite a single file entry's path from `oldPath` to `newPath`. -/
def renameFileEntries (oldPath newPath : String) : List MemEntry → List MemEntry
  | [] => []
  | e :: rest =>
    if strEq e.path oldPath then
      { path := newPath, node := e.node } :: renameFileEntries oldPath newPath rest
    else
      e :: renameFileEntries oldPath newPath rest

/-- Rewrite a directory entry at `oldPath` and all of its descendants `oldPath ++ "/..."`
to `newPath` and `newPath ++ "/..."`. -/
def renameDirEntries (oldPath newPath : String) (oldBytes newBytes : List UInt8) :
    List MemEntry → List MemEntry
  | [] => []
  | e :: rest =>
    let e' : MemEntry :=
      if strEq e.path oldPath then
        { path := newPath, node := e.node }
      else
        match stripPrefixBytes oldBytes (bytesOfStr e.path) with
        | some (b :: suffix) =>
          if u8Eq b 47 then
            { path := strOfBytes (listApp newBytes (47 :: suffix)), node := e.node }
          else
            e
        | _ => e
    e' :: renameDirEntries oldPath newPath oldBytes newBytes rest

/-- Atomically rename a file or directory (rewriting descendant prefixes) in `MemFsTree`. -/
def memRename (tree : MemFsTree) (oldPath newPath : String) : MemFsTree × FsResp :=
  if strEq oldPath "." || strEq newPath "." then
    (tree, FsResp.err errInval)
  else
    match findMemEntry tree.entries oldPath with
    | none => (tree, FsResp.err errNoEnt)
    | some srcNode =>
      if strEq oldPath newPath then
        (tree, FsResp.okUnit 0)
      else if isStrictSubpathOf oldPath newPath then
        (tree, FsResp.err errInval)
      else
        match checkParentDir tree newPath with
        | some e => (tree, FsResp.err e)
        | none =>
          match srcNode with
          | MemNode.file _ _ =>
            match findMemEntry tree.entries newPath with
            | some (MemNode.dir _) => (tree, FsResp.err errIsDir)
            | _ =>
              let pruned := removeMemEntry tree.entries newPath
              let renamed := renameFileEntries oldPath newPath pruned
              ({ nextTick := tree.nextTick + 1, entries := renamed }, FsResp.okUnit 0)
          | MemNode.dir _ =>
            match findMemEntry tree.entries newPath with
            | some (MemNode.file _ _) => (tree, FsResp.err errNotDir)
            | some (MemNode.dir _) =>
              if hasAnySubpath newPath tree.entries then
                (tree, FsResp.err errNotEmpty)
              else
                let pruned := removeMemEntry tree.entries newPath
                let renamed :=
                  renameDirEntries oldPath newPath (bytesOfStr oldPath) (bytesOfStr newPath) pruned
                ({ nextTick := tree.nextTick + 1, entries := renamed }, FsResp.okUnit 0)
            | none =>
              let renamed :=
                renameDirEntries oldPath newPath (bytesOfStr oldPath) (bytesOfStr newPath)
                  tree.entries
              ({ nextTick := tree.nextTick + 1, entries := renamed }, FsResp.okUnit 0)

/-- Pure capability-checked dispatcher for `MemFsTree` enforcing `canMutate`, `canQuit`,
and strict `resolveUnderPrefix` confinement across every `FsReq` operation. -/
def memFsDispatch (tree : MemFsTree) (cap : MountCap) (req : FsReq) : MemFsTree × FsResp :=
  match req with
  | FsReq.stat path =>
    match resolveUnderPrefix cap.prefix path with
    | none => (tree, FsResp.err errAcces)
    | some hpath => (tree, memStat tree hpath)
  | FsReq.read path offset len =>
    match resolveUnderPrefix cap.prefix path with
    | none => (tree, FsResp.err errAcces)
    | some hpath => (tree, memRead tree hpath offset len)
  | FsReq.write path offset flags data =>
    if !canMutate cap then
      (tree, FsResp.err errAcces)
    else
      match resolveUnderPrefix cap.prefix path with
      | none => (tree, FsResp.err errAcces)
      | some hpath => memWrite tree hpath offset flags data
  | FsReq.readdir path =>
    match resolveUnderPrefix cap.prefix path with
    | none => (tree, FsResp.err errAcces)
    | some hpath => (tree, memReaddir tree hpath)
  | FsReq.mkdir path =>
    if !canMutate cap then
      (tree, FsResp.err errAcces)
    else
      match resolveUnderPrefix cap.prefix path with
      | none => (tree, FsResp.err errAcces)
      | some hpath => memMkdir tree hpath
  | FsReq.unlink path isDir =>
    if !canMutate cap then
      (tree, FsResp.err errAcces)
    else
      match resolveUnderPrefix cap.prefix path with
      | none => (tree, FsResp.err errAcces)
      | some hpath => memUnlink tree hpath isDir
  | FsReq.rename oldPath newPath =>
    if !canMutate cap then
      (tree, FsResp.err errAcces)
    else
      match resolveUnderPrefix cap.prefix oldPath with
      | none => (tree, FsResp.err errAcces)
      | some h1 =>
        match resolveUnderPrefix cap.prefix newPath with
        | none => (tree, FsResp.err errAcces)
        | some h2 => memRename tree h1 h2
  | FsReq.mintSubdir _ _ =>
    (tree, FsResp.err errNoSys)
  | FsReq.quit _ =>
    if canQuit cap then (tree, FsResp.okUnit 0)
    else (tree, FsResp.err errAcces)

end IxOS.FsCore
