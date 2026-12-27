import IxOS.Util.Common

/-!
# `IxOS.Util.Du` — Pure-Ix Capability-Scoped Recursive Disk Usage (`ix-du`)

Capability-scoped, read-only recursive disk usage utility (`capFsActor`,
`ch0 = DirCap.reqChan` (`FsReq`), `ch1 = DirCap.respChan` (`FsResp`), initial event
`ConsoleFsEvent.init`) that traverses an attenuated `DirCap` (host `--ro`/`--rw` mount or
in-memory `--mock` MockFS) via deterministic post-order DFS and reports cumulative per-directory
subtree byte totals to stdout via `ConsoleFsStep.consoleWrite` (`tag 11`).

## Design & Machine-Checked Guarantees
- **Zero ambient authority & O(1) `PF_R` arenas:** Every directory query passes through
  `ch0`/`ch1` (`DirCap.readdirReq`), immediately parsing each `FsResp.okBytes` payload into
  owned `DuEntry` / `List UInt8` values so `tender.c` reclaims every consumed `PF_R` `FsResp`
  arena at the next `recv 1` boundary.
- **Deterministic post-order cumulative accounting:**
  - Parses `"<F|D> <size> <name>"` lines (skipping `"."`, `".."`, blank, and malformed lines),
    decoding file `<size>` via overflow-checked `IxOS.Util.parseU64Bound63` (defaulting to `0`
    if malformed or `≥ 2^63`), summing direct file sizes (`sumFileSizes`) and counting direct
    regular files (`countFiles`), and sorting subdirectories deterministically with
    `IxOS.Util.bytesLexLt`.
  - Maintains a post-order worklist (`DuWork.scanDir depth relPath`, `DuWork.finishDir relPath`)
    and a bounded frame stack (`List UInt64`, depth `≤ maxDuDepth + 1 = 17`) holding accumulated
    subtree bytes for each open ancestor directory.
  - When `scanDir depth relPath` succeeds, pushes `directBytes` onto `frames`, adds
    `directFiles` to `totalFiles`, increments `totalDirs` for each visited non-root directory
    (matching `ix-tree` by excluding root `"."`), and enqueues sorted child `scanDir` items
    (only if `u64Lt depth maxDuDepth`) followed by `DuWork.finishDir relPath`.
  - When `finishDir relPath` pops `subBytes` from `frames`, folds `subBytes` into the parent
    frame's top accumulator (or updates grand `totalBytes := subBytes` at root) and emits
    `"<subBytes>B  <dispPath>/\n"` (`"./"` for root `"."`, `"sub/a/"` for `"sub/a"`).
  - On completion, emits `"total: <totalBytes>B  <totalDirs> dirs  <totalFiles> files\n"`,
    logs `tag=724 v0=totalBytes v1=totalFiles`, and exits `0`.
- **Bounded DFS caps & unconditional slab safety:**
  - `maxDuDepth = 16`: deepest scanned subdirectory depth is `16` (frame stack depth
    `≤ maxDuDepth + 1 = 17`).
  - `maxDuDirs = 128`: caps total `readdir` RPCs (including root `"."`) across the entire run.
  - `maxDuPathBytes = 249`: enforced via non-wrapping `pathBytesExceed` AND
    `validRelPathBytes` before every `FsReq.readdir` (`runFsDu_readdir_path_bounded`,
    `runFsDu_readdir_path_safe`); oversized or unsafe child paths emit
    `"[err 22]  <relPath>/\n"` without sending an oversized or aliased request.
  - `validChildNameAscii` validates every `readdir` child name (rejecting non-ASCII `≥ 128`,
    control bytes `< 32` including trailing `\r` (`13`), `\n`, NUL, DEL `127`, `\`, `/`,
    `.`, `..`) with lossless `strOfBytes` roundtrip (`parseReaddirLine_ascii`).
  - Every `consoleWrite` slices lazily through `IxOS.Util.splitBytesSlice maxChunkBytes` +
    `strOfBytes`, proving `text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093 bytes)
    unconditionally across all states and events (`runFsDu_consoleWrite_bounded`).
- **Fail-closed error handling:**
  - Non-`init` startup fails closed with `exit errInval` (`22`, `runFsDu_rejects_bad_init`).
  - Root `FsResp.err e` emits no stdout, logs `tag=709 v0=e v1=0`, and exits `e`
    (`runFsDu_root_err_fails_closed`).
  - Subdirectory `FsResp.err e` emits `"[err <e>]  <relPath>/\n"` and continues cleanly without
    corrupting `frames`.
  - FS IPC channel errors exit `32` (`EPIPE`); unexpected `FsResp` variants, unexpected events,
    or `consoleWrite` failures exit `91`.
- **Zero-`NatLib`, `Init`-only pure Lean 4:** Uses `IxOS.Fs.{u8Eq, u64Eq, u64Lt, maxChunkBytes,
  errInval}` and `IxOS.Util.{revAcc, listApp, bytesEq, u64ToDecBytes, strOfBytes,
  splitBytesSlice, parseU64Bound63, bytesLexLt}`, with zero `sorry`, `axiom`, `native_decide`,
  `bv_decide`, `partial`, or `unsafe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Du

open IxOS.Fs
open IxOS.Stream
open IxOS.Util

/-! ## 1. Traversal Caps & Data Types -/

/-- Maximum recursive subdirectory depth (`0..16` scanned; frame stack depth `≤ maxDuDepth + 1 = 17`). -/
def maxDuDepth : UInt64 := 16

/-- Maximum total `readdir` RPCs (including root `"."`) permitted in a single `ix-du` run. -/
def maxDuDirs : UInt64 := 128

/-- Maximum relative path byte length sent in a `DirCap.readdirReq` (`249` bytes, strictly
`< 250` matching `linux_fs_sip`'s `rlen >= 250` guard). -/
def maxDuPathBytes : UInt64 := maxSafeFsPathBytes

/-- Parsed directory entry from an `FsReq.readdir` response line `"<F|D> <size> <name>"`.
Regular files store their parsed `size` (`parseU64Bound63`, defaulting to `0` on malformed or
`≥ 2^63` size fields); directory entries store `size := 0`. -/
structure DuEntry where
  isDir : Bool
  size  : UInt64
  name  : List UInt8
  deriving BEq, Repr

/-- Post-order DFS worklist item. -/
inductive DuWork where
  | scanDir   (depth : UInt64) (relPath : List UInt8)
  | finishDir (relPath : List UInt8)

/-- Continuation executed once a bounded `consoleWrite` slice sequence finishes draining. -/
inductive DuWriteCont where
  | continueWork (dirsVisited totalDirs totalFiles totalBytes : UInt64)
                 (frames : List UInt64) (work : List DuWork)
  | finishLog    (totalBytes totalFiles : UInt64)

/-- State machine for `runFsDu` (`init` MUST remain nullary constructor 0 / tag 0 so
`ctor0Word 0 = 1` matches `tender.c` `ixos_actor_entry`). -/
inductive DuState where
  | init
  | waitSend    (depth : UInt64) (isRoot : Bool) (dirPath : List UInt8)
                (dirsVisited totalDirs totalFiles totalBytes : UInt64)
                (frames : List UInt64) (work : List DuWork)
  | waitReaddir (depth : UInt64) (isRoot : Bool) (dirPath : List UInt8)
                (dirsVisited totalDirs totalFiles totalBytes : UInt64)
                (frames : List UInt64) (work : List DuWork)
  | afterWrite  (pending : List UInt8) (cont : DuWriteCont)
  | done        (code : UInt64)

/-! ## 2. Pure `IxCC`-Safe Helpers (`readdir` Parser, File Accounting, Sorter, Formatter) -/

/-- Tail-recursive, structurally recursive O(`cap`) check returning `true` iff
`bs.length > cap.toNat` (zero `NatLib`, zero `UInt64` wraparound). -/
def pathBytesExceed (cap : UInt64) : List UInt8 → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq cap 0 then true
    else pathBytesExceed (cap - 1) rest

private def splitAtSpaceRev (acc : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 32 then some (revAcc [] acc, rest)
    else splitAtSpaceRev (b :: acc) rest

/-- Parse a single `\n`-delimited `FsReq.readdir` line `"<F|D> <size> <name>"`.
Does NOT strip trailing `\r` (`13`) because `tender.c` formats `readdir` lines with `\n` only.
Fails closed (`none`) on empty lines, unknown kind bytes (anything other than `'D'` = 68 or
`'F'` = 70), missing spaces, empty size or name fields, `"."` / `".."` entries, and any name
failing `IxOS.Util.validChildNameAscii` (rejecting trailing `\r`, control bytes `< 32`/NUL,
DEL `127`, non-ASCII `≥ 128`, `/`, and `\`, eliminating `'?'` path aliasing).
File sizes are decoded via `IxOS.Util.parseU64Bound63`, defaulting to `0` if malformed. -/
def parseReaddirLine (line : List UInt8) : Option DuEntry :=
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
            if !validChildNameAscii nameBytes then none
            else if isDir then
              some { isDir := true, size := 0, name := nameBytes }
            else
              let sz :=
                match parseU64Bound63 szBytes with
                | some n => n
                | none => 0
              some { isDir := false, size := sz, name := nameBytes }
  | _ => none

private def parseReaddirPayloadGo (curRev : List UInt8) (acc : List DuEntry) :
    List UInt8 → List DuEntry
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
def parseReaddirPayload (bs : List UInt8) : List DuEntry :=
  parseReaddirPayloadGo [] [] bs

private def sumFileSizesGo (acc : UInt64) : List DuEntry → UInt64
  | [] => acc
  | e :: rest =>
    let acc' := if e.isDir then acc else acc + e.size
    sumFileSizesGo acc' rest

/-- Tail-recursive O(1)-stack sum of direct regular-file sizes across parsed directory entries
(directory entries contribute `0`; zero `NatLib`). -/
def sumFileSizes (es : List DuEntry) : UInt64 :=
  sumFileSizesGo 0 es

private def countFilesGo (acc : UInt64) : List DuEntry → UInt64
  | [] => acc
  | e :: rest =>
    let acc' := if e.isDir then acc else acc + 1
    countFilesGo acc' rest

/-- Tail-recursive O(1)-stack count of direct regular-file entries (zero `NatLib`). -/
def countFiles (es : List DuEntry) : UInt64 :=
  countFilesGo 0 es

private def insertDirNameRev (x : List UInt8) (preRev : List (List UInt8)) :
    List (List UInt8) → List (List UInt8)
  | [] => revAcc [x] preRev
  | y :: ys =>
    if bytesLexLt x y then revAcc (x :: y :: ys) preRev
    else insertDirNameRev x (y :: preRev) ys

/-- Tail-recursive O(1)-stack insertion of `x` into a sorted `List (List UInt8)` under
`IxOS.Util.bytesLexLt`. -/
def insertDirName (x : List UInt8) (xs : List (List UInt8)) : List (List UInt8) :=
  insertDirNameRev x [] xs

private def extractSortedSubdirsGo (acc : List (List UInt8)) :
    List DuEntry → List (List UInt8)
  | [] => acc
  | e :: rest =>
    if e.isDir then extractSortedSubdirsGo (insertDirName e.name acc) rest
    else extractSortedSubdirsGo acc rest

/-- Extract subdirectory names from parsed entries and sort them deterministically in
ascending byte order via `IxOS.Util.bytesLexLt` (tail-recursive O(1) stack, zero `NatLib`). -/
def extractSortedSubdirs (es : List DuEntry) : List (List UInt8) :=
  extractSortedSubdirsGo [] es

/-- Join a relative directory path and child entry name (`""` or `"."` collapses to `name`;
otherwise `dir ++ "/" ++ name`). -/
def joinRelPath (dir name : List UInt8) : List UInt8 :=
  match dir with
  | [] => name
  | _ :: _ =>
    if bytesEq dir [46] then name
    else listApp dir (47 :: name)

/-- Normalize display path bytes: empty collapses to `"."` (`[46]`), otherwise unchanged. -/
def dispPathBytes (relPath : List UInt8) : List UInt8 :=
  match relPath with
  | [] => [46]
  | _ :: _ => relPath

/-- Format one post-order directory usage line: `"<subBytes>B  <dispPath>/\n"`. -/
def formatDirLine (subBytes : UInt64) (relPath : List UInt8) : List UInt8 :=
  listApp (u64ToDecBytes subBytes)
    (66 :: 32 :: 32 :: listApp (dispPathBytes relPath) [47, 10])

/-- Format a subdirectory error line: `"[err <e>]  <dispPath>/\n"`. -/
def formatErrLine (errCode : UInt64) (relPath : List UInt8) : List UInt8 :=
  listApp [91, 101, 114, 114, 32]
    (listApp (u64ToDecBytes errCode)
      (93 :: 32 :: 32 :: listApp (dispPathBytes relPath) [47, 10]))

/-- Format the final summary line:
`"total: <totalBytes>B  <totalDirs> dirs  <totalFiles> files\n"`. -/
def formatSummaryLine (totalBytes totalDirs totalFiles : UInt64) : List UInt8 :=
  listApp [116, 111, 116, 97, 108, 58, 32]
    (listApp (u64ToDecBytes totalBytes)
      (listApp [66, 32, 32]
        (listApp (u64ToDecBytes totalDirs)
          (listApp [32, 100, 105, 114, 115, 32, 32]
            (listApp (u64ToDecBytes totalFiles)
              [32, 102, 105, 108, 101, 115, 10])))))

/-! ## 3. Post-Order DFS Worklist, Frame Stack & `runFsDu` Actor Driver (`ix-du`) -/

private def buildScanItemsRev (childDepth : UInt64) (dirPath : List UInt8)
    (accRev : List DuWork) : List (List UInt8) → List DuWork
  | [] => accRev
  | name :: rest =>
    let childPath := joinRelPath dirPath name
    buildScanItemsRev childDepth dirPath
      (DuWork.scanDir childDepth childPath :: accRev) rest

/-- Prepend sorted child `DuWork.scanDir` items (only when `depth < maxDuDepth`) followed by
`DuWork.finishDir dirPath` onto `work` in deterministic post-order (tail-recursive). -/
def prependChildWork (depth : UInt64) (dirPath : List UInt8)
    (subdirs : List (List UInt8)) (work : List DuWork) : List DuWork :=
  let tail := DuWork.finishDir dirPath :: work
  if u64Lt depth maxDuDepth then
    revAcc tail (buildScanItemsRev (depth + 1) dirPath [] subdirs)
  else
    tail

/-- Pop the finished directory's cumulative byte total `subBytes` from `frames`, folding it
into the parent ancestor frame (if any) or updating `totalBytes` when popping the root frame. -/
def popFrame (frames : List UInt64) (totalBytes : UInt64) :
    UInt64 × List UInt64 × UInt64 :=
  match frames with
  | [] => (0, [], totalBytes)
  | [subBytes] => (subBytes, [], subBytes)
  | subBytes :: parentBytes :: rest =>
    (subBytes, (parentBytes + subBytes) :: rest, totalBytes)

private def nextActionableWork (dirsVisited : UInt64) : List DuWork → List DuWork
  | [] => []
  | item :: rest =>
    match item with
    | DuWork.scanDir _ _ =>
      if u64Lt dirsVisited maxDuDirs then item :: rest
      else nextActionableWork dirsVisited rest
    | DuWork.finishDir _ => item :: rest

private def emitLine (bytes : List UInt8) (cont : DuWriteCont) : ConsoleFsStep DuState :=
  let (head, tail) := splitBytesSlice maxChunkBytes bytes
  ConsoleFsStep.consoleWrite (strOfBytes head) (DuState.afterWrite tail cont)

private def stepWork (dirsVisited totalDirs totalFiles totalBytes : UInt64)
    (frames : List UInt64) (work : List DuWork) : ConsoleFsStep DuState :=
  match nextActionableWork dirsVisited work with
  | [] =>
    emitLine (formatSummaryLine totalBytes totalDirs totalFiles)
      (DuWriteCont.finishLog totalBytes totalFiles)
  | DuWork.finishDir relPath :: rest =>
    let (subBytes, frames', totalBytes') := popFrame frames totalBytes
    emitLine (formatDirLine subBytes relPath)
      (DuWriteCont.continueWork dirsVisited totalDirs totalFiles totalBytes' frames' rest)
  | DuWork.scanDir depth relPath :: rest =>
    if pathBytesExceed maxDuPathBytes relPath || !validRelPathBytes maxDuPathBytes relPath then
      emitLine (formatErrLine errInval relPath)
        (DuWriteCont.continueWork dirsVisited totalDirs totalFiles totalBytes frames rest)
    else
      ConsoleFsStep.sendFrozen 0 (DirCap.readdirReq (strOfBytes relPath))
        (DuState.waitSend depth false relPath (dirsVisited + 1)
          totalDirs totalFiles totalBytes frames rest)

/-- Pure-Ix **`ix-du` Capability-Scoped Recursive Disk Usage** actor driver (`capFsActor`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Starts on `ConsoleFsEvent.init` by scanning root `"."` at depth `0`; any other startup event
  fails closed with `ConsoleFsStep.exit errInval` (`22`).
- Traverses subdirectories in deterministic post-order (`bytesLexLt` child order, bounded by
  `maxDuDepth = 16`, `maxDuDirs = 128`, `maxDuPathBytes = 255`), accumulating subtree byte totals
  on a bounded frame stack (`depth ≤ 17`) and printing `"<subBytes>B  <dispPath>/\n"` as each
  directory finishes.
- `totalDirs` counts all successfully scanned subdirectories (excluding root `"."`).
- Root `FsResp.err e` emits no stdout, logs `tag=709 v0=e v1=0`, and exits `e`.
- Subdirectory `FsResp.err e` prints `"[err <e>]  <relPath>/\n"` and continues cleanly.
- Every `consoleWrite` slices lazily via `splitBytesSlice maxChunkBytes` (`≤ 4,093B`).
- On completion, prints `"total: <totalBytes>B  <totalDirs> dirs  <totalFiles> files\n"`,
  logs `tag=724 v0=totalBytes v1=totalFiles`, and exits `0`.
- Exits `32` (`EPIPE`) on FS IPC channel errors and `91` on unexpected `FsResp` variants,
  unexpected events, or `consoleWrite` failure. -/
def runFsDu (st : DuState) (ev : ConsoleFsEvent) : ConsoleFsStep DuState :=
  match st with
  | DuState.init =>
    match ev with
    | ConsoleFsEvent.init =>
      ConsoleFsStep.sendFrozen 0 (DirCap.readdirReq ".")
        (DuState.waitSend 0 true [46] 1 0 0 0 [] [])
    | _ => ConsoleFsStep.exit errInval
  | DuState.waitSend depth isRoot dirPath dirsVisited totalDirs totalFiles totalBytes frames work =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1
        (DuState.waitReaddir depth isRoot dirPath dirsVisited totalDirs totalFiles totalBytes frames work)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DuState.waitReaddir depth isRoot dirPath dirsVisited totalDirs totalFiles totalBytes frames work =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes _ _ data =>
        let entries     := parseReaddirPayload data.data.toList
        let directBytes := sumFileSizes entries
        let directFiles := countFiles entries
        let subdirs     := extractSortedSubdirs entries
        let totalDirs'  := if isRoot then totalDirs else totalDirs + 1
        let totalFiles' := totalFiles + directFiles
        let frames'     := directBytes :: frames
        let work'       := prependChildWork depth dirPath subdirs work
        stepWork dirsVisited totalDirs' totalFiles' totalBytes frames' work'
      | FsResp.err e =>
        if isRoot then
          ConsoleFsStep.log 709 e 0 (DuState.done e)
        else
          emitLine (formatErrLine e dirPath)
            (DuWriteCont.continueWork dirsVisited totalDirs totalFiles totalBytes frames work)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DuState.afterWrite pending cont =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | [] =>
        match cont with
        | DuWriteCont.continueWork dirsVisited totalDirs totalFiles totalBytes frames work =>
          stepWork dirsVisited totalDirs totalFiles totalBytes frames work
        | DuWriteCont.finishLog totalBytes totalFiles =>
          ConsoleFsStep.log 724 totalBytes totalFiles (DuState.done 0)
      | _ :: _ =>
        emitLine pending cont
    | _ => ConsoleFsStep.exit 91
  | DuState.done code =>
    ConsoleFsStep.exit code

/-! ## 4. Formal Soundness, Bounds & Fail-Closed Proofs -/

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

/-- **Exact non-wrapping length bound:** `pathBytesExceed cap bs = false` iff `bs.length ≤ cap.toNat`. -/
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

/-- Empty line parses to `none`. -/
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
    (hValid : validChildNameAscii name = true) :
    parseReaddirLine (68 :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := true, size := 0, name := name } := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: name) = some (sz, name) := by
    simpa using (splitAtSpaceRev_spec [] sz name hszNoSp).symm
  unfold parseReaddirLine
  cases sz with
  | nil => exact absurd rfl hszNe
  | cons _ _ =>
    cases name with
    | nil => cases hValid
    | cons _ _ =>
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hsp, hValid]

/-- Exact roundtrip specification on valid file `readdir` lines `"F <sz> <name>"`. -/
theorem parseReaddirLine_file (sz name : List UInt8)
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hValid : validChildNameAscii name = true) :
    parseReaddirLine (70 :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := false,
             size := match parseU64Bound63 sz with | some n => n | none => 0,
             name := name } := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: name) = some (sz, name) := by
    simpa using (splitAtSpaceRev_spec [] sz name hszNoSp).symm
  unfold parseReaddirLine
  cases sz with
  | nil => exact absurd rfl hszNe
  | cons _ _ =>
    cases name with
    | nil => cases hValid
    | cons _ _ =>
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp, hValid]

/-- **ASCII & lossless roundtrip guarantee of `parseReaddirLine`:** every entry accepted by
`parseReaddirLine` satisfies `validChildNameAscii e.name = true`, every byte is strictly
`< 128`, and `strOfBytes e.name` roundtrips verbatim with zero `'?'` aliasing. -/
theorem parseReaddirLine_ascii (line : List UInt8) (e : DuEntry)
    (h : parseReaddirLine line = some e) :
    validChildNameAscii e.name = true ∧
    (∀ b ∈ e.name, b.toNat < 128) ∧
    (strOfBytes e.name).toByteArray.data.toList = e.name := by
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
                cases hv : validChildNameAscii (n0 :: nrest) with
                | false => rw [hv] at h; simp at h
                | true =>
                  rw [hv] at h
                  have heName : e.name = n0 :: nrest := by
                    cases isDir <;> simp at h <;> (subst h; rfl)
                  rw [heName]
                  have hlt := validChildNameAscii_lt128 (n0 :: nrest) hv
                  refine ⟨hv, hlt, ?_⟩
                  rw [strOfBytes_toByteArray, sanitizeAscii_eq]
                  have hmap : (n0 :: nrest).map sanitizeAsciiByte = (n0 :: nrest).map id :=
                    List.map_congr_left fun b hb => sanitizeAsciiByte_ascii (hlt b hb)
                  simpa using hmap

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
    | cons _ _ => rfl
  · by_cases hF : k = 70
    · subst hF
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ => rfl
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
    | cons _ _ => rfl
  · by_cases hF : k = 70
    · subst hF
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ => rfl
    · simp [u8Eq_eq_decide, hD, hF]

/-- Empty payload parses to `[]`. -/
theorem parseReaddirPayload_nil : parseReaddirPayload [] = [] := rfl

private theorem sumFileSizesGo_append_eq (acc : UInt64) (xs ys : List DuEntry) :
    sumFileSizesGo (sumFileSizesGo acc xs) ys = sumFileSizesGo acc (xs ++ ys) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, sumFileSizesGo]
    exact ih (if e.isDir then acc else acc + e.size)

private theorem sumFileSizesGo_shift (acc : UInt64) (xs : List DuEntry) :
    acc + sumFileSizesGo 0 xs = sumFileSizesGo acc xs := by
  induction xs generalizing acc with
  | nil =>
    simp [sumFileSizesGo]
  | cons e rest ih =>
    simp only [sumFileSizesGo]
    by_cases hd : e.isDir
    · simp only [hd, ↓reduceIte]
      exact ih acc
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      rw [← ih (0 + e.size), ← ih (acc + e.size)]
      have h0 : (0 : UInt64) + e.size = e.size := UInt64.zero_add e.size
      rw [h0, UInt64.add_assoc]

/-- **Additivity of pure file-size summation:** summing direct file sizes across concatenated
parsed entry lists equals the sum of each half's direct file sizes. -/
theorem sumFileSizes_append (xs ys : List DuEntry) :
    sumFileSizes (xs ++ ys) = sumFileSizes xs + sumFileSizes ys := by
  unfold sumFileSizes
  rw [← sumFileSizesGo_append_eq 0 xs ys, ← sumFileSizesGo_shift (sumFileSizesGo 0 xs) ys]

private theorem countFilesGo_append_eq (acc : UInt64) (xs ys : List DuEntry) :
    countFilesGo (countFilesGo acc xs) ys = countFilesGo acc (xs ++ ys) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, countFilesGo]
    exact ih (if e.isDir then acc else acc + 1)

private theorem countFilesGo_shift (acc : UInt64) (xs : List DuEntry) :
    acc + countFilesGo 0 xs = countFilesGo acc xs := by
  induction xs generalizing acc with
  | nil =>
    simp [countFilesGo]
  | cons e rest ih =>
    simp only [countFilesGo]
    by_cases hd : e.isDir
    · simp only [hd, ↓reduceIte]
      exact ih acc
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      rw [← ih (0 + 1), ← ih (acc + 1)]
      have h0 : (0 : UInt64) + 1 = 1 := rfl
      rw [h0, UInt64.add_assoc]

/-- **Additivity of direct regular-file counting:** counting files across concatenated entry
lists equals the sum of each half's file counts. -/
theorem countFiles_append (xs ys : List DuEntry) :
    countFiles (xs ++ ys) = countFiles xs + countFiles ys := by
  unfold countFiles
  rw [← countFilesGo_append_eq 0 xs ys, ← countFilesGo_shift (countFilesGo 0 xs) ys]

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

private theorem insertDirNameRev_pairwise (x : List UInt8) (preRev ys : List (List UInt8))
    (hSorted : List.Pairwise (fun a b => bytesLexLt b a = false) (preRev.reverse ++ ys))
    (hPre : ∀ p ∈ preRev, bytesLexLt x p = false) :
    List.Pairwise (fun a b => bytesLexLt b a = false) (insertDirNameRev x preRev ys) := by
  induction ys generalizing preRev with
  | nil =>
    simp only [insertDirNameRev, revAcc_eq, List.append_nil] at hSorted ⊢
    rw [List.pairwise_append]
    refine ⟨hSorted, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_reverse] at ha
    rw [List.mem_singleton] at hb
    subst hb
    exact hPre a ha
  | cons y ys ih =>
    unfold insertDirNameRev
    by_cases hxy : bytesLexLt x y = true
    · simp only [hxy, ↓reduceIte, revAcc_eq]
      rw [List.pairwise_append] at hSorted ⊢
      rcases hSorted with ⟨hP, hY, hPY⟩
      refine ⟨hP, ?_, ?_⟩
      · rw [List.pairwise_cons] at hY ⊢
        rcases hY with ⟨hYrel, hYs⟩
        refine ⟨?_, List.pairwise_cons.mpr ⟨hYrel, hYs⟩⟩
        intro z hz
        cases hz with
        | head => exact bytesLexLt_asymm x y hxy
        | tail _ hzm =>
          exact bytesLexLt_neg_trans z y x (hYrel z hzm) (bytesLexLt_asymm x y hxy)
      · intro a ha b hb
        rw [List.mem_reverse] at ha
        cases hb with
        | head => exact hPre a ha
        | tail _ hbm => exact hPY a (List.mem_reverse.mpr ha) b hbm
    · simp only [hxy]
      have hxyF : bytesLexLt x y = false := Bool.eq_false_iff.mpr hxy
      apply ih (y :: preRev)
      · simpa [List.reverse_cons, List.append_assoc] using hSorted
      · intro p hp
        cases hp with
        | head => exact hxyF
        | tail _ hpm => exact hPre p hpm

private theorem extractSortedSubdirsGo_pairwise (acc : List (List UInt8)) (es : List DuEntry)
    (hAcc : List.Pairwise (fun a b => bytesLexLt b a = false) acc) :
    List.Pairwise (fun a b => bytesLexLt b a = false) (extractSortedSubdirsGo acc es) := by
  induction es generalizing acc with
  | nil => exact hAcc
  | cons e rest ih =>
    unfold extractSortedSubdirsGo
    by_cases hd : e.isDir
    · simp only [hd, ↓reduceIte]
      apply ih
      exact insertDirNameRev_pairwise e.name [] acc hAcc (fun _ h => nomatch h)
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact ih acc hAcc

/-- **Deterministic subdirectory sorting soundness:** `extractSortedSubdirs` emits subdirectory
names pairwise sorted in ascending lexicographical byte order under `IxOS.Util.bytesLexLt`. -/
theorem extractSortedSubdirs_sorted (es : List DuEntry) :
    List.Pairwise (fun a b => bytesLexLt b a = false) (extractSortedSubdirs es) :=
  extractSortedSubdirsGo_pairwise [] es List.Pairwise.nil

/-- **Depth-cap guarantee:** at `depth = maxDuDepth`, `prependChildWork` enqueues only
`DuWork.finishDir dirPath` onto `work` and zero child `DuWork.scanDir` items (bounding
frame stack depth to `maxDuDepth + 1 = 17`). -/
theorem prependChildWork_depthCap (dirPath : List UInt8) (subdirs : List (List UInt8))
    (work : List DuWork) :
    prependChildWork maxDuDepth dirPath subdirs work = DuWork.finishDir dirPath :: work := by
  unfold prependChildWork
  have hlt : u64Lt maxDuDepth maxDuDepth = false := by
    rw [u64Lt_eq_decide (by decide) (by decide)]
    decide
  simp [hlt]

/-- Frame stack pop at root updates grand `totalBytes := subBytes` and empties `frames`. -/
theorem popFrame_root (subBytes totalBytes : UInt64) :
    popFrame [subBytes] totalBytes = (subBytes, [], subBytes) := rfl

/-- Frame stack pop on a child directory folds `subBytes` into the parent frame's accumulator. -/
theorem popFrame_child (subBytes parentBytes totalBytes : UInt64) (rest : List UInt64) :
    popFrame (subBytes :: parentBytes :: rest) totalBytes =
      (subBytes, (parentBytes + subBytes) :: rest, totalBytes) := rfl

private theorem nextActionableWork_visitCap_no_scanDir (work : List DuWork) :
    ∀ d p rest, nextActionableWork maxDuDirs work ≠ DuWork.scanDir d p :: rest := by
  have hlt : u64Lt maxDuDirs maxDuDirs = false := by
    rw [u64Lt_eq_decide (by decide) (by decide)]
    decide
  induction work with
  | nil =>
    intro d p rest h
    cases h
  | cons item tail ih =>
    intro d p rest h
    unfold nextActionableWork at h
    cases item with
    | finishDir _ => cases h
    | scanDir _ _ =>
      simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
      exact ih d p rest h

private theorem emitLine_consoleWrite_bounded (bytes : List UInt8) (cont : DuWriteCont)
    (text : String) (next : DuState)
    (h : emitLine bytes cont = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitLine at h
  injection h with htext _
  subst htext
  rw [strOfBytes_size]
  exact splitBytesSlice_fst_length_le maxChunkBytes bytes

private theorem stepWork_consoleWrite_bounded
    (dirsVisited totalDirs totalFiles totalBytes : UInt64)
    (frames : List UInt64) (work : List DuWork)
    (text : String) (next : DuState)
    (h : stepWork dirsVisited totalDirs totalFiles totalBytes frames work =
      ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold stepWork at h
  cases hnext : nextActionableWork dirsVisited work with
  | nil =>
    rw [hnext] at h
    exact emitLine_consoleWrite_bounded _ _ text next h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | finishDir relPath =>
      exact emitLine_consoleWrite_bounded _ _ text next h
    | scanDir depth relPath =>
      by_cases hex : (pathBytesExceed maxDuPathBytes relPath || !validRelPathBytes maxDuPathBytes relPath) = true
      · simp only [hex, ↓reduceIte] at h
        exact emitLine_consoleWrite_bounded _ _ text next h
      · simp only [hex, Bool.false_eq_true, ↓reduceIte] at h
        cases h

/-- **Bounded `consoleWrite` invariant on the executed `runFsDu`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsDu` (across all states and events,
including oversized paths, directory usage lines, error lines, and the summary line) satisfies
`text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093 bytes), unconditionally preventing both
`IxCC` class-58 slab OOM and `tender.c`'s 8,192B buffer truncation. -/
theorem runFsDu_consoleWrite_bounded (st : DuState) (ev : ConsoleFsEvent)
    (text : String) (next : DuState)
    (h : runFsDu st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev <;> simp [runFsDu] at h
  | waitSend depth isRoot dirPath dirsVisited totalDirs totalFiles totalBytes frames work =>
    cases ev <;> simp [runFsDu] at h
  | waitReaddir depth isRoot dirPath dirsVisited totalDirs totalFiles totalBytes frames work =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes sz mtime data =>
        dsimp only [runFsDu] at h
        exact stepWork_consoleWrite_bounded dirsVisited _ _ totalBytes _ _ text next h
      | err e =>
        dsimp only [runFsDu] at h
        cases isRoot <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact emitLine_consoleWrite_bounded _ _ text next h
        · cases h
      | _ => simp [runFsDu] at h
    | _ => simp [runFsDu] at h
  | afterWrite pending cont =>
    cases ev with
    | okWord w =>
      dsimp only [runFsDu] at h
      cases pending with
      | nil =>
        cases cont with
        | continueWork dirsVisited totalDirs totalFiles totalBytes frames work =>
          exact stepWork_consoleWrite_bounded dirsVisited totalDirs totalFiles totalBytes frames work text next h
        | finishLog totalBytes totalFiles => cases h
      | cons b rest =>
        exact emitLine_consoleWrite_bounded (b :: rest) cont text next h
    | _ => simp [runFsDu] at h
  | done code =>
    simp [runFsDu] at h

private theorem stepWork_readdir_path_bounded
    (dirsVisited totalDirs totalFiles totalBytes : UInt64)
    (frames : List UInt64) (work : List DuWork)
    (ch : UInt64) (path : String) (next : DuState)
    (h : stepWork dirsVisited totalDirs totalFiles totalBytes frames work =
      ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    path.toByteArray.size ≤ maxDuPathBytes.toNat := by
  unfold stepWork at h
  cases hnext : nextActionableWork dirsVisited work with
  | nil =>
    rw [hnext] at h
    simp [emitLine] at h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | finishDir relPath =>
      simp [emitLine] at h
    | scanDir depth relPath =>
      cases hbad : (pathBytesExceed maxDuPathBytes relPath || !validRelPathBytes maxDuPathBytes relPath) with
      | true =>
        simp [hbad, emitLine] at h
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte, DirCap.readdirReq] at h
        injection h with _ hreq _
        injection hreq with hpath
        subst hpath
        rw [strOfBytes_size]
        simp only [Bool.or_eq_false_iff] at hbad
        exact (pathBytesExceed_false_iff maxDuPathBytes relPath).mp hbad.1

/-- **Bounded `readdir` path invariant on the executed `runFsDu`:** every `FsReq.readdir path`
issued by `runFsDu` (root `"."` or any subdirectory, across all states and events) satisfies
`path.toByteArray.size ≤ maxDuPathBytes.toNat` (`249` bytes). -/
theorem runFsDu_readdir_path_bounded (st : DuState) (ev : ConsoleFsEvent)
    (ch : UInt64) (path : String) (next : DuState)
    (h : runFsDu st ev = ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    path.toByteArray.size ≤ maxDuPathBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | init =>
      dsimp only [runFsDu, DirCap.readdirReq] at h
      injection h with _ hreq _
      injection hreq with hpath
      subst hpath
      decide
    | _ => simp [runFsDu] at h
  | waitSend depth isRoot dirPath dirsVisited totalDirs totalFiles totalBytes frames work =>
    cases ev <;> simp [runFsDu] at h
  | waitReaddir depth isRoot dirPath dirsVisited totalDirs totalFiles totalBytes frames work =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes sz mtime data =>
        dsimp only [runFsDu] at h
        exact stepWork_readdir_path_bounded dirsVisited _ _ totalBytes _ _ ch path next h
      | err e =>
        dsimp only [runFsDu] at h
        cases isRoot <;> simp [emitLine] at h
      | _ => simp [runFsDu] at h
    | _ => simp [runFsDu] at h
  | afterWrite pending cont =>
    cases ev with
    | okWord w =>
      dsimp only [runFsDu] at h
      cases pending with
      | nil =>
        cases cont with
        | continueWork dirsVisited totalDirs totalFiles totalBytes frames work =>
          exact stepWork_readdir_path_bounded dirsVisited totalDirs totalFiles totalBytes frames work ch path next h
        | finishLog totalBytes totalFiles => cases h
      | cons b rest =>
        simp [emitLine] at h
    | _ => simp [runFsDu] at h
  | done code =>
    simp [runFsDu] at h

private theorem dot_eq_strOfBytes_du : "." = strOfBytes [46] := by
  apply String.ext
  decide

private theorem stepWork_readdir_path_safe
    (dirsVisited totalDirs totalFiles totalBytes : UInt64)
    (frames : List UInt64) (work : List DuWork)
    (ch : UInt64) (path : String) (next : DuState)
    (h : stepWork dirsVisited totalDirs totalFiles totalBytes frames work =
      ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    (∃ relPath, path = strOfBytes relPath ∧
      (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
    (∀ b ∈ path.toByteArray.data.toList, b.toNat < 128) := by
  unfold stepWork at h
  cases hnext : nextActionableWork dirsVisited work with
  | nil =>
    rw [hnext] at h
    simp [emitLine] at h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | finishDir relPath =>
      simp [emitLine] at h
    | scanDir depth relPath =>
      cases hbad : (pathBytesExceed maxDuPathBytes relPath || !validRelPathBytes maxDuPathBytes relPath) with
      | true =>
        simp [hbad, emitLine] at h
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte, DirCap.readdirReq] at h
        injection h with _ hreq _
        injection hreq with hpath
        subst hpath
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
        have hrt := validRelPathBytes_strOfBytes_exact maxDuPathBytes relPath hbad.2
        refine ⟨⟨relPath, rfl, hrt⟩, ?_⟩
        rw [hrt]
        exact validRelPathBytes_lt128 maxDuPathBytes relPath hbad.2

/-- **Lossless ASCII non-aliasing invariant on the executed `runFsDu`:** every
`FsReq.readdir path` emitted by `runFsDu` (root `"."` or any subdirectory, across all states
and events) has lossless `strOfBytes` roundtrip and strictly ASCII bytes (`< 128`), ruling out
non-ASCII `'?'` path aliasing unconditionally. -/
theorem runFsDu_readdir_path_safe (st : DuState) (ev : ConsoleFsEvent)
    (ch : UInt64) (path : String) (next : DuState)
    (h : runFsDu st ev = ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    (∃ relPath, path = strOfBytes relPath ∧
      (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
    (∀ b ∈ path.toByteArray.data.toList, b.toNat < 128) := by
  cases st with
  | init =>
    cases ev with
    | init =>
      dsimp only [runFsDu, DirCap.readdirReq] at h
      injection h with _ hreq _
      injection hreq with hpath
      subst hpath
      have hdot : (strOfBytes [46]).toByteArray.data.toList = [46] := by decide
      refine ⟨⟨[46], dot_eq_strOfBytes_du, hdot⟩, ?_⟩
      rw [dot_eq_strOfBytes_du, hdot]
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      decide
    | _ => simp [runFsDu] at h
  | waitSend depth isRoot dirPath dirsVisited totalDirs totalFiles totalBytes frames work =>
    cases ev <;> simp [runFsDu] at h
  | waitReaddir depth isRoot dirPath dirsVisited totalDirs totalFiles totalBytes frames work =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes sz mtime data =>
        dsimp only [runFsDu] at h
        exact stepWork_readdir_path_safe dirsVisited _ _ totalBytes _ _ ch path next h
      | err e =>
        dsimp only [runFsDu] at h
        cases isRoot <;> simp [emitLine] at h
      | _ => simp [runFsDu] at h
    | _ => simp [runFsDu] at h
  | afterWrite pending cont =>
    cases ev with
    | okWord w =>
      dsimp only [runFsDu] at h
      cases pending with
      | nil =>
        cases cont with
        | continueWork dirsVisited totalDirs totalFiles totalBytes frames work =>
          exact stepWork_readdir_path_safe dirsVisited totalDirs totalFiles totalBytes frames work ch path next h
        | finishLog totalBytes totalFiles => cases h
      | cons b rest =>
        simp [emitLine] at h
    | _ => simp [runFsDu] at h
  | done code =>
    simp [runFsDu] at h

/-- **Visit-cap guarantee on the executed `runFsDu`:** once `dirsVisited = maxDuDirs`,
continuing work after a `consoleWrite` never issues another `ConsoleFsStep.sendFrozen` RPC. -/
theorem runFsDu_visitCap_no_send (totalDirs totalFiles totalBytes w ch : UInt64)
    (frames : List UInt64) (work : List DuWork) (req : FsReq) (next : DuState) :
    runFsDu (DuState.afterWrite [] (DuWriteCont.continueWork maxDuDirs totalDirs totalFiles totalBytes frames work))
      (ConsoleFsEvent.okWord w) ≠ ConsoleFsStep.sendFrozen ch req next := by
  intro h
  dsimp only [runFsDu, stepWork] at h
  cases hnext : nextActionableWork maxDuDirs work with
  | nil =>
    rw [hnext] at h
    simp [emitLine] at h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | finishDir _ =>
      simp [emitLine] at h
    | scanDir d p =>
      exact nextActionableWork_visitCap_no_scanDir work d p rest hnext

/-- **Fail-closed startup:** `runFsDu` rejects any non-`init` startup event with
`ConsoleFsStep.exit errInval` (`22`). -/
theorem runFsDu_rejects_bad_init (ev : ConsoleFsEvent) (h : ev ≠ ConsoleFsEvent.init) :
    runFsDu DuState.init ev = ConsoleFsStep.exit errInval := by
  cases ev with
  | init => exact absurd rfl h
  | okWord _ => rfl
  | okObj _ _ => rfl
  | err _ => rfl
  | okReply _ _ => rfl
  | okCfg _ _ => rfl

/-- **Root error fail-closed propagation:** if root `"."` fails with `FsResp.err e`, `runFsDu`
emits no stdout, logs `tag=709 v0=e v1=0` into `DuState.done e`, and exits `e` on the next
step. -/
theorem runFsDu_root_err_fails_closed
    (depth dirsVisited totalDirs totalFiles totalBytes e info : UInt64)
    (dirPath : List UInt8) (frames : List UInt64) (work : List DuWork)
    (evAfterLog : ConsoleFsEvent) :
    runFsDu (DuState.waitReaddir depth true dirPath dirsVisited totalDirs totalFiles totalBytes frames work)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (DuState.done e) ∧
    runFsDu (DuState.done e) evAfterLog = ConsoleFsStep.exit e :=
  ⟨rfl, rfl⟩

end IxOS.Util.Du
