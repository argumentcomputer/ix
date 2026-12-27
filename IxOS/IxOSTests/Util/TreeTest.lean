import IxOS.Util.Tree

/-!
# `IxOSTests.Util.TreeTest` — Axiom Fences & Execution Tests for `ix-tree` (`IxOS.Util.Tree`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Tree.runFsTree` and every
   public theorem in `IxOS.Util.Tree` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial actor-driver tests** simulating `tender.c` `ixos_actor_entry`
   verbatim (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as `ConsoleFsEvent.okReply` tag 4,
   `consoleWrite` tag 11 enforcing `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2
   delivering `ConsoleFsEvent.init`) across:
   - nested directories with unsorted input verified against deterministic pre-order sorted output,
   - MockFS single-file listing (`"F 21 hello.txt\n"`),
   - empty root directory,
   - depth cap (`maxTreeDepth = 16`),
   - visit cap (`maxTreeDirs = 128`),
   - root `FsResp.err` propagation (`tag=709`, exit `e`, zero spurious stdout),
   - subdirectory `FsResp.err` graceful continuation (`[err <e>]`),
   - adversarial oversized filename (> 4,093B) verifying strict `consoleWrite` slicing `≤ 4,093B`
     and non-ASCII sanitization,
   - adversarial oversized subdirectory path (≥ `maxTreePathBytes = 512`) failing closed without
     sending an oversized `FsReq.readdir`,
   - adversarial `readdir` wire edge cases (CRLF, missing trailing `\n`, blank lines, `"."`/`".."`,
     unknown kind bytes, empty size/name, filenames containing spaces),
   - adversarial non-`init` startup, unexpected `FsResp` variants, IPC `EPIPE`, and `consoleWrite`
     failures.
-/

set_option autoImplicit false

namespace IxOSTests.Util.TreeTest

open IxOS.Fs
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Tree

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Tree.runFsTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.runFsTree

/-- info: 'IxOS.Util.Tree.pathBytesExceed_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.pathBytesExceed_false_iff

/-- info: 'IxOS.Util.Tree.parseReaddirLine_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.parseReaddirLine_nil

/-- info: 'IxOS.Util.Tree.parseReaddirLine_invalid_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.parseReaddirLine_invalid_kind

/-- info: 'IxOS.Util.Tree.parseReaddirLine_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.parseReaddirLine_dir

/-- info: 'IxOS.Util.Tree.parseReaddirLine_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.parseReaddirLine_file

/-- info: 'IxOS.Util.Tree.parseReaddirLine_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.parseReaddirLine_ascii

/-- info: 'IxOS.Util.Tree.parseReaddirLine_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.parseReaddirLine_dot

/-- info: 'IxOS.Util.Tree.parseReaddirLine_dotdot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.parseReaddirLine_dotdot

/-- info: 'IxOS.Util.Tree.parseReaddirPayload_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.parseReaddirPayload_nil

/-- info: 'IxOS.Util.Tree.joinRelPath_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.joinRelPath_empty

/-- info: 'IxOS.Util.Tree.joinRelPath_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.joinRelPath_dot

/-- info: 'IxOS.Util.Tree.joinRelPath_subdir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.joinRelPath_subdir

/-- info: 'IxOS.Util.Tree.sortTreeEntries_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.sortTreeEntries_nil

/-- info: 'IxOS.Util.Tree.sortTreeEntries_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.sortTreeEntries_length

/-- info: 'IxOS.Util.Tree.mem_sortTreeEntries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.mem_sortTreeEntries

/-- info: 'IxOS.Util.Tree.treeEntryLt_asymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.treeEntryLt_asymm

/-- info: 'IxOS.Util.Tree.sortTreeEntries_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.sortTreeEntries_sorted

/-- info: 'IxOS.Util.Tree.indentSpaces_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.indentSpaces_length

/-- info: 'IxOS.Util.Tree.splitSlice_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.splitSlice_append

/-- info: 'IxOS.Util.Tree.splitSlice_fst_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.splitSlice_fst_le

/-- info: 'IxOS.Util.Tree.splitSlice_fst_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.splitSlice_fst_ne_nil

/-- info: 'IxOS.Util.Tree.splitSlice_snd_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.splitSlice_snd_lt

/-- info: 'IxOS.Util.Tree.prependDirWork_depthCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.prependDirWork_depthCap

/-- info: 'IxOS.Util.Tree.runFsTree_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.runFsTree_consoleWrite_bounded

/-- info: 'IxOS.Util.Tree.runFsTree_visitCap_no_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.runFsTree_visitCap_no_send

/-- info: 'IxOS.Util.Tree.runFsTree_rejects_non_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.runFsTree_rejects_non_init

/-- info: 'IxOS.Util.Tree.runFsTree_root_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.runFsTree_root_err

/-- info: 'IxOS.Util.Tree.runFsTree_readdir_path_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tree.runFsTree_readdir_path_safe

/-! ## 2. Faithful `tender.c` `ConsoleFsStep` Actor Harness -/

private structure TreeTrace where
  printed      : List String
  queriedPaths : List String
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat
  deriving BEq, Repr

private def TreeTrace.stdout (t : TreeTrace) : String :=
  t.printed.foldl (· ++ ·) ""

/-- Simulate `ixos_actor_entry` driving `runFsTree` against a virtual directory handler `fs`.
- `sendFrozen 0 (FsReq.readdir path)` queries `fs path` and enqueues `FsResp` for `recv 1`.
- `recv 1` delivers **`ConsoleFsEvent.okReply rep 0` (tag 4)** matching `tender.c:3059`.
- `consoleWrite text` enforces `text.toByteArray.size ≤ maxChunkBytes.toNat` (aborts with
  `exitCode = none` if exceeded!) and delivers `ConsoleFsEvent.okWord 0` (or `err 1` when
  `failWriteAt? = some wIdx`, omitting the failed write from stdout per `tender.c:3278`).
- `log tag v0 v1` records the log and delivers `ConsoleFsEvent.init` (`tender.c:2959`). -/
private def driveTree (fs : String → FsResp)
    (initEv : ConsoleFsEvent := ConsoleFsEvent.init)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (fuel : Nat := 8192) : TreeTrace :=
  let rec go (rem : Nat) (st : TreeState) (ev : ConsoleFsEvent)
      (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev : List String) (qRev : List String)
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW : Nat) : TreeTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, queriedPaths := qRev.reverse,
        logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
    | k + 1 =>
      match runFsTree st ev with
      | ConsoleFsStep.exit code =>
        { printed := outRev.reverse, queriedPaths := qRev.reverse,
          logs := logRev.reverse, exitCode := some code, maxWriteSize := maxW }
      | ConsoleFsStep.yield next =>
        go k next ConsoleFsEvent.init pendingResp? sIdx rIdx wIdx outRev qRev logRev maxW
      | ConsoleFsStep.log tag v0 v1 next =>
        go k next ConsoleFsEvent.init pendingResp? sIdx rIdx wIdx outRev qRev
          ((tag, v0, v1) :: logRev) maxW
      | ConsoleFsStep.sendFrozen ch req next =>
        if ch != 0 then
          { printed := outRev.reverse, queriedPaths := qRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
        else if failSendAt? == some sIdx then
          go k next (ConsoleFsEvent.err 1) pendingResp? (sIdx + 1) rIdx wIdx outRev qRev logRev maxW
        else
          match req with
          | FsReq.readdir path =>
            if path.toByteArray.size > maxTreePathBytes.toNat then
              { printed := outRev.reverse, queriedPaths := qRev.reverse,
                logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
            else
              let rep := fs path
              go k next (ConsoleFsEvent.okWord 0) (some rep) (sIdx + 1) rIdx wIdx
                outRev (path :: qRev) logRev maxW
          | _ =>
            { printed := outRev.reverse, queriedPaths := qRev.reverse,
              logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
      | ConsoleFsStep.recv ch next =>
        if ch != 1 then
          { printed := outRev.reverse, queriedPaths := qRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
        else if failRecvAt? == some rIdx then
          go k next (ConsoleFsEvent.err 1) none sIdx (rIdx + 1) wIdx outRev qRev logRev maxW
        else
          match pendingResp? with
          | some rep =>
            go k next (ConsoleFsEvent.okReply rep 0) none sIdx (rIdx + 1) wIdx outRev qRev logRev maxW
          | none =>
            go k next (ConsoleFsEvent.err 1) none sIdx (rIdx + 1) wIdx outRev qRev logRev maxW
      | ConsoleFsStep.consoleWrite text next =>
        let sz := text.toByteArray.size
        if sz > maxChunkBytes.toNat then
          { printed := outRev.reverse, queriedPaths := qRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := max maxW sz }
        else if failWriteAt? == some wIdx then
          go k next (ConsoleFsEvent.err 1) pendingResp? sIdx rIdx (wIdx + 1)
            outRev qRev logRev (max maxW sz)
        else
          go k next (ConsoleFsEvent.okWord 0) pendingResp? sIdx rIdx (wIdx + 1)
            (text :: outRev) qRev logRev (max maxW sz)
      | _ =>
        { printed := outRev.reverse, queriedPaths := qRev.reverse,
          logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
  go fuel TreeState.init initEv none 0 0 0 [] [] [] 0

private def okDir (s : String) : FsResp :=
  let ba := s.toByteArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def okDirBytes (bs : List UInt8) : FsResp :=
  let ba := ByteArray.mk bs.toArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-tree]: {name}")
  IO.println s!"PASS [ix-tree]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Nested directories with unsorted filesystem order -> deterministic sorted pre-order tree.
  let nestedFs : String → FsResp
    | "."        => okDir "F 25 hello.txt\nD 0 docs\nF 10 alpha.md\nD 0 bin\n"
    | "bin"      => okDir ""
    | "docs"     => okDir "F 42 notes.txt\nD 0 sub\n"
    | "docs/sub" => okDir "F 7 deep.txt\n"
    | _          => FsResp.err errNoEnt
  let tNested := driveTree nestedFs
  let expectedNested :=
    "./\n" ++
    "  +- bin/\n" ++
    "  +- docs/\n" ++
    "    +- sub/\n" ++
    "      +- deep.txt (7B)\n" ++
    "    +- notes.txt (42B)\n" ++
    "  +- alpha.md (10B)\n" ++
    "  +- hello.txt (25B)\n" ++
    "3 dirs, 4 files\n"
  check "nested dirs render deterministic sorted pre-order tree, log (714,3,4), exit 0"
    (tNested.stdout == expectedNested &&
     tNested.queriedPaths == [".", "bin", "docs", "docs/sub"] &&
     tNested.logs == [(714, 3, 4)] &&
     tNested.exitCode == some 0 &&
     tNested.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 2. MockFS single-file listing (exact `linux_fs_demo_sips.c:231` `"F 21 hello.txt\n"`).
  let mockFs : String → FsResp
    | _ => okDir "F 21 hello.txt\n"
  let tMock := driveTree mockFs
  let expectedMock :=
    "./\n" ++
    "  +- hello.txt (21B)\n" ++
    "0 dirs, 1 files\n"
  check "MockFS single-file listing renders exact tree, logs (714,0,1), exits 0"
    (tMock.stdout == expectedMock &&
     tMock.queriedPaths == ["."] &&
     tMock.logs == [(714, 0, 1)] &&
     tMock.exitCode == some 0)

  -- 3. Empty root directory.
  let emptyFs : String → FsResp
    | "." => okDir ""
    | _   => FsResp.err errNoEnt
  let tEmpty := driveTree emptyFs
  check "empty root dir renders header + 0 dirs, 0 files, logs (714,0,0), exits 0"
    (tEmpty.stdout == "./\n0 dirs, 0 files\n" &&
     tEmpty.queriedPaths == ["."] &&
     tEmpty.logs == [(714, 0, 0)] &&
     tEmpty.exitCode == some 0)

  -- 4. Depth cap (`maxTreeDepth = 16`): chain of 20 nested directories stops scanning at depth 15.
  let deepPath (k : Nat) : String :=
    if k == 0 then "."
    else String.intercalate "/" ((List.range k).map fun i => s!"d{i + 1}")
  let deepFs : String → FsResp := fun p =>
    match (List.range 20).find? (fun k => deepPath k == p) with
    | some k =>
      if k < 16 then okDir s!"D 0 d{k + 1}\n"
      else okDir "F 99 too_deep.txt\n"
    | none => FsResp.err errNoEnt
  let tDeep := driveTree deepFs
  let expectedDeepQueries := (List.range 16).map deepPath
  check "depth cap (maxTreeDepth=16) queries depths 0..15, prints d16/, never enters d16"
    (tDeep.queriedPaths == expectedDeepQueries &&
     tDeep.queriedPaths.length == 16 &&
     tDeep.printed.any (fun s => s == "                                +- d16/\n") &&
     !(tDeep.printed.any (fun s => s == "                                  +- too_deep.txt (99B)\n")) &&
     tDeep.logs == [(714, 16, 0)] &&
     tDeep.exitCode == some 0)

  -- 5. Visit cap (`maxTreeDirs = 128`): 140 subdirs in root -> queries root + first 127 only.
  let pad3 (n : Nat) : String :=
    if n < 10 then s!"00{n}"
    else if n < 100 then s!"0{n}"
    else s!"{n}"
  let wideRootListing : String :=
    ((List.range 140).map fun i => s!"D 0 d{pad3 i}\n").foldl (· ++ ·) ""
  let wideFs : String → FsResp := fun p =>
    if p == "." then okDir wideRootListing
    else okDir "F 1 leaf.txt\n"
  let tWide := driveTree wideFs (fuel := 16384)
  check "visit cap (maxTreeDirs=128) caps total readdir calls at 128 while printing all 140 root dirs"
    (tWide.queriedPaths.length == 128 &&
     tWide.queriedPaths.head? == some "." &&
     tWide.queriedPaths.getLast? == some "d126" &&
     tWide.logs == [(714, 140, 127)] &&
     tWide.exitCode == some 0 &&
     tWide.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 6. Root FS errors (`EACCES = 13` and `ENOENT = 2`): zero stdout, log (709, e, 0), exit e.
  let tRootAcces := driveTree (fun _ => FsResp.err errAcces)
  let tRootNoEnt := driveTree (fun _ => FsResp.err errNoEnt)
  check "root FsResp.err emits no stdout, logs (709, e, 0), and exits e"
    (tRootAcces.printed == [] && tRootAcces.logs == [(709, 13, 0)] && tRootAcces.exitCode == some 13 &&
     tRootNoEnt.printed == [] && tRootNoEnt.logs == [(709, 2, 0)] && tRootNoEnt.exitCode == some 2)

  -- 7. Subdirectory FS error (`EACCES = 13`): prints indented `[err 13]` and continues siblings.
  let subErrFs : String → FsResp
    | "."      => okDir "D 0 secret\nF 5 ok.txt\n"
    | "secret" => FsResp.err errAcces
    | _        => FsResp.err errNoEnt
  let tSubErr := driveTree subErrFs
  let expectedSubErr :=
    "./\n" ++
    "  +- secret/\n" ++
    "    [err 13]\n" ++
    "  +- ok.txt (5B)\n" ++
    "1 dirs, 1 files\n"
  check "subdir FsResp.err prints indented [err 13] and continues cleanly to exit 0"
    (tSubErr.stdout == expectedSubErr &&
     tSubErr.logs == [(714, 1, 1)] &&
     tSubErr.exitCode == some 0)

  -- 8. Adversarial oversized filename (> 4,093B) with printable ASCII bytes: sliced <= 4,093B per write!
  let longNameBytes : List UInt8 :=
    repeatBytes 500 [97, 98, 99, 100, 101, 102, 103, 104, 106, 105] -- 5,000 printable ASCII bytes!
  let longEntryLine : List UInt8 := [70, 32, 57, 32] ++ longNameBytes ++ [10]
  let longFs : String → FsResp
    | "." => okDirBytes longEntryLine
    | _   => FsResp.err errNoEnt
  let tLong := driveTree longFs
  let expectedLongLine :=
    strOfBytes (formatTreeLine 1 { isDir := false, sizeBytes := [57], name := longNameBytes })
  check "adversarial 5,000B ASCII filename slices every consoleWrite <= 4,093B with exact output"
    (tLong.exitCode == some 0 &&
     tLong.maxWriteSize == maxChunkBytes.toNat &&
     tLong.printed.all (fun s => s.toByteArray.size ≤ maxChunkBytes.toNat) &&
     tLong.printed.length == 4 &&
     tLong.printed.map (fun s => s.toByteArray.size) == [3, 4093, 918, 16] &&
     tLong.stdout == "./\n" ++ expectedLongLine ++ "0 dirs, 1 files\n" &&
     tLong.logs == [(714, 0, 1)])

  -- 9. Exact path-length cap (`maxTreePathBytes = 249`): 249B subdir accepted; 250B and 600B
  --    refused with `[err 22]` without sending an oversized `FsReq.readdir`!
  let dir249 : String := String.ofList (List.replicate 249 'a')
  let dir250 : String := String.ofList (List.replicate 250 'b')
  let bigDirName : String := String.ofList (List.replicate 600 'd')
  let pathCapFs : String → FsResp := fun p =>
    if p == "." then okDir s!"D 0 {dir249}\nD 0 {dir250}\nD 0 {bigDirName}\n"
    else if p == dir249 then okDir "F 3 leaf.txt\n"
    else FsResp.err errNoEnt
  let tPathCap := driveTree pathCapFs
  let expectedPathCap :=
    s!"./\n  +- {dir249}/\n    +- leaf.txt (3B)\n  +- {dir250}/\n    [err 22]\n" ++
    s!"  +- {bigDirName}/\n    [err 22]\n3 dirs, 1 files\n"
  check "path cap (maxTreePathBytes=249): 249B ok, 250B & 600B refuse readdir and emit [err 22]"
    (tPathCap.queriedPaths == [".", dir249] &&
     tPathCap.stdout == expectedPathCap &&
     tPathCap.logs == [(714, 3, 1)] &&
     tPathCap.exitCode == some 0)

  -- 10. Adversarial `readdir` wire quirks: missing trailing `\n`, blank lines, `.` / `..`,
  --     unknown kinds (`L`, `X`), empty size/name, spaces inside filename.
  let quirkyPayload :=
    "D 0 .\nD 0 ..\n\nL 0 link\nX 5 bad\nF  nosize\nF 9 \nF 12 my file.txt\nF 3 no_nl"
  let tQuirk := driveTree (fun _ => okDir quirkyPayload)
  let expectedQuirk :=
    "./\n" ++
    "  +- my file.txt (12B)\n" ++
    "  +- no_nl (3B)\n" ++
    "0 dirs, 2 files\n"
  check "adversarial readdir quirks (no trailing \\n, ./.., bad kinds, spaces) parsed safely"
    (tQuirk.stdout == expectedQuirk &&
     tQuirk.logs == [(714, 0, 2)] &&
     tQuirk.exitCode == some 0)

  -- 11. Adversarial fail-closed startup, unexpected FsResp, IPC EPIPE, and consoleWrite errors.
  let tBadInitWord := driveTree mockFs (initEv := ConsoleFsEvent.okWord 0)
  let tBadInitErr  := driveTree mockFs (initEv := ConsoleFsEvent.err 1)
  let tBadInitRep  := driveTree mockFs (initEv := ConsoleFsEvent.okReply (FsResp.okUnit 0) 0)
  let tSendFail    := driveTree mockFs (failSendAt? := some 0)
  let tRecvFail    := driveTree mockFs (failRecvAt? := some 0)
  let tBadResp     := driveTree (fun _ => FsResp.okUnit 0)
  let tWriteFail0  := driveTree mockFs (failWriteAt? := some 0)
  let tWriteFail1  := driveTree mockFs (failWriteAt? := some 1)
  let tWriteFail2  := driveTree mockFs (failWriteAt? := some 2)
  let tLongFailMid := driveTree longFs (failWriteAt? := some 2)
  check "adversarial non-init, EPIPE, bad FsResp, and consoleWrite errors fail closed"
    (tBadInitWord.exitCode == some 91 && tBadInitWord.queriedPaths == [] &&
     tBadInitErr.exitCode == some 91 && tBadInitErr.queriedPaths == [] &&
     tBadInitRep.exitCode == some 91 && tBadInitRep.queriedPaths == [] &&
     tSendFail.exitCode == some 32 &&
     tRecvFail.exitCode == some 32 &&
     tBadResp.exitCode == some 91 &&
     tWriteFail0.exitCode == some 91 && tWriteFail0.printed == [] &&
     tWriteFail1.exitCode == some 91 && tWriteFail1.printed == ["./\n"] &&
     tWriteFail2.exitCode == some 91 && tWriteFail2.printed == ["./\n", "  +- hello.txt (21B)\n"] &&
     tLongFailMid.exitCode == some 91 && tLongFailMid.printed.length == 2)

  -- 12. Direct pure helper sanity checks.
  let eDir : TreeEntry := { isDir := true, sizeBytes := [48], name := [100, 111, 99, 115] }
  let eFile : TreeEntry := { isDir := false, sizeBytes := [50, 49], name := [97] }
  check "pure helpers parseReaddirLine / joinRelPath / sortTreeEntries / indentSpaces / splitSlice"
    (parseReaddirLine [] == none &&
     parseReaddirLine "D 0 docs".toByteArray.data.toList == some eDir &&
     parseReaddirLine "F 21 a".toByteArray.data.toList == some eFile &&
     parseReaddirLine "D 0 .".toByteArray.data.toList == none &&
     parseReaddirLine "D 0 ..".toByteArray.data.toList == none &&
     parseReaddirLine "S 0 sock".toByteArray.data.toList == none &&
     joinRelPath [] [97] == [97] &&
     joinRelPath [46] [97] == [97] &&
     joinRelPath [100] [97] == [100, 47, 97] &&
     sortTreeEntries [eFile, eDir] == [eDir, eFile] &&
     (indentSpaces 0).length == 0 &&
     (indentSpaces 3).length == 6 &&
     (indentSpaces 100).length == 32 &&
     splitSlice 2 [1, 2, 3, 4] == ([1, 2], [3, 4]))

  -- 13. Adversarial `\r`-aliasing attack (`"F 5 secret\r\n"` & `"f 5 secret\r\n"` alongside
  --     `"F 5 secret\n"`, and `"D 0 dir\r\n"` alongside `"D 0 dir\n"`):
  --     entries with trailing `\r` are rejected fail-closed and NEVER alias `"secret"` or `"dir"`!
  let crFs : String → FsResp
    | "."   => okDir "F 5 secret\r\nf 5 secret\r\nF 5 secret\nD 0 dir\r\nD 0 dir\n"
    | "dir" => okDir "F 7 inner.txt\n"
    | _     => FsResp.err errNoEnt
  let tCr := driveTree crFs
  check "adversarial \\r-aliasing entries rejected fail-closed (secret printed once, dir scanned once)"
    (tCr.queriedPaths == [".", "dir"] &&
     tCr.stdout == "./\n  +- dir/\n    +- inner.txt (7B)\n  +- secret (5B)\n1 dirs, 2 files\n" &&
     tCr.logs == [(714, 1, 2)] &&
     tCr.exitCode == some 0 &&
     parseReaddirLine "F 5 secret\r".toByteArray.data.toList == none &&
     parseReaddirLine "D 0 dir\r".toByteArray.data.toList == none)

  -- 14. Adversarial non-ASCII `"diré"` vs `"dir??"` and `"café"` vs `"caf??"` path-aliasing attack
  --     (plus NUL, backslash, slash): non-ASCII & unsafe entries rejected fail-closed so `"dir??"`
  --     is scanned ONCE and `"caf??"` is printed ONCE with zero `'?'` aliasing!
  let direBytes   : List UInt8 := [100, 105, 114, 0xC3, 0xA9] -- "diré"
  let cafeBytes   : List UInt8 := [99, 97, 102, 0xC3, 0xA9]   -- "café"
  let subNulBytes : List UInt8 := [115, 117, 98, 0, 120]      -- "sub\0x"
  let aliasRoot : List UInt8 :=
    [68, 32, 48, 32] ++ direBytes ++ [10] ++
    "D 0 dir??\n".toByteArray.data.toList ++
    [70, 32, 55, 32] ++ cafeBytes ++ [10] ++
    "F 11 caf??\n".toByteArray.data.toList ++
    [68, 32, 48, 32] ++ subNulBytes ++ [10] ++
    "D 0 sub\nF 3 bad\\x\nF 4 bad/x\n".toByteArray.data.toList
  let aliasFs : String → FsResp
    | "."     => okDirBytes aliasRoot
    | "dir??" => okDir "F 20 inside.txt\n"
    | "sub"   => okDir "F 5 ok.txt\n"
    | _       => FsResp.err errNoEnt
  let tAlias := driveTree aliasFs
  let expectedAlias :=
    "./\n" ++
    "  +- dir??/\n" ++
    "    +- inside.txt (20B)\n" ++
    "  +- sub/\n" ++
    "    +- ok.txt (5B)\n" ++
    "  +- caf?? (11B)\n" ++
    "2 dirs, 3 files\n"
  check "adversarial non-ASCII diré/café & NUL/\\// aliasing rejected (dir?? & sub scanned once)"
    (tAlias.queriedPaths == [".", "dir??", "sub"] &&
     tAlias.stdout == expectedAlias &&
     tAlias.logs == [(714, 2, 3)] &&
     tAlias.exitCode == some 0)

end IxOSTests.Util.TreeTest
