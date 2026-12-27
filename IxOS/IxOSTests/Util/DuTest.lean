import IxOS.Util.Du

/-!
# `IxOSTests.Util.DuTest` — Axiom Fences & Execution Tests for `ix-du` (`IxOS.Util.Du`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Du.runFsDu` and every
   public theorem in `IxOS.Util.Du` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial actor-driver tests** simulating `tender.c` `ixos_actor_entry`
   verbatim (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as `ConsoleFsEvent.okReply` tag 4,
   `consoleWrite` tag 11 enforcing `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2
   delivering `ConsoleFsEvent.init`) across:
   - empty root directory (`0B  ./\ntotal: 0B  0 dirs  0 files\n`, `tag=724 (0,0)`),
   - MockFS single-file directory (`"F 21 hello.txt\n"`),
   - nested multi-level tree with unsorted entries and non-zero directory metadata sizes
     verifying exact deterministic post-order output and cumulative subtree byte totals,
   - depth cap (`maxDuDepth = 16`, 20-deep chain stops after depth 16),
   - visit cap (`maxDuDirs = 128`, 140 subdirs caps total `readdir` RPCs at 128),
   - root `FsResp.err` propagation (`tag=709`, exit `e`, zero stdout),
   - subdirectory `FsResp.err` (`[err 13]  secret/\n`, continues siblings cleanly to exit `0`),
   - exact 255B subdir path acceptance vs 256B subdir path refusal (`[err 22]`),
   - adversarial 5,000B non-ASCII subdir path testing both > 255B `readdir` refusal and
     > 4,093B lazy `consoleWrite` slicing (`≤ 4,093B`),
   - adversarial `readdir` wire edge cases (CRLF, missing trailing `\n`, blank lines, `.`/`..`,
     unknown kinds, malformed/overflow file sizes defaulting to `0`, spaces in filenames),
   - adversarial non-`init` startup (`exit errInval = 22`), IPC `EPIPE` (`exit 32`), unexpected
     `FsResp` variants, and `consoleWrite` failures (`exit 91`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.DuTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Du

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Du.runFsDu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.runFsDu

/-- info: 'IxOS.Util.Du.pathBytesExceed_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.pathBytesExceed_false_iff

/-- info: 'IxOS.Util.Du.parseReaddirLine_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.parseReaddirLine_nil

/-- info: 'IxOS.Util.Du.parseReaddirLine_invalid_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.parseReaddirLine_invalid_kind

/-- info: 'IxOS.Util.Du.parseReaddirLine_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.parseReaddirLine_dir

/-- info: 'IxOS.Util.Du.parseReaddirLine_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.parseReaddirLine_file

/-- info: 'IxOS.Util.Du.parseReaddirLine_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.parseReaddirLine_ascii

/-- info: 'IxOS.Util.Du.parseReaddirLine_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.parseReaddirLine_dot

/-- info: 'IxOS.Util.Du.parseReaddirLine_dotdot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.parseReaddirLine_dotdot

/-- info: 'IxOS.Util.Du.parseReaddirPayload_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.parseReaddirPayload_nil

/-- info: 'IxOS.Util.Du.sumFileSizes_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Du.sumFileSizes_append

/-- info: 'IxOS.Util.Du.countFiles_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Du.countFiles_append

/-- info: 'IxOS.Util.Du.extractSortedSubdirs_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.extractSortedSubdirs_sorted

/-- info: 'IxOS.Util.Du.prependChildWork_depthCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.prependChildWork_depthCap

/-- info: 'IxOS.Util.Du.popFrame_root' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Util.Du.popFrame_root

/-- info: 'IxOS.Util.Du.popFrame_child' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Util.Du.popFrame_child

/-- info: 'IxOS.Util.Du.runFsDu_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.runFsDu_consoleWrite_bounded

/-- info: 'IxOS.Util.Du.runFsDu_readdir_path_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.runFsDu_readdir_path_bounded

/-- info: 'IxOS.Util.Du.runFsDu_readdir_path_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.runFsDu_readdir_path_safe

/-- info: 'IxOS.Util.Du.runFsDu_visitCap_no_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.runFsDu_visitCap_no_send

/-- info: 'IxOS.Util.Du.runFsDu_rejects_bad_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.runFsDu_rejects_bad_init

/-- info: 'IxOS.Util.Du.runFsDu_root_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Du.runFsDu_root_err_fails_closed

/-! ## 2. Faithful `tender.c` `ConsoleFsStep` Actor Harness -/

private structure DuTrace where
  printed      : List String
  queriedPaths : List String
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat
  maxPathSize  : Nat
  deriving BEq, Repr

private def DuTrace.stdout (t : DuTrace) : String :=
  t.printed.foldl (· ++ ·) ""

/-- Simulate `ixos_actor_entry` driving `runFsDu` against a virtual directory handler `fs`.
- `sendFrozen 0 (FsReq.readdir path)` enforces `path.toByteArray.size ≤ maxDuPathBytes.toNat`,
  queries `fs path`, and enqueues `FsResp` for `recv 1`.
- `recv 1` delivers **`ConsoleFsEvent.okReply rep 0` (tag 4)** matching `tender.c`.
- `consoleWrite text` enforces `text.toByteArray.size ≤ maxChunkBytes.toNat` (aborting with
  `exitCode = none` if exceeded) and delivers `ConsoleFsEvent.okWord 0` (or `err 1` when
  `failWriteAt? = some wIdx`).
- `log tag v0 v1` records the log and delivers `ConsoleFsEvent.init`. -/
private def driveDu (fs : String → FsResp)
    (initEv : ConsoleFsEvent := ConsoleFsEvent.init)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (fuel : Nat := 8192) : DuTrace :=
  let rec go (rem : Nat) (st : DuState) (ev : ConsoleFsEvent)
      (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev : List String) (qRev : List String)
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW maxP : Nat) : DuTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, queriedPaths := qRev.reverse,
        logs := logRev.reverse, exitCode := none,
        maxWriteSize := maxW, maxPathSize := maxP }
    | k + 1 =>
      match runFsDu st ev with
      | ConsoleFsStep.exit code =>
        { printed := outRev.reverse, queriedPaths := qRev.reverse,
          logs := logRev.reverse, exitCode := some code,
          maxWriteSize := maxW, maxPathSize := maxP }
      | ConsoleFsStep.yield next =>
        go k next ConsoleFsEvent.init pendingResp? sIdx rIdx wIdx outRev qRev logRev maxW maxP
      | ConsoleFsStep.log tag v0 v1 next =>
        go k next ConsoleFsEvent.init pendingResp? sIdx rIdx wIdx outRev qRev
          ((tag, v0, v1) :: logRev) maxW maxP
      | ConsoleFsStep.sendFrozen ch req next =>
        if ch != 0 then
          { printed := outRev.reverse, queriedPaths := qRev.reverse,
            logs := logRev.reverse, exitCode := none,
            maxWriteSize := maxW, maxPathSize := maxP }
        else if failSendAt? == some sIdx then
          go k next (ConsoleFsEvent.err 1) pendingResp? (sIdx + 1) rIdx wIdx
            outRev qRev logRev maxW maxP
        else
          match req with
          | FsReq.readdir path =>
            let psz := path.toByteArray.size
            if psz > maxDuPathBytes.toNat then
              { printed := outRev.reverse, queriedPaths := qRev.reverse,
                logs := logRev.reverse, exitCode := none,
                maxWriteSize := maxW, maxPathSize := max maxP psz }
            else
              let rep := fs path
              go k next (ConsoleFsEvent.okWord 0) (some rep) (sIdx + 1) rIdx wIdx
                outRev (path :: qRev) logRev maxW (max maxP psz)
          | _ =>
            { printed := outRev.reverse, queriedPaths := qRev.reverse,
              logs := logRev.reverse, exitCode := none,
              maxWriteSize := maxW, maxPathSize := maxP }
      | ConsoleFsStep.recv ch next =>
        if ch != 1 then
          { printed := outRev.reverse, queriedPaths := qRev.reverse,
            logs := logRev.reverse, exitCode := none,
            maxWriteSize := maxW, maxPathSize := maxP }
        else if failRecvAt? == some rIdx then
          go k next (ConsoleFsEvent.err 1) none sIdx (rIdx + 1) wIdx
            outRev qRev logRev maxW maxP
        else
          match pendingResp? with
          | some rep =>
            go k next (ConsoleFsEvent.okReply rep 0) none sIdx (rIdx + 1) wIdx
              outRev qRev logRev maxW maxP
          | none =>
            go k next (ConsoleFsEvent.err 1) none sIdx (rIdx + 1) wIdx
              outRev qRev logRev maxW maxP
      | ConsoleFsStep.consoleWrite text next =>
        let sz := text.toByteArray.size
        if sz > maxChunkBytes.toNat then
          { printed := outRev.reverse, queriedPaths := qRev.reverse,
            logs := logRev.reverse, exitCode := none,
            maxWriteSize := max maxW sz, maxPathSize := maxP }
        else if failWriteAt? == some wIdx then
          go k next (ConsoleFsEvent.err 1) pendingResp? sIdx rIdx (wIdx + 1)
            outRev qRev logRev (max maxW sz) maxP
        else
          go k next (ConsoleFsEvent.okWord 0) pendingResp? sIdx rIdx (wIdx + 1)
            (text :: outRev) qRev logRev (max maxW sz) maxP
      | _ =>
        { printed := outRev.reverse, queriedPaths := qRev.reverse,
          logs := logRev.reverse, exitCode := none,
          maxWriteSize := maxW, maxPathSize := maxP }
  go fuel DuState.init initEv none 0 0 0 [] [] [] 0 0

private def okDir (s : String) : FsResp :=
  let ba := s.toByteArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def okDirBytes (bs : List UInt8) : FsResp :=
  let ba := ByteArray.mk bs.toArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-du]: {name}")
  IO.println s!"PASS [ix-du]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Empty root directory.
  let emptyFs : String → FsResp
    | "." => okDir ""
    | _   => FsResp.err errNoEnt
  let tEmpty := driveDu emptyFs
  check "empty root dir renders 0B ./ + total 0B 0 dirs 0 files, logs (724,0,0), exits 0"
    (tEmpty.stdout == "0B  ./\ntotal: 0B  0 dirs  0 files\n" &&
     tEmpty.queriedPaths == ["."] &&
     tEmpty.logs == [(724, 0, 0)] &&
     tEmpty.exitCode == some 0)

  -- 2. MockFS single-file directory (`"F 21 hello.txt\n"`).
  let mockFs : String → FsResp
    | _ => okDir "F 21 hello.txt\n"
  let tMock := driveDu mockFs
  check "MockFS single-file dir renders 21B ./ + summary, logs (724,21,1), exits 0"
    (tMock.stdout == "21B  ./\ntotal: 21B  0 dirs  1 files\n" &&
     tMock.queriedPaths == ["."] &&
     tMock.logs == [(724, 21, 1)] &&
     tMock.exitCode == some 0)

  -- 3. Nested multi-level tree (unsorted input + non-zero dir metadata sizes) ->
  --    deterministic post-order cumulative subtree totals (child dirs before parent).
  let nestedFs : String → FsResp
    | "."        => okDir "F 25 hello.txt\nD 4096 docs\nF 10 alpha.md\nD 4096 bin\n"
    | "bin"      => okDir ""
    | "docs"     => okDir "F 42 notes.txt\nD 4096 sub\nD 4096 a\n"
    | "docs/a"   => okDir "F 100 readme.md\n"
    | "docs/sub" => okDir "F 7 deep.txt\nF 3 more.txt\n"
    | _          => FsResp.err errNoEnt
  let tNested := driveDu nestedFs
  let expectedNested :=
    "0B  bin/\n" ++
    "100B  docs/a/\n" ++
    "10B  docs/sub/\n" ++
    "152B  docs/\n" ++
    "187B  ./\n" ++
    "total: 187B  4 dirs  6 files\n"
  check "nested multi-level tree prints deterministic post-order cumulative subtree totals"
    (tNested.stdout == expectedNested &&
     tNested.queriedPaths == [".", "bin", "docs", "docs/a", "docs/sub"] &&
     tNested.logs == [(724, 187, 6)] &&
     tNested.exitCode == some 0 &&
     tNested.maxWriteSize ≤ maxChunkBytes.toNat &&
     tNested.maxPathSize ≤ maxDuPathBytes.toNat)

  -- 4. Depth cap (`maxDuDepth = 16`): chain of 20 nested directories stops after depth 16.
  let deepPath (k : Nat) : String :=
    if k == 0 then "."
    else String.intercalate "/" ((List.range k).map fun i => s!"d{i + 1}")
  let deepFs : String → FsResp := fun p =>
    match (List.range 20).find? (fun k => deepPath k == p) with
    | some k => okDir s!"F 10 f.txt\nD 0 d{k + 1}\n"
    | none   => FsResp.err errNoEnt
  let tDeep := driveDu deepFs
  let expectedDeepQueries := (List.range 17).map deepPath
  check "depth cap (maxDuDepth=16) queries depths 0..16, accumulates 170B post-order, never enters d17"
    (tDeep.queriedPaths == expectedDeepQueries &&
     tDeep.queriedPaths.length == 17 &&
     tDeep.printed.head? == some s!"10B  {deepPath 16}/\n" &&
     tDeep.printed.any (fun s => s == "170B  ./\n") &&
     tDeep.printed.getLast? == some "total: 170B  16 dirs  17 files\n" &&
     tDeep.logs == [(724, 170, 17)] &&
     tDeep.exitCode == some 0)

  -- 5. Visit cap (`maxDuDirs = 128`): 140 subdirs in root -> queries root + first 127 only.
  let pad3 (n : Nat) : String :=
    if n < 10 then s!"00{n}"
    else if n < 100 then s!"0{n}"
    else s!"{n}"
  let wideRootListing : String :=
    "F 5 root.txt\n" ++
    ((List.range 140).map fun i => s!"D 0 d{pad3 i}\n").foldl (· ++ ·) ""
  let wideFs : String → FsResp := fun p =>
    if p == "." then okDir wideRootListing
    else okDir "F 2 leaf.txt\n"
  let tWide := driveDu wideFs (fuel := 16384)
  check "visit cap (maxDuDirs=128) caps total readdir calls at 128 and finishes root cleanly"
    (tWide.queriedPaths.length == 128 &&
     tWide.queriedPaths.head? == some "." &&
     tWide.queriedPaths.getLast? == some "d126" &&
     tWide.printed.any (fun s => s == "259B  ./\n") &&
     tWide.printed.getLast? == some "total: 259B  127 dirs  128 files\n" &&
     tWide.logs == [(724, 259, 128)] &&
     tWide.exitCode == some 0 &&
     tWide.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 6. Root FS errors (`EACCES = 13` and `ENOENT = 2`): no stdout, log (709, e, 0), exit e.
  let tRootAcces := driveDu (fun _ => FsResp.err errAcces)
  let tRootNoEnt := driveDu (fun _ => FsResp.err errNoEnt)
  check "root FsResp.err emits no stdout, logs (709, e, 0), and exits e"
    (tRootAcces.printed == [] && tRootAcces.logs == [(709, 13, 0)] && tRootAcces.exitCode == some 13 &&
     tRootNoEnt.printed == [] && tRootNoEnt.logs == [(709, 2, 0)] && tRootNoEnt.exitCode == some 2)

  -- 7. Subdirectory FS error (`EACCES = 13`): prints `[err 13]  secret/\n` and continues siblings.
  let subErrFs : String → FsResp
    | "."      => okDir "D 0 secret\nF 5 root.txt\nD 0 ok\nD 0 zzz\n"
    | "ok"     => okDir "F 10 a.txt\n"
    | "secret" => FsResp.err errAcces
    | "zzz"    => okDir "F 20 z.txt\n"
    | _        => FsResp.err errNoEnt
  let tSubErr := driveDu subErrFs
  let expectedSubErr :=
    "10B  ok/\n" ++
    "[err 13]  secret/\n" ++
    "20B  zzz/\n" ++
    "35B  ./\n" ++
    "total: 35B  2 dirs  3 files\n"
  check "subdir FsResp.err prints [err 13]  secret/ and continues cleanly to exit 0"
    (tSubErr.stdout == expectedSubErr &&
     tSubErr.logs == [(724, 35, 3)] &&
     tSubErr.exitCode == some 0)

  -- 8. Exact path-length boundary: 249B subdir path is accepted; 250B subdir path is refused.
  let dir249 : String := String.ofList (List.replicate 249 'a')
  let dir250 : String := String.ofList (List.replicate 250 'b')
  let pathCapFs : String → FsResp := fun p =>
    if p == "." then okDir s!"D 0 {dir249}\nD 0 {dir250}\nF 1 r.txt\n"
    else if p == dir249 then okDir "F 3 leaf.txt\n"
    else FsResp.err errNoEnt
  let tPathCap := driveDu pathCapFs
  let expectedPathCap :=
    s!"3B  {dir249}/\n" ++
    s!"[err 22]  {dir250}/\n" ++
    "4B  ./\n" ++
    "total: 4B  1 dirs  2 files\n"
  check "path cap (maxDuPathBytes=249) accepts 249B subdir and refuses 250B subdir with [err 22]"
    (tPathCap.queriedPaths == [".", dir249] &&
     tPathCap.maxPathSize == 249 &&
     tPathCap.stdout == expectedPathCap &&
     tPathCap.logs == [(724, 4, 2)] &&
     tPathCap.exitCode == some 0)

  -- 9. Adversarial oversized 5,000B ASCII subdir name:
  --    refused before `FsReq.readdir` (> 249B) AND error line (> 4,093B) sliced <= 4,093B per write!
  let longDirBytes : List UInt8 :=
    repeatBytes 500 [97, 98, 99, 100, 101, 102, 103, 104, 106, 105] -- 5,000 printable ASCII bytes!
  let longPayload : List UInt8 :=
    [68, 32, 48, 32] ++ longDirBytes ++ [10] ++ "F 9 ok.txt\n".toByteArray.data.toList
  let longFs : String → FsResp
    | "." => okDirBytes longPayload
    | _   => FsResp.err errNoEnt
  let tLong := driveDu longFs
  let expectedErrLine := strOfBytes (formatErrLine errInval longDirBytes)
  check "adversarial 5,000B ASCII subdir refuses readdir (>249B) and slices consoleWrite <= 4,093B"
    (tLong.queriedPaths == ["."] &&
     tLong.maxPathSize == 1 &&
     tLong.exitCode == some 0 &&
     tLong.maxWriteSize == maxChunkBytes.toNat &&
     tLong.printed.all (fun s => s.toByteArray.size ≤ maxChunkBytes.toNat) &&
     tLong.printed.map (fun s => s.toByteArray.size) == [4093, 919, 7, 27] &&
     tLong.stdout == expectedErrLine ++ "9B  ./\ntotal: 9B  0 dirs  1 files\n" &&
     tLong.logs == [(724, 9, 1)])

  -- 10. Adversarial `readdir` wire quirks: missing trailing `\n`, blank lines, `.` / `..`,
  --     unknown kinds (`L`, `X`), malformed / overflow `>= 2^63` file sizes (default to 0B),
  --     spaces in filename.
  let quirkyPayload :=
    "D 0 .\nD 0 ..\n\nL 99 link\nX 5 bad\nF  nosize\nF 9 \n" ++
    "F abc badsize.txt\nF 9223372036854775808 over63.txt\n" ++
    "F 12 my file.txt\nF 3 no_nl"
  let tQuirk := driveDu (fun _ => okDir quirkyPayload)
  check "adversarial readdir quirks (no trailing \\n, ./.., bad kinds, malformed/overflow sizes, spaces)"
    (tQuirk.stdout == "15B  ./\ntotal: 15B  0 dirs  4 files\n" &&
     tQuirk.logs == [(724, 15, 4)] &&
     tQuirk.exitCode == some 0)

  -- 11. Adversarial non-`init` startup (`exit errInval = 22`), IPC `EPIPE` (`exit 32`),
  --     unexpected `FsResp` (`exit 91`), and `consoleWrite` failures (`exit 91`).
  let tBadInitWord  := driveDu mockFs (initEv := ConsoleFsEvent.okWord 0)
  let tBadInitObj   := driveDu mockFs (initEv := ConsoleFsEvent.okObj (FsResp.okUnit 0) 0)
  let tBadInitErr   := driveDu mockFs (initEv := ConsoleFsEvent.err 1)
  let tBadInitRep   := driveDu mockFs (initEv := ConsoleFsEvent.okReply (FsResp.okUnit 0) 0)
  let tBadInitCfg   := driveDu mockFs (initEv := ConsoleFsEvent.okCfg (StreamConfig.pattern ".") 0)
  let tSendFail     := driveDu mockFs (failSendAt? := some 0)
  let tRecvFail     := driveDu mockFs (failRecvAt? := some 0)
  let tBadRespUnit  := driveDu (fun _ => FsResp.okUnit 0)
  let tBadRespStat  := driveDu (fun _ => FsResp.okStat kindDir 0 0)
  let tWriteFail0   := driveDu mockFs (failWriteAt? := some 0)
  let tWriteFail1   := driveDu mockFs (failWriteAt? := some 1)
  let tLongFailMid  := driveDu longFs (failWriteAt? := some 1)
  check "adversarial bad init (22), IPC EPIPE (32), bad FsResp (91), consoleWrite failure (91)"
    (tBadInitWord.exitCode == some errInval && tBadInitWord.queriedPaths == [] &&
     tBadInitObj.exitCode == some errInval && tBadInitObj.queriedPaths == [] &&
     tBadInitErr.exitCode == some errInval && tBadInitErr.queriedPaths == [] &&
     tBadInitRep.exitCode == some errInval && tBadInitRep.queriedPaths == [] &&
     tBadInitCfg.exitCode == some errInval && tBadInitCfg.queriedPaths == [] &&
     tSendFail.exitCode == some 32 &&
     tRecvFail.exitCode == some 32 &&
     tBadRespUnit.exitCode == some 91 &&
     tBadRespStat.exitCode == some 91 &&
     tWriteFail0.exitCode == some 91 && tWriteFail0.printed == [] &&
     tWriteFail1.exitCode == some 91 && tWriteFail1.printed == ["21B  ./\n"] &&
     tLongFailMid.exitCode == some 91 && tLongFailMid.printed.length == 1)

  -- 12. Direct pure helper sanity checks.
  let eDir  : DuEntry := { isDir := true, size := 0, name := [100, 111, 99, 115] }
  let eDir2 : DuEntry := { isDir := true, size := 0, name := [98, 105, 110] }
  let eFile : DuEntry := { isDir := false, size := 21, name := [97] }
  let eZero : DuEntry := { isDir := false, size := 0, name := [98] }
  check "pure helpers parseReaddirLine / sumFileSizes / countFiles / extractSortedSubdirs / popFrame"
    (parseReaddirLine [] == none &&
     parseReaddirLine "D 4096 docs".toByteArray.data.toList == some eDir &&
     parseReaddirLine "F 21 a".toByteArray.data.toList == some eFile &&
     parseReaddirLine "F bad b".toByteArray.data.toList == some eZero &&
     parseReaddirLine "D 0 .".toByteArray.data.toList == none &&
     parseReaddirLine "D 0 ..".toByteArray.data.toList == none &&
     parseReaddirLine "S 0 sock".toByteArray.data.toList == none &&
     sumFileSizes [eDir, eFile, eZero] == 21 &&
     sumFileSizes ([eFile] ++ [eFile, eDir]) == sumFileSizes [eFile] + sumFileSizes [eFile, eDir] &&
     countFiles [eDir, eFile, eZero] == 2 &&
     extractSortedSubdirs [eDir, eFile, eDir2] == [[98, 105, 110], [100, 111, 99, 115]] &&
     joinRelPath [] [97] == [97] &&
     joinRelPath [46] [97] == [97] &&
     joinRelPath [100] [97] == [100, 47, 97] &&
     pathBytesExceed 3 [1, 2, 3] == false &&
     pathBytesExceed 3 [1, 2, 3, 4] == true &&
     popFrame [10, 20, 30] 0 == (10, [30, 30], 0) &&
     popFrame [42] 0 == (42, [], 42))

  -- 13. Adversarial `\r`-aliasing attack (`"F 5 secret\r\n"` & `"f 5 secret\r\n"` alongside
  --     `"F 5 secret\n"`, and `"D 0 dir\r\n"` alongside `"D 0 dir\n"`):
  --     entries with trailing `\r` are rejected fail-closed and NEVER alias `"secret"` or `"dir"`!
  let crFs : String → FsResp
    | "."   => okDir "F 5 secret\r\nf 5 secret\r\nF 5 secret\nD 0 dir\r\nD 0 dir\n"
    | "dir" => okDir "F 7 inner.txt\n"
    | _     => FsResp.err errNoEnt
  let tCr := driveDu crFs
  check "adversarial \\r-aliasing entries rejected fail-closed (secret counted once, dir scanned once)"
    (tCr.queriedPaths == [".", "dir"] &&
     tCr.stdout == "7B  dir/\n12B  ./\ntotal: 12B  1 dirs  2 files\n" &&
     tCr.logs == [(724, 12, 2)] &&
     tCr.exitCode == some 0 &&
     parseReaddirLine "F 5 secret\r".toByteArray.data.toList == none &&
     parseReaddirLine "D 0 dir\r".toByteArray.data.toList == none)

  -- 14. Adversarial non-ASCII `"diré"` vs `"dir??"` and `"café"` vs `"caf??"` path-aliasing attack
  --     (plus NUL, backslash, slash, DEL): non-ASCII & unsafe entries rejected fail-closed so
  --     `"dir??"` is scanned ONCE and `"caf??"` is counted ONCE!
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
  let tAlias := driveDu aliasFs
  check "adversarial non-ASCII diré/café & NUL/\\// aliasing rejected (dir?? & sub scanned once)"
    (tAlias.queriedPaths == [".", "dir??", "sub"] &&
     tAlias.stdout == "20B  dir??/\n5B  sub/\n36B  ./\ntotal: 36B  2 dirs  3 files\n" &&
     tAlias.logs == [(724, 36, 3)] &&
     tAlias.exitCode == some 0)

end IxOSTests.Util.DuTest
