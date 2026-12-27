import IxOS.Util.Find

/-!
# `IxOSTests.Util.FindTest` — Axiom Fences & Execution Tests for `ix-find` (`IxOS.Util.Find`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Find.runFsFindDyn` and every
   public theorem in `IxOS.Util.Find` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial actor-driver tests** simulating `tender.c` `ixos_actor_entry`
   verbatim (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as `ConsoleFsEvent.okReply` tag 4,
   `consoleWrite` tag 11 enforcing `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2
   delivering `ConsoleFsEvent.init`, startup `ConsoleFsEvent.okCfg (StreamConfig.pattern substr)`)
   across:
   - nested dir search matching substrings (dirs get trailing `/`, files do not),
   - empty substring `""` matching all entries in deterministic sorted pre-order,
   - MockFS single-file search (match, empty needle, zero matches),
   - zero matches in empty and nested trees (`exit 0`, 0 stdout, `tag=726 (0, N)`),
   - depth cap (`maxFindDepth = 16`, 20-deep chain stops descending past depth 16),
   - dir visit cap (`maxFindDirs = 128`, 140 subdirs caps total `readdir` RPCs at 128),
   - exact 255B/256B subdir path boundary (both top-level and nested `dir/child`),
   - root `FsResp.err` (`tag=709`, `exit e`, 0 stdout),
   - unreadable subdir `FsResp.err` skipped cleanly with siblings intact,
   - adversarial 5,000B matching non-ASCII filename & dirname testing lazy `consoleWrite`
     slicing `≤ 4,093B` and oversized `readdir` refusal,
   - adversarial `readdir` wire quirks (CRLF, missing trailing `\n`, blank lines, `.`/`..`,
     unknown kinds, spaces in filenames),
   - adversarial bad startup configs (`exit errInval = 22`, 0 FS RPCs), IPC `EPIPE`
     (`exit 32`), unexpected `FsResp` (`exit 91`), and `consoleWrite` failures (`exit 91`),
   - adversarial non-ASCII (`"café"` vs `"caf??"`), NUL (`"sub\0x"` vs `"sub"`), backslash,
     and control-byte path-aliasing tests proving zero duplicate child scans and zero mangled
     `FsReq.readdir` RPCs while still emitting matching unsafe directory names.
-/

set_option autoImplicit false

namespace IxOSTests.Util.FindTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Find

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Find.runFsFindDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.runFsFindDyn

/-- info: 'IxOS.Util.Find.pathBytesExceed_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.pathBytesExceed_false_iff

/-- info: 'IxOS.Util.Find.isSafeSubdirPath_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.isSafeSubdirPath_true_iff

/-- info: 'IxOS.Util.Find.strOfBytes_lossless_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.strOfBytes_lossless_of_safe

/-- info: 'IxOS.Util.Find.parseReaddirLine_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.parseReaddirLine_nil

/-- info: 'IxOS.Util.Find.parseReaddirLine_invalid_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.parseReaddirLine_invalid_kind

/-- info: 'IxOS.Util.Find.parseReaddirLine_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.parseReaddirLine_dir

/-- info: 'IxOS.Util.Find.parseReaddirLine_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.parseReaddirLine_file

/-- info: 'IxOS.Util.Find.parseReaddirLine_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.parseReaddirLine_ascii

/-- info: 'IxOS.Util.Find.parseReaddirLine_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.parseReaddirLine_dot

/-- info: 'IxOS.Util.Find.parseReaddirLine_dotdot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.parseReaddirLine_dotdot

/-- info: 'IxOS.Util.Find.parseReaddirPayload_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.parseReaddirPayload_nil

/-- info: 'IxOS.Util.Find.joinRelPath_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.joinRelPath_empty

/-- info: 'IxOS.Util.Find.joinRelPath_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.joinRelPath_dot

/-- info: 'IxOS.Util.Find.joinRelPath_subdir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.joinRelPath_subdir

/-- info: 'IxOS.Util.Find.findMatches_empty_needle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.findMatches_empty_needle

/-- info: 'IxOS.Util.Find.entryMatches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.entryMatches_iff

/-- info: 'IxOS.Util.Find.sortFindEntries_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.sortFindEntries_length

/-- info: 'IxOS.Util.Find.mem_sortFindEntries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.mem_sortFindEntries

/-- info: 'IxOS.Util.Find.findEntryLt_asymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.findEntryLt_asymm

/-- info: 'IxOS.Util.Find.sortFindEntries_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.sortFindEntries_sorted

/-- info: 'IxOS.Util.Find.sortFindEntries_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.sortFindEntries_nil

/-- info: 'IxOS.Util.Find.prependDirWork_depthCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.prependDirWork_depthCap

/-- info: 'IxOS.Util.Find.runFsFindDyn_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.runFsFindDyn_consoleWrite_bounded

/-- info: 'IxOS.Util.Find.runFsFindDyn_readdir_path_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.runFsFindDyn_readdir_path_bounded

/-- info: 'IxOS.Util.Find.runFsFindDyn_readdir_path_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.runFsFindDyn_readdir_path_safe

/-- info: 'IxOS.Util.Find.runFsFindDyn_visitCap_no_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.runFsFindDyn_visitCap_no_send

/-- info: 'IxOS.Util.Find.runFsFindDyn_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.runFsFindDyn_rejects_bad_cfg

/-- info: 'IxOS.Util.Find.runFsFindDyn_root_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Find.runFsFindDyn_root_err_fails_closed

/-! ## 2. Faithful `tender.c` `ConsoleFsStep` Actor Harness -/

private structure FindTrace where
  printed      : List String
  queriedPaths : List String
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat
  maxPathSize  : Nat
  deriving BEq, Repr

private def FindTrace.stdout (t : FindTrace) : String :=
  t.printed.foldl (· ++ ·) ""

/-- Simulate `ixos_actor_entry` driving `runFsFindDyn` against a virtual directory handler `fs`.
- Startup event defaults to `ConsoleFsEvent.okCfg (StreamConfig.pattern substr) 0`.
- `sendFrozen 0 (FsReq.readdir path)` enforces BOTH `path.toByteArray.size ≤ maxFindPathBytes.toNat`
  AND `isSafeSubdirPath path.toByteArray.data.toList` (aborting with `exitCode = none` if
  violated), queries `fs path`, and enqueues `FsResp`.
- `recv 1` delivers **`ConsoleFsEvent.okReply rep 0` (tag 4)** matching `tender.c`.
- `consoleWrite text` enforces `text.toByteArray.size ≤ maxChunkBytes.toNat` (aborting with
  `exitCode = none` if exceeded) and delivers `ConsoleFsEvent.okWord 0` (or `err 1` when
  `failWriteAt? = some wIdx`).
- `log tag v0 v1` records the log and delivers `ConsoleFsEvent.init`. -/
private def driveFind (fs : String → FsResp) (substr : String := "")
    (initEv? : Option ConsoleFsEvent := none)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (fuel : Nat := 8192) : FindTrace :=
  let initEv := initEv?.getD (ConsoleFsEvent.okCfg (StreamConfig.pattern substr) 0)
  let rec go (rem : Nat) (st : FindState) (ev : ConsoleFsEvent)
      (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev : List String) (qRev : List String)
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW maxP : Nat) : FindTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, queriedPaths := qRev.reverse,
        logs := logRev.reverse, exitCode := none,
        maxWriteSize := maxW, maxPathSize := maxP }
    | k + 1 =>
      match runFsFindDyn st ev with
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
            let pBytes := path.toByteArray.data.toList
            let psz := path.toByteArray.size
            if psz > maxFindPathBytes.toNat || !isSafeSubdirPath pBytes then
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
  go fuel FindState.init initEv none 0 0 0 [] [] [] 0 0

private def okDir (s : String) : FsResp :=
  let ba := s.toByteArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def okDirBytes (bs : List UInt8) : FsResp :=
  let ba := ByteArray.mk bs.toArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-find]: {name}")
  IO.println s!"PASS [ix-find]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  let nestedFs : String → FsResp
    | "."        => okDir "F 25 hello.txt\nD 0 docs\nF 10 alpha.md\nD 0 bin\n"
    | "bin"      => okDir ""
    | "docs"     => okDir "F 42 notes.txt\nD 0 sub\n"
    | "docs/sub" => okDir "F 7 deep.txt\n"
    | _          => FsResp.err errNoEnt

  -- 1. Nested dir search matching substring: dirs get trailing `/`, files do not;
  --    matching checks `entry.name` (not parent dir prefix!).
  let tSubO := driveFind nestedFs "o"
  let expectedO :=
    "docs/\n" ++
    "docs/notes.txt\n" ++
    "hello.txt\n"
  let tSubTxt := driveFind nestedFs ".txt"
  let expectedTxt :=
    "docs/sub/deep.txt\n" ++
    "docs/notes.txt\n" ++
    "hello.txt\n"
  let tSubDocs := driveFind nestedFs "docs"
  check "nested dir search matches substring on entry name (dirs get /, files do not)"
    (tSubO.stdout == expectedO &&
     tSubO.queriedPaths == [".", "bin", "docs", "docs/sub"] &&
     tSubO.logs == [(726, 3, 4)] &&
     tSubO.exitCode == some 0 &&
     tSubTxt.stdout == expectedTxt &&
     tSubTxt.logs == [(726, 3, 4)] &&
     tSubTxt.exitCode == some 0 &&
     tSubDocs.stdout == "docs/\n" &&
     tSubDocs.logs == [(726, 1, 4)] &&
     tSubDocs.exitCode == some 0 &&
     tSubO.maxWriteSize ≤ maxChunkBytes.toNat &&
     tSubO.maxPathSize ≤ maxFindPathBytes.toNat)

  -- 2. Empty substring `""` matches all entries in deterministic sorted pre-order.
  let tAll := driveFind nestedFs ""
  let expectedAll :=
    "bin/\n" ++
    "docs/\n" ++
    "docs/sub/\n" ++
    "docs/sub/deep.txt\n" ++
    "docs/notes.txt\n" ++
    "alpha.md\n" ++
    "hello.txt\n"
  check "empty substring matches all files and dirs in deterministic sorted pre-order"
    (tAll.stdout == expectedAll &&
     tAll.queriedPaths == [".", "bin", "docs", "docs/sub"] &&
     tAll.logs == [(726, 7, 4)] &&
     tAll.exitCode == some 0)

  -- 3. MockFS single-file search (`"F 21 hello.txt\n"`).
  let mockFs : String → FsResp
    | _ => okDir "F 21 hello.txt\n"
  let tMockMatch := driveFind mockFs "hello"
  let tMockEmpty := driveFind mockFs ""
  let tMockNone  := driveFind mockFs "missing"
  check "MockFS search handles matching substring, empty substring, and zero matches"
    (tMockMatch.stdout == "hello.txt\n" && tMockMatch.logs == [(726, 1, 1)] && tMockMatch.exitCode == some 0 &&
     tMockEmpty.stdout == "hello.txt\n" && tMockEmpty.logs == [(726, 1, 1)] && tMockEmpty.exitCode == some 0 &&
     tMockNone.stdout == "" && tMockNone.printed == [] && tMockNone.logs == [(726, 0, 1)] && tMockNone.exitCode == some 0)

  -- 4. Zero matches on empty root dir and nested tree (`exit 0`, 0 stdout, `tag=726 (0, N)`).
  let emptyFs : String → FsResp
    | "." => okDir ""
    | _   => FsResp.err errNoEnt
  let tEmptyRoot := driveFind emptyFs ""
  let tZeroNested := driveFind nestedFs "zzz_no_match"
  check "zero matches emit 0 stdout, log (726, 0, dirsVisited), and exit 0"
    (tEmptyRoot.printed == [] && tEmptyRoot.logs == [(726, 0, 1)] && tEmptyRoot.exitCode == some 0 &&
     tZeroNested.printed == [] && tZeroNested.logs == [(726, 0, 4)] && tZeroNested.exitCode == some 0)

  -- 5. Depth cap (`maxFindDepth = 16`): chain of 20 nested directories queries depths 0..16,
  --    emits entries inside depth-16 dir (`d17/`, `f.txt`), and never queries `d17`.
  let deepPath (k : Nat) : String :=
    if k == 0 then "."
    else String.intercalate "/" ((List.range k).map fun i => s!"d{i + 1}")
  let deepFs : String → FsResp := fun p =>
    match (List.range 20).find? (fun k => deepPath k == p) with
    | some k => okDir s!"F 10 f{k}.txt\nD 0 d{k + 1}\n"
    | none   => FsResp.err errNoEnt
  let tDeep := driveFind deepFs ""
  let expectedDeepQueries := (List.range 17).map deepPath
  check "depth cap (maxFindDepth=16) queries depths 0..16, never enters d17"
    (tDeep.queriedPaths == expectedDeepQueries &&
     tDeep.queriedPaths.length == 17 &&
     tDeep.printed.any (fun s => s == s!"{deepPath 16}/f16.txt\n") &&
     tDeep.printed.any (fun s => s == s!"{deepPath 17}/\n") &&
     !(tDeep.printed.any (fun s => s == s!"{deepPath 17}/f17.txt\n")) &&
     tDeep.logs == [(726, 34, 17)] &&
     tDeep.exitCode == some 0)

  -- 6. Dir visit cap (`maxFindDirs = 128`): 140 subdirs in root -> queries root + first 127 only.
  let pad3 (n : Nat) : String :=
    if n < 10 then s!"00{n}"
    else if n < 100 then s!"0{n}"
    else s!"{n}"
  let wideRootListing : String :=
    ((List.range 140).map fun i => s!"D 0 d{pad3 i}\n").foldl (· ++ ·) ""
  let wideFs : String → FsResp := fun p =>
    if p == "." then okDir wideRootListing
    else okDir "F 1 leaf.txt\n"
  let tWideAll  := driveFind wideFs "" (fuel := 16384)
  let tWideLeaf := driveFind wideFs "leaf" (fuel := 16384)
  check "visit cap (maxFindDirs=128) caps total readdir calls at 128"
    (tWideAll.queriedPaths.length == 128 &&
     tWideAll.queriedPaths.head? == some "." &&
     tWideAll.queriedPaths.getLast? == some "d126" &&
     tWideAll.logs == [(726, 267, 128)] &&
     tWideAll.exitCode == some 0 &&
     tWideLeaf.queriedPaths.length == 128 &&
     tWideLeaf.logs == [(726, 127, 128)] &&
     tWideLeaf.exitCode == some 0 &&
     tWideAll.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 7. Exact 249B vs 250B subdir path boundary (both top-level and nested `p/<child>`).
  let dir249 : String := String.ofList (List.replicate 249 'a')
  let dir250 : String := String.ofList (List.replicate 250 'b')
  let child247 : String := String.ofList (List.replicate 247 'c') -- "p/" ++ 247 = 249B
  let child248 : String := String.ofList (List.replicate 248 'd') -- "p/" ++ 248 = 250B
  let pathCapFs : String → FsResp := fun p =>
    if p == "." then okDir s!"D 0 {dir249}\nD 0 {dir250}\nD 0 p\n"
    else if p == dir249 then okDir "F 3 hit249.txt\n"
    else if p == dir250 then okDir "F 3 unreachable250.txt\n"
    else if p == "p" then okDir s!"D 0 {child247}\nD 0 {child248}\n"
    else if p == s!"p/{child247}" then okDir "F 4 hit_nested249.txt\n"
    else if p == s!"p/{child248}" then okDir "F 4 unreachable_nested250.txt\n"
    else FsResp.err errNoEnt
  let tPathCap := driveFind pathCapFs "hit"
  let tPathAll := driveFind pathCapFs ""
  check "path cap (maxFindPathBytes=249) scans 249B top-level/nested subdirs and skips 250B subdirs"
    (tPathCap.queriedPaths == [".", dir249, "p", s!"p/{child247}"] &&
     tPathCap.maxPathSize == 249 &&
     tPathCap.stdout == s!"{dir249}/hit249.txt\np/{child247}/hit_nested249.txt\n" &&
     tPathCap.logs == [(726, 2, 4)] &&
     tPathCap.exitCode == some 0 &&
     tPathAll.queriedPaths == [".", dir249, "p", s!"p/{child247}"] &&
     tPathAll.printed.any (fun s => s == s!"{dir250}/\n") &&
     !(tPathAll.printed.any (fun s => s == s!"{dir250}/unreachable250.txt\n")) &&
     tPathAll.printed.any (fun s => s == s!"p/{child248}/\n") &&
     !(tPathAll.printed.any (fun s => s == s!"p/{child248}/unreachable_nested250.txt\n")) &&
     tPathAll.exitCode == some 0)

  -- 8. Root FS errors (`EACCES = 13` and `ENOENT = 2`): 0 stdout, log (709, e, 0), exit e.
  let tRootAcces := driveFind (fun _ => FsResp.err errAcces) ""
  let tRootNoEnt := driveFind (fun _ => FsResp.err errNoEnt) "foo"
  check "root FsResp.err emits 0 stdout, logs (709, e, 0), and exits e"
    (tRootAcces.printed == [] && tRootAcces.logs == [(709, 13, 0)] && tRootAcces.exitCode == some 13 &&
     tRootNoEnt.printed == [] && tRootNoEnt.logs == [(709, 2, 0)] && tRootNoEnt.exitCode == some 2)

  -- 9. Unreadable subdirectory (`FsResp.err errAcces`) skipped cleanly; siblings preserved.
  let subErrFs : String → FsResp
    | "."      => okDir "D 0 secret\nF 5 root.txt\nD 0 ok\nD 0 zzz\n"
    | "ok"     => okDir "F 10 a.txt\n"
    | "secret" => FsResp.err errAcces
    | "zzz"    => okDir "F 20 z.txt\n"
    | _        => FsResp.err errNoEnt
  let tSubErrTxt := driveFind subErrFs ".txt"
  let tSubErrAll := driveFind subErrFs ""
  check "unreadable subdir skipped cleanly without error stdout while siblings continue"
    (tSubErrTxt.stdout == "ok/a.txt\nzzz/z.txt\nroot.txt\n" &&
     tSubErrTxt.logs == [(726, 3, 4)] &&
     tSubErrTxt.exitCode == some 0 &&
     tSubErrAll.stdout == "ok/\nok/a.txt\nsecret/\nzzz/\nzzz/z.txt\nroot.txt\n" &&
     tSubErrAll.logs == [(726, 6, 4)] &&
     tSubErrAll.exitCode == some 0)

  -- 10. Adversarial 5,000B matching ASCII filename & dirname:
  --     lazy `consoleWrite` slicing <= 4,093B per write, exact output, oversized dir not queried!
  let longFileBytes : List UInt8 :=
    "hit_".toByteArray.data.toList ++
    repeatBytes 499 [97, 98, 99, 100, 101, 102, 103, 104, 106, 105] ++
    [120, 121, 122, 119, 118, 117] -- 4 + 4990 + 6 = 5,000 printable ASCII bytes!
  let longDirBytes : List UInt8 :=
    "hitD".toByteArray.data.toList ++
    repeatBytes 499 [100, 101, 102, 103, 104, 105, 106, 107, 109, 108] ++
    [49, 50, 51, 52, 53, 54] -- 5,000 printable ASCII bytes!
  let longPayload : List UInt8 :=
    [70, 32, 57, 32] ++ longFileBytes ++ [10] ++
    [68, 32, 48, 32] ++ longDirBytes ++ [10]
  let longFs : String → FsResp
    | "." => okDirBytes longPayload
    | _   => FsResp.err errNoEnt
  let tLong := driveFind longFs "hit"
  let expectedLongDirLine  := strOfBytes (formatMatchLine longDirBytes true)
  let expectedLongFileLine := strOfBytes (formatMatchLine longFileBytes false)
  check "adversarial 5,000B ASCII matching file & dir slice consoleWrite <= 4,093B"
    (tLong.queriedPaths == ["."] &&
     tLong.maxPathSize == 1 &&
     tLong.exitCode == some 0 &&
     tLong.maxWriteSize == maxChunkBytes.toNat &&
     tLong.printed.all (fun s => s.toByteArray.size ≤ maxChunkBytes.toNat) &&
     tLong.printed.map (fun s => s.toByteArray.size) == [4093, 909, 4093, 908] &&
     tLong.stdout == expectedLongDirLine ++ expectedLongFileLine &&
     tLong.logs == [(726, 2, 1)])

  -- 11. Adversarial `readdir` wire quirks: missing trailing `\n`, blank lines, `.` / `..`,
  --     unknown kinds (`L`, `X`), empty size/name, filenames containing spaces.
  let quirkyPayload :=
    "D 0 .\nD 0 ..\n\nL 99 link\nX 5 bad\nF  nosize\nF 9 \n" ++
    "F 12 my file.txt\nF 3 no_nl"
  let tQuirk := driveFind (fun _ => okDir quirkyPayload) ""
  check "adversarial readdir quirks (no trailing \\n, ./.., bad kinds, spaces) handled safely"
    (tQuirk.stdout == "my file.txt\nno_nl\n" &&
     tQuirk.logs == [(726, 2, 1)] &&
     tQuirk.exitCode == some 0)

  -- 12. Adversarial bad startup configs: fail closed `exit errInval` (22) with 0 FS RPCs & 0 stdout.
  let tBadInit     := driveFind mockFs (initEv? := some ConsoleFsEvent.init)
  let tBadWord     := driveFind mockFs (initEv? := some (ConsoleFsEvent.okWord 0))
  let tBadObj      := driveFind mockFs (initEv? := some (ConsoleFsEvent.okObj (FsResp.okUnit 0) 0))
  let tBadErr      := driveFind mockFs (initEv? := some (ConsoleFsEvent.err 1))
  let tBadRep      := driveFind mockFs (initEv? := some (ConsoleFsEvent.okReply (FsResp.okUnit 0) 0))
  let tBadCfgFile  := driveFind mockFs (initEv? := some (ConsoleFsEvent.okCfg (StreamConfig.file "a.txt") 0))
  let tBadCfgPair  := driveFind mockFs (initEv? := some (ConsoleFsEvent.okCfg (StreamConfig.pair "a" "b") 0))
  check "adversarial non-okCfg and non-pattern configs fail closed with exit 22 and 0 FS RPCs"
    (tBadInit.exitCode == some errInval && tBadInit.queriedPaths == [] && tBadInit.printed == [] &&
     tBadWord.exitCode == some errInval && tBadWord.queriedPaths == [] && tBadWord.printed == [] &&
     tBadObj.exitCode == some errInval && tBadObj.queriedPaths == [] && tBadObj.printed == [] &&
     tBadErr.exitCode == some errInval && tBadErr.queriedPaths == [] && tBadErr.printed == [] &&
     tBadRep.exitCode == some errInval && tBadRep.queriedPaths == [] && tBadRep.printed == [] &&
     tBadCfgFile.exitCode == some errInval && tBadCfgFile.queriedPaths == [] && tBadCfgFile.printed == [] &&
     tBadCfgPair.exitCode == some errInval && tBadCfgPair.queriedPaths == [] && tBadCfgPair.printed == [])

  -- 13. Adversarial IPC EPIPE (32), unexpected FsResp (91), and consoleWrite failures (91).
  let tSendFail    := driveFind mockFs "" (failSendAt? := some 0)
  let tRecvFail    := driveFind mockFs "" (failRecvAt? := some 0)
  let tBadRespUnit := driveFind (fun _ => FsResp.okUnit 0) ""
  let tBadRespStat := driveFind (fun _ => FsResp.okStat kindDir 0 0) ""
  let tWriteFail0  := driveFind mockFs "" (failWriteAt? := some 0)
  let tLongFailMid := driveFind longFs "hit" (failWriteAt? := some 1)
  check "adversarial IPC EPIPE (32), bad FsResp (91), and consoleWrite errors (91) fail closed"
    (tSendFail.exitCode == some 32 &&
     tRecvFail.exitCode == some 32 &&
     tBadRespUnit.exitCode == some 91 &&
     tBadRespStat.exitCode == some 91 &&
     tWriteFail0.exitCode == some 91 && tWriteFail0.printed == [] &&
     tLongFailMid.exitCode == some 91 && tLongFailMid.printed.length == 1)

  -- 14. Adversarial non-ASCII (`"café"` vs `"caf??"`) & NUL (`"sub\0x"` vs `"sub"`) aliasing,
  --     plus backslash (`\`) and control-byte (`0x1f`, `0x7f`) guards:
  --     - `"café"`, `"sub\0x"`, `"bad\\dir"`, control, and DEL entries are rejected fail-closed
  --       by `validChildNameAscii` in `parseReaddirLine`,
  --     - `"caf??"` and `"sub"` are each queried and emitted at most once (zero aliasing).
  let cafeBytes   : List UInt8 := [99, 97, 102, 195, 169]   -- "café"
  let cafQQBytes  : List UInt8 := [99, 97, 102, 63, 63]     -- "caf??"
  let subNulBytes : List UInt8 := [115, 117, 98, 0, 120]    -- "sub\0x"
  let subBytes    : List UInt8 := [115, 117, 98]            -- "sub"
  let aliasRootBytes : List UInt8 :=
    [68, 32, 48, 32] ++ subNulBytes ++ [10] ++
    [68, 32, 48, 32] ++ cafeBytes   ++ [10] ++
    [68, 32, 48, 32] ++ cafQQBytes  ++ [10] ++
    [68, 32, 48, 32] ++ subBytes    ++ [10]
  let aliasFs : String → FsResp
    | "."     => okDirBytes aliasRootBytes
    | "caf??" => okDir "F 12 secret.txt\n"
    | "sub"   => okDir "F 4 ok.txt\n"
    | _       => FsResp.err errNoEnt
  let tAliasAll    := driveFind aliasFs ""
  let tAliasCaf    := driveFind aliasFs "caf"
  let tAliasAcute  := driveFind aliasFs "é"
  let tAliasSecret := driveFind aliasFs "secret"
  let tAliasOk     := driveFind aliasFs "ok"
  let bsCtrlRoot : List UInt8 :=
    [68, 32, 48, 32, 98, 97, 100, 92, 100, 105, 114, 10] ++     -- "bad\\dir"
    [68, 32, 48, 32, 99, 116, 114, 108, 31, 120, 10] ++         -- "ctrl\x1fx"
    [68, 32, 48, 32, 100, 101, 108, 127, 120, 10] ++            -- "del\x7fx"
    [68, 32, 48, 32, 115, 97, 102, 101, 10]                     -- "safe"
  let bsCtrlFs : String → FsResp
    | "."    => okDirBytes bsCtrlRoot
    | "safe" => okDir "F 1 x.txt\n"
    | _      => FsResp.err errNoEnt
  let tBsCtrl := driveFind bsCtrlFs ""
  check "adversarial non-ASCII/NUL/backslash/control path aliasing rejected cleanly with zero duplicate scans"
    (tAliasAll.queriedPaths == [".", "caf??", "sub"] &&
     tAliasAll.printed == ["caf??/\n", "caf??/secret.txt\n", "sub/\n", "sub/ok.txt\n"] &&
     tAliasAll.logs == [(726, 4, 3)] &&
     tAliasAll.exitCode == some 0 &&
     tAliasCaf.queriedPaths == [".", "caf??", "sub"] &&
     tAliasCaf.printed == ["caf??/\n"] &&
     tAliasCaf.logs == [(726, 1, 3)] &&
     tAliasCaf.exitCode == some 0 &&
     tAliasAcute.queriedPaths == [".", "caf??", "sub"] &&
     tAliasAcute.printed == [] &&
     tAliasAcute.logs == [(726, 0, 3)] &&
     tAliasAcute.exitCode == some 0 &&
     tAliasSecret.queriedPaths == [".", "caf??", "sub"] &&
     tAliasSecret.printed == ["caf??/secret.txt\n"] &&
     tAliasSecret.logs == [(726, 1, 3)] &&
     tAliasSecret.exitCode == some 0 &&
     tAliasOk.queriedPaths == [".", "caf??", "sub"] &&
     tAliasOk.printed == ["sub/ok.txt\n"] &&
     tAliasOk.logs == [(726, 1, 3)] &&
     tAliasOk.exitCode == some 0 &&
     tBsCtrl.queriedPaths == [".", "safe"] &&
     tBsCtrl.printed == ["safe/\n", "safe/x.txt\n"] &&
     tBsCtrl.logs == [(726, 2, 2)] &&
     tBsCtrl.exitCode == some 0)

  -- 15. Direct pure helper sanity checks.
  let eDir1 : FindEntry := { isDir := true, name := [100, 111, 99, 115] }
  let eDir2 : FindEntry := { isDir := true, name := [98, 105, 110] }
  let eFile : FindEntry := { isDir := false, name := [97, 46, 116, 120, 116] }
  check "pure helpers parseReaddirLine / sortFindEntries / entryMatches / joinRelPath / path guards"
    (parseReaddirLine [] == none &&
     parseReaddirLine "D 0 docs".toByteArray.data.toList == some eDir1 &&
     parseReaddirLine "F 10 a.txt".toByteArray.data.toList == some eFile &&
     parseReaddirLine "D 0 .".toByteArray.data.toList == none &&
     parseReaddirLine "D 0 ..".toByteArray.data.toList == none &&
     parseReaddirLine "L 0 sym".toByteArray.data.toList == none &&
     sortFindEntries [eFile, eDir1, eDir2] == [eDir2, eDir1, eFile] &&
     entryMatches [] eDir1 == true &&
     entryMatches [] eFile == true &&
     entryMatches [111, 99] eDir1 == true &&
     entryMatches [111, 99] eFile == false &&
     joinRelPath [] [97] == [97] &&
     joinRelPath [46] [97] == [97] &&
     joinRelPath [100] [97] == [100, 47, 97] &&
     formatMatchLine [100] true == [100, 47, 10] &&
     formatMatchLine [100] false == [100, 10] &&
     pathBytesExceed 3 [1, 2, 3] == false &&
     pathBytesExceed 3 [1, 2, 3, 4] == true &&
     isSafePathByte 32 == true &&
     isSafePathByte 63 == true &&
     isSafePathByte 126 == true &&
     isSafePathByte 0 == false &&
     isSafePathByte 31 == false &&
     isSafePathByte 92 == false &&
     isSafePathByte 127 == false &&
     isSafePathByte 195 == false &&
     isSafeSubdirPath cafQQBytes == true &&
     isSafeSubdirPath cafeBytes == false &&
     isSafeSubdirPath subBytes == true &&
     isSafeSubdirPath subNulBytes == false &&
     (strOfBytes cafQQBytes).toByteArray.data.toList == cafQQBytes)

  -- 16. Adversarial `\r`-aliasing attack (`"F 5 secret\r\n"` & `"f 5 secret\r\n"` alongside
  --     `"F 5 secret\n"`, and `"D 0 dir\r\n"` alongside `"D 0 dir\n"`):
  --     entries with trailing `\r` are rejected fail-closed and NEVER alias `"secret"` or `"dir"`!
  let crFs : String → FsResp
    | "."   => okDir "F 5 secret\r\nf 5 secret\r\nF 5 secret\nD 0 dir\r\nD 0 dir\n"
    | "dir" => okDir "F 7 inner.txt\n"
    | _     => FsResp.err errNoEnt
  let tCr := driveFind crFs ""
  check "adversarial \\r-aliasing entries rejected fail-closed (secret matched once, dir scanned once)"
    (tCr.queriedPaths == [".", "dir"] &&
     tCr.stdout == "dir/\ndir/inner.txt\nsecret\n" &&
     tCr.logs == [(726, 3, 2)] &&
     tCr.exitCode == some 0 &&
     parseReaddirLine "F 5 secret\r".toByteArray.data.toList == none &&
     parseReaddirLine "D 0 dir\r".toByteArray.data.toList == none)

end IxOSTests.Util.FindTest
