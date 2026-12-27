import IxOS.Util.Rmr

/-!
# `IxOSTests.Util.RmrTest` — Axiom Fences & Execution Tests for `ix-rmr` (`IxOS.Util.Rmr`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Rmr.runFsRmrDyn` and every
   public theorem in `IxOS.Util.Rmr` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial actor-driver tests** simulating `tender.c` `ixos_actor_entry` and
   `linux_fs_sip` verbatim (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as
   `ConsoleFsEvent.okReply` tag 4, `FsReq.unlink` returning `FsResp.okUnit 0` per
   `linux_fs_sip.c:471` with `FsResp.okWrite 0` compatibility also verified, stateful virtual
   FS enforcing POSIX `ENOTEMPTY` on `rmdir`, `consoleWrite` tag 11 enforcing
   `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2 delivering `ConsoleFsEvent.init`) across:
   - single file deletion (`1 files, 0 dirs`),
   - empty directory deletion (`0 files, 1 dirs`),
   - nested multi-level directory tree verifying exact deterministic post-order deletion
     (files before subdirs, ascending byte order, every descendant removed strictly before
     every `rmdir`, parent and sibling paths untouched),
   - RO `DirCap` (`EACCES = 13`) failing closed (`tag=709`, `exit 13`, zero stdout),
   - depth cap (`maxRmrDepth = 16`: 16 levels succeed, 17th level fails closed `exit 12`),
   - node cap (`maxRmrNodes = 256`: 256 nodes succeed, 257 nodes fail closed `exit 12`),
   - oversized child path (`> 255B`) & hostile `readdir` names (`../escape`, `a/b`, `\`,
     control bytes) failing closed `exit 22`, plus benign `readdir` quirks (CRLF, `.`/`..`,
     spaces in filename),
   - strict startup rejection of `""`, `"."`, `".."`, `"/"`, `"/foo"`, `"foo/"`, `"foo//bar"`,
     `"./a"`, `"../a"`, `"a/."`, `"a/.."`, `"a/./b"`, `"a/../b"`, `"a\\b"`, control bytes
     (`< 32` / `127`), non-ASCII bytes (`≥ 128`, e.g. `"café"` leaving sibling `"caf??"`
     untouched), `256B` path, non-`.pattern` configs, and non-`okCfg` events (`exit 22`,
     zero FS RPCs), alongside acceptance of valid `255B` and dotfile paths,
   - non-ASCII `readdir` child entries (`"café"`, raw byte `0x80`/`0xFF`) failing closed via
     `allChildPathsValid` (`tag=709`, `exit 22`, zero `unlink`/`rmdir` RPCs, leaving sibling
     `"caf??"` untouched),
   - unknown `stat` kind (`kind = 0`, `kind = 3`) failing closed (`tag=709`, `exit 22`),
   - large `> 4,093B` `afterWrite` lazy slicing (`≤ 4,093B` per `consoleWrite`),
   - IPC `EPIPE` (`exit 32`), unexpected `FsResp` variants (`exit 91`), and `consoleWrite`
     failures (`exit 91`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.RmrTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Rmr

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Rmr.runFsRmrDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.runFsRmrDyn

/-- info: 'IxOS.Util.Rmr.listLenExceed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.listLenExceed_iff

/-- info: 'IxOS.Util.Rmr.validRmrPath_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_nil

/-- info: 'IxOS.Util.Rmr.validRmrPath_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_dot

/-- info: 'IxOS.Util.Rmr.validRmrPath_dotdot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_dotdot

/-- info: 'IxOS.Util.Rmr.validRmrPath_leading_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_leading_slash

/-- info: 'IxOS.Util.Rmr.validRmrPath_trailing_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_trailing_slash

/-- info: 'IxOS.Util.Rmr.validRmrPath_double_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_double_slash

/-- info: 'IxOS.Util.Rmr.validRmrPath_dot_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_dot_prefix

/-- info: 'IxOS.Util.Rmr.validRmrPath_dotdot_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_dotdot_prefix

/-- info: 'IxOS.Util.Rmr.validRmrPath_slash_dot_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_slash_dot_end

/-- info: 'IxOS.Util.Rmr.validRmrPath_slash_dotdot_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_slash_dotdot_end

/-- info: 'IxOS.Util.Rmr.validRmrPath_slash_dot_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_slash_dot_slash

/-- info: 'IxOS.Util.Rmr.validRmrPath_slash_dotdot_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_slash_dotdot_slash

/-- info: 'IxOS.Util.Rmr.validRmrPath_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_length_le

/-- info: 'IxOS.Util.Rmr.validRmrPath_too_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_too_long

/-- info: 'IxOS.Util.Rmr.validRmrPath_no_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_no_forbidden

/-- info: 'IxOS.Util.Rmr.validRmrPath_rejects_non_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_rejects_non_ascii

/-- info: 'IxOS.Util.Rmr.validChildName_no_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validChildName_no_forbidden

/-- info: 'IxOS.Util.Rmr.validRmrPath_strOfBytes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validRmrPath_strOfBytes_exact

/-- info: 'IxOS.Util.Rmr.validChildName_strOfBytes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.validChildName_strOfBytes_exact

/-- info: 'IxOS.Util.Rmr.joinChildPath_strOfBytes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.joinChildPath_strOfBytes_exact

/-- info: 'IxOS.Util.Rmr.sortRmrEntries_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.sortRmrEntries_length

/-- info: 'IxOS.Util.Rmr.mem_sortRmrEntries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.mem_sortRmrEntries

/-- info: 'IxOS.Util.Rmr.rmrEntryLt_asymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.rmrEntryLt_asymm

/-- info: 'IxOS.Util.Rmr.sortRmrEntries_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.sortRmrEntries_sorted

/-- info: 'IxOS.Util.Rmr.buildPostOrderItems_ends_with_delDir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.buildPostOrderItems_ends_with_delDir

/-- info: 'IxOS.Util.Rmr.runFsRmrDyn_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.runFsRmrDyn_consoleWrite_bounded

/-- info: 'IxOS.Util.Rmr.runFsRmrDyn_rejects_invalid_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.runFsRmrDyn_rejects_invalid_path

/-- info: 'IxOS.Util.Rmr.runFsRmrDyn_rejects_root_and_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.runFsRmrDyn_rejects_root_and_bad_cfg

/-- info: 'IxOS.Util.Rmr.runFsRmrDyn_depth_cap_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.runFsRmrDyn_depth_cap_fails_closed

/-- info: 'IxOS.Util.Rmr.parseReaddirLineStrict_rejects_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.parseReaddirLineStrict_rejects_unsafe

/-- info: 'IxOS.Util.Rmr.runFsRmrDyn_malformed_readdir_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.runFsRmrDyn_malformed_readdir_fails_closed

/-- info: 'IxOS.Util.Rmr.runFsRmrDyn_node_cap_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.runFsRmrDyn_node_cap_fails_closed

/-- info: 'IxOS.Util.Rmr.runFsRmrDyn_fs_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.runFsRmrDyn_fs_err_fails_closed

/-- info: 'IxOS.Util.Rmr.runFsRmrDyn_unknown_kind_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rmr.runFsRmrDyn_unknown_kind_fails_closed

/-! ## 2. Stateful Virtual-FS & Faithful `tender.c` `ConsoleFsStep` Harness -/

private structure VFs where
  files           : List (String × Nat)
  dirs            : List String
  writable        : Bool := true
  useOkWriteReply : Bool := false
  customStat?     : Option (String → Option FsResp) := none
  customReaddir?  : Option (String → Option FsResp) := none

private def immediateChild? (dir full : String) : Option String :=
  let pref := dir ++ "/"
  if full.startsWith pref then
    let rest := (full.drop pref.length).toString
    if rest.isEmpty || rest.contains '/' then none else some rest
  else none

private def hasAnyDescendant (fs : VFs) (dir : String) : Bool :=
  let pref := dir ++ "/"
  fs.files.any (fun (p, _) => p.startsWith pref) ||
  fs.dirs.any (fun d => d.startsWith pref)

private def okDirResp (s : String) : FsResp :=
  let ba := s.toByteArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def okDirBytesResp (bs : List UInt8) : FsResp :=
  let ba := ByteArray.mk bs.toArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def vfsHandle (fs : VFs) (req : FsReq) : VFs × FsResp × String :=
  match req with
  | FsReq.stat p =>
    let op := s!"stat:{p}"
    match fs.customStat? with
    | some f =>
      match f p with
      | some r => (fs, r, op)
      | none =>
        match fs.files.find? (fun (fp, _) => fp == p) with
        | some (_, sz) => (fs, FsResp.okStat kindFile (UInt64.ofNat sz) 0, op)
        | none =>
          if fs.dirs.contains p then (fs, FsResp.okStat kindDir 0 0, op)
          else (fs, FsResp.err errNoEnt, op)
    | none =>
      match fs.files.find? (fun (fp, _) => fp == p) with
      | some (_, sz) => (fs, FsResp.okStat kindFile (UInt64.ofNat sz) 0, op)
      | none =>
        if fs.dirs.contains p then (fs, FsResp.okStat kindDir 0 0, op)
        else (fs, FsResp.err errNoEnt, op)
  | FsReq.readdir p =>
    let op := s!"readdir:{p}"
    match fs.customReaddir? with
    | some f =>
      match f p with
      | some r => (fs, r, op)
      | none =>
        if !fs.dirs.contains p then
          if fs.files.any (fun (fp, _) => fp == p) then (fs, FsResp.err errNotDir, op)
          else (fs, FsResp.err errNoEnt, op)
        else
          -- Emit dirs before files in reverse order deliberately so deterministic sorting is exercised!
          let dirLines := fs.dirs.reverse.filterMap fun d =>
            (immediateChild? p d).map fun name => s!"D 0 {name}\n"
          let fileLines := fs.files.reverse.filterMap fun (fp, sz) =>
            (immediateChild? p fp).map fun name => s!"F {sz} {name}\n"
          let body := (dirLines ++ fileLines).foldl (· ++ ·) ""
          (fs, okDirResp body, op)
    | none =>
      if !fs.dirs.contains p then
        if fs.files.any (fun (fp, _) => fp == p) then (fs, FsResp.err errNotDir, op)
        else (fs, FsResp.err errNoEnt, op)
      else
        let dirLines := fs.dirs.reverse.filterMap fun d =>
          (immediateChild? p d).map fun name => s!"D 0 {name}\n"
        let fileLines := fs.files.reverse.filterMap fun (fp, sz) =>
          (immediateChild? p fp).map fun name => s!"F {sz} {name}\n"
        let body := (dirLines ++ fileLines).foldl (· ++ ·) ""
        (fs, okDirResp body, op)
  | FsReq.unlink p isDir =>
    let op := if isDir == 0 then s!"unlink:{p}" else s!"rmdir:{p}"
    if !fs.writable then
      (fs, FsResp.err errAcces, op)
    else
      let okRep := if fs.useOkWriteReply then FsResp.okWrite 0 else FsResp.okUnit 0
      if isDir == 0 then
        if fs.files.any (fun (fp, _) => fp == p) then
          ({ fs with files := fs.files.filter (fun (fp, _) => fp != p) }, okRep, op)
        else if fs.dirs.contains p then
          (fs, FsResp.err errIsDir, op)
        else
          (fs, FsResp.err errNoEnt, op)
      else
        if fs.dirs.contains p then
          if hasAnyDescendant fs p then
            (fs, FsResp.err 39, op) -- ENOTEMPTY: post-order violation!
          else
            ({ fs with dirs := fs.dirs.filter (fun d => d != p) }, okRep, op)
        else if fs.files.any (fun (fp, _) => fp == p) then
          (fs, FsResp.err errNotDir, op)
        else
          (fs, FsResp.err errNoEnt, op)
  | _ =>
    (fs, FsResp.err errInval, "unexpected-req")

private structure RmrTrace where
  printed      : List String
  ops          : List String
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat
  finalFs      : VFs

private def RmrTrace.stdout (t : RmrTrace) : String :=
  t.printed.foldl (· ++ ·) ""

private def driveRmr (fs0 : VFs) (initEv : ConsoleFsEvent)
    (initState : RmrState := RmrState.init)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (badRespAt? : Option (Nat × FsResp) := none)
    (fuel : Nat := 16384) : RmrTrace :=
  let rec go (rem : Nat) (st : RmrState) (ev : ConsoleFsEvent) (fs : VFs)
      (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev opsRev : List String)
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW : Nat) : RmrTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, ops := opsRev.reverse, logs := logRev.reverse,
        exitCode := none, maxWriteSize := maxW, finalFs := fs }
    | k + 1 =>
      match runFsRmrDyn st ev with
      | ConsoleFsStep.exit code =>
        { printed := outRev.reverse, ops := opsRev.reverse, logs := logRev.reverse,
          exitCode := some code, maxWriteSize := maxW, finalFs := fs }
      | ConsoleFsStep.yield next =>
        go k next ConsoleFsEvent.init fs pendingResp? sIdx rIdx wIdx outRev opsRev logRev maxW
      | ConsoleFsStep.log tag v0 v1 next =>
        go k next ConsoleFsEvent.init fs pendingResp? sIdx rIdx wIdx outRev opsRev
          ((tag, v0, v1) :: logRev) maxW
      | ConsoleFsStep.sendFrozen ch req next =>
        if ch != 0 then
          { printed := outRev.reverse, ops := opsRev.reverse, logs := logRev.reverse,
            exitCode := none, maxWriteSize := maxW, finalFs := fs }
        else if failSendAt? == some sIdx then
          go k next (ConsoleFsEvent.err 1) fs pendingResp? (sIdx + 1) rIdx wIdx
            outRev opsRev logRev maxW
        else
          let (fs', rep, opStr) := vfsHandle fs req
          go k next (ConsoleFsEvent.okWord 0) fs' (some rep) (sIdx + 1) rIdx wIdx
            outRev (opStr :: opsRev) logRev maxW
      | ConsoleFsStep.recv ch next =>
        if ch != 1 then
          { printed := outRev.reverse, ops := opsRev.reverse, logs := logRev.reverse,
            exitCode := none, maxWriteSize := maxW, finalFs := fs }
        else if failRecvAt? == some rIdx then
          go k next (ConsoleFsEvent.err 1) fs none sIdx (rIdx + 1) wIdx
            outRev opsRev logRev maxW
        else
          let delivered? :=
            match badRespAt? with
            | some (idx, forcedRep) => if idx == rIdx then some forcedRep else pendingResp?
            | none => pendingResp?
          match delivered? with
          | some rep =>
            go k next (ConsoleFsEvent.okReply rep 0) fs none sIdx (rIdx + 1) wIdx
              outRev opsRev logRev maxW
          | none =>
            go k next (ConsoleFsEvent.err 1) fs none sIdx (rIdx + 1) wIdx
              outRev opsRev logRev maxW
      | ConsoleFsStep.consoleWrite text next =>
        let sz := text.toByteArray.size
        if sz > maxChunkBytes.toNat then
          { printed := outRev.reverse, ops := opsRev.reverse, logs := logRev.reverse,
            exitCode := none, maxWriteSize := max maxW sz, finalFs := fs }
        else if failWriteAt? == some wIdx then
          go k next (ConsoleFsEvent.err 1) fs pendingResp? sIdx rIdx (wIdx + 1)
            outRev opsRev logRev (max maxW sz)
        else
          go k next (ConsoleFsEvent.okWord 0) fs pendingResp? sIdx rIdx (wIdx + 1)
            (text :: outRev) opsRev logRev (max maxW sz)
      | _ =>
        { printed := outRev.reverse, ops := opsRev.reverse, logs := logRev.reverse,
          exitCode := none, maxWriteSize := maxW, finalFs := fs }
  go fuel initState initEv fs0 none 0 0 0 [] [] [] 0

private def cfgPat (p : String) : ConsoleFsEvent :=
  ConsoleFsEvent.okCfg (StreamConfig.pattern p) 0

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-rmr]: {name}")
  IO.println s!"PASS [ix-rmr]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Single file delete (`FsResp.okUnit 0` matching `linux_fs_sip.c` AND `FsResp.okWrite 0` compat).
  let singleFs : VFs :=
    { files := [("solo.txt", 42), ("keep.txt", 7)], dirs := ["keepdir"] }
  let tSingle := driveRmr singleFs (cfgPat "solo.txt")
  let tSingleOkWrite := driveRmr { singleFs with useOkWriteReply := true } (cfgPat "solo.txt")
  check "single file delete removes only target, prints exact line, logs (721,1,0), exits 0"
    (tSingle.stdout == "removed 1 files, 0 dirs: solo.txt\n" &&
     tSingle.ops == ["stat:solo.txt", "unlink:solo.txt"] &&
     tSingle.logs == [(721, 1, 0)] &&
     tSingle.exitCode == some 0 &&
     tSingle.finalFs.files == [("keep.txt", 7)] &&
     tSingle.finalFs.dirs == ["keepdir"] &&
     tSingleOkWrite.stdout == "removed 1 files, 0 dirs: solo.txt\n" &&
     tSingleOkWrite.logs == [(721, 1, 0)] &&
     tSingleOkWrite.exitCode == some 0)

  -- 2. Empty directory delete (`0 files, 1 dirs`).
  let emptyDirFs : VFs :=
    { files := [("keep.txt", 3)], dirs := ["empty", "keepdir"] }
  let tEmpty := driveRmr emptyDirFs (cfgPat "empty")
  check "empty dir delete removes only target dir, prints 0 files 1 dirs, logs (721,0,1), exits 0"
    (tEmpty.stdout == "removed 0 files, 1 dirs: empty\n" &&
     tEmpty.ops == ["stat:empty", "readdir:empty", "rmdir:empty"] &&
     tEmpty.logs == [(721, 0, 1)] &&
     tEmpty.exitCode == some 0 &&
     tEmpty.finalFs.files == [("keep.txt", 3)] &&
     tEmpty.finalFs.dirs == ["keepdir"])

  -- 3. Nested multi-level tree verifying exact deterministic post-order (children deleted
  --    strictly before every `rmdir`, files before subdirs ascending, parent/siblings intact).
  let treeFs : VFs :=
    { files :=
        [ ("other.txt", 1)
        , ("work/keep/safe.txt", 9)
        , ("work/target/z.txt", 3)
        , ("work/target/m.txt", 1)
        , ("work/target/a/x.txt", 2)
        , ("work/target/a/deep/leaf.txt", 4)
        , ("work/target/a/deep/alpha.txt", 5)
        ]
    , dirs :=
        [ "work"
        , "work/keep"
        , "work/target"
        , "work/target/b"
        , "work/target/a"
        , "work/target/a/deep"
        ]
    }
  let tTree := driveRmr treeFs (cfgPat "work/target")
  let tTreeOkWrite := driveRmr { treeFs with useOkWriteReply := true } (cfgPat "work/target")
  let expectedOps : List String :=
    [ "stat:work/target"
    , "readdir:work/target"
    , "unlink:work/target/m.txt"
    , "unlink:work/target/z.txt"
    , "readdir:work/target/a"
    , "unlink:work/target/a/x.txt"
    , "readdir:work/target/a/deep"
    , "unlink:work/target/a/deep/alpha.txt"
    , "unlink:work/target/a/deep/leaf.txt"
    , "rmdir:work/target/a/deep"
    , "rmdir:work/target/a"
    , "readdir:work/target/b"
    , "rmdir:work/target/b"
    , "rmdir:work/target"
    ]
  check "nested multi-level tree deletes in exact deterministic post-order leaving parent & siblings intact"
    (tTree.stdout == "removed 5 files, 4 dirs: work/target\n" &&
     tTree.ops == expectedOps &&
     tTree.logs == [(721, 5, 4)] &&
     tTree.exitCode == some 0 &&
     tTree.finalFs.files == [("other.txt", 1), ("work/keep/safe.txt", 9)] &&
     tTree.finalFs.dirs == ["work", "work/keep"] &&
     tTreeOkWrite.ops == expectedOps &&
     tTreeOkWrite.logs == [(721, 5, 4)] &&
     tTreeOkWrite.exitCode == some 0)

  -- 4. RO `DirCap` (`EACCES = 13`) and `ENOENT = 2` fail closed (`tag=709`, `exit e`, zero stdout).
  let roSingle := driveRmr { singleFs with writable := false } (cfgPat "solo.txt")
  let roTree := driveRmr { treeFs with writable := false } (cfgPat "work/target")
  let missingTarget := driveRmr singleFs (cfgPat "does_not_exist")
  let readdirAccesFs : VFs :=
    { dirs := ["locked"]
    , files := []
    , customReaddir? := some (fun p => if p == "locked" then some (FsResp.err errAcces) else none)
    }
  let roReaddir := driveRmr readdirAccesFs (cfgPat "locked")
  check "RO DirCap EACCES (13) and ENOENT (2) fail closed with tag=709, exit e, zero stdout"
    (roSingle.printed == [] && roSingle.logs == [(709, 13, 0)] && roSingle.exitCode == some 13 &&
     roSingle.finalFs.files == singleFs.files &&
     roTree.printed == [] && roTree.logs == [(709, 13, 0)] && roTree.exitCode == some 13 &&
     roTree.finalFs.files == treeFs.files && roTree.finalFs.dirs == treeFs.dirs &&
     missingTarget.printed == [] && missingTarget.logs == [(709, 2, 0)] &&
     missingTarget.exitCode == some 2 &&
     roReaddir.printed == [] && roReaddir.logs == [(709, 13, 0)] && roReaddir.exitCode == some 13)

  -- 5. Depth cap (`maxRmrDepth = 16`): 16 dir levels (depth 0..15) succeed; 17 levels fail closed `exit 12`.
  let mkChainPath (k : Nat) : String :=
    String.intercalate "/" ((List.range (k + 1)).map fun i => s!"d{i}")
  let dirs16 := (List.range 16).map mkChainPath
  let fsDepth16 : VFs :=
    { dirs := dirs16, files := [(mkChainPath 15 ++ "/ok.txt", 1)] }
  let tDepth16 := driveRmr fsDepth16 (cfgPat "d0")
  let dirs17 := (List.range 17).map mkChainPath
  let fsDepth17 : VFs :=
    { dirs := dirs17, files := [(mkChainPath 16 ++ "/too_deep.txt", 1)] }
  let tDepth17 := driveRmr fsDepth17 (cfgPat "d0")
  check "depth cap (maxRmrDepth=16): 16 levels succeed; 17th level fails closed (709,12,0) exit 12"
    (tDepth16.stdout == "removed 1 files, 16 dirs: d0\n" &&
     tDepth16.logs == [(721, 1, 16)] &&
     tDepth16.exitCode == some 0 &&
     tDepth16.finalFs.files == [] && tDepth16.finalFs.dirs == [] &&
     tDepth17.printed == [] &&
     tDepth17.logs == [(709, 12, 0)] &&
     tDepth17.exitCode == some 12 &&
     !(tDepth17.ops.contains s!"readdir:{mkChainPath 16}"))

  -- 6. Node cap (`maxRmrNodes = 256`): 1 root + 255 files (= 256) succeeds; 1 root + 256 files (= 257) fails closed `exit 12`.
  let pad3 (n : Nat) : String :=
    if n < 10 then s!"00{n}" else if n < 100 then s!"0{n}" else s!"{n}"
  let files255 := (List.range 255).map fun i => (s!"big256/f{pad3 i}", 1)
  let tNodes256 := driveRmr { dirs := ["big256"], files := files255 } (cfgPat "big256")
  let files256 := (List.range 256).map fun i => (s!"big257/f{pad3 i}", 1)
  let tNodes257 := driveRmr { dirs := ["big257"], files := files256 } (cfgPat "big257")
  -- Multi-level node cap overflow: root + 200 files + subdir + 55 files inside subdir = 257 nodes!
  let multiFiles :=
    ((List.range 200).map fun i => (s!"m/a{pad3 i}", 1)) ++
    ((List.range 55).map fun i => (s!"m/sub/b{pad3 i}", 1))
  let tNodesMulti := driveRmr { dirs := ["m", "m/sub"], files := multiFiles } (cfgPat "m")
  check "node cap (maxRmrNodes=256): 256 nodes succeed; 257 nodes (flat & nested) fail closed exit 12"
    (tNodes256.stdout == "removed 255 files, 1 dirs: big256\n" &&
     tNodes256.logs == [(721, 255, 1)] &&
     tNodes256.exitCode == some 0 &&
     tNodes256.finalFs.files == [] && tNodes256.finalFs.dirs == [] &&
     tNodes257.printed == [] &&
     tNodes257.logs == [(709, 12, 0)] &&
     tNodes257.exitCode == some 12 &&
     tNodes257.finalFs.files.length == 256 &&
     tNodesMulti.printed == [] &&
     tNodesMulti.logs == [(709, 12, 0)] &&
     tNodesMulti.exitCode == some 12)

  -- 7. Oversized child path (> 249B), exact 249B child path, hostile readdir names, and benign readdir quirks.
  let name248 := String.ofList (List.replicate 248 'x') -- "d/" ++ 248 = 250B (> 249B!)
  let name247 := String.ofList (List.replicate 247 'y') -- "d/" ++ 247 = 249B (exact max!)
  let tChild250 := driveRmr { dirs := ["d"], files := [(s!"d/{name248}", 1)] } (cfgPat "d")
  let tChild249 := driveRmr { dirs := ["d"], files := [(s!"d/{name247}", 1)] } (cfgPat "d")
  let hostileReaddir (badLine : String) : RmrTrace :=
    driveRmr
      { dirs := ["d"], files := []
      , customReaddir? := some (fun p => if p == "d" then some (okDirResp badLine) else none) }
      (cfgPat "d")
  let tHostileDotDot := hostileReaddir "F 5 ../escape\n"
  let tHostileSlash  := hostileReaddir "F 5 sub/escape\n"
  let tHostileBs     := hostileReaddir "F 5 bad\\name\n"
  let tHostileCtrl   := driveRmr
      { dirs := ["d"], files := []
      , customReaddir? := some (fun p =>
          if p == "d" then some (okDirBytesResp ([70, 32, 49, 32, 97, 7, 98, 10])) else none) }
      (cfgPat "d")
  let quirkyFs : VFs :=
    { dirs := ["q"]
    , files := [("q/my file.txt", 12), ("q/no_nl", 3)]
    , customReaddir? := some (fun p =>
        if p == "q" then
          some (okDirResp "D 0 .\nD 0 ..\n\nF 12 my file.txt\nF 3 no_nl")
        else none)
    }
  let tQuirk := driveRmr quirkyFs (cfgPat "q")
  check "child path cap (249B ok / 250B exit 22), hostile readdir names exit 22, benign readdir quirks ok"
    (tChild250.printed == [] && tChild250.logs == [(709, 22, 0)] && tChild250.exitCode == some 22 &&
     tChild250.ops == ["stat:d", "readdir:d"] &&
     tChild249.stdout == "removed 1 files, 1 dirs: d\n" && tChild249.logs == [(721, 1, 1)] &&
     tChild249.exitCode == some 0 &&
     tHostileDotDot.exitCode == some 22 && tHostileDotDot.logs == [(709, 22, 0)] &&
     tHostileSlash.exitCode == some 22 && tHostileSlash.logs == [(709, 22, 0)] &&
     tHostileBs.exitCode == some 22 && tHostileBs.logs == [(709, 22, 0)] &&
     tHostileCtrl.exitCode == some 22 && tHostileCtrl.logs == [(709, 22, 0)] &&
     tQuirk.stdout == "removed 2 files, 1 dirs: q\n" &&
     tQuirk.logs == [(721, 2, 1)] && tQuirk.exitCode == some 0)

  -- 8. Strict startup validation refuses root/traversal/bad paths & configs with exit 22 and 0 FS RPCs;
  --    valid 249B path & dotfile paths succeed.
  let badPaths : List String :=
    [ "", ".", "..", "/", "/foo", "foo/", "foo//bar"
    , "./a", "../a", "a/.", "a/..", "a/./b", "a/../b"
    , "a\\b", "a\nb", "a\rb", "a\tb"
    , String.ofList ['a', Char.ofNat 0, 'b']
    , String.ofList ['a', Char.ofNat 31, 'b']
    , String.ofList ['a', Char.ofNat 127, 'b']
    , String.ofList (List.replicate 250 'a')
    , String.ofList (List.replicate 256 'a')
    ]
  let badEvents : List ConsoleFsEvent :=
    (badPaths.map cfgPat) ++
    [ ConsoleFsEvent.okCfg (StreamConfig.file "solo.txt") 0
    , ConsoleFsEvent.okCfg (StreamConfig.pair "a" "b") 0
    , ConsoleFsEvent.init
    , ConsoleFsEvent.okWord 0
    , ConsoleFsEvent.err 1
    , ConsoleFsEvent.okReply (FsResp.okUnit 0) 0
    ]
  let allBadRejected := badEvents.all fun ev =>
    let t := driveRmr singleFs ev
    t.exitCode == some 22 && t.ops == [] && t.logs == [] && t.printed == []
  let p249 := String.ofList (List.replicate 249 'a')
  let tValid249 := driveRmr { dirs := [], files := [(p249, 1)] } (cfgPat p249)
  let tDotfile := driveRmr { dirs := ["dir"], files := [("dir/.hidden", 1), ("dir/a..b", 1), ("dir/...", 1)] }
    (cfgPat "dir")
  check "startup refuses root/dot/traversal/control/>249B/bad-cfg (exit 22, 0 RPCs); accepts 249B & dotfiles"
    (allBadRejected &&
     tValid249.exitCode == some 0 && tValid249.logs == [(721, 1, 0)] &&
     tDotfile.exitCode == some 0 && tDotfile.logs == [(721, 3, 1)])

  -- 9. Unknown `stat` kind (`kind = 0`, `kind = 3`, `kind = 99`) fails closed `(709, 22, 0)`, `exit 22`.
  let unkKindTrace (k : UInt64) : RmrTrace :=
    driveRmr
      { dirs := [], files := []
      , customStat? := some (fun _ => some (FsResp.okStat k 0 0)) }
      (cfgPat "special")
  let tKind0  := unkKindTrace 0
  let tKind3  := unkKindTrace 3
  let tKind99 := unkKindTrace 99
  check "unknown stat kind (0, 3, 99) fails closed with log (709,22,0), exit 22, zero unlinks"
    (tKind0.exitCode == some 22 && tKind0.logs == [(709, 22, 0)] && tKind0.ops == ["stat:special"] &&
     tKind0.printed == [] &&
     tKind3.exitCode == some 22 && tKind3.logs == [(709, 22, 0)] && tKind3.ops == ["stat:special"] &&
     tKind99.exitCode == some 22 && tKind99.logs == [(709, 22, 0)] && tKind99.ops == ["stat:special"])

  -- 10. Large `> 4,093B` lazy `afterWrite` slicing verifies every `consoleWrite ≤ 4,093B`.
  let bigOut : List UInt8 := repeatBytes 500 [97, 98, 99, 100, 101, 102, 103, 104, 200, 105] -- 5,000B!
  let tBigWrite := driveRmr singleFs (ConsoleFsEvent.okWord 0)
    (initState := RmrState.afterWrite bigOut 3 2)
  check "large 5,000B afterWrite slices lazily <= 4,093B per consoleWrite, logs (721,3,2), exits 0"
    (tBigWrite.exitCode == some 0 &&
     tBigWrite.maxWriteSize == maxChunkBytes.toNat &&
     tBigWrite.printed.map (fun s => s.toByteArray.size) == [4093, 907] &&
     tBigWrite.stdout == strOfBytes bigOut &&
     tBigWrite.logs == [(721, 3, 2)])

  -- 11. Adversarial IPC `EPIPE` (`exit 32`), unexpected `FsResp` variants (`exit 91`),
  --     and `consoleWrite` errors (`exit 91`).
  let tSendFail0 := driveRmr singleFs (cfgPat "solo.txt") (failSendAt? := some 0)
  let tRecvFail0 := driveRmr singleFs (cfgPat "solo.txt") (failRecvAt? := some 0)
  let tSendFail1 := driveRmr singleFs (cfgPat "solo.txt") (failSendAt? := some 1)
  let tRecvFail1 := driveRmr singleFs (cfgPat "solo.txt") (failRecvAt? := some 1)
  let tDirRecvFail := driveRmr treeFs (cfgPat "work/target") (failRecvAt? := some 1)
  let tBadStatRep := driveRmr singleFs (cfgPat "solo.txt") (badRespAt? := some (0, FsResp.okUnit 0))
  let tBadUnlinkRep := driveRmr singleFs (cfgPat "solo.txt") (badRespAt? := some (1, FsResp.okBytes 0 0 ByteArray.empty))
  let tBadReaddirRep := driveRmr emptyDirFs (cfgPat "empty") (badRespAt? := some (1, FsResp.okUnit 0))
  let tBadRmdirRep := driveRmr emptyDirFs (cfgPat "empty") (badRespAt? := some (2, FsResp.okStat 1 0 0))
  let tWriteFail0 := driveRmr singleFs (cfgPat "solo.txt") (failWriteAt? := some 0)
  let tBigWriteFail1 := driveRmr singleFs (ConsoleFsEvent.okWord 0)
    (initState := RmrState.afterWrite bigOut 3 2) (failWriteAt? := some 1)
  check "adversarial IPC EPIPE (32), bad FsResp variants (91), and consoleWrite failures (91) fail closed"
    (tSendFail0.exitCode == some 32 &&
     tRecvFail0.exitCode == some 32 &&
     tSendFail1.exitCode == some 32 &&
     tRecvFail1.exitCode == some 32 &&
     tDirRecvFail.exitCode == some 32 &&
     tBadStatRep.exitCode == some 91 &&
     tBadUnlinkRep.exitCode == some 91 &&
     tBadReaddirRep.exitCode == some 91 &&
     tBadRmdirRep.exitCode == some 91 &&
     tWriteFail0.exitCode == some 91 && tWriteFail0.printed == [] &&
     tBigWriteFail1.exitCode == some 91 && tBigWriteFail1.printed.length == 1)

  -- 12. Adversarial non-ASCII path & child-name aliasing attacks ("café" MUST NEVER alias "caf??").
  let aliasFs : VFs :=
    { dirs := ["caf??", "café", "box"]
    , files := [("caf??/secret.txt", 99), ("café/note.txt", 11), ("box/caf??", 77)]
    }
  let tCafeStartup := driveRmr aliasFs (cfgPat "café")
  let tCafeSubStartup := driveRmr aliasFs (cfgPat "café/note.txt")
  let tHighByteStartup := driveRmr aliasFs (cfgPat (String.ofList ['a', Char.ofNat 0x80, 'b']))
  let readdirNonAscii (rawLine : List UInt8) : RmrTrace :=
    driveRmr
      { aliasFs with
        customReaddir? := some (fun p => if p == "box" then some (okDirBytesResp rawLine) else none) }
      (cfgPat "box")
  -- "F 5 café\n" in UTF-8 bytes: 'é' = 0xC3 (195), 0xA9 (169)
  let tReaddirCafeFile := readdirNonAscii [70, 32, 53, 32, 99, 97, 102, 195, 169, 10]
  -- "D 0 café\n" in UTF-8 bytes
  let tReaddirCafeDir  := readdirNonAscii [68, 32, 48, 32, 99, 97, 102, 195, 169, 10]
  -- Raw non-ASCII bytes 0x80 and 0xFF in child name
  let tReaddirByte128  := readdirNonAscii [70, 32, 49, 32, 97, 128, 98, 10]
  let tReaddirByte255  := readdirNonAscii [70, 32, 49, 32, 97, 255, 98, 10]
  check "adversarial non-ASCII target & readdir children fail closed (exit 22) without aliasing caf??"
    (tCafeStartup.exitCode == some 22 && tCafeStartup.ops == [] && tCafeStartup.logs == [] &&
     tCafeStartup.printed == [] &&
     tCafeStartup.finalFs.dirs == aliasFs.dirs && tCafeStartup.finalFs.files == aliasFs.files &&
     tCafeSubStartup.exitCode == some 22 && tCafeSubStartup.ops == [] &&
     tHighByteStartup.exitCode == some 22 && tHighByteStartup.ops == [] &&
     tReaddirCafeFile.exitCode == some 22 && tReaddirCafeFile.logs == [(709, 22, 0)] &&
     tReaddirCafeFile.ops == ["stat:box", "readdir:box"] && tReaddirCafeFile.printed == [] &&
     tReaddirCafeFile.finalFs.files == aliasFs.files && tReaddirCafeFile.finalFs.dirs == aliasFs.dirs &&
     tReaddirCafeDir.exitCode == some 22 && tReaddirCafeDir.logs == [(709, 22, 0)] &&
     tReaddirCafeDir.ops == ["stat:box", "readdir:box"] &&
     tReaddirByte128.exitCode == some 22 && tReaddirByte128.logs == [(709, 22, 0)] &&
     tReaddirByte128.ops == ["stat:box", "readdir:box"] &&
     tReaddirByte255.exitCode == some 22 && tReaddirByte255.logs == [(709, 22, 0)] &&
     tReaddirByte255.ops == ["stat:box", "readdir:box"])

  -- 13. Direct pure helper sanity checks.
  let eDirA  : RmrEntry := { isDir := true,  name := [97] }
  let eDirB  : RmrEntry := { isDir := true,  name := [98] }
  let eFileA : RmrEntry := { isDir := false, name := [97] }
  let eFileZ : RmrEntry := { isDir := false, name := [122] }
  let sorted := sortRmrEntries [eDirB, eFileZ, eDirA, eFileA]
  let postOrder := buildPostOrderItems 1 [100] sorted [RmrItem.delDir [112]]
  check "pure helpers validRmrPath / validChildName / listLenExceed / sortRmrEntries / buildPostOrderItems / formatRemovedLine"
    (!validRmrPath [] &&
     !validRmrPath [46] &&
     !validRmrPath [46, 46] &&
     !validRmrPath [47, 97] &&
     !validRmrPath [99, 97, 102, 195, 169] &&
     !validRmrPath [128] &&
     !validRmrPath [255] &&
     !validChildName [99, 97, 102, 195, 169] &&
     !validChildName [128] &&
     validRmrPath "a/b.txt".toByteArray.data.toList &&
     strOfBytes "a/b.txt".toByteArray.data.toList == "a/b.txt" &&
     !listLenExceed 3 [1, 2, 3] &&
     listLenExceed 2 [1, 2, 3] &&
     sorted == [eFileA, eFileZ, eDirA, eDirB] &&
     postOrder ==
       [ RmrItem.delFile [100, 47, 97]
       , RmrItem.delFile [100, 47, 122]
       , RmrItem.expandDir 1 [100, 47, 97]
       , RmrItem.expandDir 1 [100, 47, 98]
       , RmrItem.delDir [100]
       , RmrItem.delDir [112]
       ] &&
     strOfBytes (formatRemovedLine 4 2 "foo/bar".toByteArray.data.toList) ==
       "removed 4 files, 2 dirs: foo/bar\n")

  -- 14. Adversarial `\r`-aliasing attack (`"F 5 secret\r\n"` alongside `"F 5 secret\n"`,
  --     `"f 5 secret\r\n"`, and `"D 0 dir\r\n"`): trailing `\r` MUST NOT be stripped;
  --     `ix-rmr` fails closed (`exit 22`, zero unlinks) and NEVER aliases/unlinks `"secret"`!
  let crFs : VFs :=
    { dirs := ["box", "box/dir"]
    , files := [("box/secret", 5), ("box/dir/inner.txt", 3)] }
  let runCrCase (payload : String) : RmrTrace :=
    driveRmr
      { crFs with customReaddir? := some (fun p => if p == "box" then some (okDirResp payload) else none) }
      (cfgPat "box")
  let tCrFile  := runCrCase "F 5 secret\r\nF 5 secret\n"
  let tCrLower := runCrCase "f 5 secret\r\nF 5 secret\n"
  let tCrDir   := runCrCase "D 0 dir\r\nD 0 dir\n"
  let tCrDot   := runCrCase "D 0 .\r\nF 5 secret\n"
  check "adversarial \\r-aliasing readdir entries fail closed (exit 22, 0 unlinks, secret untouched)"
    (tCrFile.exitCode == some 22 && tCrFile.logs == [(709, 22, 0)] &&
     tCrFile.ops == ["stat:box", "readdir:box"] && tCrFile.finalFs.files == crFs.files &&
     tCrLower.exitCode == some 22 && tCrLower.logs == [(709, 22, 0)] &&
     tCrLower.ops == ["stat:box", "readdir:box"] && tCrLower.finalFs.files == crFs.files &&
     tCrDir.exitCode == some 22 && tCrDir.logs == [(709, 22, 0)] &&
     tCrDir.ops == ["stat:box", "readdir:box"] && tCrDir.finalFs.dirs == crFs.dirs &&
     tCrDot.exitCode == some 22 && tCrDot.logs == [(709, 22, 0)] &&
     tCrDot.ops == ["stat:box", "readdir:box"] && tCrDot.finalFs.files == crFs.files)

  -- 15. Adversarial malformed / unknown-kind `readdir` lines fail closed WITHOUT partial deletion!
  let malPayloads : List String :=
    [ "F 5 good.txt\nL 0 sym\n"
    , "F 5 good.txt\nX bad\n"
    , "F 5 good.txt\nf 5 lower.txt\n"
    , "F 5 good.txt\nF  nosize\n"
    , "F 5 good.txt\nF 0 .\n"
    , "F 5 good.txt\nF 0 ..\n" ]
  let malFs : VFs := { dirs := ["box"], files := [("box/good.txt", 5)] }
  let allMalClosed := malPayloads.all fun payload =>
    let t := driveRmr
      { malFs with customReaddir? := some (fun p => if p == "box" then some (okDirResp payload) else none) }
      (cfgPat "box")
    t.exitCode == some 22 && t.logs == [(709, 22, 0)] &&
    t.ops == ["stat:box", "readdir:box"] && t.finalFs.files == malFs.files &&
    t.finalFs.dirs == malFs.dirs
  check "adversarial malformed/unknown-kind readdir lines fail closed (exit 22) with zero partial deletion"
    allMalClosed

end IxOSTests.Util.RmrTest
