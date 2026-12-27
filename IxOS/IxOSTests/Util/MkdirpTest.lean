import IxOS.Util.Mkdirp

/-!
# `IxOSTests.Util.MkdirpTest` — Axiom Fences & Execution Tests for `ix-mkdirp` (`IxOS.Util.Mkdirp`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Mkdirp.runFsMkdirpDyn` and
   every public theorem in `IxOS.Util.Mkdirp` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial virtual-FS actor tests** simulating `tender.c` `ixos_actor_entry`
   verbatim (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as `ConsoleFsEvent.okReply` tag 4,
   `consoleWrite` tag 11 enforcing `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2
   delivering `ConsoleFsEvent.init`) covering:
   - nested directory creation (`a/b/c`, both `FsResp.okUnit` as emitted by `linux_fs_sip.c`
     and `FsResp.okWrite`),
   - partial pre-existing prefix (`a` exists, creates `a/b` and `a/b/c`),
   - all prefixes already exist (`exists: a/b/c\n`, `tag=720 (0,3)`),
   - exact 255-byte boundary path & valid edge-case names (`.hidden`, `...`, spaces),
   - `EEXIST` colliding with a regular file (intermediate & leaf) and non-dir stat kind
     failing closed (`tag=709 (20,0)`, `exit 20 ENOTDIR`),
   - `EEXIST` followed by `stat` FS error failing closed (`tag=709 (es,0)`, `exit es`),
   - read-only `DirCap` `EACCES = 13` failing closed (`tag=709 (13,0)`, `exit 13`),
   - all rejected invalid paths (`""`, `"/"`, `"/a"`, `"a/"`, `"a//b"`, `"."`, `".."`,
     `"./a"`, `"a/."`, `"a/./b"`, `"../a"`, `"a/.."`, `"a/../b"`, `"a\\b"`, NUL/TAB/LF/CR/31/DEL
     control bytes, 256B and 5000B paths) exiting `22` (`errInval`) with 0 FS RPCs,
   - non-`.pattern` `StreamConfig` & non-`okCfg` startup events exiting `22` with 0 FS RPCs,
   - IPC errors (`exit 32 EPIPE`), `consoleWrite` errors (`exit 91`), unexpected `FsResp`
     variants (`exit 91`), and unexpected events (`exit 91`),
   - multi-chunk `> 4,093B` lazy `consoleWrite` slicing (`9,000B` → `4093 + 4093 + 814`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.MkdirpTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Mkdirp

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_empty

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_leading_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_leading_slash

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_trailing_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_trailing_slash

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_double_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_double_slash

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_dot

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_dotdot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_dotdot

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_backslash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_backslash

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_control_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_control_byte

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_non_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_non_ascii

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_strOfBytes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_strOfBytes_exact

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_too_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_too_long

/-- info: 'IxOS.Util.Mkdirp.parseMkdirpPrefixes_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.parseMkdirpPrefixes_bounds

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn_consoleWrite_bounded

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn_chan_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn_chan_bounds

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn_rejects_bad_cfg

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn_eexist_non_dir_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn_eexist_non_dir_fails_closed

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn_eexist_dir_preserves_created' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn_eexist_dir_preserves_created

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn_fs_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn_fs_err_fails_closed

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn_stat_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn_stat_err_fails_closed

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn_ipc_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn_ipc_err_fails_closed

/-- info: 'IxOS.Util.Mkdirp.runFsMkdirpDyn_mkdir_ok_increments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Mkdirp.runFsMkdirpDyn_mkdir_ok_increments

/-! ## 2. Faithful `tender.c` `ConsoleFsStep` Virtual-FS Actor Harness -/

private inductive VNode where
  | dir
  | file
  | other (kind : UInt64)
  deriving BEq, Repr

private inductive RpcOp where
  | mkdir (path : String)
  | stat  (path : String)
  deriving BEq, Repr

private structure Vfs where
  entries   : List (String × VNode)
  writable  : Bool := true
  useOkUnit : Bool := true
  statErr?  : Option UInt64 := none
  mkdirErr? : Option UInt64 := none
  deriving BEq, Repr

private def Vfs.lookup (fs : Vfs) (p : String) : Option VNode :=
  match fs.entries.find? (fun kv => kv.1 == p) with
  | some (_, v) => some v
  | none => none

private def Vfs.handle (fs : Vfs) (req : FsReq) : Vfs × FsResp × Option RpcOp :=
  match req with
  | FsReq.mkdir p =>
    match fs.mkdirErr? with
    | some e => (fs, FsResp.err e, some (RpcOp.mkdir p))
    | none =>
      if !fs.writable then
        (fs, FsResp.err errAcces, some (RpcOp.mkdir p))
      else
        match fs.lookup p with
        | some _ => (fs, FsResp.err errExist, some (RpcOp.mkdir p))
        | none =>
          let fs' := { fs with entries := (p, VNode.dir) :: fs.entries }
          let rep := if fs.useOkUnit then FsResp.okUnit 0 else FsResp.okWrite 0
          (fs', rep, some (RpcOp.mkdir p))
  | FsReq.stat p =>
    match fs.statErr? with
    | some e => (fs, FsResp.err e, some (RpcOp.stat p))
    | none =>
      match fs.lookup p with
      | some VNode.dir => (fs, FsResp.okStat kindDir 0 0, some (RpcOp.stat p))
      | some VNode.file => (fs, FsResp.okStat kindFile 42 0, some (RpcOp.stat p))
      | some (VNode.other k) => (fs, FsResp.okStat k 0 0, some (RpcOp.stat p))
      | none => (fs, FsResp.err errNoEnt, some (RpcOp.stat p))
  | _ => (fs, FsResp.err errInval, none)

private structure MkdirpTrace where
  printed      : List String
  rpcs         : List RpcOp
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat
  finalFs      : Vfs
  deriving BEq, Repr

private def MkdirpTrace.stdout (t : MkdirpTrace) : String :=
  t.printed.foldl (· ++ ·) ""

private def driveMkdirpFrom (initState : MkdirpState) (initEv : ConsoleFsEvent)
    (initFs : Vfs := { entries := [] })
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (overrideRespAt? : Option (Nat × FsResp) := none)
    (fuel : Nat := 2048) : MkdirpTrace :=
  let rec go (rem : Nat) (st : MkdirpState) (ev : ConsoleFsEvent) (fs : Vfs)
      (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev : List String) (rpcRev : List RpcOp)
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW : Nat) : MkdirpTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, rpcs := rpcRev.reverse, logs := logRev.reverse,
        exitCode := none, maxWriteSize := maxW, finalFs := fs }
    | k + 1 =>
      match runFsMkdirpDyn st ev with
      | ConsoleFsStep.exit code =>
        { printed := outRev.reverse, rpcs := rpcRev.reverse, logs := logRev.reverse,
          exitCode := some code, maxWriteSize := maxW, finalFs := fs }
      | ConsoleFsStep.yield next =>
        go k next ConsoleFsEvent.init fs pendingResp? sIdx rIdx wIdx outRev rpcRev logRev maxW
      | ConsoleFsStep.log tag v0 v1 next =>
        go k next ConsoleFsEvent.init fs pendingResp? sIdx rIdx wIdx outRev rpcRev
          ((tag, v0, v1) :: logRev) maxW
      | ConsoleFsStep.sendFrozen ch req next =>
        if ch != 0 then
          { printed := outRev.reverse, rpcs := rpcRev.reverse, logs := logRev.reverse,
            exitCode := none, maxWriteSize := maxW, finalFs := fs }
        else if failSendAt? == some sIdx then
          go k next (ConsoleFsEvent.err 1) fs pendingResp? (sIdx + 1) rIdx wIdx
            outRev rpcRev logRev maxW
        else
          let (fs', rep, op?) := fs.handle req
          match op? with
          | none =>
            { printed := outRev.reverse, rpcs := rpcRev.reverse, logs := logRev.reverse,
              exitCode := none, maxWriteSize := maxW, finalFs := fs }
          | some op =>
            go k next (ConsoleFsEvent.okWord 0) fs' (some rep) (sIdx + 1) rIdx wIdx
              outRev (op :: rpcRev) logRev maxW
      | ConsoleFsStep.recv ch next =>
        if ch != 1 then
          { printed := outRev.reverse, rpcs := rpcRev.reverse, logs := logRev.reverse,
            exitCode := none, maxWriteSize := maxW, finalFs := fs }
        else if failRecvAt? == some rIdx then
          go k next (ConsoleFsEvent.err 1) fs none sIdx (rIdx + 1) wIdx
            outRev rpcRev logRev maxW
        else
          let respOpt :=
            match overrideRespAt? with
            | some (idx, forced) => if idx == rIdx then some forced else pendingResp?
            | none => pendingResp?
          match respOpt with
          | some rep =>
            go k next (ConsoleFsEvent.okReply rep 0) fs none sIdx (rIdx + 1) wIdx
              outRev rpcRev logRev maxW
          | none =>
            go k next (ConsoleFsEvent.err 1) fs none sIdx (rIdx + 1) wIdx
              outRev rpcRev logRev maxW
      | ConsoleFsStep.consoleWrite text next =>
        let sz := text.toByteArray.size
        if sz > maxChunkBytes.toNat then
          { printed := outRev.reverse, rpcs := rpcRev.reverse, logs := logRev.reverse,
            exitCode := none, maxWriteSize := max maxW sz, finalFs := fs }
        else if failWriteAt? == some wIdx then
          go k next (ConsoleFsEvent.err 1) fs pendingResp? sIdx rIdx (wIdx + 1)
            outRev rpcRev logRev (max maxW sz)
        else
          go k next (ConsoleFsEvent.okWord 0) fs pendingResp? sIdx rIdx (wIdx + 1)
            (text :: outRev) rpcRev logRev (max maxW sz)
      | _ =>
        { printed := outRev.reverse, rpcs := rpcRev.reverse, logs := logRev.reverse,
          exitCode := none, maxWriteSize := maxW, finalFs := fs }
  go fuel initState initEv initFs none 0 0 0 [] [] [] 0

private def drivePath (path : String) (initFs : Vfs := { entries := [] })
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (overrideRespAt? : Option (Nat × FsResp) := none) : MkdirpTrace :=
  driveMkdirpFrom MkdirpState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern path) 0)
    initFs failSendAt? failRecvAt? failWriteAt? overrideRespAt?

private def repeatChar (n : Nat) (c : Char) : String :=
  String.ofList (List.replicate n c)

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-mkdirp]: {name}")
  IO.println s!"PASS [ix-mkdirp]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Create nested `a/b/c` on empty FS (linux_fs_sip `okUnit 0` wire response).
  let tNestedUnit := drivePath "a/b/c" { entries := [], useOkUnit := true }
  check "nested a/b/c creates 3 dirs via okUnit, logs (720,3,3), exits 0"
    (tNestedUnit.stdout == "created 3 dirs: a/b/c\n" &&
     tNestedUnit.rpcs == [RpcOp.mkdir "a", RpcOp.mkdir "a/b", RpcOp.mkdir "a/b/c"] &&
     tNestedUnit.logs == [(720, 3, 3)] &&
     tNestedUnit.exitCode == some 0 &&
     tNestedUnit.finalFs.lookup "a" == some VNode.dir &&
     tNestedUnit.finalFs.lookup "a/b" == some VNode.dir &&
     tNestedUnit.finalFs.lookup "a/b/c" == some VNode.dir &&
     tNestedUnit.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 2. Create nested `a/b/c` on empty FS (`okWrite 0` response).
  let tNestedWrite := drivePath "a/b/c" { entries := [], useOkUnit := false }
  check "nested a/b/c creates 3 dirs via okWrite, logs (720,3,3), exits 0"
    (tNestedWrite.stdout == "created 3 dirs: a/b/c\n" &&
     tNestedWrite.rpcs == [RpcOp.mkdir "a", RpcOp.mkdir "a/b", RpcOp.mkdir "a/b/c"] &&
     tNestedWrite.logs == [(720, 3, 3)] &&
     tNestedWrite.exitCode == some 0)

  -- 3. Partial existing prefix `a` + creates `a/b` and `a/b/c`.
  let tPartial := drivePath "a/b/c" { entries := [("a", VNode.dir)] }
  check "partial existing prefix a creates 2 dirs, stats a, logs (720,2,3), exits 0"
    (tPartial.stdout == "created 2 dirs: a/b/c\n" &&
     tPartial.rpcs == [RpcOp.mkdir "a", RpcOp.stat "a", RpcOp.mkdir "a/b", RpcOp.mkdir "a/b/c"] &&
     tPartial.logs == [(720, 2, 3)] &&
     tPartial.exitCode == some 0)

  -- 4. All prefixes already exist -> `exists: a/b/c\n`, logs `(720, 0, 3)`.
  let tExists := drivePath "a/b/c"
    { entries := [("a", VNode.dir), ("a/b", VNode.dir), ("a/b/c", VNode.dir)] }
  check "all prefixes already exist prints exists line, logs (720,0,3), exits 0"
    (tExists.stdout == "exists: a/b/c\n" &&
     tExists.rpcs == [RpcOp.mkdir "a", RpcOp.stat "a",
                      RpcOp.mkdir "a/b", RpcOp.stat "a/b",
                      RpcOp.mkdir "a/b/c", RpcOp.stat "a/b/c"] &&
     tExists.logs == [(720, 0, 3)] &&
     tExists.exitCode == some 0)

  -- 5. Valid edge-case names (single dir, hidden `.hidden`, `...`, spaces).
  let tEdge := drivePath ".hidden/.../my dir"
  check "valid hidden/triple-dot/space path creates 3 dirs, exits 0"
    (tEdge.stdout == "created 3 dirs: .hidden/.../my dir\n" &&
     tEdge.rpcs == [RpcOp.mkdir ".hidden", RpcOp.mkdir ".hidden/...",
                    RpcOp.mkdir ".hidden/.../my dir"] &&
     tEdge.logs == [(720, 3, 3)] &&
     tEdge.exitCode == some 0)

  -- 6. Exact 249-byte boundary path succeeds (`maxSafeFsPathBytes = 249`).
  let p249 := repeatChar 249 'x'
  let t249 := drivePath p249
  check "exact 249B path accepted, creates 1 dir, exits 0"
    (t249.stdout == s!"created 1 dirs: {p249}\n" &&
     t249.rpcs == [RpcOp.mkdir p249] &&
     t249.logs == [(720, 1, 1)] &&
     t249.exitCode == some 0 &&
     t249.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 7. EEXIST on existing regular file (intermediate prefix) fails closed with ENOTDIR (20).
  let tFileMid := drivePath "a/b/c" { entries := [("a", VNode.file)] }
  check "EEXIST on intermediate regular file fails closed: log (709,20,0), exit 20"
    (tFileMid.stdout == "" &&
     tFileMid.rpcs == [RpcOp.mkdir "a", RpcOp.stat "a"] &&
     tFileMid.logs == [(709, errNotDir, 0)] &&
     tFileMid.exitCode == some errNotDir)

  -- 8. EEXIST on existing regular file (leaf prefix) fails closed with ENOTDIR (20).
  let tFileLeaf := drivePath "a/b" { entries := [("a", VNode.dir), ("a/b", VNode.file)] }
  check "EEXIST on leaf regular file fails closed: log (709,20,0), exit 20"
    (tFileLeaf.stdout == "" &&
     tFileLeaf.rpcs == [RpcOp.mkdir "a", RpcOp.stat "a", RpcOp.mkdir "a/b", RpcOp.stat "a/b"] &&
     tFileLeaf.logs == [(709, errNotDir, 0)] &&
     tFileLeaf.exitCode == some errNotDir)

  -- 9. EEXIST followed by unknown non-dir stat kind fails closed with ENOTDIR (20).
  let tOtherKind := drivePath "a" { entries := [("a", VNode.other 99)] }
  check "EEXIST with non-dir stat kind=99 fails closed: log (709,20,0), exit 20"
    (tOtherKind.stdout == "" &&
     tOtherKind.logs == [(709, errNotDir, 0)] &&
     tOtherKind.exitCode == some errNotDir)

  -- 10. EEXIST followed by stat error propagates stat errno.
  let tStatErr := drivePath "a/b" { entries := [("a", VNode.dir)], statErr? := some errNoEnt }
  check "EEXIST followed by stat errNoEnt logs (709,2,0), exits 2"
    (tStatErr.stdout == "" &&
     tStatErr.rpcs == [RpcOp.mkdir "a", RpcOp.stat "a"] &&
     tStatErr.logs == [(709, errNoEnt, 0)] &&
     tStatErr.exitCode == some errNoEnt)

  -- 11. Read-only DirCap returns EACCES (13) -> log (709, 13, 0), exit 13.
  let tRo := drivePath "a/b/c" { entries := [], writable := false }
  check "RO DirCap EACCES fails closed: log (709,13,0), exit 13, 1 RPC"
    (tRo.stdout == "" &&
     tRo.rpcs == [RpcOp.mkdir "a"] &&
     tRo.logs == [(709, errAcces, 0)] &&
     tRo.exitCode == some errAcces)

  -- 12. Other mkdir FS error (e.g., EROFS = 30) propagates errno.
  let tErofs := drivePath "a" { entries := [], mkdirErr? := some 30 }
  check "mkdir EROFS=30 fails closed: log (709,30,0), exit 30"
    (tErofs.stdout == "" &&
     tErofs.logs == [(709, 30, 0)] &&
     tErofs.exitCode == some 30)

  -- 13. Rejected invalid paths -> exit 22 (errInval) with 0 FS RPCs, 0 logs, 0 stdout.
  let badPaths : List (String × String) := [
    ("empty",          ""),
    ("root slash",     "/"),
    ("leading slash",  "/a"),
    ("trailing slash", "a/"),
    ("double slash",   "a//b"),
    ("dot",            "."),
    ("dotdot",         ".."),
    ("leading dot",    "./a"),
    ("trailing dot",   "a/."),
    ("middle dot",     "a/./b"),
    ("leading dotdot", "../a"),
    ("trailing dotdot","a/.."),
    ("middle dotdot",  "a/../b"),
    ("backslash",      "a\\b"),
    ("NUL byte",       String.ofList ['a', Char.ofNat 0, 'b']),
    ("TAB byte",       "a\tb"),
    ("LF byte",        "a\nb"),
    ("CR byte",        "a\rb"),
    ("US 0x1f byte",   String.ofList ['a', Char.ofNat 31, 'b']),
    ("DEL 0x7f byte",  String.ofList ['a', Char.ofNat 127, 'b']),
    ("non-ASCII café", "café"),
    ("non-ASCII dir",  "a/café/b"),
    ("250B path",      repeatChar 250 'a'),
    ("256B path",      repeatChar 256 'a'),
    ("5000B path",     repeatChar 5000 'a')
  ]
  for (label, p) in badPaths do
    let t := drivePath p
    check s!"rejects invalid path ({label}) -> exit 22, 0 RPCs"
      (t.exitCode == some errInval && t.rpcs.isEmpty && t.logs.isEmpty && t.stdout == "")

  -- 14. Non-.pattern StreamConfig and non-okCfg startup events -> exit 22, 0 FS RPCs.
  let badStarts : List (String × ConsoleFsEvent) := [
    ("init",        ConsoleFsEvent.init),
    ("okWord",      ConsoleFsEvent.okWord 0),
    ("err",         ConsoleFsEvent.err 1),
    ("okReply",     ConsoleFsEvent.okReply (FsResp.okUnit 0) 0),
    ("cfg file",    ConsoleFsEvent.okCfg (StreamConfig.file "a/b") 0),
    ("cfg pair",    ConsoleFsEvent.okCfg (StreamConfig.pair "a" "b") 0)
  ]
  for (label, ev) in badStarts do
    let t := driveMkdirpFrom MkdirpState.init ev
    check s!"rejects bad startup ({label}) -> exit 22, 0 RPCs"
      (t.exitCode == some errInval && t.rpcs.isEmpty && t.logs.isEmpty && t.stdout == "")

  -- 15. IPC & consoleWrite failures fail closed.
  let tSendErr := drivePath "a/b" { entries := [] } (failSendAt? := some 0)
  check "mkdir sendFrozen IPC error -> exit 32 (EPIPE)"
    (tSendErr.exitCode == some 32 && tSendErr.stdout == "")

  let tRecvErr := drivePath "a/b" { entries := [] } (failRecvAt? := some 0)
  check "mkdir recv IPC error -> exit 32 (EPIPE)"
    (tRecvErr.exitCode == some 32 && tRecvErr.stdout == "")

  let tStatSendErr := drivePath "a/b" { entries := [("a", VNode.dir)] } (failSendAt? := some 1)
  check "stat sendFrozen IPC error -> exit 32 (EPIPE)"
    (tStatSendErr.exitCode == some 32 && tStatSendErr.stdout == "")

  let tStatRecvErr := drivePath "a/b" { entries := [("a", VNode.dir)] } (failRecvAt? := some 1)
  check "stat recv IPC error -> exit 32 (EPIPE)"
    (tStatRecvErr.exitCode == some 32 && tStatRecvErr.stdout == "")

  let tWriteErr := drivePath "a/b" { entries := [] } (failWriteAt? := some 0)
  check "consoleWrite error -> exit 91"
    (tWriteErr.exitCode == some 91 && tWriteErr.stdout == "")

  -- 16. Unexpected FsResp variants fail closed with exit 91.
  let tBadMkdirResp1 := drivePath "a" { entries := [] }
    (overrideRespAt? := some (0, FsResp.okStat kindDir 0 0))
  let tBadMkdirResp2 := drivePath "a" { entries := [] }
    (overrideRespAt? := some (0, FsResp.okBytes 0 0 ByteArray.empty))
  let tBadMkdirResp3 := drivePath "a" { entries := [] }
    (overrideRespAt? := some (0, FsResp.okSubdir 0 0))
  let tBadStatResp := drivePath "a" { entries := [("a", VNode.dir)] }
    (overrideRespAt? := some (1, FsResp.okUnit 0))
  check "unexpected FsResp variants on mkdir/stat fail closed -> exit 91"
    (tBadMkdirResp1.exitCode == some 91 &&
     tBadMkdirResp2.exitCode == some 91 &&
     tBadMkdirResp3.exitCode == some 91 &&
     tBadStatResp.exitCode == some 91)

  -- 17. Unexpected non-okWord events on active states fail closed with exit 91.
  let tUnexpSend := driveMkdirpFrom
    (MkdirpState.waitMkdirSend [97] [97] [] 0 1) ConsoleFsEvent.init
  let tUnexpResp := driveMkdirpFrom
    (MkdirpState.waitMkdirResp [97] [97] [] 0 1) (ConsoleFsEvent.okWord 0)
  let tUnexpStatSend := driveMkdirpFrom
    (MkdirpState.waitStatSend [97] [] 0 1) ConsoleFsEvent.init
  let tUnexpStatResp := driveMkdirpFrom
    (MkdirpState.waitStatResp [97] [] 0 1) (ConsoleFsEvent.okWord 0)
  let tUnexpWrite := driveMkdirpFrom
    (MkdirpState.afterWrite [] 1 1) ConsoleFsEvent.init
  check "unexpected events on active states fail closed -> exit 91"
    (tUnexpSend.exitCode == some 91 &&
     tUnexpResp.exitCode == some 91 &&
     tUnexpStatSend.exitCode == some 91 &&
     tUnexpStatResp.exitCode == some 91 &&
     tUnexpWrite.exitCode == some 91)

  -- 18. Large >4,093B lazy consoleWrite slicing drain (9,000B -> 4093 + 4093 + 814).
  let bigPending : List UInt8 := List.replicate 9000 (65 : UInt8)
  let tBig := driveMkdirpFrom (MkdirpState.afterWrite bigPending 2 3) (ConsoleFsEvent.okWord 0)
  check "9000B pending consoleWrite slices lazily into 4093+4093+814B chunks, logs (720,2,3), exits 0"
    (tBig.printed.length == 3 &&
     tBig.printed.map (fun s => s.toByteArray.size) == [4093, 4093, 814] &&
     tBig.stdout == repeatChar 9000 'A' &&
     tBig.maxWriteSize == 4093 &&
     tBig.logs == [(720, 2, 3)] &&
     tBig.exitCode == some 0)

  IO.println "ALL ix-mkdirp TESTS PASSED"

end IxOSTests.Util.MkdirpTest
