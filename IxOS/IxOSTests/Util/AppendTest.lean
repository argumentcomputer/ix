import IxOS.Util.Append

/-!
# `IxOSTests.Util.AppendTest` — Axiom Fences & Execution Tests for `ix-append` (`IxOS.Util.Append`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Append.runFsAppendDyn` and
   every public theorem in `IxOS.Util.Append` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial virtual-FS actor tests** simulating `tender.c` `ixos_actor_entry`
   verbatim (`ch0` = `StreamIn` delivering `BridgeActorEvent.okObj` tag 2, `ch1` = `DirCap.respChan`
   delivering `BridgeActorEvent.okReply` tag 4, `ch2` = `DirCap.reqChan` accepting `sendFs 2`
   and completing with `BridgeActorEvent.okWord 0`, `log` delivering `BridgeActorEvent.init`)
   across:
   - appending to an existing file (1 chunk and multi-chunk > 10 KiB, verifying every write uses
     `flags = 0`, monotonic offsets, and original prefix bytes remain intact),
   - appending to an existing 0-byte file (`flags = 0` at offset `0`),
   - appending to a non-existent file (chunk 0 uses `openCreateTrunc = 3`, chunk 1+ uses
     `flags = 0`),
   - empty stream (and empty-chunk-only stream) to an existing file (0 writes, content preserved),
   - empty stream (and empty-chunk-then-eof) to a non-existent file (creates 0B file via
     `writeAtomicReq`),
   - empty chunks interleaved with non-empty chunks (zero wasted RPCs, `needCreate` preserved),
   - directory target (`stat` -> `kindDir` -> `tag=709`, `exit 21`, zero writes, stream untouched),
   - read-only `DirCap` (`EACCES = 13` on existing file, new file, and empty-create),
   - non-`ENOENT` `stat` error (`ENOTDIR = 20`) and mid-stream `FsResp.err` (`ENOMEM = 12`),
   - upstream `StreamMsg.err` (immediate on existing/new file and mid-stream),
   - partial write (`okWrite n` with `n < chunk.size`) advancing `off` and `writtenBytes` by `n`,
   - adversarial bad `StreamConfig` (`.pattern`, `.pair`, empty `.file ""`) and non-`okCfg`
     startup events (fail closed `exit 22`, zero RPCs),
   - adversarial IPC `EPIPE` (`BridgeActorEvent.err`) on every wait state (`exit 32`), unexpected
     `FsResp` variants (`exit 87`), and unexpected `BridgeActorEvent`s (`exit 85`/`86`/`88`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.AppendTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Append

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Append.runFsAppendDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn

/-- info: 'IxOS.Util.Append.runFsAppendDyn_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_rejects_bad_cfg

/-- info: 'IxOS.Util.Append.runFsAppendDyn_rejects_empty_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_rejects_empty_path

/-- info: 'IxOS.Util.Append.runFsAppendDyn_dir_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_dir_fails_closed

/-- info: 'IxOS.Util.Append.runFsAppendDyn_non_regular_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_non_regular_fails_closed

/-- info: 'IxOS.Util.Append.runFsAppendDyn_stat_existing_enters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_stat_existing_enters

/-- info: 'IxOS.Util.Append.runFsAppendDyn_stat_enoent_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_stat_enoent_creates

/-- info: 'IxOS.Util.Append.runFsAppendDyn_existing_never_truncates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_existing_never_truncates

/-- info: 'IxOS.Util.Append.runFsAppendDyn_existing_chunk_flags_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_existing_chunk_flags_zero

/-- info: 'IxOS.Util.Append.runFsAppendDyn_empty_chunk_no_rpc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_empty_chunk_no_rpc

/-- info: 'IxOS.Util.Append.runFsAppendDyn_zero_write_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_zero_write_fails_closed

/-- info: 'IxOS.Util.Append.runFsAppendDyn_u63_overflow_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_u63_overflow_fails_closed

/-- info: 'IxOS.Util.Append.runFsAppendDyn_okWrite_clears_needCreate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_okWrite_clears_needCreate

/-- info: 'IxOS.Util.Append.runFsAppendDyn_existing_eof_no_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_existing_eof_no_write

/-- info: 'IxOS.Util.Append.runFsAppendDyn_new_file_eof_creates_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_new_file_eof_creates_empty

/-- info: 'IxOS.Util.Append.runFsAppendDyn_fs_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_fs_err_fails_closed

/-- info: 'IxOS.Util.Append.runFsAppendDyn_stream_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_stream_err_fails_closed

/-- info: 'IxOS.Util.Append.runFsAppendDyn_ipc_epipe_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Append.runFsAppendDyn_ipc_epipe_fails_closed

/-! ## 2. Faithful Virtual FS & `tender.c` `BridgeActorStep` Harness -/

private inductive VNode where
  | file (data : ByteArray)
  | dir

private structure VFs where
  entries         : List (String × VNode) := []
  readOnly        : Bool := false
  statErrOverride : Option (String × UInt64) := none
  failWriteAt     : Option (Nat × UInt64) := none
  partialWriteCap : Option Nat := none
  writeCount      : Nat := 0

private def VFs.lookup (fs : VFs) (path : String) : Option VNode :=
  match fs.entries.find? (fun p => p.1 == path) with
  | some (_, node) => some node
  | none => none

private def VFs.readFile? (fs : VFs) (path : String) : Option ByteArray :=
  match fs.lookup path with
  | some (VNode.file data) => some data
  | _ => none

private def VFs.setNode (fs : VFs) (path : String) (node : VNode) : VFs :=
  let filtered := fs.entries.filter (fun p => p.1 != path)
  { fs with entries := (path, node) :: filtered }

private def pwriteBytes (old : ByteArray) (offset : Nat) (data : ByteArray) : ByteArray :=
  let oldList := old.data.toList
  let newList := data.data.toList
  let pre :=
    if offset ≤ oldList.length then oldList.take offset
    else oldList ++ List.replicate (offset - oldList.length) 0
  let suf := oldList.drop (offset + newList.length)
  ByteArray.mk (pre ++ newList ++ suf).toArray

private def VFs.applyReq (fs : VFs) (req : FsReq) : VFs × FsResp :=
  match req with
  | FsReq.stat path =>
    match fs.statErrOverride with
    | some (p, e) =>
      if p == path then (fs, FsResp.err e)
      else
        match fs.lookup path with
        | none => (fs, FsResp.err errNoEnt)
        | some VNode.dir => (fs, FsResp.okStat kindDir 0 0)
        | some (VNode.file data) => (fs, FsResp.okStat kindFile (UInt64.ofNat data.size) 0)
    | none =>
      match fs.lookup path with
      | none => (fs, FsResp.err errNoEnt)
      | some VNode.dir => (fs, FsResp.okStat kindDir 0 0)
      | some (VNode.file data) => (fs, FsResp.okStat kindFile (UInt64.ofNat data.size) 0)
  | FsReq.write path offset flags data =>
    let wIdx := fs.writeCount
    let fs1 := { fs with writeCount := wIdx + 1 }
    if fs.readOnly then
      (fs1, FsResp.err errAcces)
    else
      match fs.failWriteAt with
      | some (failIdx, e) =>
        if failIdx == wIdx then (fs1, FsResp.err e)
        else
          match fs.lookup path with
          | some VNode.dir => (fs1, FsResp.err errIsDir)
          | optNode =>
            let chunk :=
              match fs.partialWriteCap with
              | some cap => ByteArray.mk (data.data.toList.take cap).toArray
              | none => data
            if flags == openAtomic then
              (fs1.setNode path (VNode.file chunk), FsResp.okWrite (UInt64.ofNat chunk.size))
            else if flags == openCreateTrunc then
              let merged := pwriteBytes ByteArray.empty offset.toNat chunk
              (fs1.setNode path (VNode.file merged), FsResp.okWrite (UInt64.ofNat chunk.size))
            else if flags == 0 then
              match optNode with
              | some (VNode.file old) =>
                let merged := pwriteBytes old offset.toNat chunk
                (fs1.setNode path (VNode.file merged), FsResp.okWrite (UInt64.ofNat chunk.size))
              | _ => (fs1, FsResp.err errNoEnt)
            else
              (fs1, FsResp.err errInval)
      | none =>
        match fs.lookup path with
        | some VNode.dir => (fs1, FsResp.err errIsDir)
        | optNode =>
          let chunk :=
            match fs.partialWriteCap with
            | some cap => ByteArray.mk (data.data.toList.take cap).toArray
            | none => data
          if flags == openAtomic then
            (fs1.setNode path (VNode.file chunk), FsResp.okWrite (UInt64.ofNat chunk.size))
          else if flags == openCreateTrunc then
            let merged := pwriteBytes ByteArray.empty offset.toNat chunk
            (fs1.setNode path (VNode.file merged), FsResp.okWrite (UInt64.ofNat chunk.size))
          else if flags == 0 then
            match optNode with
            | some (VNode.file old) =>
              let merged := pwriteBytes old offset.toNat chunk
              (fs1.setNode path (VNode.file merged), FsResp.okWrite (UInt64.ofNat chunk.size))
            | _ => (fs1, FsResp.err errNoEnt)
          else
            (fs1, FsResp.err errInval)
  | _ => (fs, FsResp.err errInval)

private structure AppendTrace where
  reqs           : List FsReq
  logs           : List (UInt64 × UInt64 × UInt64)
  exitCode       : Option UInt64
  finalFs        : VFs
  streamConsumed : Nat

/-- Simulate `ixos_actor_entry` driving `runFsAppendDyn` against a virtual `VFs` and
a `ch0` stream event queue. Enforces exact `capStreamSinkDyn` channels:
- `ch0`: `StreamIn` (`recv 0` -> `BridgeActorEvent.okObj`)
- `ch1`: `DirCap.respChan` (`recv 1` -> `BridgeActorEvent.okReply`)
- `ch2`: `DirCap.reqChan` (`sendFs 2` -> `BridgeActorEvent.okWord 0`) -/
private def driveAppend (initFs : VFs) (initEv : BridgeActorEvent)
    (streamQueue : List BridgeActorEvent)
    (failSendAt? : Option Nat := none)
    (failRecvFsAt? : Option Nat := none)
    (overrideRespAt? : Option (Nat × FsResp) := none)
    (fuel : Nat := 2048) : AppendTrace :=
  let rec go (rem : Nat) (st : AppendState) (ev : BridgeActorEvent)
      (fs : VFs) (q : List BridgeActorEvent) (pendingResp? : Option FsResp)
      (sIdx rIdx sConsumed : Nat) (reqRev : List FsReq)
      (logRev : List (UInt64 × UInt64 × UInt64)) : AppendTrace :=
    match rem with
    | 0 =>
      { reqs := reqRev.reverse, logs := logRev.reverse, exitCode := none,
        finalFs := fs, streamConsumed := sConsumed }
    | k + 1 =>
      match runFsAppendDyn st ev with
      | BridgeActorStep.exit code =>
        { reqs := reqRev.reverse, logs := logRev.reverse, exitCode := some code,
          finalFs := fs, streamConsumed := sConsumed }
      | BridgeActorStep.yield next =>
        go k next BridgeActorEvent.init fs q pendingResp? sIdx rIdx sConsumed reqRev logRev
      | BridgeActorStep.log tag v0 v1 next =>
        go k next BridgeActorEvent.init fs q pendingResp? sIdx rIdx sConsumed reqRev
          ((tag, v0, v1) :: logRev)
      | BridgeActorStep.sendFs ch req next =>
        if ch != 2 then
          { reqs := reqRev.reverse, logs := logRev.reverse, exitCode := none,
            finalFs := fs, streamConsumed := sConsumed }
        else if failSendAt? == some sIdx then
          go k next (BridgeActorEvent.err 1) fs q pendingResp? (sIdx + 1) rIdx sConsumed
            reqRev logRev
        else
          let (fs', rep) := fs.applyReq req
          go k next (BridgeActorEvent.okWord 0) fs' q (some rep) (sIdx + 1) rIdx sConsumed
            (req :: reqRev) logRev
      | BridgeActorStep.recv ch next =>
        if ch == 0 then
          match q with
          | evNext :: qRest =>
            go k next evNext fs qRest pendingResp? sIdx rIdx (sConsumed + 1) reqRev logRev
          | [] =>
            go k next (BridgeActorEvent.err 1) fs [] pendingResp? sIdx rIdx (sConsumed + 1)
              reqRev logRev
        else if ch == 1 then
          if failRecvFsAt? == some rIdx then
            go k next (BridgeActorEvent.err 1) fs q none sIdx (rIdx + 1) sConsumed reqRev logRev
          else
            match overrideRespAt? with
            | some (idx, forcedRep) =>
              if idx == rIdx then
                go k next (BridgeActorEvent.okReply forcedRep 0) fs q none sIdx (rIdx + 1)
                  sConsumed reqRev logRev
              else
                match pendingResp? with
                | some rep =>
                  go k next (BridgeActorEvent.okReply rep 0) fs q none sIdx (rIdx + 1)
                    sConsumed reqRev logRev
                | none =>
                  go k next (BridgeActorEvent.err 1) fs q none sIdx (rIdx + 1)
                    sConsumed reqRev logRev
            | none =>
              match pendingResp? with
              | some rep =>
                go k next (BridgeActorEvent.okReply rep 0) fs q none sIdx (rIdx + 1)
                  sConsumed reqRev logRev
              | none =>
                go k next (BridgeActorEvent.err 1) fs q none sIdx (rIdx + 1)
                  sConsumed reqRev logRev
        else
          { reqs := reqRev.reverse, logs := logRev.reverse, exitCode := none,
            finalFs := fs, streamConsumed := sConsumed }
      | _ =>
        { reqs := reqRev.reverse, logs := logRev.reverse, exitCode := none,
          finalFs := fs, streamConsumed := sConsumed }
  go fuel AppendState.init initEv initFs streamQueue none 0 0 0 [] []

private def mkFileCfg (path : String) : BridgeActorEvent :=
  BridgeActorEvent.okCfg (StreamConfig.file path) 0

private def mkStreamEvents (msgs : List StreamMsg) : List BridgeActorEvent :=
  msgs.map fun m => BridgeActorEvent.okObj m 0

private def extractWrites (reqs : List FsReq) : List (String × UInt64 × UInt64 × Nat) :=
  reqs.filterMap fun r =>
    match r with
    | FsReq.write p off flags data => some (p, off, flags, data.size)
    | _ => none

private def sliceList (cap : UInt64) (bs : List UInt8) (fuel : Nat := 128) : List ByteArray :=
  match fuel, bs with
  | 0, _ => []
  | _, [] => []
  | k + 1, _ :: _ =>
    let (hd, tl) := splitBytesSlice cap bs
    ByteArray.mk hd.toArray :: sliceList cap tl k

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-append]: {name}")
  IO.println s!"PASS [ix-append]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Append single chunk to existing file: verifies flags = 0, offset = old size, prefix intact.
  let fs1 : VFs := { entries := [("log.txt", VNode.file "hello ".toByteArray)] }
  let t1 := driveAppend fs1 (mkFileCfg "log.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "world\n".toByteArray, StreamMsg.eof 6 1])
  check "append 1 chunk to existing file uses flags=0, preserves prefix, logs (716,6,1), exits 0"
    (t1.exitCode == some 0 &&
     t1.logs == [(716, 6, 1)] &&
     extractWrites t1.reqs == [("log.txt", 6, 0, 6)] &&
     t1.finalFs.readFile? "log.txt" == some "hello world\n".toByteArray)

  -- 2. Append multi-chunk (> 10 KiB) to existing file: every write uses flags = 0 and original
  --    prefix bytes stay intact across 3 slabs (4093 + 4093 + 2314 = 10,500B).
  let prefixBytes := "HEADER-PREFIX-12345\n".toByteArray
  let payloadList := repeatBytes 525 "IxOS append line 01\n".toByteArray.data.toList
  let payloadChunks := sliceList maxChunkBytes payloadList
  let bigMsgs :=
    (payloadChunks.zipIdx.map fun (c, i) => StreamMsg.chunk (UInt64.ofNat i) c) ++
    [StreamMsg.eof (UInt64.ofNat payloadList.length) (UInt64.ofNat payloadChunks.length)]
  let fs2 : VFs := { entries := [("big.log", VNode.file prefixBytes)] }
  let t2 := driveAppend fs2 (mkFileCfg "big.log") (mkStreamEvents bigMsgs)
  let t2Writes := extractWrites t2.reqs
  let expectedBig := ByteArray.mk (prefixBytes.data.toList ++ payloadList).toArray
  check "append multi-chunk 10,500B to existing file uses flags=0 on every chunk and preserves prefix"
    (payloadList.length == 10500 &&
     payloadChunks.length == 3 &&
     t2.exitCode == some 0 &&
     t2.logs == [(716, 10500, 3)] &&
     t2Writes == [("big.log", 20, 0, 4093), ("big.log", 4113, 0, 4093), ("big.log", 8206, 0, 2314)] &&
     t2Writes.all (fun (_, _, fl, _) => fl == 0) &&
     t2.finalFs.readFile? "big.log" == some expectedBig)

  -- 3. Append to existing 0-byte file: still uses flags = 0 (not openCreateTrunc).
  let fs3 : VFs := { entries := [("zero.txt", VNode.file ByteArray.empty)] }
  let t3 := driveAppend fs3 (mkFileCfg "zero.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "abc".toByteArray, StreamMsg.eof 3 1])
  check "append to existing 0-byte file uses flags=0 at offset 0, logs (716,3,1), exits 0"
    (t3.exitCode == some 0 &&
     t3.logs == [(716, 3, 1)] &&
     extractWrites t3.reqs == [("zero.txt", 0, 0, 3)] &&
     t3.finalFs.readFile? "zero.txt" == some "abc".toByteArray)

  -- 4. Append to non-existent file (multi-chunk): chunk 0 uses openCreateTrunc (3),
  --    chunk 1 and chunk 2 use flags = 0.
  let fs4 : VFs := {}
  let t4 := driveAppend fs4 (mkFileCfg "new.txt")
    (mkStreamEvents
      [ StreamMsg.chunk 0 "first-".toByteArray
      , StreamMsg.chunk 1 "second-".toByteArray
      , StreamMsg.chunk 2 "third\n".toByteArray
      , StreamMsg.eof 19 3 ])
  check "append to non-existent file creates with openCreateTrunc on chunk 0 and flags=0 on chunks 1..2"
    (t4.exitCode == some 0 &&
     t4.logs == [(716, 19, 3)] &&
     extractWrites t4.reqs ==
       [ ("new.txt", 0, openCreateTrunc, 6)
       , ("new.txt", 6, 0, 7)
       , ("new.txt", 13, 0, 6) ] &&
     t4.finalFs.readFile? "new.txt" == some "first-second-third\n".toByteArray)

  -- 5. Empty stream to existing file: 0 writes issued, content preserved, logs (716,0,0), exits 0.
  let fs5 : VFs := { entries := [("keep.txt", VNode.file "untouched data\n".toByteArray)] }
  let t5 := driveAppend fs5 (mkFileCfg "keep.txt") (mkStreamEvents [StreamMsg.eof 0 0])
  check "empty stream to existing file issues 0 writes and preserves content"
    (t5.exitCode == some 0 &&
     t5.logs == [(716, 0, 0)] &&
     extractWrites t5.reqs == [] &&
     t5.reqs.length == 1 &&
     t5.finalFs.readFile? "keep.txt" == some "untouched data\n".toByteArray)

  -- 6. Empty chunks only to existing file: 0 writes issued, content preserved.
  let t6 := driveAppend fs5 (mkFileCfg "keep.txt")
    (mkStreamEvents [StreamMsg.chunk 0 ByteArray.empty, StreamMsg.chunk 1 ByteArray.empty, StreamMsg.eof 0 2])
  check "empty chunks only to existing file skip wasted RPCs and preserve content"
    (t6.exitCode == some 0 &&
     t6.logs == [(716, 0, 0)] &&
     extractWrites t6.reqs == [] &&
     t6.finalFs.readFile? "keep.txt" == some "untouched data\n".toByteArray)

  -- 7. Empty stream to non-existent file: creates 0B file via writeAtomicReq (flags = openAtomic).
  let fs7 : VFs := {}
  let t7 := driveAppend fs7 (mkFileCfg "empty_new.txt") (mkStreamEvents [StreamMsg.eof 0 0])
  check "empty stream to non-existent file creates 0B file via writeAtomicReq, logs (716,0,0), exits 0"
    (t7.exitCode == some 0 &&
     t7.logs == [(716, 0, 0)] &&
     extractWrites t7.reqs == [("empty_new.txt", 0, openAtomic, 0)] &&
     t7.finalFs.readFile? "empty_new.txt" == some ByteArray.empty)

  -- 8. Empty chunks interleaved on non-existent file: needCreate preserved across leading empty chunks.
  let t8a := driveAppend fs7 (mkFileCfg "empty_chunk_new.txt")
    (mkStreamEvents [StreamMsg.chunk 0 ByteArray.empty, StreamMsg.eof 0 1])
  let t8b := driveAppend fs7 (mkFileCfg "skip_empty.txt")
    (mkStreamEvents
      [ StreamMsg.chunk 0 ByteArray.empty
      , StreamMsg.chunk 1 "hi".toByteArray
      , StreamMsg.chunk 2 ByteArray.empty
      , StreamMsg.chunk 3 "!".toByteArray
      , StreamMsg.eof 3 4 ])
  check "empty chunks preserve needCreate on new file and skip wasted FS RPCs"
    (t8a.exitCode == some 0 &&
     t8a.logs == [(716, 0, 0)] &&
     extractWrites t8a.reqs == [("empty_chunk_new.txt", 0, openAtomic, 0)] &&
     t8a.finalFs.readFile? "empty_chunk_new.txt" == some ByteArray.empty &&
     t8b.exitCode == some 0 &&
     t8b.logs == [(716, 3, 2)] &&
     extractWrites t8b.reqs == [("skip_empty.txt", 0, openCreateTrunc, 2), ("skip_empty.txt", 2, 0, 1)] &&
     t8b.finalFs.readFile? "skip_empty.txt" == some "hi!".toByteArray)

  -- 9. Directory target fails closed with tag=709, exit 21 (errIsDir), zero writes, stream unread.
  let fs9 : VFs := { entries := [("subdir", VNode.dir)] }
  let t9 := driveAppend fs9 (mkFileCfg "subdir")
    (mkStreamEvents [StreamMsg.chunk 0 "nope".toByteArray, StreamMsg.eof 4 1])
  check "directory target logs (709,21,0), exits 21 (errIsDir), issues 0 writes, never reads stream"
    (t9.exitCode == some errIsDir &&
     t9.logs == [(709, errIsDir, 0)] &&
     extractWrites t9.reqs == [] &&
     t9.streamConsumed == 0)

  -- 10. Read-only DirCap (EACCES = 13): existing file write, new file write, and empty-create all fail closed.
  let fsRo : VFs := { entries := [("ro.txt", VNode.file "secret".toByteArray)], readOnly := true }
  let tRoExist := driveAppend fsRo (mkFileCfg "ro.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "hack".toByteArray, StreamMsg.eof 4 1])
  let tRoNew := driveAppend fsRo (mkFileCfg "ro_new.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "hack".toByteArray, StreamMsg.eof 4 1])
  let tRoEmpty := driveAppend fsRo (mkFileCfg "ro_empty.txt")
    (mkStreamEvents [StreamMsg.eof 0 0])
  check "read-only DirCap fails closed with tag=709 and exit 13 (EACCES) without mutating FS"
    (tRoExist.exitCode == some errAcces && tRoExist.logs == [(709, errAcces, 0)] &&
     tRoExist.finalFs.readFile? "ro.txt" == some "secret".toByteArray &&
     tRoNew.exitCode == some errAcces && tRoNew.logs == [(709, errAcces, 0)] &&
     tRoNew.finalFs.readFile? "ro_new.txt" == none &&
     tRoEmpty.exitCode == some errAcces && tRoEmpty.logs == [(709, errAcces, 0)] &&
     tRoEmpty.finalFs.readFile? "ro_empty.txt" == none)

  -- 11. Non-ENOENT stat error (ENOTDIR = 20) and mid-stream FsResp.err (ENOMEM = 12).
  let fsStatErr : VFs := { statErrOverride := some ("file/child", errNotDir) }
  let tStatErr := driveAppend fsStatErr (mkFileCfg "file/child")
    (mkStreamEvents [StreamMsg.eof 0 0])
  let fsMidErr : VFs :=
    { entries := [("mid.txt", VNode.file "init-".toByteArray)]
      failWriteAt := some (1, errNoMem) }
  let tMidErr := driveAppend fsMidErr (mkFileCfg "mid.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "ok-".toByteArray, StreamMsg.chunk 1 "fail".toByteArray, StreamMsg.eof 7 2])
  check "non-ENOENT stat error (ENOTDIR) and mid-stream FsResp.err (ENOMEM) log tag=709 and exit errno"
    (tStatErr.exitCode == some errNotDir &&
     tStatErr.logs == [(709, errNotDir, 0)] &&
     extractWrites tStatErr.reqs == [] &&
     tMidErr.exitCode == some errNoMem &&
     tMidErr.logs == [(709, errNoMem, 0)] &&
     tMidErr.finalFs.readFile? "mid.txt" == some "init-ok-".toByteArray)

  -- 12. Upstream StreamMsg.err (immediate on existing & missing files, and mid-stream).
  let tUpExist := driveAppend fs5 (mkFileCfg "keep.txt") (mkStreamEvents [StreamMsg.err errNoEnt])
  let tUpNew := driveAppend fs7 (mkFileCfg "never.txt") (mkStreamEvents [StreamMsg.err errAcces])
  let tUpMid := driveAppend fs1 (mkFileCfg "log.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "ok".toByteArray, StreamMsg.err 5])
  check "upstream StreamMsg.err logs tag=709 and exits errno without creating/corrupting files"
    (tUpExist.exitCode == some errNoEnt && tUpExist.logs == [(709, errNoEnt, 0)] &&
     extractWrites tUpExist.reqs == [] &&
     tUpExist.finalFs.readFile? "keep.txt" == some "untouched data\n".toByteArray &&
     tUpNew.exitCode == some errAcces && tUpNew.logs == [(709, errAcces, 0)] &&
     extractWrites tUpNew.reqs == [] &&
     tUpNew.finalFs.readFile? "never.txt" == none &&
     tUpMid.exitCode == some 5 && tUpMid.logs == [(709, 5, 0)] &&
     tUpMid.finalFs.readFile? "log.txt" == some "hello ok".toByteArray)

  -- 13. Partial write response (`okWrite n` < `chunk.size`) advances offset/bytes by actual `n`.
  let fsPartial : VFs :=
    { entries := [("part.txt", VNode.file "AB".toByteArray)]
      partialWriteCap := some 2 }
  let tPart := driveAppend fsPartial (mkFileCfg "part.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "1234".toByteArray, StreamMsg.chunk 1 "5678".toByteArray, StreamMsg.eof 8 2])
  check "partial write advances off and writtenBytes by actual okWrite n"
    (tPart.exitCode == some 0 &&
     tPart.logs == [(716, 4, 2)] &&
     extractWrites tPart.reqs == [("part.txt", 2, 0, 4), ("part.txt", 4, 0, 4)] &&
     tPart.finalFs.readFile? "part.txt" == some "AB1256".toByteArray)

  -- 14. Adversarial bad StreamConfig variants, empty path, and non-okCfg startup events -> exit 22 (errInval).
  let badInitEvents : List BridgeActorEvent :=
    [ BridgeActorEvent.init
    , BridgeActorEvent.okWord 0
    , BridgeActorEvent.okObj (StreamMsg.eof 0 0) 0
    , BridgeActorEvent.err 1
    , BridgeActorEvent.okReply (FsResp.okUnit 0) 0
    , BridgeActorEvent.okCfg (StreamConfig.pattern "pat") 0
    , BridgeActorEvent.okCfg (StreamConfig.pair "a" "b") 0
    , BridgeActorEvent.okCfg (StreamConfig.file "") 0 ]
  let allBadRejected := badInitEvents.all fun ev =>
    let t := driveAppend fs1 ev (mkStreamEvents [StreamMsg.eof 0 0])
    t.exitCode == some errInval && t.reqs.isEmpty && t.logs.isEmpty
  check "all bad StreamConfig variants, empty path, and non-okCfg startup events exit 22 with 0 RPCs"
    allBadRejected

  -- 15. Adversarial IPC EPIPE (BridgeActorEvent.err) on every send/recv boundary -> exit 32.
  let tPipeStatSend := driveAppend fs1 (mkFileCfg "log.txt") [] (failSendAt? := some 0)
  let tPipeStatRecv := driveAppend fs1 (mkFileCfg "log.txt") [] (failRecvFsAt? := some 0)
  let tPipeStream   := driveAppend fs1 (mkFileCfg "log.txt") [] -- empty stream queue -> EPIPE on recv 0
  let tPipeWriteSend := driveAppend fs1 (mkFileCfg "log.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "x".toByteArray, StreamMsg.eof 1 1]) (failSendAt? := some 1)
  let tPipeWriteRecv := driveAppend fs1 (mkFileCfg "log.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "x".toByteArray, StreamMsg.eof 1 1]) (failRecvFsAt? := some 1)
  let tPipeEmptySend := driveAppend fs7 (mkFileCfg "new_e.txt")
    (mkStreamEvents [StreamMsg.eof 0 0]) (failSendAt? := some 1)
  let tPipeEmptyRecv := driveAppend fs7 (mkFileCfg "new_e.txt")
    (mkStreamEvents [StreamMsg.eof 0 0]) (failRecvFsAt? := some 1)
  check "IPC EPIPE on every send/recv boundary fails closed with exit 32"
    (tPipeStatSend.exitCode == some 32 &&
     tPipeStatRecv.exitCode == some 32 &&
     tPipeStream.exitCode == some 32 &&
     tPipeWriteSend.exitCode == some 32 &&
     tPipeWriteRecv.exitCode == some 32 &&
     tPipeEmptySend.exitCode == some 32 &&
     tPipeEmptyRecv.exitCode == some 32)

  -- 16. Adversarial unexpected FsResp variants (exit 87) and unexpected BridgeActorEvent variants (85/86/88).
  let tBadStatResp := driveAppend fs1 (mkFileCfg "log.txt") []
    (overrideRespAt? := some (0, FsResp.okUnit 0))
  let tBadWriteResp := driveAppend fs1 (mkFileCfg "log.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "x".toByteArray, StreamMsg.eof 1 1])
    (overrideRespAt? := some (1, FsResp.okUnit 0))
  let tBadEmptyResp := driveAppend fs7 (mkFileCfg "new_e.txt")
    (mkStreamEvents [StreamMsg.eof 0 0])
    (overrideRespAt? := some (1, FsResp.okUnit 0))
  let tBadStreamEv := driveAppend fs1 (mkFileCfg "log.txt") [BridgeActorEvent.okWord 99]
  let badDirectSteps :=
    (match runFsAppendDyn (AppendState.waitStatSend "a") BridgeActorEvent.init with
      | BridgeActorStep.exit 86 => true | _ => false) &&
    (match runFsAppendDyn (AppendState.waitFsSend "a" 0 0 0) BridgeActorEvent.init with
      | BridgeActorStep.exit 86 => true | _ => false) &&
    (match runFsAppendDyn AppendState.waitEmptySend BridgeActorEvent.init with
      | BridgeActorStep.exit 86 => true | _ => false) &&
    (match runFsAppendDyn (AppendState.waitStatResp "a") BridgeActorEvent.init with
      | BridgeActorStep.exit 88 => true | _ => false) &&
    (match runFsAppendDyn (AppendState.waitFsResp "a" 0 0 0) BridgeActorEvent.init with
      | BridgeActorStep.exit 88 => true | _ => false) &&
    (match runFsAppendDyn AppendState.waitEmptyResp BridgeActorEvent.init with
      | BridgeActorStep.exit 88 => true | _ => false)
  check "unexpected FsResp (exit 87) and unexpected BridgeActorEvents (exit 85/86/88) fail closed"
    (tBadStatResp.exitCode == some 87 &&
     tBadWriteResp.exitCode == some 87 &&
     tBadEmptyResp.exitCode == some 87 &&
     tBadStreamEv.exitCode == some 85 &&
     badDirectSteps)

  -- 17. Non-regular target (`kind = 0` FIFO/socket/device & `kind = 99`) fails closed with
  --     `log (709, 22, 0)`, `exit 22`, zero writes, stream unread.
  let tKind0 := driveAppend fs1 (mkFileCfg "fifo.pipe")
    (mkStreamEvents [StreamMsg.chunk 0 "nope".toByteArray, StreamMsg.eof 4 1])
    (overrideRespAt? := some (0, FsResp.okStat 0 0 0))
  let tKind99 := driveAppend fs1 (mkFileCfg "dev.node")
    (mkStreamEvents [StreamMsg.chunk 0 "nope".toByteArray, StreamMsg.eof 4 1])
    (overrideRespAt? := some (0, FsResp.okStat 99 10 0))
  let u63Bit : UInt64 := (1 : UInt64) <<< 63
  let tHugeStat := driveAppend fs1 (mkFileCfg "huge.bin")
    (mkStreamEvents [StreamMsg.chunk 0 "nope".toByteArray, StreamMsg.eof 4 1])
    (overrideRespAt? := some (0, FsResp.okStat kindFile u63Bit 0))
  check "non-regular stat kind (0, 99) and >= 2^63 stat size fail closed log (709,22,0), exit 22, 0 writes"
    (tKind0.exitCode == some errInval && tKind0.logs == [(709, errInval, 0)] &&
     extractWrites tKind0.reqs == [] && tKind0.streamConsumed == 0 &&
     tKind99.exitCode == some errInval && tKind99.logs == [(709, errInval, 0)] &&
     extractWrites tKind99.reqs == [] && tKind99.streamConsumed == 0 &&
     tHugeStat.exitCode == some errInval && tHugeStat.logs == [(709, errInval, 0)] &&
     extractWrites tHugeStat.reqs == [] && tHugeStat.streamConsumed == 0)

  -- 18. Adversarial `FsResp.okWrite 0` on non-empty chunk & 63-bit write offset overflow fail closed!
  let tZeroWrite := driveAppend fs1 (mkFileCfg "log.txt")
    (mkStreamEvents [StreamMsg.chunk 0 "abc".toByteArray, StreamMsg.eof 3 1])
    (overrideRespAt? := some (1, FsResp.okWrite 0))
  let stepSumOver := runFsAppendDyn (AppendState.waitFsResp "log.txt" (u63Bit - 5) 0 0)
    (BridgeActorEvent.okReply (FsResp.okWrite 10) 0)
  let stepFiveE18 := runFsAppendDyn (AppendState.waitFsResp "log.txt" 5000000000000000000 0 0)
    (BridgeActorEvent.okReply (FsResp.okWrite 5000000000000000000) 0)
  let isErrInvalLog : BridgeActorStep AppendState → Bool
    | BridgeActorStep.log 709 22 0 (AppendState.done 22) => true
    | _ => false
  check "FsResp.okWrite 0 on non-empty chunk and >= 2^63 write-offset overflow fail closed (log 709,22,0, exit 22)"
    (tZeroWrite.exitCode == some errInval &&
     tZeroWrite.logs == [(709, errInval, 0)] &&
     isErrInvalLog stepSumOver &&
     isErrInvalLog stepFiveE18)

  -- 19. Client-side path validation: 249B accepted; 250B, traversal, slashes, backslash, control, non-ASCII rejected!
  let p249 := String.ofList (List.replicate 249 'a')
  let p250 := String.ofList (List.replicate 250 'a')
  let t249 := driveAppend {} (mkFileCfg p249) (mkStreamEvents [StreamMsg.eof 0 0])
  let badRelPaths : List String := [
    p250, ".", "..", "./a", "../a", "a/.", "a/..", "a/./b", "a/../b",
    "/", "/a", "a/", "a//b", "a\\b", "a\nb", "a\rb", "a\tb",
    String.ofList ['a', Char.ofNat 0, 'b'],
    String.ofList ['a', Char.ofNat 31, 'b'],
    String.ofList ['a', Char.ofNat 127, 'b'],
    "café.txt", "sub/café.txt"
  ]
  let badRelOk := badRelPaths.all fun p =>
    let t := driveAppend fs1 (mkFileCfg p) (mkStreamEvents [StreamMsg.eof 0 0])
    t.exitCode == some errInval && t.reqs.isEmpty && t.logs.isEmpty
  check "client-side path validation accepts 249B and rejects 250B/traversal/control/non-ASCII (exit 22, 0 RPCs)"
    (t249.exitCode == some 0 && badRelOk)

end IxOSTests.Util.AppendTest
