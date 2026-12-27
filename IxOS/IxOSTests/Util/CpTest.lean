import IxOS.Util.Cp

/-!
# `IxOSTests.Util.CpTest` — Axiom Fences & Execution Tests for `ix-cp` (`IxOS.Util.Cp`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Cp.runFsCpPair` and every
   public theorem in `IxOS.Util.Cp` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial virtual-FS actor-driver tests** simulating `tender.c`
   `ixos_actor_entry` (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as `ConsoleFsEvent.okReply`
   tag 4, `consoleWrite` tag 11 enforcing `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2
   delivering `ConsoleFsEvent.init`) covering:
   - small file exact copy,
   - exact chunk-boundary copies (`4,093B` and `8,186B`),
   - 10,000B multi-chunk copy (3 chunks, exact bytes & `[openCreateTrunc, 0, 0]` write flags),
   - 0B empty file atomic copy (`openAtomic`) and empty-over-nonempty overwrite,
   - full binary byte range `0x00..0xFF` preserved verbatim,
   - `src == dst` self-overwrite protection (`exit 22`, 0 FS RPCs),
   - directory `src` (`exit 21`, `log 709 21 0`, 0 writes),
   - missing `src` (`exit 2`, `log 709 2 0`),
   - read-only `DirCap` `EACCES` on write (`exit 13`, both non-empty and 0B) and directory `dst`
     (`exit 21`),
   - boundary path lengths (`249B` accepted, `250B`, `256B`, `0B`, path traversal, `./a`,
     control/backslash, and non-ASCII rejected with `exit 22`, 0 FS RPCs),
   - bad startup configs (`StreamConfig.file`, `StreamConfig.pattern`) and non-`okCfg` events,
   - TOCTOU shrink-to-0B after `stat` and mid-copy shrink after chunk 0,
   - adversarial oversized > 4,093B summary slicing (`≤ 4,093B` per `consoleWrite`),
   - adversarial non-regular `src` (`okStat 0 0 0` FIFO/socket/device & unknown `kind`),
   - adversarial zero-byte chunk write (`okWrite 0` on non-empty chunk -> `log 709 22 0`, `exit 22`),
   - adversarial `≥ 2^63` `totalSz` / `off` / `n` / `off + n` overflow fail-closed (`log 709 22 0`, `exit 22`),
   - adversarial IPC `EPIPE` (`exit 32`), unexpected `FsResp` variants, and `consoleWrite` errors
     (`exit 91`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.CpTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Cp

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Cp.runFsCpPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair

/-- info: 'IxOS.Util.Cp.bytesLenGt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.bytesLenGt_iff

/-- info: 'IxOS.Util.Cp.validCpPaths_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.validCpPaths_iff

/-- info: 'IxOS.Util.Cp.formatCopySummary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.formatCopySummary_eq

/-- info: 'IxOS.Util.Cp.runFsCpPair_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_consoleWrite_bounded

/-- info: 'IxOS.Util.Cp.runFsCpPair_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_rejects_bad_cfg

/-- info: 'IxOS.Util.Cp.runFsCpPair_rejects_same_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_rejects_same_path

/-- info: 'IxOS.Util.Cp.runFsCpPair_valid_cfg_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_valid_cfg_stats

/-- info: 'IxOS.Util.Cp.runFsCpPair_dir_src_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_dir_src_fails_closed

/-- info: 'IxOS.Util.Cp.runFsCpPair_non_regular_src_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_non_regular_src_fails_closed

/-- info: 'IxOS.Util.Cp.runFsCpPair_empty_file_atomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_empty_file_atomic

/-- info: 'IxOS.Util.Cp.runFsCpPair_first_chunk_trunc_rest_pwrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_first_chunk_trunc_rest_pwrite

/-- info: 'IxOS.Util.Cp.runFsCpPair_zero_write_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_zero_write_fails_closed

/-- info: 'IxOS.Util.Cp.runFsCpPair_u63_overflow_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_u63_overflow_fails_closed

/-- info: 'IxOS.Util.Cp.runFsCpPair_fs_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cp.runFsCpPair_fs_err_fails_closed

/-! ## 2. Faithful Virtual-FS `ConsoleFsStep` Actor Driver -/

private structure VirtualFs where
  files    : List (String × ByteArray) := []
  dirs     : List String := []
  readOnly : Bool := false

private def VirtualFs.getFile (fs : VirtualFs) (path : String) : Option ByteArray :=
  match fs.files.find? (fun p => p.1 == path) with
  | some (_, ba) => some ba
  | none => none

private def VirtualFs.setFile (fs : VirtualFs) (path : String) (ba : ByteArray) : VirtualFs :=
  let filtered := fs.files.filter (fun p => p.1 != path)
  { fs with files := (path, ba) :: filtered }

private def sliceByteArray (ba : ByteArray) (off len : Nat) : ByteArray :=
  let total := ba.size
  if off >= total then ByteArray.empty
  else
    let stop := Nat.min total (off + len)
    ByteArray.mk (ba.data.extract off stop)

private def pwriteByteArray (old : ByteArray) (off : Nat) (chunk : ByteArray) : ByteArray :=
  let oldList := old.data.toList
  let chunkList := chunk.data.toList
  let padLen := if off > oldList.length then off - oldList.length else 0
  let prefixBytes := oldList.take off ++ List.replicate padLen (0 : UInt8)
  let suffixBytes := oldList.drop (off + chunkList.length)
  ByteArray.mk (prefixBytes ++ chunkList ++ suffixBytes).toArray

private def VirtualFs.handleReq (fs : VirtualFs) (req : FsReq) : VirtualFs × FsResp :=
  match req with
  | FsReq.stat path =>
    if fs.dirs.contains path then
      (fs, FsResp.okStat kindDir 0 0)
    else
      match fs.getFile path with
      | some ba => (fs, FsResp.okStat kindFile (UInt64.ofNat ba.size) 0)
      | none => (fs, FsResp.err errNoEnt)
  | FsReq.read path off len =>
    if fs.dirs.contains path then
      (fs, FsResp.err errIsDir)
    else
      match fs.getFile path with
      | some ba =>
        let slice := sliceByteArray ba off.toNat len.toNat
        (fs, FsResp.okBytes (UInt64.ofNat ba.size) 0 slice)
      | none => (fs, FsResp.err errNoEnt)
  | FsReq.write path off flags data =>
    if fs.readOnly then
      (fs, FsResp.err errAcces)
    else if fs.dirs.contains path then
      (fs, FsResp.err errIsDir)
    else if flags == openAtomic || flags == openCreateTrunc then
      if off == 0 then
        (fs.setFile path data, FsResp.okWrite (UInt64.ofNat data.size))
      else
        (fs, FsResp.err errInval)
    else if flags == 0 then
      match fs.getFile path with
      | some old =>
        let updated := pwriteByteArray old off.toNat data
        (fs.setFile path updated, FsResp.okWrite (UInt64.ofNat data.size))
      | none => (fs, FsResp.err errNoEnt)
    else
      (fs, FsResp.err errInval)
  | _ => (fs, FsResp.err errInval)

private structure CpTrace where
  printed      : List String
  reqs         : List FsReq
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat
  finalFs      : VirtualFs

private def CpTrace.stdout (t : CpTrace) : String :=
  t.printed.foldl (· ++ ·) ""

private def CpTrace.writeFlags (t : CpTrace) : List (UInt64 × UInt64 × Nat) :=
  t.reqs.filterMap fun
    | FsReq.write _ off flags data => some (off, flags, data.size)
    | _ => none

private def driveCpFrom (initSt : CpState) (initEv : ConsoleFsEvent)
    (initFs : VirtualFs)
    (customHandler? : Option (Nat → VirtualFs → FsReq → VirtualFs × FsResp) := none)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (fuel : Nat := 1024) : CpTrace :=
  let rec go (rem : Nat) (st : CpState) (ev : ConsoleFsEvent)
      (fs : VirtualFs) (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev : List String) (reqRev : List FsReq)
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW : Nat) : CpTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, reqs := reqRev.reverse,
        logs := logRev.reverse, exitCode := none, maxWriteSize := maxW, finalFs := fs }
    | k + 1 =>
      match runFsCpPair st ev with
      | ConsoleFsStep.exit code =>
        { printed := outRev.reverse, reqs := reqRev.reverse,
          logs := logRev.reverse, exitCode := some code, maxWriteSize := maxW, finalFs := fs }
      | ConsoleFsStep.yield next =>
        go k next ConsoleFsEvent.init fs pendingResp? sIdx rIdx wIdx outRev reqRev logRev maxW
      | ConsoleFsStep.log tag v0 v1 next =>
        go k next ConsoleFsEvent.init fs pendingResp? sIdx rIdx wIdx outRev reqRev
          ((tag, v0, v1) :: logRev) maxW
      | ConsoleFsStep.sendFrozen ch req next =>
        if ch != 0 then
          { printed := outRev.reverse, reqs := reqRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := maxW, finalFs := fs }
        else if failSendAt? == some sIdx then
          go k next (ConsoleFsEvent.err 1) fs pendingResp? (sIdx + 1) rIdx wIdx
            outRev reqRev logRev maxW
        else
          let (fs', rep) :=
            match customHandler? with
            | some h => h sIdx fs req
            | none => fs.handleReq req
          go k next (ConsoleFsEvent.okWord 0) fs' (some rep) (sIdx + 1) rIdx wIdx
            outRev (req :: reqRev) logRev maxW
      | ConsoleFsStep.recv ch next =>
        if ch != 1 then
          { printed := outRev.reverse, reqs := reqRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := maxW, finalFs := fs }
        else if failRecvAt? == some rIdx then
          go k next (ConsoleFsEvent.err 1) fs none sIdx (rIdx + 1) wIdx
            outRev reqRev logRev maxW
        else
          match pendingResp? with
          | some rep =>
            go k next (ConsoleFsEvent.okReply rep 0) fs none sIdx (rIdx + 1) wIdx
              outRev reqRev logRev maxW
          | none =>
            go k next (ConsoleFsEvent.err 1) fs none sIdx (rIdx + 1) wIdx
              outRev reqRev logRev maxW
      | ConsoleFsStep.consoleWrite text next =>
        let sz := text.toByteArray.size
        if sz > maxChunkBytes.toNat then
          { printed := outRev.reverse, reqs := reqRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := max maxW sz, finalFs := fs }
        else if failWriteAt? == some wIdx then
          go k next (ConsoleFsEvent.err 1) fs pendingResp? sIdx rIdx (wIdx + 1)
            outRev reqRev logRev (max maxW sz)
        else
          go k next (ConsoleFsEvent.okWord 0) fs pendingResp? sIdx rIdx (wIdx + 1)
            (text :: outRev) reqRev logRev (max maxW sz)
      | _ =>
        { printed := outRev.reverse, reqs := reqRev.reverse,
          logs := logRev.reverse, exitCode := none, maxWriteSize := maxW, finalFs := fs }
  go fuel initSt initEv initFs none 0 0 0 [] [] [] 0

private def driveCp (src dst : String) (initFs : VirtualFs)
    (customHandler? : Option (Nat → VirtualFs → FsReq → VirtualFs × FsResp) := none)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none) : CpTrace :=
  driveCpFrom CpState.init (ConsoleFsEvent.okCfg (StreamConfig.pair src dst) 0)
    initFs customHandler? failSendAt? failRecvAt? failWriteAt?

private def mkPatternBytes (n : Nat) : ByteArray :=
  ByteArray.mk ((List.range n).map fun i => UInt8.ofNat ((i * 37 + 13) % 256)).toArray

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-cp]: {name}")
  IO.println s!"PASS [ix-cp]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Small file exact copy.
  let smallBytes := "hello from pure ix-cp".toByteArray
  let fsSmall : VirtualFs := { files := [("hello.txt", smallBytes)] }
  let tSmall := driveCp "hello.txt" "copy.txt" fsSmall
  check "small file exact copy writes chunk 0 with openCreateTrunc, prints summary, logs (719,21,1), exits 0"
    (tSmall.exitCode == some 0 &&
     tSmall.finalFs.getFile "copy.txt" == some smallBytes &&
     tSmall.finalFs.getFile "hello.txt" == some smallBytes &&
     tSmall.writeFlags == [(0, openCreateTrunc, 21)] &&
     tSmall.stdout == "copied 21B: hello.txt -> copy.txt\n" &&
     tSmall.logs == [(719, 21, 1)] &&
     tSmall.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 2. Exact chunk-boundary copies: 4,093B (1 chunk) and 8,186B (2 full chunks).
  let oneChunkBytes := mkPatternBytes 4093
  let tOne := driveCp "one.bin" "one_out.bin" { files := [("one.bin", oneChunkBytes)] }
  let twoChunkBytes := mkPatternBytes 8186
  let tTwo := driveCp "two.bin" "two_out.bin" { files := [("two.bin", twoChunkBytes)] }
  check "exact chunk boundaries (4,093B = 1 chunk; 8,186B = 2 chunks) copy verbatim with exact flags"
    (tOne.exitCode == some 0 &&
     tOne.finalFs.getFile "one_out.bin" == some oneChunkBytes &&
     tOne.writeFlags == [(0, openCreateTrunc, 4093)] &&
     tOne.stdout == "copied 4093B: one.bin -> one_out.bin\n" &&
     tOne.logs == [(719, 4093, 1)] &&
     tTwo.exitCode == some 0 &&
     tTwo.finalFs.getFile "two_out.bin" == some twoChunkBytes &&
     tTwo.writeFlags == [(0, openCreateTrunc, 4093), (4093, 0, 4093)] &&
     tTwo.stdout == "copied 8186B: two.bin -> two_out.bin\n" &&
     tTwo.logs == [(719, 8186, 2)])

  -- 3. 10,000B multi-chunk copy (3 chunks: 4,093 + 4,093 + 1,814; flags [openCreateTrunc, 0, 0]).
  let bigBytes := mkPatternBytes 10000
  let fsBig : VirtualFs := { files := [("big.bin", bigBytes), ("big_copy.bin", "stale data".toByteArray)] }
  let tBig := driveCp "big.bin" "big_copy.bin" fsBig
  check "10,000B multi-chunk copy uses 3 chunks (4093+4093+1814), flags [3,0,0], exact bytes, log (719,10000,3)"
    (tBig.exitCode == some 0 &&
     tBig.finalFs.getFile "big_copy.bin" == some bigBytes &&
     tBig.writeFlags == [(0, openCreateTrunc, 4093), (4093, 0, 4093), (8186, 0, 1814)] &&
     tBig.stdout == "copied 10000B: big.bin -> big_copy.bin\n" &&
     tBig.logs == [(719, 10000, 3)] &&
     tBig.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 4. 0B empty file copy (atomic write, 0 reads) + overwriting non-empty dst with 0B src.
  let fsEmpty : VirtualFs := { files := [("empty.txt", ByteArray.empty), ("old.txt", "overwrite me".toByteArray)] }
  let tEmptyNew := driveCp "empty.txt" "empty_copy.txt" fsEmpty
  let tEmptyOver := driveCp "empty.txt" "old.txt" fsEmpty
  check "0B empty file copy uses writeAtomicReq (openAtomic), 0 reads, logs (719,0,0), exits 0"
    (tEmptyNew.exitCode == some 0 &&
     tEmptyNew.finalFs.getFile "empty_copy.txt" == some ByteArray.empty &&
     tEmptyNew.writeFlags == [(0, openAtomic, 0)] &&
     tEmptyNew.reqs.length == 2 &&
     tEmptyNew.stdout == "copied 0B: empty.txt -> empty_copy.txt\n" &&
     tEmptyNew.logs == [(719, 0, 0)] &&
     tEmptyOver.exitCode == some 0 &&
     tEmptyOver.finalFs.getFile "old.txt" == some ByteArray.empty &&
     tEmptyOver.stdout == "copied 0B: empty.txt -> old.txt\n" &&
     tEmptyOver.logs == [(719, 0, 0)])

  -- 5. Binary bytes 0x00..0xFF copied bit-for-bit verbatim.
  let all256 := ByteArray.mk ((List.range 256).map UInt8.ofNat).toArray
  let tBin := driveCp "raw.bin" "raw_copy.bin" { files := [("raw.bin", all256)] }
  check "binary bytes 0x00..0xFF copied bit-for-bit verbatim without UTF-8 distortion"
    (tBin.exitCode == some 0 &&
     tBin.finalFs.getFile "raw_copy.bin" == some all256 &&
     tBin.stdout == "copied 256B: raw.bin -> raw_copy.bin\n" &&
     tBin.logs == [(719, 256, 1)])

  -- 6. Self-copy `src == dst` rejected immediately with exit 22 and 0 FS RPCs!
  let tSelf := driveCp "hello.txt" "hello.txt" fsSmall
  check "src == dst fails closed with exit 22, 0 FS RPCs, 0 stdout, original file preserved"
    (tSelf.exitCode == some errInval &&
     tSelf.reqs.isEmpty &&
     tSelf.printed.isEmpty &&
     tSelf.logs.isEmpty &&
     tSelf.finalFs.getFile "hello.txt" == some smallBytes)

  -- 7. Directory `src` fails closed with log (709, 21, 0) and exit 21 without touching `dst`.
  let fsDir : VirtualFs := { dirs := ["docs"], files := [("hello.txt", smallBytes)] }
  let tDir := driveCp "docs" "docs_copy" fsDir
  check "directory src fails closed with log (709,21,0), exit 21, 0 writes, dst untouched"
    (tDir.exitCode == some errIsDir &&
     tDir.logs == [(709, errIsDir, 0)] &&
     tDir.printed.isEmpty &&
     tDir.reqs.length == 1 &&
     tDir.writeFlags.isEmpty &&
     tDir.finalFs.getFile "docs_copy" == none)

  -- 8. Missing `src` fails closed with log (709, 2, 0) and exit 2.
  let tMissing := driveCp "nope.txt" "out.txt" fsSmall
  check "missing src fails closed with log (709,2,0), exit 2, dst untouched"
    (tMissing.exitCode == some errNoEnt &&
     tMissing.logs == [(709, errNoEnt, 0)] &&
     tMissing.printed.isEmpty &&
     tMissing.reqs.length == 1 &&
     tMissing.finalFs.getFile "out.txt" == none)

  -- 9. Read-only DirCap (`EACCES = 13`) on write (both non-empty & 0B) and directory `dst` (`EISDIR = 21`).
  let fsRo : VirtualFs := { files := [("hello.txt", smallBytes), ("empty.txt", ByteArray.empty)], readOnly := true }
  let tRoFile := driveCp "hello.txt" "out.txt" fsRo
  let tRoEmpty := driveCp "empty.txt" "out.txt" fsRo
  let tDstDir := driveCp "hello.txt" "docs" fsDir
  check "RO DirCap EACCES (13) on non-empty/0B writes and dir dst EISDIR (21) fail closed with tag 709"
    (tRoFile.exitCode == some errAcces &&
     tRoFile.logs == [(709, errAcces, 0)] &&
     tRoFile.printed.isEmpty &&
     tRoEmpty.exitCode == some errAcces &&
     tRoEmpty.logs == [(709, errAcces, 0)] &&
     tRoEmpty.printed.isEmpty &&
     tDstDir.exitCode == some errIsDir &&
     tDstDir.logs == [(709, errIsDir, 0)] &&
     tDstDir.printed.isEmpty)

  -- 10. Path length boundaries: 249B accepted; 250B, 256B, and 0B rejected with exit 22 and 0 FS RPCs.
  let p249a := String.ofList (List.replicate 249 'a')
  let p249b := String.ofList (List.replicate 249 'b')
  let p250  := String.ofList (List.replicate 250 'c')
  let p256  := String.ofList (List.replicate 256 'd')
  let tMaxOk := driveCp p249a p249b { files := [(p249a, smallBytes)] }
  let tOver250Src := driveCp p250 "ok.txt" { files := [(p250, smallBytes)] }
  let tOver250Dst := driveCp "hello.txt" p250 fsSmall
  let tOverSrc := driveCp p256 "ok.txt" { files := [(p256, smallBytes)] }
  let tOverDst := driveCp "hello.txt" p256 fsSmall
  let tEmptySrc := driveCp "" "ok.txt" fsSmall
  let tEmptyDst := driveCp "hello.txt" "" fsSmall
  check "path length boundaries (249B ok; 250B, 256B, or empty fails closed exit 22 with 0 FS RPCs)"
    (tMaxOk.exitCode == some 0 &&
     tMaxOk.finalFs.getFile p249b == some smallBytes &&
     tMaxOk.stdout == s!"copied 21B: {p249a} -> {p249b}\n" &&
     tMaxOk.logs == [(719, 21, 1)] &&
     tOver250Src.exitCode == some errInval && tOver250Src.reqs.isEmpty &&
     tOver250Dst.exitCode == some errInval && tOver250Dst.reqs.isEmpty &&
     tOverSrc.exitCode == some errInval && tOverSrc.reqs.isEmpty &&
     tOverDst.exitCode == some errInval && tOverDst.reqs.isEmpty &&
     tEmptySrc.exitCode == some errInval && tEmptySrc.reqs.isEmpty &&
     tEmptyDst.exitCode == some errInval && tEmptyDst.reqs.isEmpty)

  -- 11. Bad startup configs and non-`okCfg` events fail closed with exit 22 and 0 FS RPCs.
  let badEvents : List ConsoleFsEvent :=
    [ ConsoleFsEvent.init
    , ConsoleFsEvent.okWord 0
    , ConsoleFsEvent.okObj (FsResp.okUnit 0) 0
    , ConsoleFsEvent.err 1
    , ConsoleFsEvent.okReply (FsResp.okUnit 0) 0
    , ConsoleFsEvent.okCfg (StreamConfig.file "hello.txt") 0
    , ConsoleFsEvent.okCfg (StreamConfig.pattern "hello") 0 ]
  let allBadRejected := badEvents.all fun ev =>
    let t := driveCpFrom CpState.init ev fsSmall
    t.exitCode == some errInval && t.reqs.isEmpty && t.printed.isEmpty && t.logs.isEmpty
  check "non-pair StreamConfig and non-okCfg startup events fail closed with exit 22 and 0 FS RPCs"
    allBadRejected

  -- 12. TOCTOU shrink-to-0B after stat (chunk 0 returns 0B) and mid-copy shrink (chunk 1 returns 0B).
  let shrinkToZeroHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "shrunk.txt" => (fs, FsResp.okStat kindFile 500 0)
    | FsReq.read "shrunk.txt" 0 _ => (fs, FsResp.okBytes 0 0 ByteArray.empty)
    | other => fs.handleReq other
  let tShrink0 := driveCp "shrunk.txt" "shrunk_out.txt" {} (customHandler? := some shrinkToZeroHandler)
  let shrinkMidHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "mid.bin" => (fs, FsResp.okStat kindFile 10000 0)
    | FsReq.read "mid.bin" 0 _ => (fs, FsResp.okBytes 10000 0 oneChunkBytes)
    | FsReq.read "mid.bin" 4093 _ => (fs, FsResp.okBytes 4093 0 ByteArray.empty)
    | other => fs.handleReq other
  let tShrinkMid := driveCp "mid.bin" "mid_out.bin" {} (customHandler? := some shrinkMidHandler)
  check "TOCTOU shrink-to-0B writes atomic empty file; mid-copy shrink finishes cleanly at copied offset"
    (tShrink0.exitCode == some 0 &&
     tShrink0.finalFs.getFile "shrunk_out.txt" == some ByteArray.empty &&
     tShrink0.writeFlags == [(0, openAtomic, 0)] &&
     tShrink0.stdout == "copied 0B: shrunk.txt -> shrunk_out.txt\n" &&
     tShrink0.logs == [(719, 0, 0)] &&
     tShrinkMid.exitCode == some 0 &&
     tShrinkMid.finalFs.getFile "mid_out.bin" == some oneChunkBytes &&
     tShrinkMid.stdout == "copied 4093B: mid.bin -> mid_out.bin\n" &&
     tShrinkMid.logs == [(719, 4093, 1)])

  -- 13. Adversarial oversized (> 4,093B) summary slicing: verifies lazy splitBytesSlice <= 4,093B!
  let hugeSrc := String.ofList (List.replicate 3000 's')
  let hugeDst := String.ofList (List.replicate 3000 'd')
  let tHugeSlice := driveCpFrom (CpState.waitEmptyResp hugeSrc hugeDst)
    (ConsoleFsEvent.okReply (FsResp.okWrite 0) 0) {}
  let expectedHugeSummary := s!"copied 0B: {hugeSrc} -> {hugeDst}\n"
  check "adversarial > 4,093B summary slices every consoleWrite <= 4,093B with exact output"
    (tHugeSlice.exitCode == some 0 &&
     tHugeSlice.maxWriteSize == maxChunkBytes.toNat &&
     tHugeSlice.printed.length == 2 &&
     tHugeSlice.printed.all (fun s => s.toByteArray.size ≤ maxChunkBytes.toNat) &&
     tHugeSlice.stdout == expectedHugeSummary &&
     tHugeSlice.logs == [(719, 0, 0)])

  -- 14. Adversarial IPC EPIPE (32), unexpected FsResp (91), read error mid-copy (709), and consoleWrite err (91).
  let tSendFail0 := driveCp "hello.txt" "copy.txt" fsSmall (failSendAt? := some 0)
  let tSendFail1 := driveCp "hello.txt" "copy.txt" fsSmall (failSendAt? := some 1)
  let tSendFail2 := driveCp "hello.txt" "copy.txt" fsSmall (failSendAt? := some 2)
  let tRecvFail0 := driveCp "hello.txt" "copy.txt" fsSmall (failRecvAt? := some 0)
  let tRecvFail1 := driveCp "hello.txt" "copy.txt" fsSmall (failRecvAt? := some 1)
  let tRecvFail2 := driveCp "hello.txt" "copy.txt" fsSmall (failRecvAt? := some 2)
  let tWriteErr  := driveCp "hello.txt" "copy.txt" fsSmall (failWriteAt? := some 0)
  let badStatHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs _ =>
    (fs, FsResp.okUnit 0)
  let tBadStat := driveCp "hello.txt" "copy.txt" fsSmall (customHandler? := some badStatHandler)
  let readErrHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.read _ _ _ => (fs, FsResp.err errAcces)
    | other => fs.handleReq other
  let tReadErr := driveCp "hello.txt" "copy.txt" fsSmall (customHandler? := some readErrHandler)
  check "adversarial IPC EPIPE (32), bad FsResp (91), read FsResp.err (709/13), and consoleWrite err (91)"
    (tSendFail0.exitCode == some 32 &&
     tSendFail1.exitCode == some 32 &&
     tSendFail2.exitCode == some 32 &&
     tRecvFail0.exitCode == some 32 &&
     tRecvFail1.exitCode == some 32 &&
     tRecvFail2.exitCode == some 32 &&
     tWriteErr.exitCode == some 91 && tWriteErr.printed.isEmpty &&
     tBadStat.exitCode == some 91 &&
     tReadErr.exitCode == some errAcces && tReadErr.logs == [(709, errAcces, 0)])

  -- 15. Adversarial non-regular `src` (`okStat 0 0 0` FIFO/socket/device & unknown `kind = 99`):
  --     fails closed with log (709, 22, 0), exit 22, zero stdout, zero writes, dst untouched.
  let specialStatHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "fifo.pipe" => (fs, FsResp.okStat 0 0 0)
    | FsReq.stat "weird.dev" => (fs, FsResp.okStat 99 128 0)
    | other => fs.handleReq other
  let tFifo := driveCp "fifo.pipe" "fifo_out" fsSmall (customHandler? := some specialStatHandler)
  let tWeird := driveCp "weird.dev" "weird_out" fsSmall (customHandler? := some specialStatHandler)
  check "adversarial non-regular src (okStat 0 0 0 & kind=99) fails closed log (709,22,0), exit 22, 0 writes"
    (tFifo.exitCode == some errInval &&
     tFifo.logs == [(709, errInval, 0)] &&
     tFifo.printed.isEmpty &&
     tFifo.reqs.length == 1 &&
     tFifo.writeFlags.isEmpty &&
     tFifo.finalFs.getFile "fifo_out" == none &&
     tWeird.exitCode == some errInval &&
     tWeird.logs == [(709, errInval, 0)] &&
     tWeird.printed.isEmpty &&
     tWeird.reqs.length == 1 &&
     tWeird.writeFlags.isEmpty &&
     tWeird.finalFs.getFile "weird_out" == none)

  -- 16. Adversarial zero-byte chunk write (`FsResp.okWrite 0` on non-empty chunk):
  --     fails closed with log (709, 22, 0), exit 22, zero stdout (never reports success!).
  let zeroWriteHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.write _ _ _ _ => (fs, FsResp.okWrite 0)
    | other => fs.handleReq other
  let tZeroWrite := driveCp "hello.txt" "zero_out.txt" fsSmall (customHandler? := some zeroWriteHandler)
  check "adversarial okWrite 0 on non-empty chunk fails closed log (709,22,0), exit 22, 0 stdout"
    (tZeroWrite.exitCode == some errInval &&
     tZeroWrite.logs == [(709, errInval, 0)] &&
     tZeroWrite.printed.isEmpty)

  -- 17. Adversarial >= 2^63 totalSz / off / n / off + n overflow fail closed with log (709,22,0), exit 22.
  let u63Bit : UInt64 := (1 : UInt64) <<< 63
  let hugeTotalHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.read "hello.txt" 0 _ => (fs, FsResp.okBytes u63Bit 0 smallBytes)
    | other => fs.handleReq other
  let tHugeTotal := driveCp "hello.txt" "huge_tot.txt" fsSmall (customHandler? := some hugeTotalHandler)
  let tSumOver := driveCpFrom
    (CpState.waitWriteResp "a" "b" (u63Bit - 10) 1 (u63Bit - 1))
    (ConsoleFsEvent.okReply (FsResp.okWrite 20) 0) {}
  let fiveE18 : UInt64 := 5000000000000000000
  let tFiveE18Over := driveCpFrom
    (CpState.waitWriteResp "a" "b" fiveE18 1 (u63Bit - 1))
    (ConsoleFsEvent.okReply (FsResp.okWrite fiveE18) 0) {}
  let tNOver := driveCpFrom
    (CpState.waitWriteResp "a" "b" 0 0 100)
    (ConsoleFsEvent.okReply (FsResp.okWrite u63Bit) 0) {}
  let tOffOver := driveCpFrom
    (CpState.waitWriteResp "a" "b" u63Bit 1 100)
    (ConsoleFsEvent.okReply (FsResp.okWrite 5) 0) {}
  check "adversarial >= 2^63 totalSz, off+n (incl 5e18+5e18), n, and off fail closed log (709,22,0), exit 22"
    (tHugeTotal.exitCode == some errInval &&
     tHugeTotal.logs == [(709, errInval, 0)] &&
     tHugeTotal.printed.isEmpty &&
     tHugeTotal.reqs.length == 3 &&
     tSumOver.exitCode == some errInval &&
     tSumOver.logs == [(709, errInval, 0)] &&
     tSumOver.printed.isEmpty &&
     tFiveE18Over.exitCode == some errInval &&
     tFiveE18Over.logs == [(709, errInval, 0)] &&
     tFiveE18Over.printed.isEmpty &&
     tNOver.exitCode == some errInval &&
     tNOver.logs == [(709, errInval, 0)] &&
     tNOver.printed.isEmpty &&
     tOffOver.exitCode == some errInval &&
     tOffOver.logs == [(709, errInval, 0)] &&
     tOffOver.printed.isEmpty)

  -- 18. Client-side path validation: traversal, `./a` self-copy aliasing bypass, slashes,
  --     backslash, control bytes, and non-ASCII fail closed upfront with exit 22 and 0 FS RPCs.
  let tAliasSelf := driveCp "hello.txt" "./hello.txt" fsSmall
  let badPaths : List String :=
    [ ".", "..", "./hello.txt", "../hello.txt", "sub/../hello.txt", "sub/./hello.txt",
      "/hello.txt", "hello.txt/", "sub//hello.txt", "sub\\hello.txt",
      "bad\nname", "bad\rname", "bad\tname", String.ofList ['a', Char.ofNat 0, 'b'],
      String.ofList ['a', Char.ofNat 127], "café.txt" ]
  let allBadSrcRejected := badPaths.all fun p =>
    let t := driveCp p "ok.txt" fsSmall
    t.exitCode == some errInval && t.reqs.isEmpty && t.printed.isEmpty && t.logs.isEmpty
  let allBadDstRejected := badPaths.all fun p =>
    let t := driveCp "hello.txt" p fsSmall
    t.exitCode == some errInval && t.reqs.isEmpty && t.printed.isEmpty && t.logs.isEmpty
  check "client-side path validation rejects ./a aliasing, traversal, control, backslash, and non-ASCII with 0 RPCs"
    (tAliasSelf.exitCode == some errInval && tAliasSelf.reqs.isEmpty &&
     tAliasSelf.finalFs.getFile "hello.txt" == some smallBytes &&
     allBadSrcRejected && allBadDstRejected)

end IxOSTests.Util.CpTest
