import IxOS.Util.Cmp

/-!
# `IxOSTests.Util.CmpTest` — Axiom Fences & Execution Tests for `ix-cmp` (`IxOS.Util.Cmp`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Cmp.runFsCmpPair` and every
   public theorem in `IxOS.Util.Cmp` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial virtual-FS actor-driver tests** simulating `tender.c`
   `ixos_actor_entry` (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as `ConsoleFsEvent.okReply`
   tag 4, `consoleWrite` tag 11 enforcing `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2
   delivering `ConsoleFsEvent.init`) covering:
   - identical small files (`exit 0`, `"identical (<n>B)\n"`, `log (727, n, 0)`),
   - identical exact-chunk-boundary (`4,093B`, `8,186B`) and 10,000B multi-chunk files (`exit 0`),
   - identical 0B empty files (`exit 0`, `"identical (0B)\n"`, `log (727, 0, 0)`),
   - identical self-compare (`a.txt` vs `a.txt`, `exit 0`),
   - differ at byte 1 line 1 (`exit 1`, `"differ: byte 1, line 1\n"`, `log (727, 1, 1)`),
   - differ on line 3 mid-file (`exit 1`, exact byte & line number),
   - differ across 4,093B chunk boundary (including newline at byte 4,093 -> byte 4,094 line 2!),
   - prefix mismatch in both directions (small, empty-vs-nonempty, trailing newline, and across
     exact 4,093B vs 4,094B boundary -> `exit 1` at exact byte & line!),
   - full binary byte range `0x00..0xFF` (identical and differing at high bytes),
   - directory (`exit 21`) and special-file `kind = 0` / unknown `kind = 99` (`exit 22`) on both
     `pathA` and `pathB`,
   - missing file (`exit 2`, `log (709, 2, 0)`) and read-time `FsResp.err` (`exit 13`),
   - TOCTOU shrink-to-EOF identically mid-stream (`exit 0` at exact compared offset), and TOCTOU
     file growth past initial `stat` size detected via live `FsResp.okBytes` `totalSize` (`exit 1`),
   - `≥ 2^63` size/offset guards on `stat pathA`, `stat pathB`, `waitReadAResp`, and `waitReadBResp` (`exit 22`),
   - path length boundaries (`249B` ok; `250B`, `256B`, `0B`, traversal, control/backslash, non-ASCII,
     non-`.pair`, non-`okCfg` -> `exit 22`, 0 FS RPCs),
   - adversarial `> 4,093B` `afterWrite` lazy slicing (`≤ 4,093B` per `consoleWrite`),
   - adversarial IPC `EPIPE` (`exit 32`), unexpected `FsResp` variants (`exit 91`), and
     `consoleWrite` errors (`exit 91`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.CmpTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Cmp

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Cmp.runFsCmpPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.runFsCmpPair

/-- info: 'IxOS.Util.Cmp.bytesLenGt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.bytesLenGt_iff

/-- info: 'IxOS.Util.Cmp.validCmpPaths_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.validCmpPaths_iff

/-- info: 'IxOS.Util.Cmp.formatDiffer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.formatDiffer_eq

/-- info: 'IxOS.Util.Cmp.formatIdentical_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.formatIdentical_eq

/-- info: 'IxOS.Util.Cmp.cmpChunkPair_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.cmpChunkPair_eq_iff

/-- info: 'IxOS.Util.Cmp.cmpChunkPair_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.cmpChunkPair_append

/-- info: 'IxOS.Util.Cmp.runFsCmpPair_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.runFsCmpPair_consoleWrite_bounded

/-- info: 'IxOS.Util.Cmp.runFsCmpPair_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.runFsCmpPair_rejects_bad_cfg

/-- info: 'IxOS.Util.Cmp.runFsCmpPair_valid_cfg_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.runFsCmpPair_valid_cfg_stats

/-- info: 'IxOS.Util.Cmp.runFsCmpPair_non_regular_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.runFsCmpPair_non_regular_fails_closed

/-- info: 'IxOS.Util.Cmp.runFsCmpPair_u63_overflow_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.runFsCmpPair_u63_overflow_fails_closed

/-- info: 'IxOS.Util.Cmp.runFsCmpPair_fs_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cmp.runFsCmpPair_fs_err_fails_closed

/-! ## 2. Faithful Virtual-FS `ConsoleFsStep` Actor Driver -/

private structure VirtualFs where
  files : List (String × ByteArray) := []
  dirs  : List String := []

private def VirtualFs.getFile (fs : VirtualFs) (path : String) : Option ByteArray :=
  match fs.files.find? (fun p => p.1 == path) with
  | some (_, ba) => some ba
  | none => none

private def sliceByteArray (ba : ByteArray) (off len : Nat) : ByteArray :=
  let total := ba.size
  if off >= total then ByteArray.empty
  else
    let stop := Nat.min total (off + len)
    ByteArray.mk (ba.data.extract off stop)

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
  | _ => (fs, FsResp.err errInval)

private structure CmpTrace where
  printed      : List String
  reqs         : List FsReq
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat

private def CmpTrace.stdout (t : CmpTrace) : String :=
  t.printed.foldl (· ++ ·) ""

private def driveCmpFrom (initSt : CmpState) (initEv : ConsoleFsEvent)
    (initFs : VirtualFs)
    (customHandler? : Option (Nat → VirtualFs → FsReq → VirtualFs × FsResp) := none)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (fuel : Nat := 1024) : CmpTrace :=
  let rec go (rem : Nat) (st : CmpState) (ev : ConsoleFsEvent)
      (fs : VirtualFs) (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev : List String) (reqRev : List FsReq)
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW : Nat) : CmpTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, reqs := reqRev.reverse,
        logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
    | k + 1 =>
      match runFsCmpPair st ev with
      | ConsoleFsStep.exit code =>
        { printed := outRev.reverse, reqs := reqRev.reverse,
          logs := logRev.reverse, exitCode := some code, maxWriteSize := maxW }
      | ConsoleFsStep.yield next =>
        go k next ConsoleFsEvent.init fs pendingResp? sIdx rIdx wIdx outRev reqRev logRev maxW
      | ConsoleFsStep.log tag v0 v1 next =>
        go k next ConsoleFsEvent.init fs pendingResp? sIdx rIdx wIdx outRev reqRev
          ((tag, v0, v1) :: logRev) maxW
      | ConsoleFsStep.sendFrozen ch req next =>
        if ch != 0 then
          { printed := outRev.reverse, reqs := reqRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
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
            logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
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
            logs := logRev.reverse, exitCode := none, maxWriteSize := max maxW sz }
        else if failWriteAt? == some wIdx then
          go k next (ConsoleFsEvent.err 1) fs pendingResp? sIdx rIdx (wIdx + 1)
            outRev reqRev logRev (max maxW sz)
        else
          go k next (ConsoleFsEvent.okWord 0) fs pendingResp? sIdx rIdx (wIdx + 1)
            (text :: outRev) reqRev logRev (max maxW sz)
      | _ =>
        { printed := outRev.reverse, reqs := reqRev.reverse,
          logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
  go fuel initSt initEv initFs none 0 0 0 [] [] [] 0

private def driveCmp (pathA pathB : String) (initFs : VirtualFs)
    (customHandler? : Option (Nat → VirtualFs → FsReq → VirtualFs × FsResp) := none)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none) : CmpTrace :=
  driveCmpFrom CmpState.init (ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) 0)
    initFs customHandler? failSendAt? failRecvAt? failWriteAt?

private def mkPatternBytes (n : Nat) : ByteArray :=
  ByteArray.mk ((List.range n).map fun i => UInt8.ofNat ((i * 37 + 13) % 256)).toArray

private def cmpResEq : CmpRes → CmpRes → Bool
  | CmpRes.eq b1 l1, CmpRes.eq b2 l2 => b1 == b2 && l1 == l2
  | CmpRes.diff b1 l1, CmpRes.diff b2 l2 => b1 == b2 && l1 == l2
  | _, _ => false

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-cmp]: {name}")
  IO.println s!"PASS [ix-cmp]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 0. Pure `cmpChunkPair` direct checks (eq, diff, newline tracking, prefix, split invariance).
  let rEq := cmpChunkPair 1 1 "ab\ncd".toByteArray.data.toList "ab\ncd".toByteArray.data.toList
  let rDiff := cmpChunkPair 1 1 "ab\ncd".toByteArray.data.toList "ab\nxd".toByteArray.data.toList
  let rPref := cmpChunkPair 1 1 "ab\n".toByteArray.data.toList "ab\nc".toByteArray.data.toList
  check "pure cmpChunkPair tracks exact (bytePos, lineNo) for eq, diff, and prefix mismatch"
    (cmpResEq rEq (CmpRes.eq 6 2) &&
     cmpResEq rDiff (CmpRes.diff 4 2) &&
     cmpResEq rPref (CmpRes.diff 4 2))

  -- 1. Identical small files -> exit 0, "identical (<n>B)\n", log (727, n, 0).
  let smallBytes := "hello from pure ix-cmp\n".toByteArray
  let fsSmall : VirtualFs := { files := [("a.txt", smallBytes), ("b.txt", smallBytes)] }
  let tSmall := driveCmp "a.txt" "b.txt" fsSmall
  check "identical small files report identical (23B), log (727,23,0), exit 0"
    (tSmall.exitCode == some 0 &&
     tSmall.stdout == "identical (23B)\n" &&
     tSmall.logs == [(727, 23, 0)] &&
     tSmall.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 2. Identical 10,000B multi-chunk files (3 lockstep chunks: 4093+4093+1814) & exact boundaries.
  let bigBytes := mkPatternBytes 10000
  let oneChunk := mkPatternBytes 4093
  let twoChunk := mkPatternBytes 8186
  let fsMulti : VirtualFs :=
    { files := [("bigA.bin", bigBytes), ("bigB.bin", bigBytes),
                ("oneA.bin", oneChunk), ("oneB.bin", oneChunk),
                ("twoA.bin", twoChunk), ("twoB.bin", twoChunk)] }
  let tBig := driveCmp "bigA.bin" "bigB.bin" fsMulti
  let tOne := driveCmp "oneA.bin" "oneB.bin" fsMulti
  let tTwo := driveCmp "twoA.bin" "twoB.bin" fsMulti
  check "identical 10,000B multi-chunk and exact 4,093B/8,186B boundary files exit 0 with exact bytes"
    (tBig.exitCode == some 0 &&
     tBig.stdout == "identical (10000B)\n" &&
     tBig.logs == [(727, 10000, 0)] &&
     tBig.reqs.length == 8 &&  -- 2 stats + 3*2 reads
     tOne.exitCode == some 0 &&
     tOne.stdout == "identical (4093B)\n" &&
     tOne.logs == [(727, 4093, 0)] &&
     tTwo.exitCode == some 0 &&
     tTwo.stdout == "identical (8186B)\n" &&
     tTwo.logs == [(727, 8186, 0)])

  -- 3. Identical 0B empty files -> exit 0, "identical (0B)\n", log (727, 0, 0).
  let fsEmpty : VirtualFs := { files := [("e1.txt", ByteArray.empty), ("e2.txt", ByteArray.empty)] }
  let tEmpty := driveCmp "e1.txt" "e2.txt" fsEmpty
  check "identical 0B empty files report identical (0B), log (727,0,0), exit 0"
    (tEmpty.exitCode == some 0 &&
     tEmpty.stdout == "identical (0B)\n" &&
     tEmpty.logs == [(727, 0, 0)])

  -- 4. Identical self-compare (`a.txt` vs `a.txt`) is allowed and reports identical!
  let tSelf := driveCmp "a.txt" "a.txt" fsSmall
  let tSelfEmpty := driveCmp "e1.txt" "e1.txt" fsEmpty
  check "self-compare (a.txt vs a.txt and empty vs empty) succeeds with exit 0"
    (tSelf.exitCode == some 0 &&
     tSelf.stdout == "identical (23B)\n" &&
     tSelf.logs == [(727, 23, 0)] &&
     tSelfEmpty.exitCode == some 0 &&
     tSelfEmpty.stdout == "identical (0B)\n" &&
     tSelfEmpty.logs == [(727, 0, 0)])

  -- 5. Differ at byte 1, line 1 -> exit 1, "differ: byte 1, line 1\n", log (727, 1, 1).
  let fsDiff1 : VirtualFs := { files := [("x.txt", "alpha".toByteArray), ("y.txt", "beta".toByteArray)] }
  let tDiff1 := driveCmp "x.txt" "y.txt" fsDiff1
  check "differ at byte 1 line 1 reports exact byte/line, log (727,1,1), exit 1"
    (tDiff1.exitCode == some 1 &&
     tDiff1.stdout == "differ: byte 1, line 1\n" &&
     tDiff1.logs == [(727, 1, 1)])

  -- 6. Differ on line 3 mid-file -> exit 1, exact byte & line number.
  -- "line1\n" (6B) + "line2\n" (6B) + "abXde\n" vs "abYde\n": differs at byte 15, line 3!
  let fsMid : VirtualFs :=
    { files := [("m1.txt", "line1\nline2\nabXde\n".toByteArray),
                ("m2.txt", "line1\nline2\nabYde\n".toByteArray)] }
  let tMid := driveCmp "m1.txt" "m2.txt" fsMid
  check "differ on line 3 mid-file reports byte 15, line 3, log (727,15,3), exit 1"
    (tMid.exitCode == some 1 &&
     tMid.stdout == "differ: byte 15, line 3\n" &&
     tMid.logs == [(727, 15, 3)])

  -- 7. Differ across 4,093B chunk boundary (including newline right at byte 4,093 -> byte 4,094 line 2,
  --    and mid-chunk-2 diff after 5 newlines -> exact byte & line!).
  let prefix4092 := List.replicate 4092 (97 : UInt8) -- 'a' * 4092
  let boundA := ByteArray.mk (prefix4092 ++ [10, 98, 122]).toArray -- byte 4093 = '\n', byte 4094 = 'b'
  let boundB := ByteArray.mk (prefix4092 ++ [10, 99, 122]).toArray -- byte 4093 = '\n', byte 4094 = 'c'
  let tBound := driveCmp "ba.txt" "bb.txt" { files := [("ba.txt", boundA), ("bb.txt", boundB)] }
  -- 4 lines of 1,500B ('x'*1499 + '\n') = 6,000B, then line 5 differs at offset 6,010 (byte 6,011, line 5).
  let line1500 : List UInt8 := List.replicate 1499 (120 : UInt8) ++ [10]
  let fourLines : List UInt8 := line1500 ++ line1500 ++ line1500 ++ line1500
  let deepA := ByteArray.mk (fourLines ++ List.replicate 10 (112 : UInt8) ++ [65, 10]).toArray
  let deepB := ByteArray.mk (fourLines ++ List.replicate 10 (112 : UInt8) ++ [66, 10]).toArray
  let tDeep := driveCmp "da.txt" "db.txt" { files := [("da.txt", deepA), ("db.txt", deepB)] }
  check "differ across 4,093B chunk boundary tracks exact byte & line across chunks (4094/2 and 6011/5)"
    (tBound.exitCode == some 1 &&
     tBound.stdout == "differ: byte 4094, line 2\n" &&
     tBound.logs == [(727, 4094, 2)] &&
     tDeep.exitCode == some 1 &&
     tDeep.stdout == "differ: byte 6011, line 5\n" &&
     tDeep.logs == [(727, 6011, 5)])

  -- 8. Prefix mismatch (shorter file hits EOF first): both directions, empty vs non-empty,
  --    trailing newline, and exact 4,093B vs 4,094B boundary!
  let fsPref : VirtualFs :=
    { files := [("short.txt", "abc".toByteArray),
                ("long.txt", "abcd".toByteArray),
                ("nlShort.txt", "ab\n".toByteArray),
                ("nlLong.txt", "ab\nc".toByteArray),
                ("empty.txt", ByteArray.empty),
                ("oneByte.txt", "z".toByteArray),
                ("c4093.bin", ByteArray.mk (List.replicate 4093 (65 : UInt8)).toArray),
                ("c4094.bin", ByteArray.mk (List.replicate 4093 (65 : UInt8) ++ [66]).toArray)] }
  let tPrefAB := driveCmp "short.txt" "long.txt" fsPref
  let tPrefBA := driveCmp "long.txt" "short.txt" fsPref
  let tPrefNl := driveCmp "nlShort.txt" "nlLong.txt" fsPref
  let tPrefEmptyA := driveCmp "empty.txt" "oneByte.txt" fsPref
  let tPrefEmptyB := driveCmp "oneByte.txt" "empty.txt" fsPref
  let tPrefChunkA := driveCmp "c4093.bin" "c4094.bin" fsPref
  let tPrefChunkB := driveCmp "c4094.bin" "c4093.bin" fsPref
  check "prefix mismatch (A<B, B<A, trailing newline, 0B vs 1B, 4093B vs 4094B) exits 1 at exact byte/line"
    (tPrefAB.exitCode == some 1 && tPrefAB.stdout == "differ: byte 4, line 1\n" && tPrefAB.logs == [(727, 4, 1)] &&
     tPrefBA.exitCode == some 1 && tPrefBA.stdout == "differ: byte 4, line 1\n" && tPrefBA.logs == [(727, 4, 1)] &&
     tPrefNl.exitCode == some 1 && tPrefNl.stdout == "differ: byte 4, line 2\n" && tPrefNl.logs == [(727, 4, 2)] &&
     tPrefEmptyA.exitCode == some 1 && tPrefEmptyA.stdout == "differ: byte 1, line 1\n" && tPrefEmptyA.logs == [(727, 1, 1)] &&
     tPrefEmptyB.exitCode == some 1 && tPrefEmptyB.stdout == "differ: byte 1, line 1\n" && tPrefEmptyB.logs == [(727, 1, 1)] &&
     tPrefChunkA.exitCode == some 1 && tPrefChunkA.stdout == "differ: byte 4094, line 1\n" && tPrefChunkA.logs == [(727, 4094, 1)] &&
     tPrefChunkB.exitCode == some 1 && tPrefChunkB.stdout == "differ: byte 4094, line 1\n" && tPrefChunkB.logs == [(727, 4094, 1)])

  -- 9. Binary bytes 0x00..0xFF: identical and differing at high byte 0xFE (byte 255, after 0x0A at byte 11 -> line 2).
  let all256List := (List.range 256).map UInt8.ofNat
  let all256 := ByteArray.mk all256List.toArray
  let all256Diff := ByteArray.mk (all256List.take 254 ++ [0x00, 0xFF]).toArray
  let fsBin : VirtualFs := { files := [("bin1.raw", all256), ("bin2.raw", all256), ("binDiff.raw", all256Diff)] }
  let tBinEq := driveCmp "bin1.raw" "bin2.raw" fsBin
  let tBinDiff := driveCmp "bin1.raw" "binDiff.raw" fsBin
  check "binary bytes 0x00..0xFF compare verbatim (identical 256B -> exit 0; diff at 0xFE -> byte 255 line 2)"
    (tBinEq.exitCode == some 0 &&
     tBinEq.stdout == "identical (256B)\n" &&
     tBinEq.logs == [(727, 256, 0)] &&
     tBinDiff.exitCode == some 1 &&
     tBinDiff.stdout == "differ: byte 255, line 2\n" &&
     tBinDiff.logs == [(727, 255, 2)])

  -- 10. Directory (`exit 21`) and special-file `kind = 0` / unknown `kind = 99` (`exit 22`) on both pathA & pathB.
  let fsDir : VirtualFs := { dirs := ["docs"], files := [("a.txt", smallBytes)] }
  let tDirA := driveCmp "docs" "a.txt" fsDir
  let tDirB := driveCmp "a.txt" "docs" fsDir
  let specialStatHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "fifo.pipe" => (fs, FsResp.okStat 0 0 0)
    | FsReq.stat "weird.dev" => (fs, FsResp.okStat 99 128 0)
    | other => fs.handleReq other
  let tFifoA := driveCmp "fifo.pipe" "a.txt" fsSmall (customHandler? := some specialStatHandler)
  let tFifoB := driveCmp "a.txt" "fifo.pipe" fsSmall (customHandler? := some specialStatHandler)
  let tWeirdA := driveCmp "weird.dev" "a.txt" fsSmall (customHandler? := some specialStatHandler)
  let tWeirdB := driveCmp "a.txt" "weird.dev" fsSmall (customHandler? := some specialStatHandler)
  check "directory (exit 21) and non-regular kind=0/99 (exit 22) fail closed on both pathA and pathB with 0 reads"
    (tDirA.exitCode == some errIsDir && tDirA.logs == [(709, errIsDir, 0)] && tDirA.printed.isEmpty && tDirA.reqs.length == 1 &&
     tDirB.exitCode == some errIsDir && tDirB.logs == [(709, errIsDir, 0)] && tDirB.printed.isEmpty && tDirB.reqs.length == 2 &&
     tFifoA.exitCode == some errInval && tFifoA.logs == [(709, errInval, 0)] && tFifoA.printed.isEmpty && tFifoA.reqs.length == 1 &&
     tFifoB.exitCode == some errInval && tFifoB.logs == [(709, errInval, 0)] && tFifoB.printed.isEmpty && tFifoB.reqs.length == 2 &&
     tWeirdA.exitCode == some errInval && tWeirdA.logs == [(709, errInval, 0)] && tWeirdA.printed.isEmpty &&
     tWeirdB.exitCode == some errInval && tWeirdB.logs == [(709, errInval, 0)] && tWeirdB.printed.isEmpty)

  -- 11. Missing file (`exit 2`, `log 709 2 0`) on pathA/pathB and read-time `FsResp.err` (`exit 13`).
  let tMissA := driveCmp "missing.txt" "a.txt" fsSmall
  let tMissB := driveCmp "a.txt" "missing.txt" fsSmall
  let readErrAHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.read "a.txt" _ _ => (fs, FsResp.err errAcces)
    | other => fs.handleReq other
  let readErrBHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.read "b.txt" _ _ => (fs, FsResp.err errAcces)
    | other => fs.handleReq other
  let tReadErrA := driveCmp "a.txt" "b.txt" fsSmall (customHandler? := some readErrAHandler)
  let tReadErrB := driveCmp "a.txt" "b.txt" fsSmall (customHandler? := some readErrBHandler)
  check "missing file (exit 2) and read-time FsResp.err (exit 13) log tag 709 and fail closed"
    (tMissA.exitCode == some errNoEnt && tMissA.logs == [(709, errNoEnt, 0)] && tMissA.printed.isEmpty &&
     tMissB.exitCode == some errNoEnt && tMissB.logs == [(709, errNoEnt, 0)] && tMissB.printed.isEmpty &&
     tReadErrA.exitCode == some errAcces && tReadErrA.logs == [(709, errAcces, 0)] && tReadErrA.printed.isEmpty &&
     tReadErrB.exitCode == some errAcces && tReadErrB.logs == [(709, errAcces, 0)] && tReadErrB.printed.isEmpty)

  -- 12. TOCTOU shrink-to-EOF identically mid-stream (both stat 10,000B, both return 0B at off=4093).
  let shrinkBothHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat _ => (fs, FsResp.okStat kindFile 10000 0)
    | FsReq.read _ 0 _ => (fs, FsResp.okBytes 10000 0 oneChunk)
    | FsReq.read _ 4093 _ => (fs, FsResp.okBytes 4093 0 ByteArray.empty)
    | other => fs.handleReq other
  let tShrink := driveCmp "sa.bin" "sb.bin" {} (customHandler? := some shrinkBothHandler)
  check "TOCTOU simultaneous shrink to EOF reports identical (4093B), log (727,4093,0), exit 0"
    (tShrink.exitCode == some 0 &&
     tShrink.stdout == "identical (4093B)\n" &&
     tShrink.logs == [(727, 4093, 0)])

  -- 13. Adversarial >= 2^63 size & offset guards on stat pathA, stat pathB, and waitReadBResp.
  let u63Bit : UInt64 := (1 : UInt64) <<< 63
  let hugeStatAHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "hugeA" => (fs, FsResp.okStat kindFile u63Bit 0)
    | other => fs.handleReq other
  let hugeStatBHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "hugeB" => (fs, FsResp.okStat kindFile u63Bit 0)
    | other => fs.handleReq other
  let tHugeStatA := driveCmp "hugeA" "a.txt" fsSmall (customHandler? := some hugeStatAHandler)
  let tHugeStatB := driveCmp "a.txt" "hugeB" fsSmall (customHandler? := some hugeStatBHandler)
  let small10 := "0123456789".toByteArray
  let tOffSumOver := driveCmpFrom
    (CmpState.waitReadBResp "a" "b" (u63Bit - 1) (u63Bit - 1) (u63Bit - 5) (u63Bit - 4) 1 small10.data.toList)
    (ConsoleFsEvent.okReply (FsResp.okBytes (u63Bit - 1) 0 small10) 0) {}
  let tOffBit63 := driveCmpFrom
    (CmpState.waitReadBResp "a" "b" 100 100 u63Bit 1 1 small10.data.toList)
    (ConsoleFsEvent.okReply (FsResp.okBytes 100 0 small10) 0) {}
  let tSzABit63 := driveCmpFrom
    (CmpState.waitReadBResp "a" "b" u63Bit 100 0 1 1 small10.data.toList)
    (ConsoleFsEvent.okReply (FsResp.okBytes 100 0 small10) 0) {}
  let tTotalSzABit63 := driveCmpFrom
    (CmpState.waitReadAResp "a" "b" 100 100 0 1 1)
    (ConsoleFsEvent.okReply (FsResp.okBytes u63Bit 0 small10) 0) {}
  let tTotalSzBBit63 := driveCmpFrom
    (CmpState.waitReadBResp "a" "b" 100 100 0 1 1 small10.data.toList)
    (ConsoleFsEvent.okReply (FsResp.okBytes u63Bit 0 small10) 0) {}
  let fiveE18 : UInt64 := 5000000000000000000
  check "adversarial >= 2^63 stat/read totalSz and offset/sum/szA overflow fail closed log (709,22,0), exit 22"
    (tHugeStatA.exitCode == some errInval && tHugeStatA.logs == [(709, errInval, 0)] && tHugeStatA.printed.isEmpty &&
     tHugeStatB.exitCode == some errInval && tHugeStatB.logs == [(709, errInval, 0)] && tHugeStatB.printed.isEmpty &&
     tOffSumOver.exitCode == some errInval && tOffSumOver.logs == [(709, errInval, 0)] && tOffSumOver.printed.isEmpty &&
     tOffBit63.exitCode == some errInval && tOffBit63.logs == [(709, errInval, 0)] && tOffBit63.printed.isEmpty &&
     tSzABit63.exitCode == some errInval && tSzABit63.logs == [(709, errInval, 0)] && tSzABit63.printed.isEmpty &&
     tTotalSzABit63.exitCode == some errInval && tTotalSzABit63.logs == [(709, errInval, 0)] && tTotalSzABit63.printed.isEmpty &&
     tTotalSzBBit63.exitCode == some errInval && tTotalSzBBit63.logs == [(709, errInval, 0)] && tTotalSzBBit63.printed.isEmpty &&
     u64AddChecked63 fiveE18 fiveE18 == none)

  -- 14. Path length boundaries (249B ok; 250B, 256B, 0B, traversal, control, non-ASCII rejected)
  --     & bad startup configs / non-okCfg.
  let p249a := String.ofList (List.replicate 249 'a')
  let p249b := String.ofList (List.replicate 249 'b')
  let p250  := String.ofList (List.replicate 250 'c')
  let p256  := String.ofList (List.replicate 256 'd')
  let tMaxOk := driveCmp p249a p249b { files := [(p249a, smallBytes), (p249b, smallBytes)] }
  let tOver250A := driveCmp p250 "a.txt" fsSmall
  let tOver250B := driveCmp "a.txt" p250 fsSmall
  let tOverA := driveCmp p256 "a.txt" fsSmall
  let tOverB := driveCmp "a.txt" p256 fsSmall
  let tEmptyA := driveCmp "" "a.txt" fsSmall
  let tEmptyB := driveCmp "a.txt" "" fsSmall
  let badPaths : List String :=
    [ ".", "..", "./a.txt", "../a.txt", "sub/../a.txt", "sub/./a.txt",
      "/a.txt", "a.txt/", "sub//a.txt", "sub\\a.txt",
      "bad\nname", "bad\rname", "bad\tname", String.ofList ['a', Char.ofNat 0, 'b'],
      String.ofList ['a', Char.ofNat 127], "café.txt" ]
  let allBadPathA := badPaths.all fun p =>
    let t := driveCmp p "a.txt" fsSmall
    t.exitCode == some errInval && t.reqs.isEmpty && t.printed.isEmpty && t.logs.isEmpty
  let allBadPathB := badPaths.all fun p =>
    let t := driveCmp "a.txt" p fsSmall
    t.exitCode == some errInval && t.reqs.isEmpty && t.printed.isEmpty && t.logs.isEmpty
  let badEvents : List ConsoleFsEvent :=
    [ ConsoleFsEvent.init
    , ConsoleFsEvent.okWord 0
    , ConsoleFsEvent.okObj (FsResp.okUnit 0) 0
    , ConsoleFsEvent.err 1
    , ConsoleFsEvent.okReply (FsResp.okUnit 0) 0
    , ConsoleFsEvent.okCfg (StreamConfig.file "a.txt") 0
    , ConsoleFsEvent.okCfg (StreamConfig.pattern "hello") 0 ]
  let allBadRejected := badEvents.all fun ev =>
    let t := driveCmpFrom CmpState.init ev fsSmall
    t.exitCode == some errInval && t.reqs.isEmpty && t.printed.isEmpty && t.logs.isEmpty
  check "path boundaries (249B ok; 250B/256B/empty/traversal/non-ASCII/non-pair fail closed exit 22, 0 RPCs)"
    (tMaxOk.exitCode == some 0 && tMaxOk.stdout == "identical (23B)\n" &&
     tOver250A.exitCode == some errInval && tOver250A.reqs.isEmpty &&
     tOver250B.exitCode == some errInval && tOver250B.reqs.isEmpty &&
     tOverA.exitCode == some errInval && tOverA.reqs.isEmpty &&
     tOverB.exitCode == some errInval && tOverB.reqs.isEmpty &&
     tEmptyA.exitCode == some errInval && tEmptyA.reqs.isEmpty &&
     tEmptyB.exitCode == some errInval && tEmptyB.reqs.isEmpty &&
     allBadPathA && allBadPathB && allBadRejected)

  -- 15. Adversarial > 4,093B pending console output in afterWrite slices lazily <= 4,093B per write!
  let hugePending := List.replicate 9000 (65 : UInt8) -- 9,000 'A's = 4093 + 4093 + 814
  let tHugeWrite := driveCmpFrom (CmpState.afterWrite hugePending 9000 0 0)
    (ConsoleFsEvent.okWord 0) {}
  check "adversarial > 4,093B pending consoleWrite slices lazily into <= 4,093B writes (4093+4093+814)"
    (tHugeWrite.exitCode == some 0 &&
     tHugeWrite.printed.length == 3 &&
     tHugeWrite.maxWriteSize == maxChunkBytes.toNat &&
     tHugeWrite.printed.all (fun s => s.toByteArray.size ≤ maxChunkBytes.toNat) &&
     tHugeWrite.stdout == String.ofList (List.replicate 9000 'A') &&
     tHugeWrite.logs == [(727, 9000, 0)])

  -- 16. Adversarial IPC EPIPE (32), unexpected FsResp (91), and consoleWrite errors (91).
  let tSend0 := driveCmp "a.txt" "b.txt" fsSmall (failSendAt? := some 0)
  let tSend1 := driveCmp "a.txt" "b.txt" fsSmall (failSendAt? := some 1)
  let tSend2 := driveCmp "a.txt" "b.txt" fsSmall (failSendAt? := some 2)
  let tSend3 := driveCmp "a.txt" "b.txt" fsSmall (failSendAt? := some 3)
  let tRecv0 := driveCmp "a.txt" "b.txt" fsSmall (failRecvAt? := some 0)
  let tRecv1 := driveCmp "a.txt" "b.txt" fsSmall (failRecvAt? := some 1)
  let tRecv2 := driveCmp "a.txt" "b.txt" fsSmall (failRecvAt? := some 2)
  let tRecv3 := driveCmp "a.txt" "b.txt" fsSmall (failRecvAt? := some 3)
  let tWriteErr := driveCmp "a.txt" "b.txt" fsSmall (failWriteAt? := some 0)
  let badStatHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs _ =>
    (fs, FsResp.okUnit 0)
  let tBadStat := driveCmp "a.txt" "b.txt" fsSmall (customHandler? := some badStatHandler)
  let badReadHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.read _ _ _ => (fs, FsResp.okUnit 0)
    | other => fs.handleReq other
  let tBadRead := driveCmp "a.txt" "b.txt" fsSmall (customHandler? := some badReadHandler)
  check "adversarial IPC EPIPE (32) across stat/read, unexpected FsResp (91), and consoleWrite err (91)"
    (tSend0.exitCode == some 32 &&
     tSend1.exitCode == some 32 &&
     tSend2.exitCode == some 32 &&
     tSend3.exitCode == some 32 &&
     tRecv0.exitCode == some 32 &&
     tRecv1.exitCode == some 32 &&
     tRecv2.exitCode == some 32 &&
     tRecv3.exitCode == some 32 &&
     tWriteErr.exitCode == some 91 && tWriteErr.printed.isEmpty &&
     tBadStat.exitCode == some 91 &&
     tBadRead.exitCode == some 91)

  -- 17. Adversarial TOCTOU file growth past initial `stat` size: loop continuation uses live
  --     `totalSize` from `FsResp.okBytes`, NOT stale initial `stat` `szA`/`szB`!
  let chunk4093A := ByteArray.mk (List.replicate 4093 (97 : UInt8)).toArray
  let extraTail  := "EXTRA!!".toByteArray
  let growBHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat _ => (fs, FsResp.okStat kindFile 4093 0)
    | FsReq.read "ga.bin" 0 _ => (fs, FsResp.okBytes 4093 0 chunk4093A)
    | FsReq.read "gb.bin" 0 _ => (fs, FsResp.okBytes 4100 0 chunk4093A)
    | FsReq.read "ga.bin" 4093 _ => (fs, FsResp.okBytes 4093 0 ByteArray.empty)
    | FsReq.read "gb.bin" 4093 _ => (fs, FsResp.okBytes 4100 0 extraTail)
    | other => fs.handleReq other
  let growAHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat _ => (fs, FsResp.okStat kindFile 4093 0)
    | FsReq.read "ga.bin" 0 _ => (fs, FsResp.okBytes 4100 0 chunk4093A)
    | FsReq.read "gb.bin" 0 _ => (fs, FsResp.okBytes 4093 0 chunk4093A)
    | FsReq.read "ga.bin" 4093 _ => (fs, FsResp.okBytes 4100 0 extraTail)
    | FsReq.read "gb.bin" 4093 _ => (fs, FsResp.okBytes 4093 0 ByteArray.empty)
    | other => fs.handleReq other
  let growBothSameHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat _ => (fs, FsResp.okStat kindFile 4093 0)
    | FsReq.read _ 0 _ => (fs, FsResp.okBytes 4100 0 chunk4093A)
    | FsReq.read _ 4093 _ => (fs, FsResp.okBytes 4100 0 extraTail)
    | other => fs.handleReq other
  let tGrowB := driveCmp "ga.bin" "gb.bin" {} (customHandler? := some growBHandler)
  let tGrowA := driveCmp "ga.bin" "gb.bin" {} (customHandler? := some growAHandler)
  let tGrowBoth := driveCmp "ga.bin" "gb.bin" {} (customHandler? := some growBothSameHandler)
  check "TOCTOU growth past initial stat size detected via live okBytes totalSize (never falsely identical!)"
    (tGrowB.exitCode == some 1 &&
     tGrowB.stdout == "differ: byte 4094, line 1\n" &&
     tGrowB.logs == [(727, 4094, 1)] &&
     tGrowA.exitCode == some 1 &&
     tGrowA.stdout == "differ: byte 4094, line 1\n" &&
     tGrowA.logs == [(727, 4094, 1)] &&
     tGrowBoth.exitCode == some 0 &&
     tGrowBoth.stdout == "identical (4100B)\n" &&
     tGrowBoth.logs == [(727, 4100, 0)])

end IxOSTests.Util.CmpTest
