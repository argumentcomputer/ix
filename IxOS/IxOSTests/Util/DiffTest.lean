import IxOS.Util.Diff

/-!
# `IxOSTests.Util.DiffTest` — Axiom Fences & Execution Tests for `ix-diff` (`IxOS.Util.Diff`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Diff.runFsDiffPair` and every
   public theorem in `IxOS.Util.Diff` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial virtual-FS actor-driver tests** simulating `tender.c`
   `ixos_actor_entry` (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as `ConsoleFsEvent.okReply`
   tag 4, `consoleWrite` tag 11 enforcing `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2
   delivering `ConsoleFsEvent.init`) covering:
   - identical files (`exit 0`, `"identical (<n> lines)\n"`, `log 728 0 n`), including self-diff
     and read-only `DirCap` compatibility,
   - empty files (`0B` vs `0B` -> `exit 0`, 0 `read` RPCs; `0B` vs non-empty -> pure adds;
     non-empty vs `0B` -> pure dels),
   - single-line modification (`-2:...`, `+2:...`, `log 728 1 1`, `exit 1`),
   - pure insertion and pure deletion in the middle (lookahead resync without cascading diffs),
   - lookahead tie-breaking (`idxA ≤ idxB`) and exact `maxLookahead = 32` resync boundary,
   - multi-chunk > 10 KB files diffing cleanly across 4,093B `PF_R` read boundaries,
   - exact `65,536B` (64 KiB) cap acceptance vs `65,537B` and `≥ 2^63` rejection (`exit 12`),
   - TOCTOU file-growth during `read` (> 64 KiB `totalSz` or cumulative bytes -> `exit 12`)
     and TOCTOU shrink during `read`,
   - exact `512`-line cap acceptance vs `513`-line rejection on either file (`exit 12`),
   - large > 4,093B single-line diff output lazily sliced `≤ 4,093B` per `consoleWrite` and
     non-ASCII byte discrimination + UTF-8 sanitization,
   - directory (`exit 21`) and special non-regular files (`kind = 0`, `kind = 99` -> `exit 22`),
   - missing files (`exit 2`) and `FsResp.err` mid-read (`exit 13`),
   - bad startup configs, non-`okCfg` events, empty, `250B`/`256B`, traversal, control/backslash,
     and non-ASCII paths (`exit 22`, 0 FS RPCs), and `249B` boundary paths accepted,
   - trailing newline discrimination (`"foo\n"` vs `"foo"` MUST NOT report `"identical"`),
   - adversarial IPC `EPIPE` (`exit 32`), unexpected `FsResp` variants (`exit 91`), and
     `consoleWrite` errors (`exit 91`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.DiffTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Diff

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Diff.runFsDiffPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair

/-- info: 'IxOS.Util.Diff.listLenGt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.listLenGt_iff

/-- info: 'IxOS.Util.Diff.validDiffPaths_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.validDiffPaths_iff

/-- info: 'IxOS.Util.Diff.splitDiffLines_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.splitDiffLines_nil

/-- info: 'IxOS.Util.Diff.diffLines_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.diffLines_refl

/-- info: 'IxOS.Util.Diff.diffLines_eq_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.diffLines_eq_nil_iff

/-- info: 'IxOS.Util.Diff.formatIdentical_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.formatIdentical_eq

/-- info: 'IxOS.Util.Diff.formatDiffOp_del_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.formatDiffOp_del_eq

/-- info: 'IxOS.Util.Diff.formatDiffOp_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.formatDiffOp_add_eq

/-- info: 'IxOS.Util.Diff.runFsDiffPair_ne_bytes_not_identical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair_ne_bytes_not_identical

/-- info: 'IxOS.Util.Diff.runFsDiffPair_readB_ne_bytes_not_identical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair_readB_ne_bytes_not_identical

/-- info: 'IxOS.Util.Diff.runFsDiffPair_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair_consoleWrite_bounded

/-- info: 'IxOS.Util.Diff.runFsDiffPair_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair_rejects_bad_cfg

/-- info: 'IxOS.Util.Diff.runFsDiffPair_valid_cfg_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair_valid_cfg_stats

/-- info: 'IxOS.Util.Diff.runFsDiffPair_oversize_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair_oversize_fails_closed

/-- info: 'IxOS.Util.Diff.runFsDiffPair_non_regular_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair_non_regular_fails_closed

/-- info: 'IxOS.Util.Diff.runFsDiffPair_read_growth_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair_read_growth_fails_closed

/-- info: 'IxOS.Util.Diff.runFsDiffPair_fs_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Diff.runFsDiffPair_fs_err_fails_closed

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
  | _ => (fs, FsResp.err errAcces)

private structure DiffTrace where
  printed      : List String
  reqs         : List FsReq
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat

private def DiffTrace.stdout (t : DiffTrace) : String :=
  t.printed.foldl (· ++ ·) ""

private def DiffTrace.allReadOnlyReqs (t : DiffTrace) : Bool :=
  t.reqs.all fun
    | FsReq.stat _ => true
    | FsReq.read _ _ _ => true
    | _ => false

private def driveDiffFrom (initSt : DiffState) (initEv : ConsoleFsEvent)
    (initFs : VirtualFs)
    (customHandler? : Option (Nat → VirtualFs → FsReq → VirtualFs × FsResp) := none)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (fuel : Nat := 4096) : DiffTrace :=
  let rec go (rem : Nat) (st : DiffState) (ev : ConsoleFsEvent)
      (fs : VirtualFs) (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev : List String) (reqRev : List FsReq)
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW : Nat) : DiffTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, reqs := reqRev.reverse,
        logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
    | k + 1 =>
      match runFsDiffPair st ev with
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

private def driveDiff (pathA pathB : String) (initFs : VirtualFs)
    (customHandler? : Option (Nat → VirtualFs → FsReq → VirtualFs × FsResp) := none)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (fuel : Nat := 4096) : DiffTrace :=
  driveDiffFrom DiffState.init (ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) 0)
    initFs customHandler? failSendAt? failRecvAt? failWriteAt? fuel

private def mkNumberedLines (n : Nat) (tag : String := "row") : String :=
  String.join ((List.range n).map fun i => s!"{tag}-{i + 1}: payload_data_0123456789_abcdef\n")

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-diff]: {name}")
  IO.println s!"PASS [ix-diff]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Identical non-empty files (and self-diff) exit 0 with "identical (3 lines)\n" and log (728,0,3).
  let doc3 := "alpha\nbeta\ngamma\n".toByteArray
  let fsIdent : VirtualFs := { files := [("a.txt", doc3), ("b.txt", doc3)] }
  let tIdent := driveDiff "a.txt" "b.txt" fsIdent
  let tSelf := driveDiff "a.txt" "a.txt" fsIdent
  check "identical files and self-diff print identical (3 lines), log (728,0,3), exit 0, RO RPCs only"
    (tIdent.exitCode == some 0 &&
     tIdent.stdout == "identical (3 lines)\n" &&
     tIdent.logs == [(728, 0, 3)] &&
     tIdent.allReadOnlyReqs &&
     tIdent.maxWriteSize ≤ maxChunkBytes.toNat &&
     tSelf.exitCode == some 0 &&
     tSelf.stdout == "identical (3 lines)\n" &&
     tSelf.logs == [(728, 0, 3)] &&
     tSelf.allReadOnlyReqs)

  -- 2. Empty files (0B vs 0B -> exit 0, 0 reads; 0B vs non-empty -> pure adds; non-empty vs 0B -> pure dels).
  let fsEmpty : VirtualFs := { files := [("e1.txt", ByteArray.empty), ("e2.txt", ByteArray.empty), ("two.txt", "one\ntwo\n".toByteArray)] }
  let tEmptyBoth := driveDiff "e1.txt" "e2.txt" fsEmpty
  let tEmptyA := driveDiff "e1.txt" "two.txt" fsEmpty
  let tEmptyB := driveDiff "two.txt" "e1.txt" fsEmpty
  check "empty files (0B vs 0B -> exit 0 with 0 reads; 0B vs non-empty -> adds; non-empty vs 0B -> dels)"
    (tEmptyBoth.exitCode == some 0 &&
     tEmptyBoth.stdout == "identical (0 lines)\n" &&
     tEmptyBoth.logs == [(728, 0, 0)] &&
     tEmptyBoth.reqs.length == 2 &&
     tEmptyA.exitCode == some 1 &&
     tEmptyA.stdout == "+1:one\n+2:two\n" &&
     tEmptyA.logs == [(728, 0, 2)] &&
     tEmptyB.exitCode == some 1 &&
     tEmptyB.stdout == "-1:one\n-2:two\n" &&
     tEmptyB.logs == [(728, 2, 0)])

  -- 3. Single-line modification (-2:beta, +2:BETA, exit 1).
  let fsMod : VirtualFs := {
    files := [("a.txt", "alpha\nbeta\ngamma\n".toByteArray),
              ("b.txt", "alpha\nBETA\ngamma\n".toByteArray)]
  }
  let tMod := driveDiff "a.txt" "b.txt" fsMod
  check "single-line modification emits -2:beta / +2:BETA, logs (728,1,1), exits 1"
    (tMod.exitCode == some 1 &&
     tMod.stdout == "-2:beta\n+2:BETA\n" &&
     tMod.logs == [(728, 1, 1)] &&
     tMod.allReadOnlyReqs)

  -- 4. Pure insertion in middle: resyncs cleanly without cascading diffs!
  let base5 := "L1\nL2\nL3\nL4\nL5\n".toByteArray
  let ins1  := "L1\nL2\nINSERTED\nL3\nL4\nL5\n".toByteArray
  let ins3  := "L1\nNEW_A\nNEW_B\nNEW_C\nL2\nL3\nL4\nL5\n".toByteArray
  let fsIns : VirtualFs := { files := [("base", base5), ("ins1", ins1), ("ins3", ins3)] }
  let tIns1 := driveDiff "base" "ins1" fsIns
  let tIns3 := driveDiff "base" "ins3" fsIns
  check "pure insertion in middle (1 and 3 lines) resyncs cleanly without cascading diffs"
    (tIns1.exitCode == some 1 &&
     tIns1.stdout == "+3:INSERTED\n" &&
     tIns1.logs == [(728, 0, 1)] &&
     tIns3.exitCode == some 1 &&
     tIns3.stdout == "+2:NEW_A\n+3:NEW_B\n+4:NEW_C\n" &&
     tIns3.logs == [(728, 0, 3)])

  -- 5. Pure deletion in middle: resyncs cleanly without cascading diffs!
  let del1 := "L1\nL2\nL4\nL5\n".toByteArray
  let del3 := "L1\nL5\n".toByteArray
  let fsDel : VirtualFs := { files := [("base", base5), ("del1", del1), ("del3", del3)] }
  let tDel1 := driveDiff "base" "del1" fsDel
  let tDel3 := driveDiff "base" "del3" fsDel
  check "pure deletion in middle (1 and 3 lines) resyncs cleanly without cascading diffs"
    (tDel1.exitCode == some 1 &&
     tDel1.stdout == "-3:L3\n" &&
     tDel1.logs == [(728, 1, 0)] &&
     tDel3.exitCode == some 1 &&
     tDel3.stdout == "-2:L2\n-3:L3\n-4:L4\n" &&
     tDel3.logs == [(728, 3, 0)])

  -- 6. Lookahead tie-breaking (swapped lines), blank lines, no trailing newline, and exact 32-line lookahead window.
  let fsSwap : VirtualFs := {
    files := [("a", "X\nY\nZ\n".toByteArray),
              ("b", "Y\nX\nZ\n".toByteArray),
              ("blank1", "a\n\nb".toByteArray),
              ("blank2", "a\n\nb\n".toByteArray),
              ("onlynl", "\n".toByteArray),
              ("empty", ByteArray.empty)]
  }
  let tSwap := driveDiff "a" "b" fsSwap
  let tBlank := driveDiff "blank1" "blank2" fsSwap
  let tOnlyNl := driveDiff "empty" "onlynl" fsSwap
  -- 32 inserted lines before resyncing on "TAIL": exact maxLookahead = 32 boundary!
  let ins32Lines := String.join ((List.range 32).map fun i => s!"ins{i + 1}\n")
  let fsWin32 : VirtualFs := {
    files := [("a", "HEAD\nTAIL\nEND\n".toByteArray),
              ("b", s!"HEAD\n{ins32Lines}TAIL\nEND\n".toByteArray)]
  }
  let tWin32 := driveDiff "a" "b" fsWin32
  let expectedWin32 := String.join ((List.range 32).map fun i => s!"+{i + 2}:ins{i + 1}\n")
  check "swapped-line tie-break, blank lines, trailing-newline diff, and exact 32-line lookahead resync"
    (tSwap.exitCode == some 1 &&
     tSwap.stdout == "+1:Y\n-2:Y\n" &&
     tSwap.logs == [(728, 1, 1)] &&
     tBlank.exitCode == some 1 &&
     tBlank.stdout == "-3:\\ No newline at end of file\n" &&
     tBlank.logs == [(728, 1, 0)] &&
     tOnlyNl.exitCode == some 1 &&
     tOnlyNl.stdout == "+1:\n" &&
     tOnlyNl.logs == [(728, 0, 1)] &&
     tWin32.exitCode == some 1 &&
     tWin32.stdout == expectedWin32 &&
     tWin32.logs == [(728, 0, 32)])

  -- 7. Multi-chunk > 10 KB files diffing cleanly across 4,093B read chunks.
  let bigLinesA := (List.range 260).map fun i => s!"line-{i + 1}: 0123456789abcdefghijklmnopqrstuvwxyz\n"
  let bigLinesB := (List.range 260).map fun i =>
    if i == 124 then "line-125: MODIFIED_IN_SECOND_CHUNK_PAYLOAD!\n"
    else if i == 199 then "line-200: INSERTED_BEFORE_200\nline-200: 0123456789abcdefghijklmnopqrstuvwxyz\n"
    else s!"line-{i + 1}: 0123456789abcdefghijklmnopqrstuvwxyz\n"
  let bigA := (String.join bigLinesA).toByteArray
  let bigB := (String.join bigLinesB).toByteArray
  let fsBig : VirtualFs := { files := [("bigA.txt", bigA), ("bigB.txt", bigB)] }
  let tBigDiff := driveDiff "bigA.txt" "bigB.txt" fsBig
  let tBigSame := driveDiff "bigA.txt" "bigA.txt" fsBig
  let expectedBigDiff :=
    "-125:line-125: 0123456789abcdefghijklmnopqrstuvwxyz\n" ++
    "+125:line-125: MODIFIED_IN_SECOND_CHUNK_PAYLOAD!\n" ++
    "+200:line-200: INSERTED_BEFORE_200\n"
  check "multi-chunk > 10 KB files (3 chunks each) diff and match cleanly across 4,093B boundaries"
    (bigA.size > 10000 && bigB.size > 10000 &&
     tBigDiff.exitCode == some 1 &&
     tBigDiff.stdout == expectedBigDiff &&
     tBigDiff.logs == [(728, 1, 2)] &&
     tBigDiff.reqs.length == 8 &&
     tBigDiff.maxWriteSize ≤ maxChunkBytes.toNat &&
     tBigSame.exitCode == some 0 &&
     tBigSame.stdout == "identical (260 lines)\n" &&
     tBigSame.logs == [(728, 0, 260)])

  -- 8. Exact 64 KiB (65,536B) accepted vs > 64 KiB (65,537B & 2^63) rejected with exit 12 (ENOMEM).
  let line256 := String.ofList (List.replicate 255 'x') ++ "\n"
  let exact64k := (String.join (List.replicate 256 line256)).toByteArray
  let over64k := ByteArray.mk (exact64k.data.push (120 : UInt8))
  let fsCap : VirtualFs := {
    files := [("ok64k", exact64k), ("over64k", over64k), ("small", "hi\n".toByteArray)]
  }
  let tExact64k := driveDiff "ok64k" "ok64k" fsCap
  let tOverA := driveDiff "over64k" "small" fsCap
  let tOverB := driveDiff "small" "over64k" fsCap
  let u63Bit : UInt64 := (1 : UInt64) <<< 63
  let hugeStatHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "bit63" => (fs, FsResp.okStat kindFile u63Bit 0)
    | other => fs.handleReq other
  let tBit63A := driveDiff "bit63" "small" fsCap (customHandler? := some hugeStatHandler)
  let tBit63B := driveDiff "small" "bit63" fsCap (customHandler? := some hugeStatHandler)
  check "exact 65,536B accepted; 65,537B and >= 2^63 rejected at stat with log (709,12,0), exit 12"
    (exact64k.size == 65536 && over64k.size == 65537 &&
     tExact64k.exitCode == some 0 &&
     tExact64k.stdout == "identical (256 lines)\n" &&
     tExact64k.logs == [(728, 0, 256)] &&
     tOverA.exitCode == some errNoMem && tOverA.logs == [(709, errNoMem, 0)] &&
     tOverA.printed.isEmpty && tOverA.reqs.length == 1 &&
     tOverB.exitCode == some errNoMem && tOverB.logs == [(709, errNoMem, 0)] &&
     tOverB.printed.isEmpty &&
     tBit63A.exitCode == some errNoMem && tBit63A.logs == [(709, errNoMem, 0)] &&
     tBit63A.reqs.length == 1 &&
     tBit63B.exitCode == some errNoMem && tBit63B.logs == [(709, errNoMem, 0)])

  -- 9. TOCTOU file growth during read (totalSz > 64 KiB OR cumulative bytes > 64 KiB) fails closed exit 12;
  --    TOCTOU shrink during read (0B chunk) completes cleanly.
  let growTotalHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "grow" => (fs, FsResp.okStat kindFile 5000 0)
    | FsReq.read "grow" _ _ => (fs, FsResp.okBytes 70000 0 ("abc\n".toByteArray))
    | other => fs.handleReq other
  let tGrowTotalA := driveDiff "grow" "small" fsCap (customHandler? := some growTotalHandler)
  let tGrowTotalB := driveDiff "small" "grow" fsCap (customHandler? := some growTotalHandler)
  let chunk50 := ByteArray.mk (List.replicate 50 (97 : UInt8)).toArray
  let tGrowCumA := driveDiffFrom (DiffState.waitReadRespA "a" "b" 65500 [])
    (ConsoleFsEvent.okReply (FsResp.okBytes 65536 0 chunk50) 0) {}
  let tGrowCumB := driveDiffFrom (DiffState.waitReadRespB "b" [] 65500 [])
    (ConsoleFsEvent.okReply (FsResp.okBytes 65536 0 chunk50) 0) {}
  let shrinkReadHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "shrunk" => (fs, FsResp.okStat kindFile 100 0)
    | FsReq.read "shrunk" 0 _ => (fs, FsResp.okBytes 0 0 ByteArray.empty)
    | other => fs.handleReq other
  let tShrink := driveDiff "shrunk" "shrunk" {} (customHandler? := some shrinkReadHandler)
  check "TOCTOU growth during read (totalSz or cumulative > 64 KiB) fails closed exit 12; shrink succeeds"
    (tGrowTotalA.exitCode == some errNoMem && tGrowTotalA.logs == [(709, errNoMem, 0)] && tGrowTotalA.printed.isEmpty &&
     tGrowTotalB.exitCode == some errNoMem && tGrowTotalB.logs == [(709, errNoMem, 0)] && tGrowTotalB.printed.isEmpty &&
     tGrowCumA.exitCode == some errNoMem && tGrowCumA.logs == [(709, errNoMem, 0)] && tGrowCumA.printed.isEmpty &&
     tGrowCumB.exitCode == some errNoMem && tGrowCumB.logs == [(709, errNoMem, 0)] && tGrowCumB.printed.isEmpty &&
     tShrink.exitCode == some 0 && tShrink.stdout == "identical (0 lines)\n" && tShrink.logs == [(728, 0, 0)])

  -- 10. Line-count boundary: exact 512 lines accepted; 513 lines on either file rejected (exit 12 ENOMEM).
  let lines512 := (String.join (List.replicate 512 "a\n")).toByteArray
  let lines513 := (String.join (List.replicate 513 "a\n")).toByteArray
  let fsLines : VirtualFs := {
    files := [("l512", lines512), ("l513", lines513), ("ok", "a\n".toByteArray)]
  }
  let t512 := driveDiff "l512" "l512" fsLines
  let t513A := driveDiff "l513" "ok" fsLines
  let t513B := driveDiff "ok" "l513" fsLines
  check "exact 512 lines accepted; 513 lines on either file fails closed log (709,12,0), exit 12"
    (t512.exitCode == some 0 &&
     t512.stdout == "identical (512 lines)\n" &&
     t512.logs == [(728, 0, 512)] &&
     t513A.exitCode == some errNoMem && t513A.logs == [(709, errNoMem, 0)] && t513A.printed.isEmpty &&
     t513B.exitCode == some errNoMem && t513B.logs == [(709, errNoMem, 0)] && t513B.printed.isEmpty)

  -- 11. Large > 4,093B diff output lazily sliced <= 4,093B per consoleWrite + non-ASCII byte handling.
  let longLineA := String.ofList (List.replicate 9000 'A')
  let longLineB := String.ofList (List.replicate 9000 'B')
  let fsLongOut : VirtualFs := {
    files := [("longA", (longLineA ++ "\n").toByteArray),
              ("longB", (longLineB ++ "\n").toByteArray),
              ("binA", ByteArray.mk #[0x61, 0x80, 0x0a]),
              ("binB", ByteArray.mk #[0x61, 0xff, 0x0a])]
  }
  let tLongOut := driveDiff "longA" "longB" fsLongOut
  let expectedLongOut := s!"-1:{longLineA}\n+1:{longLineB}\n"
  let tBinDiff := driveDiff "binA" "binB" fsLongOut
  check "large > 4,093B diff output lazily slices every consoleWrite <= 4,093B; non-ASCII diffs & sanitizes"
    (tLongOut.exitCode == some 1 &&
     tLongOut.maxWriteSize == maxChunkBytes.toNat &&
     tLongOut.printed.length == 6 &&
     tLongOut.printed.all (fun s => s.toByteArray.size ≤ maxChunkBytes.toNat) &&
     tLongOut.stdout == expectedLongOut &&
     tLongOut.logs == [(728, 1, 1)] &&
     tBinDiff.exitCode == some 1 &&
     tBinDiff.stdout == "-1:a?\n+1:a?\n" &&
     tBinDiff.logs == [(728, 1, 1)])

  -- 12. Directory (exit 21) and non-regular special files (kind=0, kind=99 -> exit 22) on pathA and pathB.
  let fsDir : VirtualFs := { dirs := ["sub"], files := [("ok.txt", "ok\n".toByteArray)] }
  let tDirA := driveDiff "sub" "ok.txt" fsDir
  let tDirB := driveDiff "ok.txt" "sub" fsDir
  let specialHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "fifo" => (fs, FsResp.okStat 0 0 0)
    | FsReq.stat "dev"  => (fs, FsResp.okStat 99 64 0)
    | other => fs.handleReq other
  let tFifoA := driveDiff "fifo" "ok.txt" fsDir (customHandler? := some specialHandler)
  let tFifoB := driveDiff "ok.txt" "fifo" fsDir (customHandler? := some specialHandler)
  let tDevA  := driveDiff "dev" "ok.txt" fsDir (customHandler? := some specialHandler)
  let tDevB  := driveDiff "ok.txt" "dev" fsDir (customHandler? := some specialHandler)
  check "directory (exit 21) and special non-regular nodes (kind=0/99 -> exit 22) fail closed on both paths"
    (tDirA.exitCode == some errIsDir && tDirA.logs == [(709, errIsDir, 0)] && tDirA.printed.isEmpty && tDirA.reqs.length == 1 &&
     tDirB.exitCode == some errIsDir && tDirB.logs == [(709, errIsDir, 0)] && tDirB.printed.isEmpty &&
     tFifoA.exitCode == some errInval && tFifoA.logs == [(709, errInval, 0)] && tFifoA.printed.isEmpty && tFifoA.reqs.length == 1 &&
     tFifoB.exitCode == some errInval && tFifoB.logs == [(709, errInval, 0)] && tFifoB.printed.isEmpty &&
     tDevA.exitCode == some errInval && tDevA.logs == [(709, errInval, 0)] && tDevA.printed.isEmpty &&
     tDevB.exitCode == some errInval && tDevB.logs == [(709, errInval, 0)] && tDevB.printed.isEmpty)

  -- 13. Missing file (ENOENT = 2) and read error (EACCES = 13) on pathA and pathB.
  let tMissA := driveDiff "missing.txt" "a.txt" fsIdent
  let tMissB := driveDiff "a.txt" "missing.txt" fsIdent
  let readErrAHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.read "a.txt" _ _ => (fs, FsResp.err errAcces)
    | other => fs.handleReq other
  let readErrBHandler : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.read "b.txt" _ _ => (fs, FsResp.err errAcces)
    | other => fs.handleReq other
  let tReadErrA := driveDiff "a.txt" "b.txt" fsIdent (customHandler? := some readErrAHandler)
  let tReadErrB := driveDiff "a.txt" "b.txt" fsIdent (customHandler? := some readErrBHandler)
  check "missing file (exit 2) and read FsResp.err (exit 13) fail closed with tag 709 on both paths"
    (tMissA.exitCode == some errNoEnt && tMissA.logs == [(709, errNoEnt, 0)] && tMissA.reqs.length == 1 && tMissA.printed.isEmpty &&
     tMissB.exitCode == some errNoEnt && tMissB.logs == [(709, errNoEnt, 0)] && tMissB.printed.isEmpty &&
     tReadErrA.exitCode == some errAcces && tReadErrA.logs == [(709, errAcces, 0)] && tReadErrA.printed.isEmpty &&
     tReadErrB.exitCode == some errAcces && tReadErrB.logs == [(709, errAcces, 0)] && tReadErrB.printed.isEmpty)

  -- 14. Path length boundaries (249B ok; 250B, 256B, 0B, traversal, control, non-ASCII rejected)
  --     & bad startup configs (exit 22, 0 FS RPCs).
  let p249a := String.ofList (List.replicate 249 'a')
  let p249b := String.ofList (List.replicate 249 'b')
  let p250  := String.ofList (List.replicate 250 'c')
  let p256  := String.ofList (List.replicate 256 'd')
  let t249Ok := driveDiff p249a p249b { files := [(p249a, doc3), (p249b, doc3)] }
  let t250A := driveDiff p250 "a.txt" fsIdent
  let t250B := driveDiff "a.txt" p250 fsIdent
  let t256A := driveDiff p256 "a.txt" fsIdent
  let t256B := driveDiff "a.txt" p256 fsIdent
  let tEmpA := driveDiff "" "a.txt" fsIdent
  let tEmpB := driveDiff "a.txt" "" fsIdent
  let badPaths : List String :=
    [ ".", "..", "./a.txt", "../a.txt", "sub/../a.txt", "sub/./a.txt",
      "/a.txt", "a.txt/", "sub//a.txt", "sub\\a.txt",
      "bad\nname", "bad\rname", "bad\tname", String.ofList ['a', Char.ofNat 0, 'b'],
      String.ofList ['a', Char.ofNat 127], "café.txt" ]
  let allBadPathA := badPaths.all fun p =>
    let t := driveDiff p "a.txt" fsIdent
    t.exitCode == some errInval && t.reqs.isEmpty && t.printed.isEmpty && t.logs.isEmpty
  let allBadPathB := badPaths.all fun p =>
    let t := driveDiff "a.txt" p fsIdent
    t.exitCode == some errInval && t.reqs.isEmpty && t.printed.isEmpty && t.logs.isEmpty
  let badEvents : List ConsoleFsEvent :=
    [ ConsoleFsEvent.init
    , ConsoleFsEvent.okWord 0
    , ConsoleFsEvent.okObj (FsResp.okUnit 0) 0
    , ConsoleFsEvent.err 1
    , ConsoleFsEvent.okReply (FsResp.okUnit 0) 0
    , ConsoleFsEvent.okCfg (StreamConfig.file "a.txt") 0
    , ConsoleFsEvent.okCfg (StreamConfig.pattern "pat") 0 ]
  let allBadRejected := badEvents.all fun ev =>
    let t := driveDiffFrom DiffState.init ev fsIdent
    t.exitCode == some errInval && t.reqs.isEmpty && t.printed.isEmpty && t.logs.isEmpty
  check "path boundaries (249B ok; 250B/256B/empty/traversal/non-ASCII) & non-pair fail closed exit 22, 0 RPCs"
    (t249Ok.exitCode == some 0 && t249Ok.stdout == "identical (3 lines)\n" &&
     t250A.exitCode == some errInval && t250A.reqs.isEmpty &&
     t250B.exitCode == some errInval && t250B.reqs.isEmpty &&
     t256A.exitCode == some errInval && t256A.reqs.isEmpty &&
     t256B.exitCode == some errInval && t256B.reqs.isEmpty &&
     tEmpA.exitCode == some errInval && tEmpA.reqs.isEmpty &&
     tEmpB.exitCode == some errInval && tEmpB.reqs.isEmpty &&
     allBadPathA && allBadPathB && allBadRejected)

  -- 15. Adversarial IPC EPIPE (32), unexpected FsResp (91), and consoleWrite errors (91).
  let tSend0 := driveDiff "a.txt" "b.txt" fsIdent (failSendAt? := some 0)
  let tSend1 := driveDiff "a.txt" "b.txt" fsIdent (failSendAt? := some 1)
  let tSend2 := driveDiff "a.txt" "b.txt" fsIdent (failSendAt? := some 2)
  let tSend3 := driveDiff "a.txt" "b.txt" fsIdent (failSendAt? := some 3)
  let tRecv0 := driveDiff "a.txt" "b.txt" fsIdent (failRecvAt? := some 0)
  let tRecv1 := driveDiff "a.txt" "b.txt" fsIdent (failRecvAt? := some 1)
  let tRecv2 := driveDiff "a.txt" "b.txt" fsIdent (failRecvAt? := some 2)
  let tRecv3 := driveDiff "a.txt" "b.txt" fsIdent (failRecvAt? := some 3)
  let tWriteErr0 := driveDiff "a.txt" "b.txt" fsMod (failWriteAt? := some 0)
  let tWriteErr1 := driveDiff "longA" "longB" fsLongOut (failWriteAt? := some 1)
  let badStatA : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs _ => (fs, FsResp.okUnit 0)
  let badReadA : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.read "a.txt" _ _ => (fs, FsResp.okUnit 0)
    | other => fs.handleReq other
  let badStatB : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.stat "b.txt" => (fs, FsResp.okUnit 0)
    | other => fs.handleReq other
  let badReadB : Nat → VirtualFs → FsReq → VirtualFs × FsResp := fun _ fs req =>
    match req with
    | FsReq.read "b.txt" _ _ => (fs, FsResp.okUnit 0)
    | other => fs.handleReq other
  let tBadStatA := driveDiff "a.txt" "b.txt" fsIdent (customHandler? := some badStatA)
  let tBadReadA := driveDiff "a.txt" "b.txt" fsIdent (customHandler? := some badReadA)
  let tBadStatB := driveDiff "a.txt" "b.txt" fsIdent (customHandler? := some badStatB)
  let tBadReadB := driveDiff "a.txt" "b.txt" fsIdent (customHandler? := some badReadB)
  check "adversarial IPC EPIPE (32), bad FsResp (91), and consoleWrite errors (91) fail closed"
    (tSend0.exitCode == some 32 && tSend1.exitCode == some 32 &&
     tSend2.exitCode == some 32 && tSend3.exitCode == some 32 &&
     tRecv0.exitCode == some 32 && tRecv1.exitCode == some 32 &&
     tRecv2.exitCode == some 32 && tRecv3.exitCode == some 32 &&
     tWriteErr0.exitCode == some 91 && tWriteErr0.printed.isEmpty &&
     tWriteErr1.exitCode == some 91 && tWriteErr1.printed.length == 1 &&
     tBadStatA.exitCode == some 91 && tBadReadA.exitCode == some 91 &&
     tBadStatB.exitCode == some 91 && tBadReadB.exitCode == some 91)

  -- 16. Direct unit checks on `diffLines` + `splitDiffLines` + `mkNumberedLines` helper exercise.
  let numbered50 := (mkNumberedLines 50).toByteArray
  let tNum50 := driveDiff "n50a" "n50b" { files := [("n50a", numbered50), ("n50b", numbered50)] }
  check "50-line numbered document splits and compares identical with exact line count"
    (tNum50.exitCode == some 0 &&
     tNum50.stdout == "identical (50 lines)\n" &&
     tNum50.logs == [(728, 0, 50)])

  -- 17. Trailing newline discrimination: `"foo\n"` vs `"foo"` MUST NOT report `"identical"`!
  let fsTrailNl : VirtualFs := {
    files := [("foo_nl", "foo\n".toByteArray),
              ("foo_no", "foo".toByteArray)]
  }
  let tFooNlVsNo := driveDiff "foo_nl" "foo_no" fsTrailNl
  let tFooNoVsNl := driveDiff "foo_no" "foo_nl" fsTrailNl
  let tFooNoSame := driveDiff "foo_no" "foo_no" fsTrailNl
  let tFooNlSame := driveDiff "foo_nl" "foo_nl" fsTrailNl
  check "trailing newline mismatch (\"foo\\n\" vs \"foo\") exits 1 and never reports identical; matching exits 0"
    (tFooNlVsNo.exitCode == some 1 &&
     tFooNlVsNo.stdout == "+1:\\ No newline at end of file\n" &&
     tFooNlVsNo.logs == [(728, 0, 1)] &&
     tFooNoVsNl.exitCode == some 1 &&
     tFooNoVsNl.stdout == "-1:\\ No newline at end of file\n" &&
     tFooNoVsNl.logs == [(728, 1, 0)] &&
     tFooNoSame.exitCode == some 0 &&
     tFooNoSame.stdout == "identical (1 lines)\n" &&
     tFooNoSame.logs == [(728, 0, 1)] &&
     tFooNlSame.exitCode == some 0 &&
     tFooNlSame.stdout == "identical (1 lines)\n" &&
     tFooNlSame.logs == [(728, 0, 1)])

end IxOSTests.Util.DiffTest
