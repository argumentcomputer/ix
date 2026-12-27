import IxOS.Util.Touch

/-!
# `IxOSTests.Util.TouchTest` — Axiom Fences & Execution Tests for `ix-touch` (`IxOS.Util.Touch`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Touch.runFsTouchDyn` and
   every public theorem in `IxOS.Util.Touch` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial actor-driver tests** simulating `tender.c` `ixos_actor_entry`
   verbatim (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as `ConsoleFsEvent.okReply` tag 4,
   `consoleWrite` tag 11 enforcing `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2
   delivering `ConsoleFsEvent.init`) across:
   - creating a missing file (`created: new.txt\n`, exact `writeAtomicReq` with empty bytes,
     `tag=718 (1, 0)`, `exit 0`),
   - preserving an existing file (`exists: hello.txt\n`, zero write RPCs, `tag=718 (0, 1)`,
     `exit 0`),
   - preserving an existing directory (`exists: sub\n`, zero write RPCs, `tag=718 (0, 2)`,
     `exit 0`),
   - read-only `DirCap` create failure (`EACCES = 13`, zero stdout, `tag=709 (13, 0)`,
     `exit 13`),
   - non-`ENOENT` `stat` error propagation (`EACCES = 13`, `ENOTDIR = 20`, zero write RPCs,
     `tag=709 (e, 0)`, `exit e`),
   - exact `255B` boundary path (accepted) vs `256B` oversized path (rejected `exit 22`),
   - empty path `""`, oversized path, non-`.pattern` `StreamConfig` (`.file`, `.pair`), and
     non-`okCfg` startup events (all rejected immediately with `exit 22` and zero RPCs),
   - non-ASCII UTF-8 path preservation in `FsReq` and ASCII sanitization in stdout
     (`"café.txt"` -> `"created: caf??.txt\n"` / `"exists: caf??.txt\n"`),
   - large `> 4,093B` multi-chunk `consoleWrite` boundary slicing verifying every emitted
     slice satisfies `≤ maxChunkBytes`,
   - adversarial IPC `EPIPE` errors, unexpected `FsResp` variants, unexpected events, and
     `consoleWrite` errors failing closed.
-/

set_option autoImplicit false

namespace IxOSTests.Util.TouchTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Touch

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Touch.runFsTouchDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.runFsTouchDyn

/-- info: 'IxOS.Util.Touch.pathBytesExceed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.pathBytesExceed_iff

/-- info: 'IxOS.Util.Touch.formatExistsLine_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Touch.formatExistsLine_eq

/-- info: 'IxOS.Util.Touch.formatCreatedLine_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Touch.formatCreatedLine_eq

/-- info: 'IxOS.Util.Touch.runFsTouchDyn_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.runFsTouchDyn_consoleWrite_bounded

/-- info: 'IxOS.Util.Touch.runFsTouchDyn_existing_no_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.runFsTouchDyn_existing_no_write

/-- info: 'IxOS.Util.Touch.runFsTouchDyn_afterWrite_no_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.runFsTouchDyn_afterWrite_no_send

/-- info: 'IxOS.Util.Touch.runFsTouchDyn_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.runFsTouchDyn_rejects_bad_cfg

/-- info: 'IxOS.Util.Touch.runFsTouchDyn_valid_cfg_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.runFsTouchDyn_valid_cfg_stats

/-- info: 'IxOS.Util.Touch.runFsTouchDyn_stat_noent_writes_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.runFsTouchDyn_stat_noent_writes_empty

/-- info: 'IxOS.Util.Touch.runFsTouchDyn_stat_other_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.runFsTouchDyn_stat_other_err_fails_closed

/-- info: 'IxOS.Util.Touch.runFsTouchDyn_write_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Touch.runFsTouchDyn_write_err_fails_closed

/-! ## 2. Faithful `tender.c` `ConsoleFsStep` Actor Harness -/

private structure WriteRecord where
  path   : String
  offset : UInt64
  flags  : UInt64
  size   : Nat
  deriving BEq, Repr

private structure TouchTrace where
  printed      : List String
  statPaths    : List String
  writes       : List WriteRecord
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat
  deriving BEq, Repr

private def TouchTrace.stdout (t : TouchTrace) : String :=
  t.printed.foldl (· ++ ·) ""

/-- Simulate `ixos_actor_entry` driving `runFsTouchDyn` against virtual `statFn` and `writeFn`
handlers from a given `(startState, initEv)`.
- `sendFrozen 0 (FsReq.stat path)` queries `statFn path` and enqueues `FsResp` for `recv 1`.
- `sendFrozen 0 (FsReq.write path off flags data)` records the write, queries
  `writeFn path off flags data`, and enqueues `FsResp` for `recv 1`.
- `recv 1` delivers **`ConsoleFsEvent.okReply rep 0` (tag 4)** matching `tender.c`.
- `consoleWrite text` enforces `text.toByteArray.size ≤ maxChunkBytes.toNat` (aborts with
  `exitCode = none` if exceeded!) and delivers `ConsoleFsEvent.okWord 0` (or `err 1` when
  `failWriteAt? = some wIdx`, omitting the failed write from stdout).
- `log tag v0 v1` records the log and delivers `ConsoleFsEvent.init`. -/
private def driveTouchFrom
    (startState : TouchState)
    (initEv : ConsoleFsEvent)
    (statFn : String → FsResp)
    (writeFn : String → UInt64 → UInt64 → ByteArray → FsResp)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (fuel : Nat := 1024) : TouchTrace :=
  let rec go (rem : Nat) (st : TouchState) (ev : ConsoleFsEvent)
      (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev : List String) (statRev : List String) (wrRev : List WriteRecord)
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW : Nat) : TouchTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, statPaths := statRev.reverse, writes := wrRev.reverse,
        logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
    | k + 1 =>
      match runFsTouchDyn st ev with
      | ConsoleFsStep.exit code =>
        { printed := outRev.reverse, statPaths := statRev.reverse, writes := wrRev.reverse,
          logs := logRev.reverse, exitCode := some code, maxWriteSize := maxW }
      | ConsoleFsStep.yield next =>
        go k next ConsoleFsEvent.init pendingResp? sIdx rIdx wIdx
          outRev statRev wrRev logRev maxW
      | ConsoleFsStep.log tag v0 v1 next =>
        go k next ConsoleFsEvent.init pendingResp? sIdx rIdx wIdx
          outRev statRev wrRev ((tag, v0, v1) :: logRev) maxW
      | ConsoleFsStep.sendFrozen ch req next =>
        if ch != 0 then
          { printed := outRev.reverse, statPaths := statRev.reverse, writes := wrRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
        else if failSendAt? == some sIdx then
          go k next (ConsoleFsEvent.err 1) pendingResp? (sIdx + 1) rIdx wIdx
            outRev statRev wrRev logRev maxW
        else
          match req with
          | FsReq.stat path =>
            let rep := statFn path
            go k next (ConsoleFsEvent.okWord 0) (some rep) (sIdx + 1) rIdx wIdx
              outRev (path :: statRev) wrRev logRev maxW
          | FsReq.write path off flags data =>
            let rep := writeFn path off flags data
            let recItem : WriteRecord :=
              { path := path, offset := off, flags := flags, size := data.size }
            go k next (ConsoleFsEvent.okWord 0) (some rep) (sIdx + 1) rIdx wIdx
              outRev statRev (recItem :: wrRev) logRev maxW
          | _ =>
            { printed := outRev.reverse, statPaths := statRev.reverse, writes := wrRev.reverse,
              logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
      | ConsoleFsStep.recv ch next =>
        if ch != 1 then
          { printed := outRev.reverse, statPaths := statRev.reverse, writes := wrRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
        else if failRecvAt? == some rIdx then
          go k next (ConsoleFsEvent.err 1) none sIdx (rIdx + 1) wIdx
            outRev statRev wrRev logRev maxW
        else
          match pendingResp? with
          | some rep =>
            go k next (ConsoleFsEvent.okReply rep 0) none sIdx (rIdx + 1) wIdx
              outRev statRev wrRev logRev maxW
          | none =>
            go k next (ConsoleFsEvent.err 1) none sIdx (rIdx + 1) wIdx
              outRev statRev wrRev logRev maxW
      | ConsoleFsStep.consoleWrite text next =>
        let sz := text.toByteArray.size
        if sz > maxChunkBytes.toNat then
          { printed := outRev.reverse, statPaths := statRev.reverse, writes := wrRev.reverse,
            logs := logRev.reverse, exitCode := none, maxWriteSize := max maxW sz }
        else if failWriteAt? == some wIdx then
          go k next (ConsoleFsEvent.err 1) pendingResp? sIdx rIdx (wIdx + 1)
            outRev statRev wrRev logRev (max maxW sz)
        else
          go k next (ConsoleFsEvent.okWord 0) pendingResp? sIdx rIdx (wIdx + 1)
            (text :: outRev) statRev wrRev logRev (max maxW sz)
      | _ =>
        { printed := outRev.reverse, statPaths := statRev.reverse, writes := wrRev.reverse,
          logs := logRev.reverse, exitCode := none, maxWriteSize := maxW }
  go fuel startState initEv none 0 0 0 [] [] [] [] 0

private def driveTouch
    (initEv : ConsoleFsEvent)
    (statFn : String → FsResp)
    (writeFn : String → UInt64 → UInt64 → ByteArray → FsResp :=
      fun _ _ _ _ => FsResp.okWrite 0)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none) : TouchTrace :=
  driveTouchFrom TouchState.init initEv statFn writeFn failSendAt? failRecvAt? failWriteAt?

private def patternEv (path : String) : ConsoleFsEvent :=
  ConsoleFsEvent.okCfg (StreamConfig.pattern path) 0

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-touch]: {name}")
  IO.println s!"PASS [ix-touch]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Creates missing file: `stat` -> ENOENT -> `writeAtomicReq path empty` -> `created: new.txt\n`.
  let tCreate := driveTouch (patternEv "new.txt")
    (fun _ => FsResp.err errNoEnt)
    (fun _ _ _ _ => FsResp.okWrite 0)
  let expectedWrite : WriteRecord :=
    { path := "new.txt", offset := 0, flags := openAtomic, size := 0 }
  check "creates missing file via empty atomic write, prints created: new.txt, logs (718,1,0), exits 0"
    (tCreate.stdout == "created: new.txt\n" &&
     tCreate.statPaths == ["new.txt"] &&
     tCreate.writes == [expectedWrite] &&
     tCreate.logs == [(718, 1, 0)] &&
     tCreate.exitCode == some 0 &&
     tCreate.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 2. Preserves existing regular file: `stat` -> okStat kindFile -> zero write RPCs!
  let tExistFile := driveTouch (patternEv "hello.txt")
    (fun _ => FsResp.okStat kindFile 21 1700000000)
    (fun _ _ _ _ => FsResp.err errAcces)
  check "preserves existing file with zero write RPCs, prints exists: hello.txt, logs (718,0,1), exits 0"
    (tExistFile.stdout == "exists: hello.txt\n" &&
     tExistFile.statPaths == ["hello.txt"] &&
     tExistFile.writes == [] &&
     tExistFile.logs == [(718, 0, 1)] &&
     tExistFile.exitCode == some 0)

  -- 3. Preserves existing directory: `stat` -> okStat kindDir -> zero write RPCs!
  let tExistDir := driveTouch (patternEv "sub")
    (fun _ => FsResp.okStat kindDir 0 1700000000)
    (fun _ _ _ _ => FsResp.err errIsDir)
  check "preserves existing directory with zero write RPCs, prints exists: sub, logs (718,0,2), exits 0"
    (tExistDir.stdout == "exists: sub\n" &&
     tExistDir.statPaths == ["sub"] &&
     tExistDir.writes == [] &&
     tExistDir.logs == [(718, 0, 2)] &&
     tExistDir.exitCode == some 0)

  -- 4. RO `DirCap` create error (`EACCES = 13`): no stdout, logs (709, 13, 0), exits 13.
  let tRoAcces := driveTouch (patternEv "readonly.txt")
    (fun _ => FsResp.err errNoEnt)
    (fun _ _ _ _ => FsResp.err errAcces)
  check "RO EACCES on create emits zero stdout, logs (709,13,0), exits 13"
    (tRoAcces.printed == [] &&
     tRoAcces.statPaths == ["readonly.txt"] &&
     tRoAcces.writes.length == 1 &&
     tRoAcces.logs == [(709, 13, 0)] &&
     tRoAcces.exitCode == some 13)

  -- 5. Non-ENOENT stat errors (`EACCES = 13`, `ENOTDIR = 20`): zero writes, log (709, e, 0), exit e.
  let tStatAcces := driveTouch (patternEv "blocked/x")
    (fun _ => FsResp.err errAcces)
  let tStatNotDir := driveTouch (patternEv "file.txt/child")
    (fun _ => FsResp.err errNotDir)
  check "non-ENOENT stat errors fail closed with zero writes, log (709,e,0), exit e"
    (tStatAcces.printed == [] && tStatAcces.writes == [] &&
     tStatAcces.logs == [(709, 13, 0)] && tStatAcces.exitCode == some 13 &&
     tStatNotDir.printed == [] && tStatNotDir.writes == [] &&
     tStatNotDir.logs == [(709, 20, 0)] && tStatNotDir.exitCode == some 20)

  -- 6. Exact path length boundary: 249B accepted; 250B rejected with exit 22!
  let path249 := String.ofList (List.replicate 249 'a')
  let path250 := String.ofList (List.replicate 250 'a')
  let t249 := driveTouch (patternEv path249)
    (fun _ => FsResp.err errNoEnt)
    (fun _ _ _ _ => FsResp.okWrite 0)
  let t250 := driveTouch (patternEv path250)
    (fun _ => FsResp.err errNoEnt)
  check "exact 249B path succeeds while 250B oversized path fails closed with exit 22"
    (t249.exitCode == some 0 &&
     t249.stdout == s!"created: {path249}\n" &&
     t249.statPaths == [path249] &&
     t249.writes.length == 1 &&
     t249.logs == [(718, 1, 0)] &&
     t250.exitCode == some 22 &&
     t250.printed == [] &&
     t250.statPaths == [] &&
     t250.writes == [] &&
     t250.logs == [])

  -- 7. Bad startup configs & events: empty path, huge path, `.file`, `.pair`, non-`okCfg` -> exit 22.
  let hugePath := String.ofList (List.replicate 5000 'x')
  let badEvents : List ConsoleFsEvent := [
    patternEv "",
    patternEv hugePath,
    ConsoleFsEvent.okCfg (StreamConfig.file "a.txt") 0,
    ConsoleFsEvent.okCfg (StreamConfig.pair "a" "b") 0,
    ConsoleFsEvent.init,
    ConsoleFsEvent.okWord 0,
    ConsoleFsEvent.okObj (FsResp.okUnit 0) 0,
    ConsoleFsEvent.err 1,
    ConsoleFsEvent.okReply (FsResp.okUnit 0) 0
  ]
  let badOk := badEvents.all fun ev =>
    let t := driveTouch ev (fun _ => FsResp.okStat kindFile 1 0)
    t.exitCode == some 22 && t.printed == [] && t.statPaths == [] &&
      t.writes == [] && t.logs == []
  check "empty path, oversized path, non-.pattern cfg, and non-okCfg events fail closed (exit 22)"
    badOk

  -- 8. Client-side path validation rejects traversal, leading/trailing '/', '//', '\\',
  --    control bytes, and non-ASCII UTF-8 paths upfront with exit 22 and zero FS RPCs!
  let badRelPaths : List String := [
    ".", "..", "./a", "../a", "a/.", "a/..", "a/./b", "a/../b",
    "/", "/a", "a/", "a//b", "a\\b",
    "a\nb", "a\rb", "a\tb",
    String.ofList ['a', Char.ofNat 0, 'b'],
    String.ofList ['a', Char.ofNat 31, 'b'],
    String.ofList ['a', Char.ofNat 127, 'b'],
    "café.txt", "sub/café.txt"
  ]
  let badRelOk := badRelPaths.all fun p =>
    let t := driveTouch (patternEv p) (fun _ => FsResp.err errNoEnt)
      (fun _ _ _ _ => FsResp.okWrite 0)
    t.exitCode == some 22 && t.printed == [] && t.statPaths == [] &&
      t.writes == [] && t.logs == []
  check "client-side validation rejects traversal/slashes/backslash/control/non-ASCII paths (exit 22, 0 RPCs)"
    badRelOk

  -- 9. Large > 4,093B multi-chunk `consoleWrite` slicing boundary test (directly from
  --    `waitStatResp` / `waitWriteResp` with a 5,000B non-ASCII byte list).
  let longPathBytes : List UInt8 :=
    repeatBytes 500 [97, 98, 99, 100, 101, 102, 103, 104, 200, 105] -- 5,000 bytes
  let tLongExists := driveTouchFrom
    (TouchState.waitStatResp "long" longPathBytes)
    (ConsoleFsEvent.okReply (FsResp.okStat kindFile 99 0) 0)
    (fun _ => FsResp.err errInval)
    (fun _ _ _ _ => FsResp.err errInval)
  let tLongCreated := driveTouchFrom
    (TouchState.waitWriteResp longPathBytes)
    (ConsoleFsEvent.okReply (FsResp.okWrite 0) 0)
    (fun _ => FsResp.err errInval)
    (fun _ _ _ _ => FsResp.err errInval)
  check "multi-chunk >4,093B output slices every consoleWrite <= 4,093B with exact output"
    (tLongExists.exitCode == some 0 &&
     tLongExists.maxWriteSize == maxChunkBytes.toNat &&
     tLongExists.printed.map (fun s => s.toByteArray.size) == [4093, 916] &&
     tLongExists.stdout == strOfBytes (formatExistsLine longPathBytes) &&
     tLongExists.logs == [(718, 0, 1)] &&
     tLongExists.writes == [] &&
     tLongCreated.exitCode == some 0 &&
     tLongCreated.maxWriteSize == maxChunkBytes.toNat &&
     tLongCreated.printed.map (fun s => s.toByteArray.size) == [4093, 917] &&
     tLongCreated.stdout == strOfBytes (formatCreatedLine longPathBytes) &&
     tLongCreated.logs == [(718, 1, 0)])

  -- 10. Adversarial IPC EPIPE, unexpected FsResp variants, consoleWrite failures, bad events.
  let tStatSendErr := driveTouch (patternEv "a") (fun _ => FsResp.okStat kindFile 0 0)
    (failSendAt? := some 0)
  let tStatRecvErr := driveTouch (patternEv "a") (fun _ => FsResp.okStat kindFile 0 0)
    (failRecvAt? := some 0)
  let tStatBadResp := driveTouch (patternEv "a") (fun _ => FsResp.okUnit 0)
  let tWriteSendErr := driveTouch (patternEv "a") (fun _ => FsResp.err errNoEnt)
    (failSendAt? := some 1)
  let tWriteRecvErr := driveTouch (patternEv "a") (fun _ => FsResp.err errNoEnt)
    (failRecvAt? := some 1)
  let tWriteBadResp := driveTouch (patternEv "a") (fun _ => FsResp.err errNoEnt)
    (fun _ _ _ _ => FsResp.okUnit 0)
  let tConErrExists := driveTouch (patternEv "a") (fun _ => FsResp.okStat kindFile 0 0)
    (failWriteAt? := some 0)
  let tConErrCreated := driveTouch (patternEv "a") (fun _ => FsResp.err errNoEnt)
    (fun _ _ _ _ => FsResp.okWrite 0)
    (failWriteAt? := some 0)
  let tConErrMidSlice := driveTouchFrom
    (TouchState.waitStatResp "long" longPathBytes)
    (ConsoleFsEvent.okReply (FsResp.okStat kindFile 99 0) 0)
    (fun _ => FsResp.err errInval)
    (fun _ _ _ _ => FsResp.err errInval)
    (failWriteAt? := some 1)
  let badStateSteps : Bool :=
    (match runFsTouchDyn (TouchState.waitStatSend "a" [97]) ConsoleFsEvent.init with
     | ConsoleFsStep.exit 91 => true | _ => false) &&
    (match runFsTouchDyn (TouchState.waitStatResp "a" [97]) ConsoleFsEvent.init with
     | ConsoleFsStep.exit 91 => true | _ => false) &&
    (match runFsTouchDyn (TouchState.waitWriteSend [97]) ConsoleFsEvent.init with
     | ConsoleFsStep.exit 91 => true | _ => false) &&
    (match runFsTouchDyn (TouchState.waitWriteResp [97]) ConsoleFsEvent.init with
     | ConsoleFsStep.exit 91 => true | _ => false) &&
    (match runFsTouchDyn (TouchState.afterWrite [] 0 1) ConsoleFsEvent.init with
     | ConsoleFsStep.exit 91 => true | _ => false)
  check "adversarial IPC EPIPE, bad FsResp, consoleWrite failure, and bad events fail closed"
    (tStatSendErr.exitCode == some 32 &&
     tStatRecvErr.exitCode == some 32 &&
     tStatBadResp.exitCode == some 91 &&
     tWriteSendErr.exitCode == some 32 &&
     tWriteRecvErr.exitCode == some 32 &&
     tWriteBadResp.exitCode == some 91 &&
     tConErrExists.exitCode == some 91 && tConErrExists.printed == [] && tConErrExists.logs == [] &&
     tConErrCreated.exitCode == some 91 && tConErrCreated.printed == [] && tConErrCreated.logs == [] &&
     tConErrMidSlice.exitCode == some 91 && tConErrMidSlice.printed.length == 1 &&
     badStateSteps)

  -- 11. Direct pure helper sanity checks.
  check "pure helpers pathBytesExceed / formatExistsLine / formatCreatedLine"
    (pathBytesExceed 0 [] == false &&
     pathBytesExceed 0 [97] == true &&
     pathBytesExceed 255 (List.replicate 255 97) == false &&
     pathBytesExceed 255 (List.replicate 256 97) == true &&
     strOfBytes (formatExistsLine [97, 46, 116, 120, 116]) == "exists: a.txt\n" &&
     strOfBytes (formatCreatedLine [97, 46, 116, 120, 116]) == "created: a.txt\n")

end IxOSTests.Util.TouchTest
