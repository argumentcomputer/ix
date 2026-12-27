import IxOS.Util.Count

/-!
# `IxOSTests.Util.CountTest` — Axiom Fences & Execution Tests for `ix-count` (`IxOS.Util.Count`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Count.runStreamCount` and
   every public formal theorem in `IxOS.Util.Count` (zero `sorry`, zero `native_decide`,
   standard Lean axioms only).
2. **Positive & adversarial actor-driver tests** simulating `tender.c` `ixos_actor_entry`
   verbatim (enforcing `text.toByteArray.size ≤ maxChunkBytes` on every `consoleWrite` and
   omitting failed writes from stdout) across:
   - empty stream (`"0L  0W  0B\n"`, `tag=723 (0,1)`, `exit 0`) and empty-chunk-only streams,
   - single-line (with/without trailing `\n`) and multi-line text,
   - words split right across 1-byte and multi-chunk boundaries (chunk-boundary invariance),
   - 10,000B multi-slab stream (`500L  2000W  10000B`) across 3 chunking layouts,
   - binary & whitespace bytes (`\t`, `\r`, `\n`, `' '`, `0x00`, `0x7F`, `0x80`, `0xFF`),
   - worst-case `UInt64` max-width line formatting (`≤ 90B` and `≤ 4,093B`),
   - adversarial EOF byte-count mismatch (`[eof-mismatch]`, `tag=723 (_,0)`, `exit 5`),
   - adversarial EOF chunk-count mismatch (`[eof-mismatch]`, `tag=723 (_,0)`, `exit 5`),
   - adversarial upstream `StreamMsg.err 13` (zero stdout, `tag=709 (13,0)`, `exit 13`),
   - adversarial bad startup events (fail-closed `exit errInval = 22`),
   - adversarial recv errors, unexpected `waitIn` events, and `consoleWrite` failures (`exit 91`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.CountTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Count

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Count.runStreamCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount

/-- info: 'IxOS.Util.Count.u64ToDecBytes_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.u64ToDecBytes_length_le

/-- info: 'IxOS.Util.Count.formatCountLine_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.formatCountLine_ascii

/-- info: 'IxOS.Util.Count.strOfBytes_formatCountLine_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.strOfBytes_formatCountLine_bytes

/-- info: 'IxOS.Util.Count.formatCountLine_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.formatCountLine_length_le

/-- info: 'IxOS.Util.Count.formatCountLine_length_le_maxChunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.formatCountLine_length_le_maxChunk

/-- info: 'IxOS.Util.Count.formatCountLine_str_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.formatCountLine_str_size_le

/-- info: 'IxOS.Util.Count.countChunks_eq_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.countChunks_eq_direct

/-- info: 'IxOS.Util.Count.runStreamCount_init_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount_init_ok

/-- info: 'IxOS.Util.Count.runStreamCount_rejects_bad_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount_rejects_bad_init

/-- info: 'IxOS.Util.Count.runStreamCount_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount_chunk

/-- info: 'IxOS.Util.Count.runStreamCount_eof_ok_exits_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount_eof_ok_exits_0

/-- info: 'IxOS.Util.Count.runStreamCount_eof_mismatch_exits_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount_eof_mismatch_exits_5

/-- info: 'IxOS.Util.Count.runStreamCount_stream_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount_stream_err_fails_closed

/-- info: 'IxOS.Util.Count.runStreamCount_waitIn_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount_waitIn_err_fails_closed

/-- info: 'IxOS.Util.Count.runStreamCount_afterWrite_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount_afterWrite_err_fails_closed

/-- info: 'IxOS.Util.Count.runStreamCount_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Count.runStreamCount_consoleWrite_bounded

/-! ## 2. Faithful `tender.c` `ConsoleStreamStep` Actor Harness -/

private structure CountTrace where
  printed  : List String
  logs     : List (UInt64 × UInt64 × UInt64)
  exitCode : Option UInt64
  deriving BEq, Repr

/-- Simulate `ixos_actor_entry` driving `runStreamCount` against a queue of `ch0` events.
- Enforces `text.toByteArray.size ≤ maxChunkBytes.toNat` on every `consoleWrite`.
- If `failWriteAt? = some k`, the `k`-th `consoleWrite` returns `StreamActorEvent.err 1`
  without appending `text` to stdout (matching `tender.c`). -/
private def driveCount (inbox : List StreamActorEvent)
    (initEv : StreamActorEvent := StreamActorEvent.init)
    (failWriteAt? : Option Nat := none) (fuel : Nat := 2048) : CountTrace :=
  let rec go (rem : Nat) (st : CountState) (ev : StreamActorEvent)
      (q : List StreamActorEvent) (wIdx : Nat)
      (outRev : List String) (logRev : List (UInt64 × UInt64 × UInt64)) : CountTrace :=
    match rem with
    | 0 => { printed := outRev.reverse, logs := logRev.reverse, exitCode := none }
    | k + 1 =>
      match runStreamCount st ev with
      | ConsoleStreamStep.exit code =>
        { printed := outRev.reverse, logs := logRev.reverse, exitCode := some code }
      | ConsoleStreamStep.yield next =>
        go k next StreamActorEvent.init q wIdx outRev logRev
      | ConsoleStreamStep.log tag v0 v1 next =>
        go k next StreamActorEvent.init q wIdx outRev ((tag, v0, v1) :: logRev)
      | ConsoleStreamStep.recv ch next =>
        if ch == 0 then
          match q with
          | evNext :: qRest => go k next evNext qRest wIdx outRev logRev
          | [] => go k next (StreamActorEvent.err 1) [] wIdx outRev logRev
        else
          { printed := outRev.reverse, logs := logRev.reverse, exitCode := none }
      | ConsoleStreamStep.consoleWrite text next =>
        if text.toByteArray.size > maxChunkBytes.toNat then
          { printed := outRev.reverse, logs := logRev.reverse, exitCode := none }
        else if failWriteAt? == some wIdx then
          go k next (StreamActorEvent.err 1) q (wIdx + 1) outRev logRev
        else
          go k next (StreamActorEvent.okWord 0) q (wIdx + 1) (text :: outRev) logRev
      | _ =>
        { printed := outRev.reverse, logs := logRev.reverse, exitCode := none }
  go fuel CountState.init initEv inbox 0 [] []

private def mkMsgEvents (msgs : List StreamMsg) : List StreamActorEvent :=
  msgs.map fun m => StreamActorEvent.okObj m 0

private def sliceEvery (n : Nat) (bs : List UInt8) : List (List UInt8) :=
  let rec go (fuel : Nat) (rest : List UInt8) (acc : List (List UInt8)) : List (List UInt8) :=
    match fuel, rest with
    | 0, _ => acc.reverse
    | _, [] => acc.reverse
    | k + 1, xs => go k (xs.drop n) (xs.take n :: acc)
  go (bs.length + 1) bs []

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-count]: {name}")
  IO.println s!"PASS [ix-count]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Empty stream: "0L  0W  0B\n", tag=723 (0,1), exit 0.
  let tEmpty := driveCount (mkMsgEvents [StreamMsg.eof 0 0])
  let tEmptyChunks := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 ByteArray.empty, StreamMsg.chunk 1 ByteArray.empty, StreamMsg.eof 0 2])
  check "empty stream & empty-chunk stream -> \"0L  0W  0B\\n\", tag=723 (0,1), exit 0"
    (tEmpty.printed == ["0L  0W  0B\n"] &&
     tEmpty.logs == [(723, 0, 1)] &&
     tEmpty.exitCode == some 0 &&
     tEmptyChunks.printed == ["0L  0W  0B\n"] &&
     tEmptyChunks.logs == [(723, 0, 1)] &&
     tEmptyChunks.exitCode == some 0)

  -- 2. Single-line (with and without trailing \n) & multi-line text.
  let tSingleNl := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 "hello world\n".toByteArray, StreamMsg.eof 12 1])
  let tSingleNoNl := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 "hello world".toByteArray, StreamMsg.eof 11 1])
  let multiText := "alpha beta\ngamma\ndelta epsilon zeta\n"
  let tMulti := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 multiText.toByteArray,
     StreamMsg.eof (UInt64.ofNat multiText.toByteArray.size) 1])
  check "single-line (with/without trailing \\n) and multi-line text counts"
    (tSingleNl.printed == ["1L  2W  12B\n"] &&
     tSingleNl.logs == [(723, 12, 1)] && tSingleNl.exitCode == some 0 &&
     tSingleNoNl.printed == ["0L  2W  11B\n"] &&
     tSingleNoNl.logs == [(723, 11, 1)] && tSingleNoNl.exitCode == some 0 &&
     tMulti.printed == ["3L  6W  36B\n"] &&
     tMulti.logs == [(723, 36, 1)] && tMulti.exitCode == some 0)

  -- 3. Chunk-boundary invariance: words split right across 1-byte and multi-chunk boundaries.
  let splitSample := "hello   world\nfoo\tbar baz\r\nqux"
  let splitBytes := splitSample.toByteArray.data.toList
  let tSplit1 := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 splitSample.toByteArray, StreamMsg.eof 30 1])
  let oneByteMsgs :=
    (splitBytes.zipIdx.map fun (b, i) => StreamMsg.chunk (UInt64.ofNat i) (ByteArray.mk #[b])) ++
    [StreamMsg.eof 30 30]
  let tSplit1B := driveCount (mkMsgEvents oneByteMsgs)
  let midWordChunks : List ByteArray :=
    [ ByteArray.empty
    , "hel".toByteArray
    , "lo  ".toByteArray
    , ByteArray.empty
    , " wor".toByteArray
    , "ld\nf".toByteArray
    , "oo\tba".toByteArray
    , "r baz\r".toByteArray
    , "\nqu".toByteArray
    , "x".toByteArray
    , ByteArray.empty ]
  let midWordMsgs :=
    (midWordChunks.zipIdx.map fun (c, i) => StreamMsg.chunk (UInt64.ofNat i) c) ++
    [StreamMsg.eof 30 (UInt64.ofNat midWordChunks.length)]
  let tSplitMid := driveCount (mkMsgEvents midWordMsgs)
  let ccMid := countChunks midWordChunks
  let directSplit := TextStats.ofBytes splitSample.toByteArray
  check "words split across 1-byte and mid-word multi-chunk boundaries (chunk-boundary invariance)"
    (ccMid.lines == directSplit.lines && ccMid.words == directSplit.words &&
     ccMid.bytes == directSplit.bytes &&
     tSplit1.printed == ["2L  6W  30B\n"] &&
     tSplit1.logs == [(723, 30, 1)] && tSplit1.exitCode == some 0 &&
     tSplit1B.printed == ["2L  6W  30B\n"] &&
     tSplit1B.logs == [(723, 30, 1)] && tSplit1B.exitCode == some 0 &&
     tSplitMid.printed == ["2L  6W  30B\n"] &&
     tSplitMid.logs == [(723, 30, 1)] && tSplitMid.exitCode == some 0)

  -- 4. 10,000B multi-slab stream (500L  2000W  10000B) across 3 chunking layouts.
  let bigBytes := repeatBytes 500 "IxOS count row 0001\n".toByteArray.data.toList
  let bigChunks := splitChunks bigBytes
  let bigMsgsSplit :=
    (bigChunks.zipIdx.map fun (c, i) => StreamMsg.chunk (UInt64.ofNat i) c) ++
    [StreamMsg.eof (UInt64.ofNat bigBytes.length) (UInt64.ofNat bigChunks.length)]
  let tBigSplit := driveCount (mkMsgEvents bigMsgsSplit)
  let tBigUnsplit := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 (ByteArray.mk bigBytes.toArray), StreamMsg.eof 10000 1])
  let small17 := sliceEvery 17 bigBytes
  let bigMsgs17 :=
    (small17.zipIdx.map fun (c, i) => StreamMsg.chunk (UInt64.ofNat i) (ByteArray.mk c.toArray)) ++
    [StreamMsg.eof (UInt64.ofNat bigBytes.length) (UInt64.ofNat small17.length)]
  let tBig17 := driveCount (mkMsgEvents bigMsgs17) (fuel := 4096)
  check "10,000B multi-slab stream (500L  2000W  10000B) invariant across 3 chunking layouts"
    (bigBytes.length == 10000 && bigChunks.length == 3 &&
     tBigSplit.printed == ["500L  2000W  10000B\n"] &&
     tBigSplit.logs == [(723, 10000, 1)] && tBigSplit.exitCode == some 0 &&
     tBigUnsplit.printed == ["500L  2000W  10000B\n"] &&
     tBigUnsplit.logs == [(723, 10000, 1)] && tBigUnsplit.exitCode == some 0 &&
     tBig17.printed == ["500L  2000W  10000B\n"] &&
     tBig17.logs == [(723, 10000, 1)] && tBig17.exitCode == some 0)

  -- 5. Binary & whitespace bytes (\t, \r, \n, space, 0x00, 0x7F, 0x80, 0xFF).
  let wsOnly := "\t\r \n  \t\r\n"
  let tWsOnly := driveCount (mkMsgEvents [StreamMsg.chunk 0 wsOnly.toByteArray, StreamMsg.eof 9 1])
  let binBytes : List UInt8 := [0, 9, 10, 13, 32, 127, 128, 255, 10, 65]
  let tBin1 := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 (ByteArray.mk binBytes.toArray), StreamMsg.eof 10 1])
  let tBin1B := driveCount (mkMsgEvents
    ((binBytes.zipIdx.map fun (b, i) => StreamMsg.chunk (UInt64.ofNat i) (ByteArray.mk #[b])) ++
     [StreamMsg.eof 10 10]))
  check "binary and whitespace bytes (\\t, \\r, \\n, space, 0x00..0xFF) counted identically across splits"
    (tWsOnly.printed == ["2L  0W  9B\n"] &&
     tWsOnly.logs == [(723, 9, 1)] && tWsOnly.exitCode == some 0 &&
     tBin1.printed == ["2L  3W  10B\n"] &&
     tBin1.logs == [(723, 10, 1)] && tBin1.exitCode == some 0 &&
     tBin1B.printed == ["2L  3W  10B\n"] &&
     tBin1B.logs == [(723, 10, 1)] && tBin1B.exitCode == some 0)

  -- 6. Worst-case UInt64 max-width line formatting (<= 90B and <= maxChunkBytes).
  let maxU64 : UInt64 := 0xFFFFFFFFFFFFFFFF
  let maxOkBytes := formatCountLine maxU64 maxU64 maxU64 true
  let maxMisBytes := formatCountLine maxU64 maxU64 maxU64 false
  let maxOkStr := strOfBytes maxOkBytes
  let maxMisStr := strOfBytes maxMisBytes
  check "UInt64 max-width line formatting fits <= 90B and <= maxChunkBytes (4,093B)"
    (maxOkStr == "18446744073709551615L  18446744073709551615W  18446744073709551615B\n" &&
     maxOkBytes.length == 68 && maxOkStr.toByteArray.size == 68 &&
     maxMisStr == "18446744073709551615L  18446744073709551615W  18446744073709551615B  [eof-mismatch]\n" &&
     maxMisBytes.length == 84 && maxMisStr.toByteArray.size == 84 &&
     maxMisBytes.length ≤ 90 && maxMisStr.toByteArray.size ≤ maxChunkBytes.toNat)

  -- 7. Adversarial: EOF byte-count mismatch -> prints `[eof-mismatch]`, logs (723, bytes, 0), exits 5.
  let tBadBytes := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 "hello world\n".toByteArray, StreamMsg.eof 99 1])
  let tBadEmptyBytes := driveCount (mkMsgEvents [StreamMsg.eof 1 0])
  check "adversarial EOF byte mismatch emits [eof-mismatch], logs (723, bytes, 0), exits 5"
    (tBadBytes.printed == ["1L  2W  12B  [eof-mismatch]\n"] &&
     tBadBytes.logs == [(723, 12, 0)] && tBadBytes.exitCode == some 5 &&
     tBadEmptyBytes.printed == ["0L  0W  0B  [eof-mismatch]\n"] &&
     tBadEmptyBytes.logs == [(723, 0, 0)] && tBadEmptyBytes.exitCode == some 5)

  -- 8. Adversarial: EOF chunk-count mismatch -> prints `[eof-mismatch]`, logs (723, bytes, 0), exits 5.
  let tBadChunks := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 "hello world\n".toByteArray, StreamMsg.eof 12 2])
  let tBadEmptyChunks := driveCount (mkMsgEvents [StreamMsg.eof 0 1])
  check "adversarial EOF chunk mismatch emits [eof-mismatch], logs (723, bytes, 0), exits 5"
    (tBadChunks.printed == ["1L  2W  12B  [eof-mismatch]\n"] &&
     tBadChunks.logs == [(723, 12, 0)] && tBadChunks.exitCode == some 5 &&
     tBadEmptyChunks.printed == ["0L  0W  0B  [eof-mismatch]\n"] &&
     tBadEmptyChunks.logs == [(723, 0, 0)] && tBadEmptyChunks.exitCode == some 5)

  -- 9. Adversarial: upstream StreamMsg.err 13 (immediate and mid-stream) -> no stdout, tag=709, exit 13.
  let tErrImm := driveCount (mkMsgEvents [StreamMsg.err 13])
  let tErrMid := driveCount (mkMsgEvents
    [StreamMsg.chunk 0 "hello world\n".toByteArray, StreamMsg.err 13])
  check "adversarial StreamMsg.err 13 emits zero stdout, logs (709, 13, 0), exits 13"
    (tErrImm.printed == [] && tErrImm.logs == [(709, 13, 0)] && tErrImm.exitCode == some 13 &&
     tErrMid.printed == [] && tErrMid.logs == [(709, 13, 0)] && tErrMid.exitCode == some 13)

  -- 10. Adversarial: bad startup events fail closed with exit errInval (22).
  let badStarts : List StreamActorEvent :=
    [ StreamActorEvent.okWord 0
    , StreamActorEvent.okObj (StreamMsg.eof 0 0) 0
    , StreamActorEvent.err 1
    , StreamActorEvent.okReply (StreamMsg.eof 0 0) 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "x") 0 ]
  let badStartOk := badStarts.all fun ev =>
    let t := driveCount [] (initEv := ev)
    t.printed == [] && t.logs == [] && t.exitCode == some errInval
  check "adversarial bad startup events fail closed with exit errInval (22)"
    badStartOk

  -- 11. Adversarial: recv error, unexpected waitIn/afterWrite events, and consoleWrite failure -> exit 91.
  let tRecvErr := driveCount [StreamActorEvent.err 1]
  let tWaitBadEvs :=
    [ StreamActorEvent.init
    , StreamActorEvent.okWord 7
    , StreamActorEvent.okReply (StreamMsg.eof 0 0) 0
    , StreamActorEvent.okCfg (StreamConfig.file "x") 0 ].all fun ev =>
      let t := driveCount [ev]
      t.printed == [] && t.logs == [] && t.exitCode == some 91
  let tWriteFail := driveCount
    (mkMsgEvents [StreamMsg.chunk 0 "hello world\n".toByteArray, StreamMsg.eof 12 1])
    (failWriteAt? := some 0)
  let tWriteFailEmpty := driveCount
    (mkMsgEvents [StreamMsg.eof 0 0])
    (failWriteAt? := some 0)
  let tAfterWriteBad :=
    match runStreamCount (CountState.afterWrite 12 true) StreamActorEvent.init,
          runStreamCount (CountState.afterWrite 12 false) (StreamActorEvent.err 1) with
    | ConsoleStreamStep.exit 91, ConsoleStreamStep.exit 91 => true
    | _, _ => false
  check "adversarial recv error, unexpected events, and consoleWrite failure fail closed with exit 91"
    (tRecvErr.printed == [] && tRecvErr.logs == [] && tRecvErr.exitCode == some 91 &&
     tWaitBadEvs &&
     tWriteFail.printed == [] && tWriteFail.logs == [] && tWriteFail.exitCode == some 91 &&
     tWriteFailEmpty.printed == [] && tWriteFailEmpty.logs == [] && tWriteFailEmpty.exitCode == some 91 &&
     tAfterWriteBad)

end IxOSTests.Util.CountTest
