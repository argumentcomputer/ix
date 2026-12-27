import IxOS.Util.Grepn

/-!
# `IxOSTests.Util.GrepnTest` — Axiom Fences & Positive/Adversarial Tests for `ix-grepn`

1. Exact `#guard_msgs in #print axioms` fences for every public theorem in `IxOS.Util.Grepn`
   and for the shipped actor driver `IxOS.Util.Grepn.runStreamGrepnDyn`.
2. Positive and adversarial tests covering 1-indexed line numbering across non-matching lines,
   multi-digit line numbers (`10:`, `100:`, `500:`), empty input, empty needle (`""`), no-match
   streams, missing trailing newline (matching and non-matching), mid-needle 2-chunk and 3-chunk
   splits, > 4,093B multi-slab `sendPending` and `sendFlush` chunking, upstream `StreamMsg.err`
   propagation (`tag=709`), downstream `EPIPE` (`32`), and fail-closed `errInval` (`22`)
   rejection of non-`.pattern` configs and unexpected init events.
-/

set_option autoImplicit false

namespace IxOSTests.Util.GrepnTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Grepn

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Grepn.grepnPrefix_no_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnPrefix_no_newline

/-- info: 'IxOS.Util.Grepn.grepnFlushCarry_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnFlushCarry_nil

/-- info: 'IxOS.Util.Grepn.grepnFlushCarry_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnFlushCarry_match

/-- info: 'IxOS.Util.Grepn.grepnFlushCarry_nomatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnFlushCarry_nomatch

/-- info: 'IxOS.Util.Grepn.grepnAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnAll_nil

/-- info: 'IxOS.Util.Grepn.grepnStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnStepChunk_append

/-- info: 'IxOS.Util.Grepn.grepnAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnAll_append

/-- info: 'IxOS.Util.Grepn.grepnStepChunk_lineNo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnStepChunk_lineNo

/-- info: 'IxOS.Util.Grepn.grepnStepChunk_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnStepChunk_line

/-- info: 'IxOS.Util.Grepn.grepnAll_line_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnAll_line_match

/-- info: 'IxOS.Util.Grepn.grepnAll_line_nomatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnAll_line_nomatch

/-- info: 'IxOS.Util.Grepn.grepnStepChunkBounded_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnStepChunkBounded_eq_some

/-- info: 'IxOS.Util.Grepn.grepnStepChunkBounded_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnStepChunkBounded_append

/-- info: 'IxOS.Util.Grepn.grepnStepChunkBounded_none_of_long_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.grepnStepChunkBounded_none_of_long_line

/-- info: 'IxOS.Util.Grepn.runStreamGrepnDyn_invalid_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.runStreamGrepnDyn_invalid_file

/-- info: 'IxOS.Util.Grepn.runStreamGrepnDyn_invalid_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.runStreamGrepnDyn_invalid_pair

/-- info: 'IxOS.Util.Grepn.runStreamGrepnDyn_invalid_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.runStreamGrepnDyn_invalid_init

/-- info: 'IxOS.Util.Grepn.runStreamGrepnDyn_errNoMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.runStreamGrepnDyn_errNoMem

/-- info: 'IxOS.Util.Grepn.runStreamGrepnDyn_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.runStreamGrepnDyn_chunk_bounded

/-- info: 'IxOS.Util.Grepn.runStreamGrepnDyn_stream_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.runStreamGrepnDyn_stream_err

/-- info: 'IxOS.Util.Grepn.runStreamGrepnDyn_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.runStreamGrepnDyn_epipe

/-- info: 'IxOS.Util.Grepn.runStreamGrepnDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepn.runStreamGrepnDyn

/-! ## 2. Actor Simulator & Positive / Adversarial Test Suite -/

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"GREPN TEST FAILED: {name}"
  IO.println s!"  [PASS] {name}"

private def toBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def toBA (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private structure SimResult where
  exitCode   : Option UInt64
  emitted    : List StreamMsg
  logs       : List (UInt64 × UInt64 × UInt64)
  drainedAll : Bool

private def driveGrepn (fuel : Nat) (st : GrepnState) (ev : StreamActorEvent)
    (inbox : List StreamMsg) (emittedRev : List StreamMsg)
    (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
  match fuel with
  | 0 => { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
           drainedAll := inbox.isEmpty }
  | k + 1 =>
    match runStreamGrepnDyn st ev with
    | StreamActorStep.exit code =>
      { exitCode := some code, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }
    | StreamActorStep.recv 0 next =>
      match inbox with
      | [] =>
        { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
          drainedAll := true }
      | msg :: rest =>
        driveGrepn k next (StreamActorEvent.okObj msg 0) rest emittedRev logsRev
    | StreamActorStep.sendFrozen 1 msg next =>
      driveGrepn k next (StreamActorEvent.okWord 0) inbox (msg :: emittedRev) logsRev
    | StreamActorStep.log tag v0 v1 next =>
      driveGrepn k next (StreamActorEvent.okWord 0) inbox emittedRev ((tag, v0, v1) :: logsRev)
    | _ =>
      { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }

private def simGrepnStream (needleStr : String) (chunks : List ByteArray) : SimResult :=
  let totalBytes : UInt64 := chunks.foldl (fun acc c => acc + byteArrayLenU64 c) 0
  let totalChunks : UInt64 := listLenU64 chunks
  let rec mkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes totalChunks]
    | c :: rest => StreamMsg.chunk seq c :: mkMsgs (seq + 1) rest
  let inbox := mkMsgs 0 chunks
  driveGrepn 4096 GrepnState.init
    (StreamActorEvent.okCfg (StreamConfig.pattern needleStr) 0) inbox [] []

private def collectOutBytes (msgs : List StreamMsg) :
    Option (List UInt8 × UInt64 × UInt64) :=
  let rec go (acc : List UInt8) (seq : UInt64) :
      List StreamMsg → Option (List UInt8 × UInt64 × UInt64)
    | [] => none
    | [StreamMsg.eof totBytes totChunks] =>
      if totBytes == listLenU64 acc && totChunks == seq then
        some (acc, totBytes, totChunks)
      else none
    | StreamMsg.chunk s data :: rest =>
      if s == seq && data.size ≤ maxChunkBytes.toNat then
        go (acc ++ data.data.toList) (seq + 1) rest
      else none
    | _ => none
  go [] 0 msgs

private def isExit (step : StreamActorStep GrepnState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

def runTests : IO Unit := do
  -- 1. Core `grepnPrefix`, `grepnAll`, `grepnStepChunk`, `grepnFlushCarry` behavior
  check "ix-grepn prefix formatting for single-digit and multi-digit line numbers"
    (grepnPrefix 1 == toBytes "1:" &&
     grepnPrefix 9 == toBytes "9:" &&
     grepnPrefix 10 == toBytes "10:" &&
     grepnPrefix 105 == toBytes "105:")

  let sample := toBytes "alpha\nmatch one\ngamma\nmatch two\ndelta\n"
  check "ix-grepn skips non-matching lines while advancing 1-indexed line numbers"
    (grepnAll (toBytes "match") sample == toBytes "2:match one\n4:match two\n" &&
     grepnAll (toBytes "NO_MATCH") sample == [] &&
     (grepnStepChunk (toBytes "NO_MATCH") 1 [] sample).2.2 == 6)

  check "ix-grepn empty input emits [] for both non-empty and empty needle"
    (grepnAll (toBytes "match") [] == [] &&
     grepnAll [] [] == [] &&
     grepnFlushCarry [] 1 [] == [])

  let withEmptyLine := toBytes "first\n\nthird\n"
  check "ix-grepn empty needle matches every line including empty lines"
    (grepnAll [] withEmptyLine == toBytes "1:first\n2:\n3:third\n")

  -- 2. Missing trailing newline behavior (matching and non-matching)
  let tailMatch := toBytes "skip1\nhit2\nskip3\nhit4-partial"
  let tailNoMatch := toBytes "skip1\nhit2\nskip3\nmiss4-partial"
  let singlePartial := toBytes "only-hit-line"
  check "ix-grepn trailing partial line emitted with <lineNo>: iff matching"
    (grepnAll (toBytes "hit") tailMatch == toBytes "2:hit2\n4:hit4-partial" &&
     grepnAll (toBytes "hit") tailNoMatch == toBytes "2:hit2\n" &&
     grepnAll (toBytes "hit") singlePartial == toBytes "1:only-hit-line" &&
     grepnAll (toBytes "miss") singlePartial == [])

  -- 3. Multi-digit line number boundary (lines 1..12, matching lines 1, 9, 10, 12)
  let twelveLines := toBytes
    "hit-a\nb\nc\nd\ne\nf\ng\nh\nhit-i\nhit-j\nk\nhit-l\n"
  check "ix-grepn multi-digit line numbers across 9 -> 10 -> 12"
    (grepnAll (toBytes "hit") twelveLines ==
      toBytes "1:hit-a\n9:hit-i\n10:hit-j\n12:hit-l\n")

  -- 4. Mid-needle 2-chunk and 3-chunk splits
  let mixed := toBytes "alpha line\nIxOS needle one\nbeta line\nfinal needle"
  let c2a := mixed.take 19 -- splits right inside "needle"!
  let c2b := mixed.drop 19
  let (o21, k21, l21) := grepnStepChunk (toBytes "needle") 1 [] c2a
  let (o22, k22, l22) := grepnStepChunk (toBytes "needle") l21 k21 c2b
  let res2 := o21 ++ o22 ++ grepnFlushCarry (toBytes "needle") l22 k22

  let c3a := mixed.take 14
  let c3b := (mixed.drop 14).take 10
  let c3c := mixed.drop 24
  let (o31, k31, l31) := grepnStepChunk (toBytes "needle") 1 [] c3a
  let (o32, k32, l32) := grepnStepChunk (toBytes "needle") l31 k31 c3b
  let (o33, k33, l33) := grepnStepChunk (toBytes "needle") l32 k32 c3c
  let res3 := o31 ++ o32 ++ o33 ++ grepnFlushCarry (toBytes "needle") l33 k33

  check "ix-grepn mid-needle 2-chunk & 3-chunk splits match grepnAll identically"
    (res2 == grepnAll (toBytes "needle") mixed &&
     res3 == grepnAll (toBytes "needle") mixed &&
     res2 == toBytes "2:IxOS needle one\n4:final needle" &&
     l22 == 4 && l33 == 4)

  -- 5. Line-number wrap mod 2^64 consistency
  let (_, _, wrappedLineNo) :=
    grepnStepChunk (toBytes "x") (0xffffffffffffffff : UInt64) [] (toBytes "a\nb\n")
  check "ix-grepn lineNo wraps mod 2^64 on newline increments"
    (wrappedLineNo == 1)

  -- 6. Multi-slab > 4,093B streaming tests (`runStreamGrepnDyn` end-to-end)
  -- Build 500 lines (> 10 KiB across 3 chunks): 9 non-matching + 1 matching repeated 50 times
  let block10 :=
    repeatBytes 9 (toBytes "ordinary filler line\n") ++
    toBytes "TARGET line here!!!!\n"
  let big500 := repeatBytes 50 block10
  let bigChunks := splitChunks big500
  let simBig := simGrepnStream "TARGET" bigChunks
  let expectedBig := grepnAll (toBytes "TARGET") big500
  check "runStreamGrepnDyn 500-line > 10KiB 3-chunk stream numbers lines 10,20,...,500"
    (simBig.exitCode == some 0 &&
     simBig.drainedAll &&
     bigChunks.length == 3 &&
     match collectOutBytes simBig.emitted with
     | some (bs, totB, totC) =>
       bs == expectedBig &&
       totB == listLenU64 expectedBig &&
       simBig.logs == [(706, totB, totC)] &&
       listContains (toBytes "10:TARGET line here!!!!\n") bs &&
       listContains (toBytes "100:TARGET line here!!!!\n") bs &&
       listContains (toBytes "500:TARGET line here!!!!\n") bs
     | none => false)

  -- Long > 4,093B matching complete line tests `sendPending` multi-chunk splitting!
  let longBody := toBytes "HEAD-" ++ repeatBytes 5000 (toBytes "x") ++ toBytes "-TAIL"
  let longComplete := toBytes "skip\n" ++ longBody ++ toBytes "\nskip2\n"
  let simLongComplete := simGrepnStream "TAIL" (splitChunks longComplete)
  let expectedLongComplete := toBytes "2:" ++ longBody ++ toBytes "\n"
  check "runStreamGrepnDyn emits > 4,093B complete line via multi-chunk sendPending"
    (simLongComplete.exitCode == some 0 &&
     simLongComplete.drainedAll &&
     match collectOutBytes simLongComplete.emitted with
     | some (bs, totB, totC) =>
       bs == expectedLongComplete && totB == 5013 && totC == 2 &&
       simLongComplete.logs == [(706, 5013, 2)]
     | none => false)

  -- Long > 4,093B matching trailing partial line (no `\n`) tests `sendFlush` multi-chunk splitting!
  let longPartial := toBytes "skip\n" ++ longBody
  let simLongPartial := simGrepnStream "HEAD" (splitChunks longPartial)
  let expectedLongPartial := toBytes "2:" ++ longBody
  check "runStreamGrepnDyn flushes > 4,093B partial line via multi-chunk sendFlush"
    (simLongPartial.exitCode == some 0 &&
     simLongPartial.drainedAll &&
     match collectOutBytes simLongPartial.emitted with
     | some (bs, totB, totC) =>
       bs == expectedLongPartial && totB == 5012 && totC == 2 &&
       simLongPartial.logs == [(706, 5012, 2)]
     | none => false)

  -- 7. Actor end-to-end tests: empty stream, empty needle, no-match stream, 3-chunk split
  let simEmpty := simGrepnStream "foo" []
  let simEmptyNeedleEmpty := simGrepnStream "" []
  let simEmptyNeedle := simGrepnStream "" [toBA (toBytes "a\nb")]
  let simNoMatch := simGrepnStream "zzz" [toBA sample]
  let sim3 := simGrepnStream "needle" [toBA c3a, toBA c3b, toBA c3c]

  check "runStreamGrepnDyn empty stream emits eof(0,0) and logs tag=706(0,0)"
    (simEmpty.exitCode == some 0 && simEmpty.drainedAll &&
     simEmpty.logs == [(706, 0, 0)] &&
     simEmptyNeedleEmpty.exitCode == some 0 && simEmptyNeedleEmpty.logs == [(706, 0, 0)] &&
     match collectOutBytes simEmpty.emitted, collectOutBytes simEmptyNeedleEmpty.emitted with
     | some (bs1, 0, 0), some (bs2, 0, 0) => bs1 == [] && bs2 == []
     | _, _ => false)

  check "runStreamGrepnDyn empty needle numbers every line including trailing partial carry"
    (simEmptyNeedle.exitCode == some 0 && simEmptyNeedle.drainedAll &&
     match collectOutBytes simEmptyNeedle.emitted with
     | some (bs, totB, totC) =>
       bs == toBytes "1:a\n2:b" && totB == 7 && totC == 2 &&
       simEmptyNeedle.logs == [(706, 7, 2)]
     | none => false)

  check "runStreamGrepnDyn no-match stream emits eof(0,0) and logs tag=706(0,0)"
    (simNoMatch.exitCode == some 0 && simNoMatch.drainedAll &&
     simNoMatch.logs == [(706, 0, 0)] &&
     match collectOutBytes simNoMatch.emitted with
     | some (bs, 0, 0) => bs == []
     | _ => false)

  check "runStreamGrepnDyn 3-chunk mid-needle split matches exact bytes & tag=706 counts"
    (sim3.exitCode == some 0 && sim3.drainedAll &&
     match collectOutBytes sim3.emitted with
     | some (bs, totB, totC) =>
       bs == toBytes "2:IxOS needle one\n4:final needle" &&
       totB == 32 && totC == 2 &&
       sim3.logs == [(706, 32, 2)]
     | none => false)

  -- 8. Adversarial tests: non-pattern config, unexpected init event, upstream error, EPIPE
  check "runStreamGrepnDyn rejects non-pattern StreamConfig & unexpected init events with errInval (22)"
    (isExit (runStreamGrepnDyn GrepnState.init
       (StreamActorEvent.okCfg (StreamConfig.file "a.txt") 0)) errInval &&
     isExit (runStreamGrepnDyn GrepnState.init
       (StreamActorEvent.okCfg (StreamConfig.pair "a" "b") 0)) errInval &&
     isExit (runStreamGrepnDyn GrepnState.init StreamActorEvent.init) errInval &&
     isExit (runStreamGrepnDyn GrepnState.init (StreamActorEvent.okWord 0)) errInval &&
     isExit (runStreamGrepnDyn GrepnState.init (StreamActorEvent.err 1)) errInval)

  let simErr := driveGrepn 64 GrepnState.init
    (StreamActorEvent.okCfg (StreamConfig.pattern "hi") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "hi\n")), StreamMsg.err 13] [] []
  check "runStreamGrepnDyn propagates upstream StreamMsg.err 13, logs tag=709(13,0), exits 13"
    (simErr.exitCode == some 13 &&
     simErr.logs == [(709, 13, 0)] &&
     match simErr.emitted with
     | [StreamMsg.chunk 0 d, StreamMsg.err 13] => d.data.toList == toBytes "1:hi\n"
     | _ => false)

  check "runStreamGrepnDyn exits 32 on downstream EPIPE in waitIn, sendPending, sendFlush, afterEof"
    (isExit (runStreamGrepnDyn (GrepnState.waitIn [] 1 [] 0 0 0) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamGrepnDyn (GrepnState.sendPending [] 2 [] 0 [] 5 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamGrepnDyn (GrepnState.sendFlush [] 5 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamGrepnDyn (GrepnState.afterEof 5 1) (StreamActorEvent.err 32)) 32)

  -- 9. 1-byte chunk splits, NUL/binary bytes 0x00..0xFF, and bounded maxLineBytes (64 KiB) cap!
  let sim1B := simGrepnStream "needle" (mixed.map fun b => toBA [b])
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let simBin := simGrepnStream "A" (all256.map fun b => toBA [b])
  check "runStreamGrepnDyn handles 1-byte chunks & NUL/binary 0x00..0xFF verbatim"
    (sim1B.exitCode == some 0 && sim1B.drainedAll &&
     simBin.exitCode == some 0 && simBin.drainedAll &&
     match collectOutBytes sim1B.emitted, collectOutBytes simBin.emitted with
     | some (b1, 32, _), some (b2, _, _) =>
       b1 == toBytes "2:IxOS needle one\n4:final needle" &&
       b2 == grepnAll (toBytes "A") all256
     | _, _ => false)

  -- Exact boundary 65,536B (`maxLineBytes`) line succeeds; 65,537B without `\n` fails closed with errNoMem (12)!
  let chunk4k := ByteArray.mk (Array.replicate 4096 (97 : UInt8))
  let exact64kChunks : List ByteArray := List.replicate 16 chunk4k -- 16 * 4096 = 65,536B
  let over64kChunks : List ByteArray := exact64kChunks ++ [ByteArray.mk #[97]] -- 65,537B
  let simExact64k := simGrepnStream "a" exact64kChunks
  let simOver64k := simGrepnStream "a" over64kChunks
  check "runStreamGrepnDyn accepts exact maxLineBytes (65,536B) & rejects 65,537B with errNoMem (12)"
    (simExact64k.exitCode == some 0 && simExact64k.drainedAll &&
     (match collectOutBytes simExact64k.emitted with
      | some (bs, 65538, 17) => bs.length == 65538 && bs.take 2 == toBytes "1:"
      | _ => false) &&
     simOver64k.exitCode == some errNoMem &&
     simOver64k.logs == [(709, errNoMem, 0)] &&
     match simOver64k.emitted with
     | [StreamMsg.err e] => e == errNoMem
     | _ => false)

  IO.println "ALL IX-GREPN TESTS PASSED!"

end IxOSTests.Util.GrepnTest
