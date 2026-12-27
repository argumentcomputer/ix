import IxOS.Util.Replace

/-!
# `IxOSTests.Util.ReplaceTest` — Axiom Fences & Positive/Adversarial Tests for `ix-replace`

1. Exact `#guard_msgs in #print axioms` fences for EVERY public theorem in `IxOS.Util.Replace`
   and for the shipped actor driver `IxOS.Util.Replace.runStreamReplacePair`.
2. Positive and adversarial tests covering:
   - `stripPrefix`, `replaceLine`, `replaceStepChunk`, `replaceFlushCarry`, `replaceAll`, and
     `takeChunkSlice` algebraic edge cases,
   - non-overlapping leftmost-first semantics (`"aa" -> "b"` on `"aaa"`, `"aba" -> "X"` on
     `"ababa"`), non-recursive self-expanding replacement (`"a" -> "aa"`), deletion
     (`newStr = ""`), self-replacement identity (`old = repl`), no-match identity,
   - empty input, empty lines (`"\n\n"`), missing trailing newline (both matched and deleted
     to empty), pattern adjacent to `\n`,
   - arbitrary mid-pattern 2-chunk, 3-chunk, and 1-byte chunk splits (chunk-boundary
     invariance),
   - **truncation-free > 64-chunk (`> 262 KiB`) lazy expansion stress tests** in BOTH
     `sendPending` (`> 300 KiB`, 74 chunks from a single 3,001B input chunk) AND `sendFlush`
     (`> 270 KiB`, 67 chunks on an unterminated trailing carry), verifying ZERO truncation,
     `1 ≤ chunk.size ≤ 4,093`, sequential `seq`, and exact `eof`/`tag=710` accounting,
   - upstream `StreamMsg.err` propagation (`tag=709`), downstream `EPIPE` (`32`), and
     fail-closed `errInval` (`22`) rejection of empty `oldStr`, non-`.pair` configs, and
     unexpected startup events.
-/

set_option autoImplicit false

namespace IxOSTests.Util.ReplaceTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Replace

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Replace.stripPrefix_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.stripPrefix_some_iff

/-- info: 'IxOS.Util.Replace.replaceLine_nil_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceLine_nil_old

/-- info: 'IxOS.Util.Replace.replaceLine_nil_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceLine_nil_line

/-- info: 'IxOS.Util.Replace.replaceLine_cons_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceLine_cons_match

/-- info: 'IxOS.Util.Replace.replaceLine_cons_nomatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceLine_cons_nomatch

/-- info: 'IxOS.Util.Replace.replaceLine_no_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceLine_no_match

/-- info: 'IxOS.Util.Replace.replaceLine_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceLine_self

/-- info: 'IxOS.Util.Replace.replaceFlushCarry_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceFlushCarry_nil

/-- info: 'IxOS.Util.Replace.replaceFlushCarry_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceFlushCarry_eq

/-- info: 'IxOS.Util.Replace.replaceStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceStepChunk_append

/-- info: 'IxOS.Util.Replace.replaceAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceAll_append

/-- info: 'IxOS.Util.Replace.replaceAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceAll_nil

/-- info: 'IxOS.Util.Replace.replaceAll_nil_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceAll_nil_old

/-- info: 'IxOS.Util.Replace.replaceAll_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceAll_self

/-- info: 'IxOS.Util.Replace.replaceStepChunk_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceStepChunk_line

/-- info: 'IxOS.Util.Replace.replaceAll_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceAll_line

/-- info: 'IxOS.Util.Replace.replaceStepChunkBounded_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceStepChunkBounded_eq_some

/-- info: 'IxOS.Util.Replace.replaceStepChunkBounded_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceStepChunkBounded_append

/-- info: 'IxOS.Util.Replace.replaceStepChunkBounded_none_of_long_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.replaceStepChunkBounded_none_of_long_line

/-- info: 'IxOS.Util.Replace.runStreamReplacePair_empty_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.runStreamReplacePair_empty_old

/-- info: 'IxOS.Util.Replace.runStreamReplacePair_invalid_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.runStreamReplacePair_invalid_file

/-- info: 'IxOS.Util.Replace.runStreamReplacePair_invalid_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.runStreamReplacePair_invalid_pattern

/-- info: 'IxOS.Util.Replace.runStreamReplacePair_invalid_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.runStreamReplacePair_invalid_init

/-- info: 'IxOS.Util.Replace.runStreamReplacePair_errNoMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.runStreamReplacePair_errNoMem

/-- info: 'IxOS.Util.Replace.runStreamReplacePair_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.runStreamReplacePair_chunk_bounded

/-- info: 'IxOS.Util.Replace.runStreamReplacePair_stream_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.runStreamReplacePair_stream_err

/-- info: 'IxOS.Util.Replace.runStreamReplacePair_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.runStreamReplacePair_epipe

/-- info: 'IxOS.Util.Replace.runStreamReplacePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Replace.runStreamReplacePair

/-! ## 2. Actor Simulator & Positive / Adversarial Test Suite -/

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"REPLACE TEST FAILED: {name}"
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

private def driveReplace (fuel : Nat) (st : ReplaceState) (ev : StreamActorEvent)
    (inbox : List StreamMsg) (emittedRev : List StreamMsg)
    (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
  match fuel with
  | 0 => { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
           drainedAll := inbox.isEmpty }
  | k + 1 =>
    match runStreamReplacePair st ev with
    | StreamActorStep.exit code =>
      { exitCode := some code, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }
    | StreamActorStep.recv 0 next =>
      match inbox with
      | [] =>
        { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
          drainedAll := true }
      | msg :: rest =>
        driveReplace k next (StreamActorEvent.okObj msg 0) rest emittedRev logsRev
    | StreamActorStep.sendFrozen 1 msg next =>
      driveReplace k next (StreamActorEvent.okWord 0) inbox (msg :: emittedRev) logsRev
    | StreamActorStep.log tag v0 v1 next =>
      driveReplace k next (StreamActorEvent.okWord 0) inbox emittedRev ((tag, v0, v1) :: logsRev)
    | _ =>
      { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }

private def simReplaceStream (oldStr newStr : String) (chunks : List ByteArray)
    (fuel : Nat := 4096) : SimResult :=
  let totalBytes : UInt64 := chunks.foldl (fun acc c => acc + byteArrayLenU64 c) 0
  let totalChunks : UInt64 := listLenU64 chunks
  let rec mkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes totalChunks]
    | c :: rest => StreamMsg.chunk seq c :: mkMsgs (seq + 1) rest
  let inbox := mkMsgs 0 chunks
  driveReplace fuel ReplaceState.init
    (StreamActorEvent.okCfg (StreamConfig.pair oldStr newStr) 0) inbox [] []

private def collectOutBytes (msgs : List StreamMsg) :
    Option (List UInt8 × UInt64 × UInt64) :=
  let rec go (accRev : List UInt8) (seq : UInt64) :
      List StreamMsg → Option (List UInt8 × UInt64 × UInt64)
    | [] => none
    | [StreamMsg.eof totBytes totChunks] =>
      let acc := revAcc [] accRev
      if totBytes == listLenU64 acc && totChunks == seq then
        some (acc, totBytes, totChunks)
      else none
    | StreamMsg.chunk s data :: rest =>
      if s == seq && 1 ≤ data.size && data.size ≤ maxChunkBytes.toNat then
        go (revAcc accRev data.data.toList) (seq + 1) rest
      else none
    | _ => none
  go [] 0 msgs

private def isExit (step : StreamActorStep ReplaceState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

def runTests : IO Unit := do
  -- 1. Pure `stripPrefix`, `replaceLine`, `takeChunkSlice` edge cases
  check "ix-replace stripPrefix exact prefix match and mismatch cases"
    (stripPrefix [] (toBytes "abc") == some (toBytes "abc") &&
     stripPrefix (toBytes "ab") (toBytes "abcd") == some (toBytes "cd") &&
     stripPrefix (toBytes "abcd") (toBytes "ab") == none &&
     stripPrefix (toBytes "ax") (toBytes "ab") == none &&
     stripPrefix [] [] == some [])

  check "ix-replace replaceLine handles empty old fallback, empty line, deletion, self-replace"
    (replaceLine [] (toBytes "X") (toBytes "abc") == toBytes "abc" &&
     replaceLine (toBytes "foo") (toBytes "bar") [] == [] &&
     replaceLine (toBytes "foo") [] (toBytes "xfooyfooz") == toBytes "xyz" &&
     replaceLine (toBytes "foo") (toBytes "foo") (toBytes "afoobfoo") == toBytes "afoobfoo" &&
     replaceLine (toBytes "zzz") (toBytes "bar") (toBytes "hello world") == toBytes "hello world")

  check "ix-replace replaceLine is leftmost-first non-overlapping & non-recursive"
    (replaceLine (toBytes "aa") (toBytes "b") (toBytes "aaa") == toBytes "ba" &&
     replaceLine (toBytes "aa") (toBytes "b") (toBytes "aaaa") == toBytes "bb" &&
     replaceLine (toBytes "aa") (toBytes "b") (toBytes "aaaaa") == toBytes "bba" &&
     replaceLine (toBytes "aba") (toBytes "X") (toBytes "ababa") == toBytes "Xba" &&
     replaceLine (toBytes "a") (toBytes "aa") (toBytes "aaa") == toBytes "aaaaaa" &&
     replaceLine (toBytes "abc") (toBytes "Z") (toBytes "ababc") == toBytes "abZ")

  check "ix-replace splitBytesSlice slices cleanly without truncation"
    (splitBytesSlice 4 [1, 2, 3] == ([1, 2, 3], []) &&
     splitBytesSlice 3 [1, 2, 3] == ([1, 2, 3], []) &&
     splitBytesSlice 2 [1, 2, 3, 4, 5] == ([1, 2], [3, 4, 5]) &&
     splitBytesSlice 0 [1, 2] == ([], [1, 2]) &&
     splitBytesSlice 5 [] == ([], []))

  -- 2. Line-oriented streaming behavior: `\n` preservation, empty lines, partial EOF carry
  let multiLine := toBytes "foo\nbar foo\n\nfoofoo\nend foo"
  check "ix-replace replaceAll preserves newlines, empty lines, and replaces trailing partial line"
    (replaceAll (toBytes "foo") (toBytes "QUX") multiLine ==
       toBytes "QUX\nbar QUX\n\nQUXQUX\nend QUX" &&
     replaceAll (toBytes "foo") [] multiLine ==
       toBytes "\nbar \n\n\nend " &&
     replaceAll (toBytes "foo") (toBytes "foo") multiLine == multiLine &&
     replaceAll (toBytes "foo") (toBytes "QUX") [] == [])

  -- 3. Chunk-boundary invariance across mid-pattern 2-chunk, 3-chunk, and 1-byte splits
  let sample := toBytes "alpha foo one\nfoofoo\nbeta foo-bar\nfinal foo"
  let c2a := sample.take 7  -- splits right inside "foo"!
  let c2b := sample.drop 7
  let (o21, k21) := replaceStepChunk (toBytes "foo") (toBytes "REPL") [] c2a
  let (o22, k22) := replaceStepChunk (toBytes "foo") (toBytes "REPL") k21 c2b
  let res2 := o21 ++ o22 ++ replaceFlushCarry (toBytes "foo") (toBytes "REPL") k22

  let c3a := sample.take 7
  let c3b := (sample.drop 7).take 9
  let c3c := sample.drop 16
  let (o31, k31) := replaceStepChunk (toBytes "foo") (toBytes "REPL") [] c3a
  let (o32, k32) := replaceStepChunk (toBytes "foo") (toBytes "REPL") k31 c3b
  let (o33, k33) := replaceStepChunk (toBytes "foo") (toBytes "REPL") k32 c3c
  let res3 := o31 ++ o32 ++ o33 ++ replaceFlushCarry (toBytes "foo") (toBytes "REPL") k33

  -- Byte-by-byte 1B chunking across the entire stream
  let (o1, k1) := sample.foldl
    (fun (accOut, carry) b =>
      let (o, c') := replaceStepChunk (toBytes "foo") (toBytes "REPL") carry [b]
      (accOut ++ o, c'))
    ([], [])
  let res1 := o1 ++ replaceFlushCarry (toBytes "foo") (toBytes "REPL") k1
  let expectedSample := toBytes "alpha REPL one\nREPLREPL\nbeta REPL-bar\nfinal REPL"

  check "ix-replace 2-chunk, 3-chunk & 1-byte mid-pattern splits match replaceAll identically"
    (res2 == replaceAll (toBytes "foo") (toBytes "REPL") sample &&
     res3 == replaceAll (toBytes "foo") (toBytes "REPL") sample &&
     res1 == replaceAll (toBytes "foo") (toBytes "REPL") sample &&
     res2 == expectedSample)

  -- 4. Binary / non-ASCII byte lists in pattern and replacement
  let binIn : List UInt8 := [0x00, 0x80, 0xFF, 0x41, 10, 0x80, 0xFF]
  check "ix-replace handles raw non-ASCII and NUL bytes verbatim"
    (replaceAll [0x80, 0xFF] [0xFE] binIn == [0x00, 0xFE, 0x41, 10, 0xFE])

  -- 5. Actor driver positive tests: empty stream, deletion to empty, mid-pattern multi-chunk
  let simEmpty := simReplaceStream "foo" "bar" []
  check "runStreamReplacePair empty stream emits eof(0,0) and logs tag=710(0,0)"
    (simEmpty.exitCode == some 0 && simEmpty.drainedAll &&
     simEmpty.logs == [(710, 0, 0)] &&
     match collectOutBytes simEmpty.emitted with
     | some (bs, 0, 0) => bs == []
     | _ => false)

  let simDelAll := simReplaceStream "foo" "" [toBA (toBytes "fo"), toBA (toBytes "o")]
  check "runStreamReplacePair deletion reducing partial line to empty emits eof(0,0), zero empty chunks"
    (simDelAll.exitCode == some 0 && simDelAll.drainedAll &&
     simDelAll.logs == [(710, 0, 0)] &&
     match collectOutBytes simDelAll.emitted with
     | some (bs, 0, 0) => bs == []
     | _ => false)

  let simSplit3 := simReplaceStream "foo" "REPL" [toBA c3a, toBA c3b, toBA c3c]
  check "runStreamReplacePair 3-chunk mid-pattern split emits exact bytes & tag=710 counts"
    (simSplit3.exitCode == some 0 && simSplit3.drainedAll &&
     match collectOutBytes simSplit3.emitted with
     | some (bs, totB, totC) =>
       bs == expectedSample &&
       totB == listLenU64 expectedSample &&
       simSplit3.logs == [(710, totB, totC)]
     | none => false)

  -- Multi-chunk line with no `\n` in chunks 0..1 and `\n` in chunk 2
  let simCarrySpan := simReplaceStream "abc" "12345"
    [toBA (toBytes "hello a"), toBA (toBytes "b"), toBA (toBytes "c world\n")]
  check "runStreamReplacePair buffers multi-chunk line carry across empty-emit intermediate chunks"
    (simCarrySpan.exitCode == some 0 && simCarrySpan.drainedAll &&
     match collectOutBytes simCarrySpan.emitted with
     | some (bs, totB, totC) =>
       bs == toBytes "hello 12345 world\n" && totB == 18 && totC == 1 &&
       simCarrySpan.logs == [(710, 18, 1)]
     | none => false)

  -- 6. TRUNCATION-FREE > 64-CHUNK (> 262 KiB) EXPANSION STRESS TESTS!
  -- 6a. `sendPending`: single 3,001B input chunk ("aaa...a\n") with 100x expansion ("a" -> 100 'X's)
  --     yields 300,001 bytes = 74 chunks (exceeding `Fs.splitChunks`'s 64-chunk = 261,952B cap!).
  let repl100Str : String := String.ofList (List.replicate 100 'X')
  let in3000Nl : List UInt8 := repeatBytes 3000 (toBytes "a") ++ [10]
  let expected300k : List UInt8 := repeatBytes 300000 (toBytes "X") ++ [10]
  let simExpandPending := simReplaceStream "a" repl100Str [toBA in3000Nl]
  check "runStreamReplacePair 100x expansion in sendPending emits 300,001B across 74 chunks (ZERO 64-chunk truncation!)"
    (simExpandPending.exitCode == some 0 && simExpandPending.drainedAll &&
     match collectOutBytes simExpandPending.emitted with
     | some (bs, totB, totC) =>
       totB == 300001 && totC == 74 &&
       bs == expected300k &&
       simExpandPending.logs == [(710, 300001, 74)]
     | none => false)

  -- 6b. `sendFlush`: single 2,700B unterminated chunk ("aaa...a", NO `\n`) with 100x expansion
  --     flushes 270,000 bytes = 66 chunks at EOF (also exceeding 64 chunks!).
  let in2700NoNl : List UInt8 := repeatBytes 2700 (toBytes "a")
  let expected270k : List UInt8 := repeatBytes 270000 (toBytes "X")
  let simExpandFlush := simReplaceStream "a" repl100Str [toBA in2700NoNl]
  check "runStreamReplacePair 100x expansion in sendFlush emits 270,000B across 66 chunks (ZERO 64-chunk truncation!)"
    (simExpandFlush.exitCode == some 0 && simExpandFlush.drainedAll &&
     match collectOutBytes simExpandFlush.emitted with
     | some (bs, totB, totC) =>
       totB == 270000 && totC == 66 &&
       bs == expected270k &&
       simExpandFlush.logs == [(710, 270000, 66)]
     | none => false)

  -- 7. Adversarial tests: empty oldStr, non-pair configs, unexpected init events, err, EPIPE
  check "runStreamReplacePair rejects empty oldStr, non-pair configs, and unexpected init events with errInval (22)"
    (isExit (runStreamReplacePair ReplaceState.init
       (StreamActorEvent.okCfg (StreamConfig.pair "" "x") 0)) errInval &&
     isExit (runStreamReplacePair ReplaceState.init
       (StreamActorEvent.okCfg (StreamConfig.pair "" "") 0)) errInval &&
     isExit (runStreamReplacePair ReplaceState.init
       (StreamActorEvent.okCfg (StreamConfig.file "a.txt") 0)) errInval &&
     isExit (runStreamReplacePair ReplaceState.init
       (StreamActorEvent.okCfg (StreamConfig.pattern "foo") 0)) errInval &&
     isExit (runStreamReplacePair ReplaceState.init StreamActorEvent.init) errInval &&
     isExit (runStreamReplacePair ReplaceState.init (StreamActorEvent.okWord 0)) errInval &&
     isExit (runStreamReplacePair ReplaceState.init (StreamActorEvent.err 1)) errInval)

  let simErr := driveReplace 64 ReplaceState.init
    (StreamActorEvent.okCfg (StreamConfig.pair "hi" "HEY") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "hi\n")), StreamMsg.err 13] [] []
  check "runStreamReplacePair propagates upstream StreamMsg.err 13, logs tag=709(13,0), exits 13"
    (simErr.exitCode == some 13 &&
     simErr.logs == [(709, 13, 0)] &&
     match simErr.emitted with
     | [StreamMsg.chunk 0 d, StreamMsg.err 13] => d.data.toList == toBytes "HEY\n"
     | _ => false)

  let simErrImmediate := driveReplace 64 ReplaceState.init
    (StreamActorEvent.okCfg (StreamConfig.pair "hi" "HEY") 0)
    [StreamMsg.err 2] [] []
  check "runStreamReplacePair propagates immediate upstream StreamMsg.err 2, logs tag=709(2,0), exits 2"
    (simErrImmediate.exitCode == some 2 &&
     simErrImmediate.logs == [(709, 2, 0)] &&
     match simErrImmediate.emitted with
     | [StreamMsg.err 2] => true
     | _ => false)

  check "runStreamReplacePair exits 32 on downstream EPIPE in waitIn, sendPending, sendFlush, afterEof"
    (isExit (runStreamReplacePair (ReplaceState.waitIn [97] [98] [] 0 0 0) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamReplacePair (ReplaceState.sendPending [97] [98] [] 0 [] 5 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamReplacePair (ReplaceState.sendFlush [] 5 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamReplacePair (ReplaceState.afterEof 5 1) (StreamActorEvent.err 32)) 32)

  -- 8. Actor 1-byte chunks, NUL/binary 0x00..0xFF, and bounded maxLineBytes (64 KiB) cap!
  let sim1B := simReplaceStream "foo" "REPL" (sample.map fun b => toBA [b])
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let simBin := simReplaceStream "A" "ZZ" (all256.map fun b => toBA [b])
  check "runStreamReplacePair handles 1-byte chunks & NUL/binary 0x00..0xFF verbatim"
    (sim1B.exitCode == some 0 && sim1B.drainedAll &&
     simBin.exitCode == some 0 && simBin.drainedAll &&
     match collectOutBytes sim1B.emitted, collectOutBytes simBin.emitted with
     | some (b1, _, _), some (b2, _, _) =>
       b1 == expectedSample && b2 == replaceAll (toBytes "A") (toBytes "ZZ") all256
     | _, _ => false)

  let chunk4k := ByteArray.mk (Array.replicate 4096 (97 : UInt8))
  let exact64kChunks : List ByteArray := List.replicate 16 chunk4k -- 65,536B
  let over64kChunks : List ByteArray := exact64kChunks ++ [ByteArray.mk #[97]] -- 65,537B
  let simExact64k := simReplaceStream "b" "c" exact64kChunks
  let simOver64k := simReplaceStream "b" "c" over64kChunks
  check "runStreamReplacePair accepts exact maxLineBytes (65,536B) & rejects 65,537B with errNoMem (12)"
    (simExact64k.exitCode == some 0 && simExact64k.drainedAll &&
     (match collectOutBytes simExact64k.emitted with
      | some (bs, 65536, 17) => bs.length == 65536 && bs.all (· == 97)
      | _ => false) &&
     simOver64k.exitCode == some errNoMem &&
     simOver64k.logs == [(709, errNoMem, 0)] &&
     match simOver64k.emitted with
     | [StreamMsg.err e] => e == errNoMem
     | _ => false)

  IO.println "ALL IX-REPLACE TESTS PASSED!"

end IxOSTests.Util.ReplaceTest
