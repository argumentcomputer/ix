import IxOS.Util.Lines

/-!
# `IxOSTests.Util.LinesTest` — Axiom Fences & Positive/Adversarial Tests for `ix-lines`

1. Exact `#guard_msgs in #print axioms` fences for every public theorem in `IxOS.Util.Lines`
   and for the executed actor driver `IxOS.Util.Lines.runStreamLinesPair`.
2. Positive and adversarial tests covering:
   - 1-indexed single-line and multi-line ranges, `start > end` empty-range zero-alloc draining,
     `start > totalLines`, `end > totalLines`, empty input, missing trailing newline, empty lines
   - Carry-free mid-line 2-chunk & 3-chunk splits and immediate chunk-by-chunk emission of
     multi-chunk `> 4,093B` lines (both `\n`-terminated and trailing partial without `\n`)
   - Defensive oversized incoming chunk (`> 4,093B`) lazy multi-slab slicing via `nextChunkSlice`
   - Overflow-checked `parseLineBoundStr`: adversarial rejection of `2^63`, `2^64`, `2^64 + 1`,
     huge decimals, `0`, `"0000"`, non-digits, plus positive boundary tests for `2^63 - 1`
     (`"9223372036854775807"`) and leading zeros (`"0000000000000000000002"`)
   - Upstream `StreamMsg.err` propagation (both in-range and past-end) and downstream `EPIPE` (`32`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.LinesTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Lines

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Lines.parseLineBoundBytes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.parseLineBoundBytes_nil

/-- info: 'IxOS.Util.Lines.parseLineBoundBytes_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.parseLineBoundBytes_bounds

/-- info: 'IxOS.Util.Lines.parseLineBoundStr_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.parseLineBoundStr_bounds

/-- info: 'IxOS.Util.Lines.nextChunkSlice_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.nextChunkSlice_append

/-- info: 'IxOS.Util.Lines.nextChunkSlice_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.nextChunkSlice_size_le

/-- info: 'IxOS.Util.Lines.nextChunkSlice_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.nextChunkSlice_progress

/-- info: 'IxOS.Util.Lines.linesStepChunk_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesStepChunk_done

/-- info: 'IxOS.Util.Lines.linesStepChunk_past_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesStepChunk_past_end

/-- info: 'IxOS.Util.Lines.linesStepChunk_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesStepChunk_length_le

/-- info: 'IxOS.Util.Lines.linesAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesAll_nil

/-- info: 'IxOS.Util.Lines.linesAll_gt_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesAll_gt_empty

/-- info: 'IxOS.Util.Lines.linesAll_gt_empty_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesAll_gt_empty_of_lt

/-- info: 'IxOS.Util.Lines.linesStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesStepChunk_append

/-- info: 'IxOS.Util.Lines.linesAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesAll_append

/-- info: 'IxOS.Util.Lines.allLines_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.allLines_flatten

/-- info: 'IxOS.Util.Lines.linesAll_eq_sliceLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesAll_eq_sliceLines

/-- info: 'IxOS.Util.Lines.linesAll_eq_sliceLines_of_parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesAll_eq_sliceLines_of_parsed

/-- info: 'IxOS.Util.Lines.linesAll_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesAll_isSlice

/-- info: 'IxOS.Util.Lines.linesAll_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesAll_length_le

/-- info: 'IxOS.Util.Lines.linesAll_full_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.linesAll_full_range

/-- info: 'IxOS.Util.Lines.runStreamLinesPair_invalid_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.runStreamLinesPair_invalid_start

/-- info: 'IxOS.Util.Lines.runStreamLinesPair_invalid_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.runStreamLinesPair_invalid_end

/-- info: 'IxOS.Util.Lines.runStreamLinesPair_non_pair_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.runStreamLinesPair_non_pair_cfg

/-- info: 'IxOS.Util.Lines.runStreamLinesPair_drain_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.runStreamLinesPair_drain_done

/-- info: 'IxOS.Util.Lines.runStreamLinesPair_drain_past_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.runStreamLinesPair_drain_past_end

/-- info: 'IxOS.Util.Lines.runStreamLinesPair_drain_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.runStreamLinesPair_drain_gt

/-- info: 'IxOS.Util.Lines.runStreamLinesPair_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.runStreamLinesPair_chunk_bounded

/-- info: 'IxOS.Util.Lines.runStreamLinesPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lines.runStreamLinesPair

/-! ## 2. Actor Simulator & Test Helpers -/

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"LINES TEST FAILED: {name}"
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

private def driveLines (fuel : Nat) (st : LinesState) (ev : StreamActorEvent)
    (inbox : List StreamMsg) (emittedRev : List StreamMsg)
    (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
  match fuel with
  | 0 => { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
           drainedAll := inbox.isEmpty }
  | k + 1 =>
    match runStreamLinesPair st ev with
    | StreamActorStep.exit code =>
      { exitCode := some code, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }
    | StreamActorStep.recv 0 next =>
      match inbox with
      | [] =>
        { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
          drainedAll := true }
      | msg :: rest =>
        driveLines k next (StreamActorEvent.okObj msg 0) rest emittedRev logsRev
    | StreamActorStep.sendFrozen 1 msg next =>
      driveLines k next (StreamActorEvent.okWord 0) inbox (msg :: emittedRev) logsRev
    | StreamActorStep.log tag v0 v1 next =>
      driveLines k next (StreamActorEvent.okWord 0) inbox emittedRev ((tag, v0, v1) :: logsRev)
    | _ =>
      { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }

private def simLinesStream (startStr endStr : String) (chunks : List ByteArray) : SimResult :=
  let totalBytes : UInt64 := chunks.foldl (fun acc c => acc + byteArrayLenU64 c) 0
  let totalChunks : UInt64 := listLenU64 chunks
  let rec mkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes totalChunks]
    | c :: rest => StreamMsg.chunk seq c :: mkMsgs (seq + 1) rest
  let inbox := mkMsgs 0 chunks
  driveLines 4096 LinesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair startStr endStr) 0) inbox [] []

private def collectOutBytes (msgs : List StreamMsg) :
    Option (List UInt8 × List Nat × UInt64 × UInt64) :=
  let rec go (acc : List UInt8) (sizesRev : List Nat) (seq : UInt64) :
      List StreamMsg → Option (List UInt8 × List Nat × UInt64 × UInt64)
    | [] => none
    | [StreamMsg.eof totBytes totChunks] =>
      if totBytes == listLenU64 acc && totChunks == seq then
        some (acc, sizesRev.reverse, totBytes, totChunks)
      else none
    | StreamMsg.chunk s data :: rest =>
      if s == seq && data.size ≤ maxChunkBytes.toNat then
        go (acc ++ data.data.toList) (data.size :: sizesRev) (seq + 1) rest
      else none
    | _ => none
  go [] [] 0 msgs

private def isExit (step : StreamActorStep LinesState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  -- 1. Core `linesAll` / `linesStepChunk` positive & edge cases
  let sample := toBytes "L1\nL2\nL3\nL4\nL5\n"
  check "ix-lines single-line & multi-line 1-indexed inclusive slices on \\n-terminated stream"
    (linesAll 1 1 sample == toBytes "L1\n" &&
     linesAll 3 3 sample == toBytes "L3\n" &&
     linesAll 5 5 sample == toBytes "L5\n" &&
     linesAll 2 4 sample == toBytes "L2\nL3\nL4\n" &&
     linesAll 1 5 sample == sample &&
     linesAll 1 99 sample == sample &&
     linesAll 4 99 sample == toBytes "L4\nL5\n" &&
     linesAll 6 10 sample == [])

  check "ix-lines start > end returns [] and empty input returns []"
    (linesAll 5 2 sample == [] &&
     linesAll 2 1 sample == [] &&
     linesAll 1 1 [] == [] &&
     linesAll 1 5 [] == [] &&
     linesAll 5 2 [] == [] &&
     linesStepChunk 2 3 4 sample == ([], 4))

  -- 2. Missing trailing newline & empty lines (`\n\n\n`)
  let noNl := toBytes "alpha\nbeta\ngamma"
  let soloNoNl := toBytes "only-partial-line"
  let emptyLines := toBytes "\n\n\n"
  check "ix-lines handles trailing partial line without \\n and empty lines accurately"
    (linesAll 1 1 noNl == toBytes "alpha\n" &&
     linesAll 2 2 noNl == toBytes "beta\n" &&
     linesAll 3 3 noNl == toBytes "gamma" &&
     linesAll 2 3 noNl == toBytes "beta\ngamma" &&
     linesAll 2 10 noNl == toBytes "beta\ngamma" &&
     linesAll 1 2 noNl == toBytes "alpha\nbeta\n" &&
     linesAll 4 5 noNl == [] &&
     linesAll 1 1 soloNoNl == soloNoNl &&
     linesAll 1 5 soloNoNl == soloNoNl &&
     linesAll 2 5 soloNoNl == [] &&
     linesAll 2 3 emptyLines == toBytes "\n\n" &&
     linesAll 1 3 emptyLines == emptyLines)

  -- 3. Carry-free mid-line 2-chunk & 3-chunk splits
  let splitInput := toBytes "first line\nsecond line\nthird line\nfourth partial"
  let c2a := splitInput.take 14 -- splits inside "second line"
  let c2b := splitInput.drop 14
  let (o21, l21) := linesStepChunk 2 3 1 c2a
  let (o22, l22) := linesStepChunk 2 3 l21 c2b

  let c3a := splitInput.take 5          -- splits inside "first" (before startLine=2)
  let c3b := (splitInput.drop 5).take 14 -- " line\nsecond l"
  let c3c := splitInput.drop 19          -- "ine\nthird line\nfourth partial"
  let (o31, l31) := linesStepChunk 2 4 1 c3a
  let (o32, l32) := linesStepChunk 2 4 l31 c3b
  let (o33, _)   := linesStepChunk 2 4 l32 c3c

  let (p31, pl31) := linesStepChunk 2 3 1 c3a
  let (p32, pl32) := linesStepChunk 2 3 pl31 c3b
  let (p33, pl33) := linesStepChunk 2 3 pl32 c3c

  check "ix-lines carry-free 2-chunk & 3-chunk mid-line splits emit immediately and match linesAll"
    (o21 == toBytes "sec" && -- emitted immediately on chunk 1 before seeing `\n`!
     o21 ++ o22 == linesAll 2 3 splitInput &&
     o21 ++ o22 == toBytes "second line\nthird line\n" &&
     l22 == 0 &&
     o31 == [] && l31 == 1 &&
     o32 == toBytes "second l" &&
     o31 ++ o32 ++ o33 == linesAll 2 4 splitInput &&
     o31 ++ o32 ++ o33 == toBytes "second line\nthird line\nfourth partial" &&
     p31 ++ p32 ++ p33 == linesAll 2 3 splitInput &&
     pl33 == 0)

  -- 4. Multi-slab > 4,093B streaming tests (`runStreamLinesPair` end-to-end)
  let pat := toBytes "IxOS PF_R chunk 42!\n" -- 20 bytes/line
  let bigBytes := repeatBytes 500 pat       -- 10,000 bytes (500 lines, 3 input slabs)
  let bigChunks := splitChunks bigBytes
  let simMid := simLinesStream "10" "25" bigChunks -- 16 lines = 320 bytes
  let expectedMid := repeatBytes 16 pat
  check "runStreamLinesPair 10..25 on 10,000B 3-chunk stream emits 320B and drains all upstream chunks"
    (simMid.exitCode == some 0 &&
     simMid.drainedAll &&
     match collectOutBytes simMid.emitted with
     | some (bs, sizes, totB, totC) =>
       bs == expectedMid && sizes == [320] && totB == 320 && totC == 1 &&
       simMid.logs == [(705, 320, 1)]
     | none => false)

  -- Multi-chunk > 4,093B `\n`-terminated line (3 incoming slabs) emits immediately chunk-by-chunk
  -- with ZERO cross-chunk carry buffering!
  let hugePre := repeatBytes 4500 (toBytes "a") ++ toBytes "\n"
  let hugeMid := repeatBytes 5000 (toBytes "b") ++ toBytes "\n"
  let hugePost := repeatBytes 4500 (toBytes "c") ++ toBytes "\n"
  let hugeStream := hugePre ++ hugeMid ++ hugePost
  let hugeChunks := splitChunks hugeStream
  let simHugeMid := simLinesStream "2" "2" hugeChunks
  -- Verify immediate emission on the first chunk that crosses into line 2 (before `\n` arrives!):
  let stepOnChunk1 :=
    match hugeChunks with
    | [ch0, ch1, _, _] =>
      let (_, ln1) := linesStepChunk 2 2 1 ch0.data.toList
      match runStreamLinesPair (LinesState.waitIn 2 2 ln1 0 0)
          (StreamActorEvent.okObj (StreamMsg.chunk 1 ch1) 0) with
      | StreamActorStep.sendFrozen 1 (StreamMsg.chunk 0 firstOut)
          (LinesState.sendPending 2 2 2 [] _ 1) =>
        firstOut.size > 0 && firstOut.size ≤ maxChunkBytes.toNat
      | _ => false
    | _ => false
  check "runStreamLinesPair streams >4,093B \\n-terminated line immediately chunk-by-chunk (0 carry)"
    (stepOnChunk1 &&
     simHugeMid.exitCode == some 0 &&
     simHugeMid.drainedAll &&
     match collectOutBytes simHugeMid.emitted with
     | some (bs, sizes, totB, totC) =>
       bs == hugeMid && sizes.all (· ≤ maxChunkBytes.toNat) &&
       totB == 5001 && totC == 2 &&
       simHugeMid.logs == [(705, 5001, 2)]
     | none => false)

  -- Multi-chunk > 4,093B trailing partial line without `\n`: emitted immediately chunk-by-chunk,
  -- and `eof` emits `StreamMsg.eof` directly with zero flush!
  let hugePartial := toBytes "skip-me\n" ++ repeatBytes 5000 (toBytes "z")
  let simHugePartial := simLinesStream "2" "2" (splitChunks hugePartial)
  check "runStreamLinesPair streams >4,093B partial line without \\n immediately (0 carry flush)"
    (simHugePartial.exitCode == some 0 &&
     simHugePartial.drainedAll &&
     match collectOutBytes simHugePartial.emitted with
     | some (bs, sizes, totB, totC) =>
       bs == repeatBytes 5000 (toBytes "z") && sizes == [4085, 915] &&
       sizes.all (· ≤ maxChunkBytes.toNat) &&
       totB == 5000 && totC == 2 &&
       simHugePartial.logs == [(705, 5000, 2)]
     | none => false)

  -- Defensive oversized single incoming chunk (> 4,093B, e.g. 9,000B) lazily sliced via `nextChunkSlice`
  let oversized := repeatBytes 9000 (toBytes "q")
  let simOversized := simLinesStream "1" "1" [toBA oversized]
  check "runStreamLinesPair lazily slices defensive 9,000B single chunk into [4093, 4093, 814]"
    (simOversized.exitCode == some 0 &&
     simOversized.drainedAll &&
     match collectOutBytes simOversized.emitted with
     | some (bs, sizes, totB, totC) =>
       bs == oversized && sizes == [4093, 4093, 814] &&
       totB == 9000 && totC == 3 &&
       simOversized.logs == [(705, 9000, 3)]
     | none => false)

  -- 5. Positive boundary tests: `2^63 - 1` (`"9223372036854775807"`) & leading zeros & 1-byte chunks
  let maxEnd : UInt64 := 9223372036854775807
  let simMaxEnd := simLinesStream "0000000000000000000002" "9223372036854775807"
    [toBA (toBytes "L1\nL2\nL3")]
  let simMaxSingle := simLinesStream "9223372036854775807" "9223372036854775807"
    [toBA (toBytes "L1\nL2\n")]
  let (mOut1, mLn1) := linesStepChunk 1 maxEnd maxEnd (toBytes "keep-at-max\ndrop-after-max\n")
  let (mOut2, mLn2) := linesStepChunk 1 maxEnd mLn1 (toBytes "still-dropped\n")
  let chunks1B := splitInput.map fun b => toBA [b]
  let sim1B := simLinesStream "2" "3" chunks1B
  let binStream : List UInt8 := [0, 128, 255, 10, 0, 1, 254, 10, 0xFE, 0x00]
  let simBin1B := simLinesStream "2" "2" (binStream.map fun b => toBA [b])
  check "parseLineBoundStr & runStreamLinesPair handle 2^63-1 without lineNo+1 overflow, plus 1-byte chunks & binary"
    (parseLineBoundStr "9223372036854775807" == some maxEnd &&
     parseLineBoundStr "0000000000000000000002" == some 2 &&
     mOut1 == toBytes "keep-at-max\n" && mLn1 == 0 &&
     mOut2 == [] && mLn2 == 0 &&
     simMaxEnd.exitCode == some 0 && simMaxEnd.drainedAll &&
     (match collectOutBytes simMaxEnd.emitted with
      | some (bs, _, 5, 1) => bs == toBytes "L2\nL3"
      | _ => false) &&
     simMaxSingle.exitCode == some 0 && simMaxSingle.drainedAll &&
     (match collectOutBytes simMaxSingle.emitted with
      | some (bs, _, 0, 0) => bs == []
      | _ => false) &&
     sim1B.exitCode == some 0 && sim1B.drainedAll &&
     (match collectOutBytes sim1B.emitted with
      | some (bs, _, 23, 23) => bs == toBytes "second line\nthird line\n"
      | _ => false) &&
     simBin1B.exitCode == some 0 && simBin1B.drainedAll &&
     (match collectOutBytes simBin1B.emitted with
      | some (bs, _, 4, 4) => bs == [0, 1, 254, 10]
      | _ => false))

  -- 6. Actor end-to-end: `start > end`, empty stream, and 3-chunk mid-line split
  let simGt := simLinesStream "5" "2" bigChunks
  let simEmpty := simLinesStream "1" "5" []
  let sim3 := simLinesStream "2" "3" [toBA c3a, toBA c3b, toBA c3c]
  let sim3Incl := simLinesStream "2" "4" [toBA c3a, toBA c3b, toBA c3c]
  check "runStreamLinesPair start > end (5..2) drains cleanly, emits eof(0,0), logs tag=705(0,0)"
    (simGt.exitCode == some 0 && simGt.drainedAll &&
     simGt.logs == [(705, 0, 0)] &&
     match collectOutBytes simGt.emitted with
     | some (bs, sizes, 0, 0) => bs == [] && sizes == []
     | _ => false)

  check "runStreamLinesPair empty stream (0 chunks) emits eof(0,0) and exits 0"
    (simEmpty.exitCode == some 0 && simEmpty.drainedAll &&
     simEmpty.logs == [(705, 0, 0)] &&
     match collectOutBytes simEmpty.emitted with
     | some (bs, sizes, 0, 0) => bs == [] && sizes == []
     | _ => false)

  check "runStreamLinesPair 3-chunk mid-line splits (2..3 and 2..4) match exact bytes & counts"
    (sim3.exitCode == some 0 && sim3.drainedAll &&
     sim3Incl.exitCode == some 0 && sim3Incl.drainedAll &&
     match collectOutBytes sim3.emitted, collectOutBytes sim3Incl.emitted with
     | some (b23, _, t23, _), some (b24, _, t24, _) =>
       b23 == toBytes "second line\nthird line\n" && t23 == 23 &&
       b24 == toBytes "second line\nthird line\nfourth partial" && t24 == 37
     | _, _ => false)

  -- 7. Adversarial: invalid / 0 / decimal overflow (>= 2^63, 2^64, 2^64+1, huge) / non-pair configs
  let badBounds : List String :=
    [ ""
    , "0"
    , "00000000"
    , "abc"
    , "-1"
    , "5a"
    , " 1"
    , "9223372036854775808"       -- 2^63
    , "18446744073709551616"      -- 2^64 (would wrap to 0 under unchecked UInt64!)
    , "18446744073709551617"      -- 2^64 + 1 (would wrap to 1 under unchecked UInt64!)
    , "99999999999999999999999"   -- huge decimal overflow
    ]
  let badConfigs : List StreamActorEvent :=
    (badBounds.map fun s => StreamActorEvent.okCfg (StreamConfig.pair s "5") 0) ++
    (badBounds.map fun s => StreamActorEvent.okCfg (StreamConfig.pair "1" s) 0) ++
    [ StreamActorEvent.okCfg (StreamConfig.file "a.txt") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "1") 0
    , StreamActorEvent.init
    , StreamActorEvent.okWord 0
    ]
  check "parseLineBoundStr & runStreamLinesPair reject 0, 2^63, 2^64, 2^64+1, huge, invalid, non-pair"
    (badBounds.all (fun s => parseLineBoundStr s == none) &&
     badConfigs.all fun ev => isExit (runStreamLinesPair LinesState.init ev) errInval)

  -- 8. Adversarial: upstream StreamMsg.err propagation (both in-range and while draining past end)
  let simErrIn := driveLines 64 LinesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair "1" "5") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "hi\n")), StreamMsg.err errAcces] [] []
  let simErrDrain := driveLines 64 LinesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair "1" "1") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "l1\nl2\n")), StreamMsg.chunk 1 (toBA (toBytes "l3\n")),
     StreamMsg.err errNoEnt] [] []
  check "runStreamLinesPair propagates StreamMsg.err in-range and past-end, logs tag=709, exits errno"
    (simErrIn.exitCode == some errAcces &&
     simErrIn.logs == [(709, errAcces, 0)] &&
     (match simErrIn.emitted with | [StreamMsg.chunk 0 _, StreamMsg.err 13] => true | _ => false) &&
     simErrDrain.exitCode == some errNoEnt &&
     simErrDrain.logs == [(709, errNoEnt, 0)] &&
     (match simErrDrain.emitted with | [StreamMsg.chunk 0 _, StreamMsg.err 2] => true | _ => false))

  -- 9. Adversarial: downstream EPIPE (exit 32) across all active states
  check "runStreamLinesPair exits 32 on downstream EPIPE in waitIn, sendPending, afterEof"
    (isExit (runStreamLinesPair (LinesState.waitIn 1 5 1 0 0) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamLinesPair (LinesState.sendPending 1 5 2 [] 3 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamLinesPair (LinesState.afterEof 3 1) (StreamActorEvent.err 32)) 32)

  IO.println "ALL IX-LINES TESTS PASSED!"

end IxOSTests.Util.LinesTest
