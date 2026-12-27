import IxOS.Util.Dellines

/-!
# `IxOSTests.Util.DellinesTest` — Axiom Fences & Positive/Adversarial Tests for `ix-dellines`

1. Exact `#guard_msgs in #print axioms` fences for `IxOS.Util.Dellines.runStreamDellinesPair`
   and every public theorem in `IxOS.Util.Dellines`.
2. Positive and adversarial tests (`runTests : IO Unit`) covering:
   - Deleting a single line (`1..1`, middle line, last line without trailing `\n`)
   - Deleting a range `2..4` and verifying exact complement conservation against
     `IxOS.Util.Lines.linesAll`
   - Deleting past EOF (leaves all lines intact), deleting ALL lines (emits 0 chunks + `eof 0 0`),
     and empty input
   - 1-byte chunks and arbitrary multi-chunk mid-line splits (chunk-boundary invariance)
   - `> 64`-chunk single line (`270,000B` across 66 slabs AND defensive single `270,000B` slab):
     strict O(1) persistent state, `1 ≤ size ≤ 4,093` on every emitted chunk, zero truncation
   - Exact `endLine = 2^63 - 1` (`"9223372036854775807"`) boundary with zero overflow
   - Adversarial startup configs (`0 5`, `5 3`, `9223372036854775808`, `2^64`, `abc`, `""`,
     non-`.pair`, non-`okCfg` -> `exit 22`)
   - Upstream `StreamMsg.err` propagation (`tag=709`) and downstream `EPIPE` (`exit 32`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.DellinesTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Dellines

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Dellines.runStreamDellinesPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.runStreamDellinesPair

/-- info: 'IxOS.Util.Dellines.parseDellinesRange_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.parseDellinesRange_bounds

/-- info: 'IxOS.Util.Dellines.dellinesStep_pastEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellinesStep_pastEnd

/-- info: 'IxOS.Util.Dellines.dellinesStep_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellinesStep_length_le

/-- info: 'IxOS.Util.Dellines.dellinesAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellinesAll_nil

/-- info: 'IxOS.Util.Dellines.dellinesAll_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellinesAll_length_le

/-- info: 'IxOS.Util.Dellines.dellinesStep_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellinesStep_append

/-- info: 'IxOS.Util.Dellines.dellinesAll_chunk_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellinesAll_chunk_invariant

/-- info: 'IxOS.Util.Dellines.dellines_lines_partition_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellines_lines_partition_exact

/-- info: 'IxOS.Util.Dellines.dellines_lines_partition_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellines_lines_partition_length

/-- info: 'IxOS.Util.Dellines.dellines_lines_partition_of_parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellines_lines_partition_of_parsed

/-- info: 'IxOS.Util.Dellines.dellinesAll_delete_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellinesAll_delete_all

/-- info: 'IxOS.Util.Dellines.dellinesAll_past_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.dellinesAll_past_eof

/-- info: 'IxOS.Util.Dellines.runStreamDellinesPair_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.runStreamDellinesPair_chunk_bounded

/-- info: 'IxOS.Util.Dellines.runStreamDellinesPair_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.runStreamDellinesPair_rejects_bad_cfg

/-- info: 'IxOS.Util.Dellines.runStreamDellinesPair_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.runStreamDellinesPair_epipe

/-- info: 'IxOS.Util.Dellines.runStreamDellinesPair_stream_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.runStreamDellinesPair_stream_err

/-- info: 'IxOS.Util.Dellines.runStreamDellinesPair_clean_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Dellines.runStreamDellinesPair_clean_eof

/-! ## 2. Actor Simulator & Test Helpers -/

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"DELLINES TEST FAILED: {name}"
  IO.println s!"  [PASS] {name}"

private def toBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def toBA (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private def sliceBA (cap : Nat) (ba : ByteArray) : List ByteArray :=
  let rec go (fuel off : Nat) (acc : List ByteArray) : List ByteArray :=
    match fuel with
    | 0 => acc.reverse
    | k + 1 =>
      if off ≥ ba.size then acc.reverse
      else
        let stop := min (off + cap) ba.size
        go k stop (ba.extract off stop :: acc)
  go (ba.size / max cap 1 + 2) 0 []

private def splitBySizes (sizes : List Nat) (bs : List UInt8) : List ByteArray :=
  let rec go (szs : List Nat) (rem : List UInt8) (acc : List ByteArray) : List ByteArray :=
    match rem with
    | [] => acc.reverse
    | _ :: _ =>
      match szs with
      | [] => (toBA rem :: acc).reverse
      | n :: rest =>
        let takeN := max n 1
        go rest (rem.drop takeN) (toBA (rem.take takeN) :: acc)
  go sizes bs []

private structure SimResult where
  exitCode   : Option UInt64
  emitted    : List StreamMsg
  logs       : List (UInt64 × UInt64 × UInt64)
  drainedAll : Bool

private def driveDellines (fuel : Nat) (st : DellinesState) (ev : StreamActorEvent)
    (inbox : List StreamMsg) (emittedRev : List StreamMsg)
    (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
  match fuel with
  | 0 => { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
           drainedAll := inbox.isEmpty }
  | k + 1 =>
    match runStreamDellinesPair st ev with
    | StreamActorStep.exit code =>
      { exitCode := some code, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }
    | StreamActorStep.recv 0 next =>
      match inbox with
      | [] =>
        { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
          drainedAll := true }
      | msg :: rest =>
        driveDellines k next (StreamActorEvent.okObj msg 0) rest emittedRev logsRev
    | StreamActorStep.sendFrozen 1 msg next =>
      driveDellines k next (StreamActorEvent.okWord 0) inbox (msg :: emittedRev) logsRev
    | StreamActorStep.log tag v0 v1 next =>
      driveDellines k next (StreamActorEvent.okWord 0) inbox emittedRev ((tag, v0, v1) :: logsRev)
    | _ =>
      { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }

private def simDellinesStream (startStr endStr : String) (chunks : List ByteArray)
    (fuel : Nat := 8192) : SimResult :=
  let totalBytes : UInt64 := chunks.foldl (fun acc c => acc + byteArrayLenU64 c) 0
  let totalChunks : UInt64 := listLenU64 chunks
  let rec mkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes totalChunks]
    | c :: rest => StreamMsg.chunk seq c :: mkMsgs (seq + 1) rest
  let inbox := mkMsgs 0 chunks
  driveDellines fuel DellinesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair startStr endStr) 0) inbox [] []

private def collectOutBA (msgs : List StreamMsg) :
    Option (ByteArray × List Nat × UInt64 × UInt64) :=
  let rec go (acc : ByteArray) (sizesRev : List Nat) (seq : UInt64) :
      List StreamMsg → Option (ByteArray × List Nat × UInt64 × UInt64)
    | [] => none
    | [StreamMsg.eof totBytes totChunks] =>
      if totBytes == byteArrayLenU64 acc && totChunks == seq then
        some (acc, sizesRev.reverse, totBytes, totChunks)
      else none
    | StreamMsg.chunk s data :: rest =>
      if s == seq && 1 ≤ data.size && data.size ≤ maxChunkBytes.toNat then
        go (acc ++ data) (data.size :: sizesRev) (seq + 1) rest
      else none
    | _ => none
  go ByteArray.empty [] 0 msgs

private def isExit (step : StreamActorStep DellinesState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  -- 1. Delete single line: 1..1, middle, last without trailing `\n`
  let sample := toBytes "L1\nL2\nL3\nL4\nL5\n"
  let noNl := toBytes "alpha\nbeta\ngamma"
  let simDel1 := simDellinesStream "1" "1" [toBA sample]
  let simDelMid := simDellinesStream "3" "3" [toBA sample]
  let simDelLastNoNl := simDellinesStream "3" "3" [toBA noNl]
  check "ix-dellines deletes single line (1..1, middle 3..3, last 3..3 without \\n)"
    (dellinesAll 1 1 sample == toBytes "L2\nL3\nL4\nL5\n" &&
     dellinesAll 3 3 sample == toBytes "L1\nL2\nL4\nL5\n" &&
     dellinesAll 5 5 sample == toBytes "L1\nL2\nL3\nL4\n" &&
     dellinesAll 3 3 noNl == toBytes "alpha\nbeta\n" &&
     simDel1.exitCode == some 0 && simDel1.drainedAll &&
     simDel1.logs == [(729, 12, 1)] &&
     (match collectOutBA simDel1.emitted with
      | some (ba, [12], 12, 1) => ba.data.toList == toBytes "L2\nL3\nL4\nL5\n"
      | _ => false) &&
     simDelMid.exitCode == some 0 && simDelMid.drainedAll &&
     simDelMid.logs == [(729, 12, 1)] &&
     (match collectOutBA simDelMid.emitted with
      | some (ba, [12], 12, 1) => ba.data.toList == toBytes "L1\nL2\nL4\nL5\n"
      | _ => false) &&
     simDelLastNoNl.exitCode == some 0 && simDelLastNoNl.drainedAll &&
     simDelLastNoNl.logs == [(729, 11, 1)] &&
     (match collectOutBA simDelLastNoNl.emitted with
      | some (ba, [11], 11, 1) => ba.data.toList == toBytes "alpha\nbeta\n"
      | _ => false))

  -- 2. Delete range 2..4 & verify exact complement conservation with `IxOS.Util.Lines.linesAll`
  let simDel24 := simDellinesStream "2" "4" [toBA sample]
  let kept24 := IxOS.Util.Lines.linesAll 2 4 sample
  let del24 := dellinesAll 2 4 sample
  let ranges : List (UInt64 × UInt64) := [(1, 1), (2, 4), (3, 5), (1, 5), (2, 2), (6, 10)]
  let complementOk (bs : List UInt8) : Bool :=
    ranges.all fun (s, e) =>
      (IxOS.Util.Lines.linesAll s e bs).length + (dellinesAll s e bs).length == bs.length
  check "ix-dellines range 2..4 & exact complement conservation with Lines.linesAll"
    (kept24 == toBytes "L2\nL3\nL4\n" &&
     del24 == toBytes "L1\nL5\n" &&
     kept24.length + del24.length == sample.length &&
     complementOk sample &&
     complementOk noNl &&
     complementOk (toBytes "\n\n\n") &&
     simDel24.exitCode == some 0 && simDel24.drainedAll &&
     simDel24.logs == [(729, 6, 1)] &&
     (match collectOutBA simDel24.emitted with
      | some (ba, [6], 6, 1) => ba.data.toList == toBytes "L1\nL5\n"
      | _ => false))

  -- 3. Delete past EOF (leaves all lines intact), delete ALL lines (0 chunks + eof 0 0), empty input
  let simPastEof := simDellinesStream "6" "10" [toBA sample]
  let simDelAll := simDellinesStream "1" "5" [toBA sample]
  let simDelAllOver := simDellinesStream "1" "99" [toBA noNl]
  let simEmpty := simDellinesStream "1" "5" []
  check "ix-dellines past-EOF intact, delete-ALL emits 0 chunks + eof(0,0), empty input"
    (simPastEof.exitCode == some 0 && simPastEof.drainedAll &&
     simPastEof.logs == [(729, 15, 1)] &&
     (match collectOutBA simPastEof.emitted with
      | some (ba, [15], 15, 1) => ba.data.toList == sample
      | _ => false) &&
     simDelAll.exitCode == some 0 && simDelAll.drainedAll &&
     simDelAll.logs == [(729, 0, 0)] &&
     (match collectOutBA simDelAll.emitted with
      | some (ba, [], 0, 0) => ba.size == 0
      | _ => false) &&
     simDelAllOver.exitCode == some 0 && simDelAllOver.drainedAll &&
     simDelAllOver.logs == [(729, 0, 0)] &&
     (match collectOutBA simDelAllOver.emitted with
      | some (ba, [], 0, 0) => ba.size == 0
      | _ => false) &&
     simEmpty.exitCode == some 0 && simEmpty.drainedAll &&
     simEmpty.logs == [(729, 0, 0)] &&
     (match collectOutBA simEmpty.emitted with
      | some (ba, [], 0, 0) => ba.size == 0
      | _ => false))

  -- 4. 1-byte chunks & arbitrary multi-chunk mid-line splits (chunk-boundary invariance!)
  let multiText := toBytes "first line\nsecond line\nthird line\nfourth line\nfifth partial"
  let expectedMulti24 := dellinesAll 2 4 multiText
  let chunks1B := sliceBA 1 (toBA multiText)
  let chunksArb := splitBySizes [3, 5, 2, 7, 1, 4, 6, 8, 9] multiText
  let sim1B := simDellinesStream "2" "4" chunks1B
  let simArb := simDellinesStream "2" "4" chunksArb
  check "ix-dellines 1-byte chunks and arbitrary multi-chunk splits match dellinesAll verbatim"
    (expectedMulti24 == toBytes "first line\nfifth partial" &&
     sim1B.exitCode == some 0 && sim1B.drainedAll &&
     sim1B.logs == [(729, 24, 24)] &&
     (match collectOutBA sim1B.emitted with
      | some (ba, sizes, 24, 24) =>
        ba.data.toList == expectedMulti24 && sizes.all (· == 1)
      | _ => false) &&
     simArb.exitCode == some 0 && simArb.drainedAll &&
     (match collectOutBA simArb.emitted with
      | some (ba, sizes, 24, _) =>
        ba.data.toList == expectedMulti24 &&
        sizes.all (fun s => 1 ≤ s && s ≤ maxChunkBytes.toNat)
      | _ => false))

  -- 5. > 64-chunk single line (`270,000B`, 66 slabs): strict O(1) state, zero truncation!
  let hugeLineBA := ByteArray.mk (Array.replicate 270000 (97 : UInt8))
  let hugeChunks := sliceBA maxChunkBytes.toNat hugeLineBA -- 66 chunks (65*4093 + 3955)
  -- 5a. Keep 270,000B single line (delete 2..2) across 66 incoming slabs:
  let simHugeKeep := simDellinesStream "2" "2" hugeChunks
  -- 5b. Delete 270,000B single line (delete 1..1) across 66 incoming slabs:
  let simHugeDrop := simDellinesStream "1" "1" hugeChunks
  -- 5c. Delete line 1 (`"drop\n"`), then pass through 270,000B line 2 via `pastEnd = true`:
  let dropPrefixBA := (toBA (toBytes "drop\n")) ++ hugeLineBA
  let simHugePastEnd := simDellinesStream "1" "1" (sliceBA maxChunkBytes.toNat dropPrefixBA)
  -- 5d. Defensive single oversized 270,000B chunk lazily sliced into 66 <= 4,093B slabs:
  let simHugeSingleSlab := simDellinesStream "2" "2" [hugeLineBA]
  check "ix-dellines streams >64-chunk 270,000B single line (66 slabs) in O(1) state, 0 truncation"
    (hugeChunks.length == 66 &&
     simHugeKeep.exitCode == some 0 && simHugeKeep.drainedAll &&
     simHugeKeep.logs == [(729, 270000, 66)] &&
     (match collectOutBA simHugeKeep.emitted with
      | some (ba, sizes, 270000, 66) =>
        ba == hugeLineBA && sizes.length == 66 &&
        sizes.all (fun s => 1 ≤ s && s ≤ maxChunkBytes.toNat)
      | _ => false) &&
     simHugeDrop.exitCode == some 0 && simHugeDrop.drainedAll &&
     simHugeDrop.logs == [(729, 0, 0)] &&
     (match collectOutBA simHugeDrop.emitted with
      | some (ba, [], 0, 0) => ba.size == 0
      | _ => false) &&
     simHugePastEnd.exitCode == some 0 && simHugePastEnd.drainedAll &&
     (match collectOutBA simHugePastEnd.emitted with
      | some (ba, sizes, 270000, totC) =>
        ba == hugeLineBA && totC == 66 &&
        sizes.all (fun s => 1 ≤ s && s ≤ maxChunkBytes.toNat) &&
        simHugePastEnd.logs == [(729, 270000, 66)]
      | _ => false) &&
     simHugeSingleSlab.exitCode == some 0 && simHugeSingleSlab.drainedAll &&
     simHugeSingleSlab.logs == [(729, 270000, 66)] &&
     (match collectOutBA simHugeSingleSlab.emitted with
      | some (ba, sizes, 270000, 66) =>
        ba == hugeLineBA && sizes.length == 66 &&
        sizes.all (fun s => 1 ≤ s && s ≤ maxChunkBytes.toNat)
      | _ => false))

  -- 6. `endLine = 2^63 - 1` (`"9223372036854775807"`) boundary (actor + direct cursor transition)
  let maxBound : UInt64 := 9223372036854775807
  let simMaxEnd := simDellinesStream "2" "9223372036854775807" [toBA (toBytes "L1\nL2\nL3")]
  let simMaxBoth := simDellinesStream "9223372036854775807" "9223372036854775807"
    [toBA (toBytes "L1\nL2\n")]
  let (bOut, bCur, bPast) :=
    dellinesStepChunk 1 maxBound maxBound false (toBytes "drop-at-max\nkeep-after-max\n")
  let (bOut2, _, bPast2) :=
    dellinesStepChunk 1 maxBound bCur bPast (toBytes "still-kept\n")
  check "ix-dellines handles endLine = 2^63 - 1 cleanly with pastEnd flag and zero overflow"
    (parseDellinesRange "1" "9223372036854775807" == some (1, maxBound) &&
     parseDellinesRange "9223372036854775807" "9223372036854775807" == some (maxBound, maxBound) &&
     simMaxEnd.exitCode == some 0 && simMaxEnd.drainedAll &&
     (match collectOutBA simMaxEnd.emitted with
      | some (ba, [3], 3, 1) => ba.data.toList == toBytes "L1\n"
      | _ => false) &&
     simMaxBoth.exitCode == some 0 && simMaxBoth.drainedAll &&
     (match collectOutBA simMaxBoth.emitted with
      | some (ba, [6], 6, 1) => ba.data.toList == toBytes "L1\nL2\n"
      | _ => false) &&
     bOut == toBytes "keep-after-max\n" && bCur == maxBound && bPast == true &&
     bOut2 == toBytes "still-kept\n" && bPast2 == true)

  -- 7. Adversarial startup configs -> `exit errInval` (`22`)
  let badPairs : List (String × String) :=
    [ ("0", "5")
    , ("0000", "5")
    , ("5", "3")
    , ("2", "1")
    , ("1", "0")
    , ("9223372036854775808", "9223372036854775808") -- 2^63
    , ("1", "9223372036854775808")
    , ("18446744073709551616", "5")                  -- 2^64
    , ("18446744073709551617", "5")                  -- 2^64 + 1
    , ("abc", "5")
    , ("1", "abc")
    , ("", "5")
    , ("1", "")
    , ("-1", "5")
    , ("1", "5a")
    , (" 1", "5")
    ]
  let badEvents : List StreamActorEvent :=
    (badPairs.map fun (s, e) => StreamActorEvent.okCfg (StreamConfig.pair s e) 0) ++
    [ StreamActorEvent.okCfg (StreamConfig.file "a.txt") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "1") 0
    , StreamActorEvent.init
    , StreamActorEvent.okWord 0
    , StreamActorEvent.err 32
    ]
  check "runStreamDellinesPair rejects 0, end<start, >=2^63, non-digits, empty, non-pair -> exit 22"
    (badPairs.all (fun (s, e) => parseDellinesRange s e == none) &&
     badEvents.all fun ev => isExit (runStreamDellinesPair DellinesState.init ev) errInval)

  -- 8. Adversarial: upstream `StreamMsg.err` propagation (`tag=709`, exits errno)
  let simErrBefore := driveDellines 64 DellinesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair "2" "3") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "L1\n")), StreamMsg.err errAcces] [] []
  let simErrAfter := driveDellines 64 DellinesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair "1" "1") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "L1\nL2\n")), StreamMsg.err errNoEnt] [] []
  check "runStreamDellinesPair propagates StreamMsg.err before/after pastEnd, logs tag=709"
    (simErrBefore.exitCode == some errAcces &&
     simErrBefore.logs == [(709, errAcces, 0)] &&
     (match simErrBefore.emitted with | [StreamMsg.chunk 0 _, StreamMsg.err 13] => true | _ => false) &&
     simErrAfter.exitCode == some errNoEnt &&
     simErrAfter.logs == [(709, errNoEnt, 0)] &&
     (match simErrAfter.emitted with | [StreamMsg.chunk 0 _, StreamMsg.err 2] => true | _ => false))

  -- 9. Adversarial: downstream `EPIPE` (`exit 32`) in every active state
  check "runStreamDellinesPair exits 32 on downstream EPIPE in waitIn, sendPending, afterEof"
    (isExit (runStreamDellinesPair (DellinesState.waitIn 2 4 1 false 0 0)
        (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamDellinesPair (DellinesState.sendPending 2 4 2 false [] 3 1)
        (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamDellinesPair (DellinesState.afterEof 3 1)
        (StreamActorEvent.err 32)) 32)

  IO.println "ALL IX-DELLINES TESTS PASSED!"

end IxOSTests.Util.DellinesTest
