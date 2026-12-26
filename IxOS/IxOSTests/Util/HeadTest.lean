import IxOS.Util.Head

/-!
# `IxOSTests.Util.HeadTest` — Axiom Fences & Positive/Adversarial Tests for `ix-head`

1. Exact `#guard_msgs in #print axioms` fences for every theorem in `IxOS.Util.Head` and for
   the shipped actor driver `IxOS.Util.Head.runStreamHeadDyn`.
2. Positive and adversarial tests covering `n=0`, `n=1`, `n=2`, `n > totalLines`, empty input,
   missing trailing newline, mid-line 2-chunk and 3-chunk splits, > 4,093B multi-slab lines,
   clean upstream drain after `rem == 0`, upstream error propagation, downstream `EPIPE`, and
   fail-closed `errInval` (`22`) rejection of invalid `StreamConfig` inputs.
-/

set_option autoImplicit false

namespace IxOSTests.Util.HeadTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Head

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Head.headFlushCarry_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headFlushCarry_zero

/-- info: 'IxOS.Util.Head.headFlushCarry_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headFlushCarry_nil

/-- info: 'IxOS.Util.Head.headStepChunk_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headStepChunk_zero

/-- info: 'IxOS.Util.Head.headAll_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_zero

/-- info: 'IxOS.Util.Head.headAll_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_nil

/-- info: 'IxOS.Util.Head.headStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headStepChunk_append

/-- info: 'IxOS.Util.Head.headAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_append

/-- info: 'IxOS.Util.Head.headAll_isPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_isPrefix

/-- info: 'IxOS.Util.Head.headAll_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_length_le

/-- info: 'IxOS.Util.Head.headAll_newlines_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_newlines_le

/-- info: 'IxOS.Util.Head.headAll_eq_self_of_newlines_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_eq_self_of_newlines_lt

/-- info: 'IxOS.Util.Head.headAll_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_idem

/-- info: 'IxOS.Util.Head.runStreamHeadDyn_invalid_cfg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.runStreamHeadDyn_invalid_cfg

/-- info: 'IxOS.Util.Head.runStreamHeadDyn_drain_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.runStreamHeadDyn_drain_zero

/-- info: 'IxOS.Util.Head.runStreamHeadDyn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.runStreamHeadDyn

/-! ## 2. Actor Simulator & Positive / Adversarial Test Suite -/

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"HEAD TEST FAILED: {name}"
  IO.println s!"  [PASS] {name}"

private def toBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def toBA (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

/-- Simulation result from driving `runStreamHeadDyn` end-to-end on a sequence of `StreamMsg`s. -/
private structure SimResult where
  exitCode   : Option UInt64
  emitted    : List StreamMsg
  logs       : List (UInt64 × UInt64 × UInt64)
  drainedAll : Bool

private def driveHead (fuel : Nat) (st : HeadState) (ev : StreamActorEvent)
    (inbox : List StreamMsg) (emittedRev : List StreamMsg)
    (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
  match fuel with
  | 0 => { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
           drainedAll := inbox.isEmpty }
  | k + 1 =>
    match runStreamHeadDyn st ev with
    | StreamActorStep.exit code =>
      { exitCode := some code, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }
    | StreamActorStep.recv 0 next =>
      match inbox with
      | [] =>
        { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
          drainedAll := true }
      | msg :: rest =>
        driveHead k next (StreamActorEvent.okObj msg 0) rest emittedRev logsRev
    | StreamActorStep.sendFrozen 1 msg next =>
      driveHead k next (StreamActorEvent.okWord 0) inbox (msg :: emittedRev) logsRev
    | StreamActorStep.log tag v0 v1 next =>
      driveHead k next (StreamActorEvent.okWord 0) inbox emittedRev ((tag, v0, v1) :: logsRev)
    | _ =>
      { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }

private def simHeadStream (nStr : String) (chunks : List ByteArray) : SimResult :=
  let totalBytes : UInt64 := chunks.foldl (fun acc c => acc + byteArrayLenU64 c) 0
  let totalChunks : UInt64 := listLenU64 chunks
  let rec mkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes totalChunks]
    | c :: rest => StreamMsg.chunk seq c :: mkMsgs (seq + 1) rest
  let inbox := mkMsgs 0 chunks
  driveHead 2048 HeadState.init
    (StreamActorEvent.okCfg (StreamConfig.pattern nStr) 0) inbox [] []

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

private def isExit (step : StreamActorStep HeadState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

def runTests : IO Unit := do
  -- 1. Core `headAll` / `headStepChunk` / `headFlushCarry` edge cases
  let sample := toBytes "alpha\nbeta\ngamma\ndelta\n"
  check "ix-head n=0 returns [] and headStepChunk 0 ignores carry+chunk"
    (headAll 0 sample == [] &&
     headStepChunk 0 (toBytes "carry") sample == ([], [], 0) &&
     headFlushCarry 0 (toBytes "carry") == [])

  check "ix-head n=1, n=2, n > totalLines on newline-terminated stream"
    (headAll 1 sample == toBytes "alpha\n" &&
     headAll 2 sample == toBytes "alpha\nbeta\n" &&
     headAll 4 sample == sample &&
     headAll 10 sample == sample)

  check "ix-head empty file returns [] for n=0, n=1, n=5"
    (headAll 0 [] == [] && headAll 1 [] == [] && headAll 5 [] == [])

  -- 2. Missing trailing newline behavior
  let noNl := toBytes "line1\nline2\nline3"
  let singleNoNl := toBytes "only-partial-line"
  check "ix-head missing trailing newline emits partial line iff fewer than N lines seen"
    (headAll 0 noNl == [] &&
     headAll 1 noNl == toBytes "line1\n" &&
     headAll 2 noNl == toBytes "line1\nline2\n" &&
     headAll 3 noNl == noNl &&
     headAll 7 noNl == noNl &&
     headAll 0 singleNoNl == [] &&
     headAll 1 singleNoNl == singleNoNl &&
     headAll 3 singleNoNl == singleNoNl)

  -- 3. Mid-line chunk splits across 2 chunks and 3 chunks
  let c2a := noNl.take 3   -- "lin"
  let c2b := noNl.drop 3   -- "e1\nline2\nline3"
  let (o21, k21, r21) := headStepChunk 2 [] c2a
  let (o22, k22, r22) := headStepChunk r21 k21 c2b
  let res2 := o21 ++ o22 ++ headFlushCarry r22 k22

  let c3a := noNl.take 4         -- "line"
  let c3b := (noNl.drop 4).take 5 -- "1\nlin"
  let c3c := noNl.drop 9          -- "e2\nline3"
  let (o31, k31, r31) := headStepChunk 3 [] c3a
  let (o32, k32, r32) := headStepChunk r31 k31 c3b
  let (o33, k33, r33) := headStepChunk r32 k32 c3c
  let res3 := o31 ++ o32 ++ o33 ++ headFlushCarry r33 k33

  let (p31, pk31, pr31) := headStepChunk 2 [] c3a
  let (p32, pk32, pr32) := headStepChunk pr31 pk31 c3b
  let (p33, pk33, pr33) := headStepChunk pr32 pk32 c3c
  let res3Two := p31 ++ p32 ++ p33 ++ headFlushCarry pr33 pk33

  check "ix-head mid-line 2-chunk & 3-chunk splits match headAll identically"
    (res2 == headAll 2 noNl && res2 == toBytes "line1\nline2\n" &&
     r22 == 0 && k22 == [] &&
     res3 == headAll 3 noNl && res3 == noNl &&
     res3Two == headAll 2 noNl && res3Two == toBytes "line1\nline2\n" &&
     pr33 == 0 && pk33 == [])

  -- 4. Multi-slab > 4,093B streaming test (`runStreamHeadDyn` end-to-end)
  let pat := toBytes "IxOS PF_R chunk 42!\n"
  let bigBytes := repeatBytes 500 pat
  let bigChunks := splitChunks bigBytes
  let simBig5 := simHeadStream "5" bigChunks
  let expectedBig5 := repeatBytes 5 pat
  check "runStreamHeadDyn n=5 on 10,000B 3-chunk stream drains all upstream chunks cleanly"
    (simBig5.exitCode == some 0 &&
     simBig5.drainedAll &&
     match collectOutBytes simBig5.emitted with
     | some (bs, totB, totC) =>
       bs == expectedBig5 && totB == 100 && totC == 1 &&
       simBig5.logs == [(703, 100, 1)]
     | none => false)

  -- Long single line (> 4,093B without `\n`) tests `sendFlush` multi-chunk splitting!
  let longLine := repeatBytes 5000 (toBytes "x")
  let longChunks := splitChunks longLine
  let simLong1 := simHeadStream "1" longChunks
  check "runStreamHeadDyn flushes > 4,093B trailing partial line via multi-chunk sendFlush"
    (simLong1.exitCode == some 0 &&
     simLong1.drainedAll &&
     match collectOutBytes simLong1.emitted with
     | some (bs, totB, totC) =>
       bs == longLine && totB == 5000 && totC == 2 &&
       simLong1.logs == [(703, 5000, 2)]
     | none => false)

  -- Long newline-terminated line (> 4,093B) tests `sendPending` multi-chunk splitting!
  let longLineNl := longLine ++ toBytes "\nsecond line\n"
  let simLongNl1 := simHeadStream "1" (splitChunks longLineNl)
  check "runStreamHeadDyn emits > 4,093B complete line via multi-chunk sendPending & drains rest"
    (simLongNl1.exitCode == some 0 &&
     simLongNl1.drainedAll &&
     match collectOutBytes simLongNl1.emitted with
     | some (bs, totB, totC) =>
       bs == (longLine ++ toBytes "\n") && totB == 5001 && totC == 2 &&
       simLongNl1.logs == [(703, 5001, 2)]
     | none => false)

  -- 5. Actor end-to-end tests for n=0, empty file, 3-chunk mid-line split
  let simZero := simHeadStream "0" bigChunks
  let simEmpty := simHeadStream "5" []
  let sim3 := simHeadStream "2" [toBA c3a, toBA c3b, toBA c3c]
  let sim3All := simHeadStream "10" [toBA c3a, toBA c3b, toBA c3c]
  check "runStreamHeadDyn n=0 drains all chunks, emits eof(0,0), logs tag=703(0,0)"
    (simZero.exitCode == some 0 && simZero.drainedAll &&
     simZero.logs == [(703, 0, 0)] &&
     match collectOutBytes simZero.emitted with
     | some (bs, 0, 0) => bs == []
     | _ => false)

  check "runStreamHeadDyn empty stream (0 chunks) emits eof(0,0) and exits 0"
    (simEmpty.exitCode == some 0 && simEmpty.drainedAll &&
     simEmpty.logs == [(703, 0, 0)] &&
     match collectOutBytes simEmpty.emitted with
     | some (bs, 0, 0) => bs == []
     | _ => false)

  check "runStreamHeadDyn 3-chunk mid-line split (n=2 and n=10) matches exact bytes & counts"
    (sim3.exitCode == some 0 && sim3.drainedAll &&
     sim3All.exitCode == some 0 && sim3All.drainedAll &&
     match collectOutBytes sim3.emitted, collectOutBytes sim3All.emitted with
     | some (b2, t2, _), some (b10, t10, _) =>
       b2 == toBytes "line1\nline2\n" && t2 == 12 &&
       b10 == noNl && t10 == 17
     | _, _ => false)

  -- 6. Adversarial tests: invalid `nStr`, wrong config kind, upstream error, downstream EPIPE
  check "runStreamHeadDyn rejects invalid nStr ('', 'abc', '-1', '12a', ' 5') with errInval (22)"
    (isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okCfg (StreamConfig.pattern "") 0)) errInval &&
     isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okCfg (StreamConfig.pattern "abc") 0)) errInval &&
     isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okCfg (StreamConfig.pattern "-1") 0)) errInval &&
     isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okCfg (StreamConfig.pattern "12a") 0)) errInval &&
     isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okCfg (StreamConfig.pattern " 5") 0)) errInval)

  check "runStreamHeadDyn rejects non-pattern StreamConfig and init event with errInval (22)"
    (isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okCfg (StreamConfig.file "a.txt") 0)) errInval &&
     isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okCfg (StreamConfig.pair "1" "2") 0)) errInval &&
     isExit (runStreamHeadDyn HeadState.init StreamActorEvent.init) errInval)

  let simErr := driveHead 64 HeadState.init
    (StreamActorEvent.okCfg (StreamConfig.pattern "5") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "hi\n")), StreamMsg.err 13] [] []
  check "runStreamHeadDyn propagates upstream StreamMsg.err 13, logs tag=709(13,0), exits 13"
    (simErr.exitCode == some 13 &&
     simErr.logs == [(709, 13, 0)] &&
     match simErr.emitted with
     | [StreamMsg.chunk 0 _, StreamMsg.err 13] => true
     | _ => false)

  check "runStreamHeadDyn exits 32 on downstream EPIPE in sendPending, sendFlush, afterEof, waitIn"
    (isExit (runStreamHeadDyn (HeadState.sendPending 1 [] [] 3 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamHeadDyn (HeadState.sendFlush [] 3 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamHeadDyn (HeadState.afterEof 3 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamHeadDyn (HeadState.waitIn 1 [] 0 0) (StreamActorEvent.err 32)) 32)

  IO.println "ALL IX-HEAD TESTS PASSED!"

end IxOSTests.Util.HeadTest
