import IxOS.Util.Head

/-!
# `IxOSTests.Util.HeadTest` — Axiom Fences & Positive/Adversarial Tests for `ix-head`

1. Exact `#guard_msgs in #print axioms` fences for every theorem in `IxOS.Util.Head` and for
   the shipped actor driver `IxOS.Util.Head.runStreamHeadDyn`.
2. Positive and adversarial tests covering `n=0`, `n=1`, `n=2`, `n > totalLines`, `n = 2^63-1`,
   empty input, missing trailing newline, mid-line 2-chunk, 3-chunk, and 1-byte chunk splits,
   NUL/binary bytes `0x00..0xFF`, `> 4,093B` (10 KB & 270 KB) newline-free lines streamed
   carry-free without truncation, clean upstream drain after `rem == 0`, upstream error
   propagation, downstream `EPIPE`, and fail-closed `errInval` (`22`) rejection of invalid /
   `≥ 2^63` / `2^64` overflow `StreamConfig` inputs.
-/

set_option autoImplicit false

namespace IxOSTests.Util.HeadTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Head

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Head.headStepChunk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headStepChunk_zero

/-- info: 'IxOS.Util.Head.headAll_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_zero

/-- info: 'IxOS.Util.Head.headAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_nil

/-- info: 'IxOS.Util.Head.headStep_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headStep_append

/-- info: 'IxOS.Util.Head.headStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headStepChunk_append

/-- info: 'IxOS.Util.Head.headAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_append

/-- info: 'IxOS.Util.Head.headStepChunk_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headStepChunk_length_le

/-- info: 'IxOS.Util.Head.headAll_isPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_isPrefix

/-- info: 'IxOS.Util.Head.headAll_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_length_le

/-- info: 'IxOS.Util.Head.headAll_newlines_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_newlines_le

/-- info: 'IxOS.Util.Head.head_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.head_bounded

/-- info: 'IxOS.Util.Head.headAll_eq_self_of_newlines_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_eq_self_of_newlines_lt

/-- info: 'IxOS.Util.Head.headAll_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.headAll_idem

/-- info: 'IxOS.Util.Head.runStreamHeadDyn_invalid_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.runStreamHeadDyn_invalid_cfg

/-- info: 'IxOS.Util.Head.runStreamHeadDyn_rejects_bad_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.runStreamHeadDyn_rejects_bad_init

/-- info: 'IxOS.Util.Head.runStreamHeadDyn_drain_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.runStreamHeadDyn_drain_zero

/-- info: 'IxOS.Util.Head.runStreamHeadDyn_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.runStreamHeadDyn_chunk_bounded

/-- info: 'IxOS.Util.Head.runStreamHeadDyn_stream_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.runStreamHeadDyn_stream_err

/-- info: 'IxOS.Util.Head.runStreamHeadDyn_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Head.runStreamHeadDyn_epipe

/-- info: 'IxOS.Util.Head.runStreamHeadDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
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

private def simHeadStream (nStr : String) (chunks : List ByteArray) (fuel : Nat := 8192) :
    SimResult :=
  let totalBytes : UInt64 := chunks.foldl (fun acc c => acc + byteArrayLenU64 c) 0
  let totalChunks : UInt64 := listLenU64 chunks
  let rec mkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes totalChunks]
    | c :: rest => StreamMsg.chunk seq c :: mkMsgs (seq + 1) rest
  let inbox := mkMsgs 0 chunks
  driveHead fuel HeadState.init
    (StreamActorEvent.okCfg (StreamConfig.pattern nStr) 0) inbox [] []

private def collectOutBytes (msgs : List StreamMsg) :
    Option (Array UInt8 × UInt64 × UInt64) :=
  let rec go (acc : Array UInt8) (seq : UInt64) :
      List StreamMsg → Option (Array UInt8 × UInt64 × UInt64)
    | [] => none
    | [StreamMsg.eof totBytes totChunks] =>
      if totBytes == UInt64.ofNat acc.size && totChunks == seq then
        some (acc, totBytes, totChunks)
      else none
    | StreamMsg.chunk s data :: rest =>
      if s == seq && 1 ≤ data.size && data.size ≤ maxChunkBytes.toNat then
        go (acc ++ data.data) (seq + 1) rest
      else none
    | _ => none
  go #[] 0 msgs

private def isExit (step : StreamActorStep HeadState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

def runTests : IO Unit := do
  -- 1. Core `headAll` / `headStepChunk` edge cases
  let sample := toBytes "alpha\nbeta\ngamma\ndelta\n"
  check "ix-head n=0 returns [] and headStepChunk 0 ignores chunk"
    (headAll 0 sample == [] &&
     headStepChunk 0 sample == ([], 0))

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

  -- 3. Mid-line 2-chunk, 3-chunk, and 1-byte chunk splits (carry-free immediate emission!)
  let c2a := noNl.take 3   -- "lin"
  let c2b := noNl.drop 3   -- "e1\nline2\nline3"
  let (o21, r21) := headStepChunk 2 c2a
  let (o22, r22) := headStepChunk r21 c2b
  let res2 := o21 ++ o22

  let c3a := noNl.take 4          -- "line"
  let c3b := (noNl.drop 4).take 5 -- "1\nlin"
  let c3c := noNl.drop 9          -- "e2\nline3"
  let (o31, r31) := headStepChunk 3 c3a
  let (o32, r32) := headStepChunk r31 c3b
  let (o33, _) := headStepChunk r32 c3c
  let res3 := o31 ++ o32 ++ o33

  let (p31, pr31) := headStepChunk 2 c3a
  let (p32, pr32) := headStepChunk pr31 c3b
  let (p33, pr33) := headStepChunk pr32 c3c
  let res3Two := p31 ++ p32 ++ p33

  let sim1B := simHeadStream "2" (noNl.map fun b => toBA [b])
  check "ix-head carry-free 2-chunk, 3-chunk & 1-byte splits match headAll identically"
    (o21 == toBytes "lin" && -- immediate carry-free emission!
     res2 == headAll 2 noNl && res2 == toBytes "line1\nline2\n" &&
     r22 == 0 &&
     res3 == headAll 3 noNl && res3 == noNl &&
     res3Two == headAll 2 noNl && res3Two == toBytes "line1\nline2\n" &&
     pr33 == 0 &&
     sim1B.exitCode == some 0 && sim1B.drainedAll &&
     match collectOutBytes sim1B.emitted with
     | some (a, 12, 12) => a.toList == toBytes "line1\nline2\n"
     | _ => false)

  -- 4. NUL & binary bytes 0x00..0xFF preserved verbatim across 1-byte and multi-byte chunks
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let simBin := simHeadStream "1" (all256.map fun b => toBA [b])
  let simBin2 := simHeadStream "2" [toBA all256]
  check "ix-head preserves NUL and all binary bytes 0x00..0xFF verbatim"
    (simBin.exitCode == some 0 && simBin.drainedAll &&
     simBin2.exitCode == some 0 && simBin2.drainedAll &&
     match collectOutBytes simBin.emitted, collectOutBytes simBin2.emitted with
     | some (a1, 11, 11), some (a2, 256, 1) =>
       a1.toList == (List.range 11).map UInt8.ofNat && -- bytes 0..10 (stops at byte 10 = '\n')
       a2.toList == all256
     | _, _ => false)

  -- 5. Multi-slab > 4,093B & 10 KB newline-free streaming tests (carry-free, zero truncation!)
  let pat := toBytes "IxOS PF_R chunk 42!\n"
  let bigBytes := repeatBytes 500 pat
  let bigChunks := splitChunks bigBytes
  let simBig5 := simHeadStream "5" bigChunks
  let expectedBig5 := repeatBytes 5 pat
  check "runStreamHeadDyn n=5 on 10,000B 3-chunk stream drains all upstream chunks cleanly"
    (simBig5.exitCode == some 0 &&
     simBig5.drainedAll &&
     match collectOutBytes simBig5.emitted with
     | some (a, totB, totC) =>
       a.toList == expectedBig5 && totB == 100 && totC == 1 &&
       simBig5.logs == [(703, 100, 1)]
     | none => false)

  -- 10,000B newline-free line (both split across chunks AND as single oversized 10KB chunk!)
  let line10k := repeatBytes 10000 (toBytes "x")
  let sim10kSplit := simHeadStream "1" (splitChunks line10k)
  let sim10kSingle := simHeadStream "1" [toBA line10k]
  check "runStreamHeadDyn streams 10 KB newline-free line without truncation (split & single slab)"
    (sim10kSplit.exitCode == some 0 && sim10kSplit.drainedAll &&
     sim10kSingle.exitCode == some 0 && sim10kSingle.drainedAll &&
     match collectOutBytes sim10kSplit.emitted, collectOutBytes sim10kSingle.emitted with
     | some (a1, 10000, 3), some (a2, 10000, 3) =>
       a1.toList == line10k && a2.toList == line10k &&
       sim10kSplit.logs == [(703, 10000, 3)] &&
       sim10kSingle.logs == [(703, 10000, 3)]
     | _, _ => false)

  -- Adversarial > 64-chunk (270,000B) single oversized chunk proves lazy splitBytesSlice (zero truncation!)
  let giantBA := ByteArray.mk (Array.replicate 270000 (97 : UInt8))
  let simGiant := simHeadStream "1" [giantBA]
  check "runStreamHeadDyn lazily slices 270,000B single slab into 66 <=4,093B slabs (0 truncation)"
    (simGiant.exitCode == some 0 && simGiant.drainedAll &&
     match collectOutBytes simGiant.emitted with
     | some (a, 270000, 66) =>
       a.size == 270000 && a.all (· == 97) &&
       simGiant.logs == [(703, 270000, 66)]
     | _ => false)

  -- 6. Actor end-to-end tests for n=0, empty file, n = 2^63-1, 3-chunk split
  let simZero := simHeadStream "0" bigChunks
  let simEmpty := simHeadStream "5" []
  let simMax63 := simHeadStream "9223372036854775807" [toBA noNl]
  let sim3 := simHeadStream "2" [toBA c3a, toBA c3b, toBA c3c]
  let sim3All := simHeadStream "10" [toBA c3a, toBA c3b, toBA c3c]
  check "runStreamHeadDyn n=0, empty stream, n=2^63-1, and 3-chunk splits work accurately"
    (simZero.exitCode == some 0 && simZero.drainedAll &&
     simZero.logs == [(703, 0, 0)] &&
     simEmpty.exitCode == some 0 && simEmpty.drainedAll &&
     simEmpty.logs == [(703, 0, 0)] &&
     simMax63.exitCode == some 0 && simMax63.drainedAll &&
     sim3.exitCode == some 0 && sim3.drainedAll &&
     sim3All.exitCode == some 0 && sim3All.drainedAll &&
     match collectOutBytes simZero.emitted, collectOutBytes simEmpty.emitted,
           collectOutBytes simMax63.emitted, collectOutBytes sim3.emitted,
           collectOutBytes sim3All.emitted with
     | some (a0, 0, 0), some (ae, 0, 0), some (am, 17, 1), some (a2, 12, _), some (a10, 17, _) =>
       a0.isEmpty && ae.isEmpty && am.toList == noNl &&
       a2.toList == toBytes "line1\nline2\n" && a10.toList == noNl
     | _, _, _, _, _ => false)

  -- 7. Adversarial tests: invalid nStr, >= 2^63 / 2^64 overflow, wrong config, upstream err, EPIPE
  let badNums : List String :=
    [ "", "abc", "-1", "12a", " 5"
    , "9223372036854775808"          -- 2^63
    , "18446744073709551615"         -- 2^64 - 1
    , "18446744073709551616"         -- 2^64 (would wrap to 0!)
    , "18446744073709551617"         -- 2^64 + 1 (would wrap to 1!)
    , "99999999999999999999999999"
    ]
  check "runStreamHeadDyn rejects invalid & >= 2^63 / 2^64 overflow nStr with errInval (22)"
    (badNums.all fun s =>
      isExit (runStreamHeadDyn HeadState.init
        (StreamActorEvent.okCfg (StreamConfig.pattern s) 0)) errInval)

  check "runStreamHeadDyn rejects non-pattern StreamConfig and init event with errInval (22)"
    (isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okCfg (StreamConfig.file "a.txt") 0)) errInval &&
     isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okCfg (StreamConfig.pair "1" "2") 0)) errInval &&
     isExit (runStreamHeadDyn HeadState.init StreamActorEvent.init) errInval &&
     isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.okWord 0)) errInval &&
     isExit (runStreamHeadDyn HeadState.init (StreamActorEvent.err 1)) errInval)

  let simErr := driveHead 64 HeadState.init
    (StreamActorEvent.okCfg (StreamConfig.pattern "5") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "hi\n")), StreamMsg.err 13] [] []
  check "runStreamHeadDyn propagates upstream StreamMsg.err 13, logs tag=709(13,0), exits 13"
    (simErr.exitCode == some 13 &&
     simErr.logs == [(709, 13, 0)] &&
     match simErr.emitted with
     | [StreamMsg.chunk 0 _, StreamMsg.err 13] => true
     | _ => false)

  check "runStreamHeadDyn exits 32 on downstream EPIPE in waitIn, sendPending, afterEof"
    (isExit (runStreamHeadDyn (HeadState.waitIn 1 0 0) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamHeadDyn (HeadState.sendPending 1 [] 3 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamHeadDyn (HeadState.afterEof 3 1) (StreamActorEvent.err 32)) 32)

  IO.println "ALL IX-HEAD TESTS PASSED!"

end IxOSTests.Util.HeadTest
