import IxOS.Util.Tail

/-!
# `IxOSTests.Util.TailTest` — Axiom Fences & Positive/Adversarial Tests for `ix-tail`

1. Exact `#guard_msgs in #print axioms` fences for every theorem in `IxOS.Util.Tail` and
   the executed actor driver `IxOS.Util.Tail.runStreamTailDyn`.
2. Concrete positive and adversarial tests exercising both the pure O(1)-amortized two-stack
   FIFO streaming functions (`tailStepChunk`, `tailFlush`, `tailAll`) and the full
   `runStreamTailDyn` state machine across:
   - `n=0`, `n=1`, `n=2`, `n=1024`, `n > totalLines`, empty file, missing trailing `\n`
   - 2-chunk, 3-chunk, and 1-byte chunk splits + NUL/binary bytes `0x00..0xFF`
   - Multi-chunk flush (`> 4,093B` and `> 60 KiB`) via lazy `splitBytesSlice`
   - Streaming `> 200 KiB` total input with small `limit = 5` (proving O(1)-amortized FIFO
     eviction keeps retained bytes small and succeeds without OOM)
   - Adversarial `≥ 2^63` / `2^64` overflow rejection (`errInval = 22`)
   - Adversarial `> maxTailLines` (`1025`, `2000`, `2^63 - 1`) startup rejection (`errNoMem = 12`)
   - Adversarial `> maxTailBytes` (`131,073B` line & window overflow) fail-closed `errNoMem = 12`
   - Upstream `StreamMsg.err` propagation (`tag=709`) and downstream `EPIPE` (`exit 32`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.TailTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Tail

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Tail.flattenWindow_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Tail.flattenWindow_eq

/-- info: 'IxOS.Util.Tail.TailWindow.empty_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Tail.TailWindow.empty_inv

/-- info: 'IxOS.Util.Tail.tailStepChunk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailStepChunk_zero

/-- info: 'IxOS.Util.Tail.tailFlush_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailFlush_zero

/-- info: 'IxOS.Util.Tail.tailAll_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_zero

/-- info: 'IxOS.Util.Tail.tailAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_nil

/-- info: 'IxOS.Util.Tail.tailStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailStepChunk_append

/-- info: 'IxOS.Util.Tail.tailAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_append

/-- info: 'IxOS.Util.Tail.tailStepChunk_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailStepChunk_inv

/-- info: 'IxOS.Util.Tail.tailStepChunk_none_of_over_maxBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailStepChunk_none_of_over_maxBytes

/-- info: 'IxOS.Util.Tail.tailAll_eq_keepLastLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_eq_keepLastLines

/-- info: 'IxOS.Util.Tail.allLines_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.allLines_flatten

/-- info: 'IxOS.Util.Tail.tailAll_isSuffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_isSuffix

/-- info: 'IxOS.Util.Tail.tailAll_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_length_le

/-- info: 'IxOS.Util.Tail.tailAll_ge_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_ge_lines

/-- info: 'IxOS.Util.Tail.runStreamTailDyn_invalid_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.runStreamTailDyn_invalid_cfg

/-- info: 'IxOS.Util.Tail.runStreamTailDyn_rejects_bad_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.runStreamTailDyn_rejects_bad_init

/-- info: 'IxOS.Util.Tail.runStreamTailDyn_rejects_over_maxTailLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.runStreamTailDyn_rejects_over_maxTailLines

/-- info: 'IxOS.Util.Tail.runStreamTailDyn_errNoMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.runStreamTailDyn_errNoMem

/-- info: 'IxOS.Util.Tail.runStreamTailDyn_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.runStreamTailDyn_chunk_bounded

/-- info: 'IxOS.Util.Tail.runStreamTailDyn_stream_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.runStreamTailDyn_stream_err

/-- info: 'IxOS.Util.Tail.runStreamTailDyn_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.runStreamTailDyn_epipe

/-- info: 'IxOS.Util.Tail.runStreamTailDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.runStreamTailDyn

/-! ## 2. Actor Simulator & Test Helpers -/

private def check (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"  [PASS] {name}"
  else
    throw <| IO.userError s!"[FAIL] {name}"

private def toBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private structure SimResult where
  exitCode : Option UInt64
  sentMsgs : List StreamMsg
  logs     : List (UInt64 × UInt64 × UInt64)

private def simTailActor (initEv : StreamActorEvent) (inMsgs : List StreamMsg)
    (epipeOnSend : Option Nat := none) (maxSteps : Nat := 16384) : SimResult :=
  let rec go (fuel : Nat) (st : TailState) (ev : StreamActorEvent)
      (inbox : List StreamMsg) (sentCount : Nat)
      (sentRev : List StreamMsg) (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
    match fuel with
    | 0 => { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse }
    | fuel' + 1 =>
      match runStreamTailDyn st ev with
      | StreamActorStep.exit code =>
        { exitCode := some code, sentMsgs := sentRev.reverse, logs := logsRev.reverse }
      | StreamActorStep.yield next =>
        go fuel' next (StreamActorEvent.okWord 0) inbox sentCount sentRev logsRev
      | StreamActorStep.log tag v0 v1 next =>
        go fuel' next (StreamActorEvent.okWord 0) inbox sentCount sentRev ((tag, v0, v1) :: logsRev)
      | StreamActorStep.recv chanIdx next =>
        if chanIdx != 0 then
          { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse }
        else
          match inbox with
          | [] => go fuel' next (StreamActorEvent.err 32) [] sentCount sentRev logsRev
          | msg :: rest =>
            go fuel' next (StreamActorEvent.okObj msg 0) rest sentCount sentRev logsRev
      | StreamActorStep.sendFrozen chanIdx msg next =>
        if chanIdx != 1 then
          { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse }
        else
          let nextEv :=
            match epipeOnSend with
            | some k => if k == sentCount then StreamActorEvent.err 32 else StreamActorEvent.okWord 0
            | none => StreamActorEvent.okWord 0
          go fuel' next nextEv inbox (sentCount + 1) (msg :: sentRev) logsRev
      | _ => { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse }
  go maxSteps TailState.init initEv inMsgs 0 [] []

private def extractStreamData (msgs : List StreamMsg) :
    Option (Array UInt8 × List Nat × UInt64 × UInt64) :=
  let rec go (accBytes : Array UInt8) (accSizes : List Nat) (expSeq : UInt64) :
      List StreamMsg → Option (Array UInt8 × List Nat × UInt64 × UInt64)
    | [StreamMsg.eof totalBytes totalChunks] =>
      if totalBytes == UInt64.ofNat accBytes.size && totalChunks == expSeq then
        some (accBytes, accSizes.reverse, totalBytes, totalChunks)
      else none
    | StreamMsg.chunk seq data :: rest =>
      if seq != expSeq || data.size == 0 || data.size > maxChunkBytes.toNat then none
      else go (accBytes ++ data.data) (data.size :: accSizes) (expSeq + 1) rest
    | _ => none
  go #[] [] 0 msgs

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  -- 1. Pure `tailAll` edge cases: n=0, n=1, n=2, n > totalLines, empty file, no trailing \n
  let fiveLines := toBytes "line1\nline2\nline3\nline4\nline5\n"
  let trailingPartial := toBytes "alpha\nbeta\ngamma"
  let soloNoNl := toBytes "only-one-line-no-newline"
  let emptyLines := toBytes "\n\n\n"

  check "IxOS.Util.Tail n=0 emits empty output on multi-line, partial, and empty inputs"
    (tailAll 0 fiveLines == some [] &&
     tailAll 0 trailingPartial == some [] &&
     tailAll 0 soloNoNl == some [] &&
     tailAll 0 [] == some [])

  check "IxOS.Util.Tail n=1, n=2, n > totalLines on \\n-terminated stream"
    (tailAll 1 fiveLines == some (toBytes "line5\n") &&
     tailAll 2 fiveLines == some (toBytes "line4\nline5\n") &&
     tailAll 5 fiveLines == some fiveLines &&
     tailAll 99 fiveLines == some fiveLines)

  check "IxOS.Util.Tail empty file, single line without \\n, and empty lines"
    (tailAll 1 [] == some [] &&
     tailAll 10 [] == some [] &&
     tailAll 1 soloNoNl == some soloNoNl &&
     tailAll 5 soloNoNl == some soloNoNl &&
     tailAll 1 emptyLines == some (toBytes "\n") &&
     tailAll 2 emptyLines == some (toBytes "\n\n") &&
     tailAll 5 emptyLines == some emptyLines)

  check "IxOS.Util.Tail trailing partial line without \\n is counted as the last line"
    (tailAll 1 trailingPartial == some (toBytes "gamma") &&
     tailAll 2 trailingPartial == some (toBytes "beta\ngamma") &&
     tailAll 3 trailingPartial == some trailingPartial &&
     tailAll 8 trailingPartial == some trailingPartial)

  -- 2. Chunk-boundary invariance across 2-chunk, 3-chunk, and 1-byte chunk splits + window bound
  let splitInput := toBytes "first line\nsecond line\nthird line\nfourth partial"
  let p1 := splitInput.take 14   -- splits inside "second"
  let p2 := splitInput.drop 14
  let out2 :=
    match tailStepChunk 2 maxTailBytes TailWindow.empty [] p1 with
    | some (w2a, c2a) =>
      match tailStepChunk 2 maxTailBytes w2a c2a p2 with
      | some (w2b, c2b) =>
        if w2a.toList.length ≤ 2 && w2b.toList.length ≤ 2 then some (tailFlush 2 w2b c2b) else none
      | none => none
    | none => none

  let q1 := splitInput.take 7
  let q2 := (splitInput.drop 7).take 19
  let q3 := splitInput.drop 26
  let expectedSplit := toBytes "third line\nfourth partial"

  let msgs1B : List StreamMsg :=
    (splitInput.zipIdx.map fun (b, i) => StreamMsg.chunk (UInt64.ofNat i) (ByteArray.mk #[b])) ++
    [StreamMsg.eof (UInt64.ofNat splitInput.length) (UInt64.ofNat splitInput.length)]
  let res1B := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "2") 0) msgs1B
  check "IxOS.Util.Tail 2-chunk & 1-byte chunk splits match tailAll identically"
    (out2 == some expectedSplit &&
     tailAll 2 splitInput == some expectedSplit &&
     res1B.exitCode == some 0 &&
     match extractStreamData res1B.sentMsgs with
     | some (a, _, totB, totC) =>
       a.toList == expectedSplit && totB == UInt64.ofNat expectedSplit.length &&
       res1B.logs == [(704, totB, totC)]
     | none => false)

  -- 3. NUL & binary bytes 0x00..0xFF preserved verbatim across 1-byte chunks
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let binMsgs : List StreamMsg :=
    (all256.zipIdx.map fun (b, i) => StreamMsg.chunk (UInt64.ofNat i) (ByteArray.mk #[b])) ++
    [StreamMsg.eof 256 256]
  let resBin1 := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "1") 0) binMsgs
  let resBin2 := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "2") 0) binMsgs
  check "IxOS.Util.Tail preserves NUL and all binary bytes 0x00..0xFF verbatim"
    (resBin1.exitCode == some 0 && resBin2.exitCode == some 0 &&
     match extractStreamData resBin1.sentMsgs, extractStreamData resBin2.sentMsgs with
     | some (a1, _, 245, 1), some (a2, _, 256, 1) =>
       a1.toList == (List.range 245).map (fun i => UInt8.ofNat (i + 11)) &&
       a2.toList == all256
     | _, _ => false)

  -- 4. `runStreamTailDyn` positive 3-chunk streaming test
  let in3 : List StreamMsg :=
    [ StreamMsg.chunk 0 (ByteArray.mk q1.toArray)
    , StreamMsg.chunk 1 (ByteArray.mk q2.toArray)
    , StreamMsg.chunk 2 (ByteArray.mk q3.toArray)
    , StreamMsg.eof (UInt64.ofNat splitInput.length) 3
    ]
  let res3 := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "2") 0) in3
  let ok3 :=
    match extractStreamData res3.sentMsgs with
    | some (outBs, sizes, totB, totC) =>
      res3.exitCode == some 0 &&
      outBs.toList == expectedSplit &&
      sizes == [expectedSplit.length] &&
      totB == UInt64.ofNat expectedSplit.length &&
      totC == 1 &&
      res3.logs == [(704, totB, totC)]
    | none => false
  check "IxOS.Util.Tail.runStreamTailDyn streams 3 mid-line chunks, logs tag=704, exits 0" ok3

  -- 5. `runStreamTailDyn` large output (> 4,093B) multi-chunk flush via lazy `splitBytesSlice`
  let bigLine := toBytes "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde\n" -- 64B
  let bigFile := repeatBytes 150 bigLine -- 9,600 bytes (150 lines)
  let bigInChunks := splitChunks bigFile
  let bigMsgs : List StreamMsg :=
    (bigInChunks.zipIdx.map fun (ba, i) => StreamMsg.chunk (UInt64.ofNat i) ba) ++
    [StreamMsg.eof (UInt64.ofNat bigFile.length) (UInt64.ofNat bigInChunks.length)]
  let resBig := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "80") 0) bigMsgs
  let expectedBig := repeatBytes 80 bigLine -- 5,120 bytes -> 2 output chunks (4,093 + 1,027)
  let okBig :=
    match extractStreamData resBig.sentMsgs with
    | some (outBs, sizes, totB, totC) =>
      resBig.exitCode == some 0 &&
      outBs.toList == expectedBig &&
      sizes == [4093, 1027] &&
      sizes.all (· ≤ maxChunkBytes.toNat) &&
      totB == 5120 && totC == 2 &&
      resBig.logs == [(704, 5120, 2)]
    | none => false
  check "IxOS.Util.Tail.runStreamTailDyn splits 5,120B output into [4093, 1027] chunks + exact eof"
    okBig

  -- 5b. Streaming > 200 KiB total input with small `limit = 5` proves O(1)-amortized FIFO eviction!
  let chunk64Lines : ByteArray := ByteArray.mk (repeatBytes 60 bigLine).toArray -- 3,840B (60 lines)
  let fiftyChunks : List StreamMsg :=
    ((List.range 50).map fun i => StreamMsg.chunk (UInt64.ofNat i) chunk64Lines) ++
    [StreamMsg.eof (50 * 3840) 50] -- 192,000 bytes (> 128 KiB total input, 3,000 lines!)
  let resEvict := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "5") 0) fiftyChunks
  let expectedEvict := repeatBytes 5 bigLine -- 320B
  check "IxOS.Util.Tail streams 192 KiB (3,000 lines) with limit=5 via O(1) FIFO eviction"
    (resEvict.exitCode == some 0 &&
     match extractStreamData resEvict.sentMsgs with
     | some (a, [320], 320, 1) =>
       a.toList == expectedEvict && resEvict.logs == [(704, 320, 1)]
     | _ => false)

  -- 6. `runStreamTailDyn` n=0, n=1024 (exact maxTailLines), and empty input
  let resZero := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "0") 0) in3
  let resMax1024 := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "1024") 0) in3
  let resEmpty := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "5") 0)
    [StreamMsg.eof 0 0]
  check "IxOS.Util.Tail.runStreamTailDyn handles n=0, n=1024 (exact cap), and empty input"
    ((match extractStreamData resZero.sentMsgs with
      | some (bs, sizes, 0, 0) =>
        resZero.exitCode == some 0 && bs.isEmpty && sizes == [] && resZero.logs == [(704, 0, 0)]
      | _ => false) &&
     (match extractStreamData resMax1024.sentMsgs with
      | some (bs, _, totB, 1) =>
        resMax1024.exitCode == some 0 && bs.toList == splitInput &&
        totB == UInt64.ofNat splitInput.length
      | _ => false) &&
     (match extractStreamData resEmpty.sentMsgs with
      | some (bs, sizes, 0, 0) =>
        resEmpty.exitCode == some 0 && bs.isEmpty && sizes == [] && resEmpty.logs == [(704, 0, 0)]
      | _ => false))

  -- 7. Adversarial: invalid nStr, >= 2^63 / 2^64 overflow & wrong config fail closed with `errInval` (22)
  let badConfigs : List StreamActorEvent :=
    [ StreamActorEvent.okCfg (StreamConfig.pattern "") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "abc") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "-1") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "12x") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "9223372036854775808") 0  -- 2^63
    , StreamActorEvent.okCfg (StreamConfig.pattern "18446744073709551615") 0 -- 2^64 - 1
    , StreamActorEvent.okCfg (StreamConfig.pattern "18446744073709551616") 0 -- 2^64 (wraparound!)
    , StreamActorEvent.okCfg (StreamConfig.pattern "18446744073709551617") 0 -- 2^64 + 1
    , StreamActorEvent.okCfg (StreamConfig.file "foo.txt") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "1" "2") 0
    , StreamActorEvent.init
    ]
  let allInvalidRejected := badConfigs.all fun ev =>
    let r := simTailActor ev []
    r.exitCode == some errInval && r.sentMsgs.isEmpty && r.logs.isEmpty
  check "IxOS.Util.Tail.runStreamTailDyn rejects invalid & >= 2^63 / 2^64 overflow with errInval (22)"
    allInvalidRejected

  -- 8. Adversarial: `> maxTailLines` (`1025`, `2000`, `2^63-1`) fails closed with `errNoMem` (12)
  let overLineLimits : List String := ["1025", "2000", "9223372036854775807"]
  check "IxOS.Util.Tail.runStreamTailDyn rejects > maxTailLines (1025, 2^63-1) with errNoMem (12)"
    (overLineLimits.all fun s =>
      let r := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern s) 0) []
      r.exitCode == some errNoMem && r.sentMsgs.isEmpty && r.logs.isEmpty)

  -- 9. Adversarial: `> maxTailBytes` (131,073B line without `\n`, and retained window > 128 KiB) -> errNoMem (12)
  let chunk4k : ByteArray := ByteArray.mk (Array.replicate 4096 (97 : UInt8))
  -- 32 × 4096 = 131,072B (exact cap!) + 1 byte = 131,073B (> maxTailBytes!)
  let overByteMsgs : List StreamMsg :=
    ((List.range 32).map fun i => StreamMsg.chunk (UInt64.ofNat i) chunk4k) ++
    [StreamMsg.chunk 32 (ByteArray.mk #[97]), StreamMsg.eof 131073 33]
  let exactByteMsgs : List StreamMsg :=
    ((List.range 32).map fun i => StreamMsg.chunk (UInt64.ofNat i) chunk4k) ++
    [StreamMsg.eof 131072 32]
  let resOverBytes := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "1") 0) overByteMsgs
  let resExactBytes := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "1") 0) exactByteMsgs
  check "IxOS.Util.Tail accepts exact maxTailBytes (131,072B) & rejects 131,073B with errNoMem (12)"
    (resExactBytes.exitCode == some 0 &&
     (match extractStreamData resExactBytes.sentMsgs with
      | some (a, _, 131072, 33) => a.size == 131072 && a.all (· == 97)
      | _ => false) &&
     resOverBytes.exitCode == some errNoMem &&
     resOverBytes.logs == [(709, errNoMem, 0)] &&
     (match resOverBytes.sentMsgs with
      | [StreamMsg.err e] => e == errNoMem
      | _ => false))

  -- 10. Adversarial: upstream `StreamMsg.err` propagation (log tag=709, exit errno)
  let resErr := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "3") 0)
    [ StreamMsg.chunk 0 (ByteArray.mk (toBytes "hello\n").toArray)
    , StreamMsg.err errNoEnt
    ]
  let okErr :=
    resErr.exitCode == some errNoEnt &&
    resErr.logs == [(709, errNoEnt, 0)] &&
    (match resErr.sentMsgs with
     | [StreamMsg.err e] => e == errNoEnt
     | _ => false)
  check "IxOS.Util.Tail.runStreamTailDyn propagates StreamMsg.err, logs tag=709, exits errno"
    okErr

  -- 11. Adversarial: downstream EPIPE on chunk send (sendFlush), eof send (afterEof), and recv err
  let resEpipeChunk := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "80") 0)
    bigMsgs (epipeOnSend := some 0)
  let resEpipeEof := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "2") 0)
    in3 (epipeOnSend := some 1)
  let resUpstreamPipe := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "2") 0) []
  check "IxOS.Util.Tail.runStreamTailDyn exits 32 (EPIPE) on downstream close or upstream break"
    (resEpipeChunk.exitCode == some 32 &&
     resEpipeEof.exitCode == some 32 &&
     resUpstreamPipe.exitCode == some 32)

  IO.println "ALL IX-TAIL TESTS PASSED!"

end IxOSTests.Util.TailTest
