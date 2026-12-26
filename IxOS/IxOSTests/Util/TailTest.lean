import IxOS.Util.Tail

/-!
# `IxOSTests.Util.TailTest` — Axiom Fences & Positive/Adversarial Tests for `ix-tail`

1. Exact `#guard_msgs in #print axioms` fences for every theorem in `IxOS.Util.Tail` and
   the executed actor driver `IxOS.Util.Tail.runStreamTailDyn`.
2. Concrete positive and adversarial tests exercising both the pure streaming functions
   (`pushWindow`, `tailStepChunk`, `tailFlush`, `tailAll`) and the full `runStreamTailDyn`
   state machine across chunk boundaries, edge cases, invalid arguments, upstream errors,
   and downstream `EPIPE`.
-/

set_option autoImplicit false

namespace IxOSTests.Util.TailTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Tail

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Tail.takeU64_eq_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.takeU64_eq_take

/-- info: 'IxOS.Util.Tail.pushWindow_eq_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.pushWindow_eq_take

/-- info: 'IxOS.Util.Tail.pushWindow_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.pushWindow_length_le

/-- info: 'IxOS.Util.Tail.flattenRevLines_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Tail.flattenRevLines_eq

/-- info: 'IxOS.Util.Tail.tailStepChunk_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailStepChunk_zero

/-- info: 'IxOS.Util.Tail.tailFlush_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailFlush_zero

/-- info: 'IxOS.Util.Tail.tailAll_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_zero

/-- info: 'IxOS.Util.Tail.tailAll_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_nil

/-- info: 'IxOS.Util.Tail.tailStepChunk_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailStepChunk_append

/-- info: 'IxOS.Util.Tail.tailAll_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_append

/-- info: 'IxOS.Util.Tail.tailWindow_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailWindow_length_le

/-- info: 'IxOS.Util.Tail.tailAll_eq_keepLastLines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_eq_keepLastLines

/-- info: 'IxOS.Util.Tail.allLines_flatten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.allLines_flatten

/-- info: 'IxOS.Util.Tail.tailAll_isSuffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_isSuffix

/-- info: 'IxOS.Util.Tail.tailAll_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_length_le

/-- info: 'IxOS.Util.Tail.tailAll_ge_lines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tail.tailAll_ge_lines

/-- info: 'IxOS.Util.Tail.runStreamTailDyn' depends on axioms: [propext, Quot.sound] -/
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

/-- Deterministic fuel-bounded simulator for `runStreamTailDyn`:
delivers `initEv` first, feeds `inMsgs` on `recv 0`, acknowledges `sendFrozen 1` with
`okWord 0` (or `err 32` once `epipeOnSend = some sendIdx`), and records all emitted
`StreamMsg`s, log tuples `(tag, v0, v1)`, and exit code. -/
private def simTailActor (initEv : StreamActorEvent) (inMsgs : List StreamMsg)
    (epipeOnSend : Option Nat := none) (maxSteps : Nat := 1024) : SimResult :=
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
    Option (List UInt8 × List Nat × UInt64 × UInt64) :=
  let rec go (accBytes : List UInt8) (accSizes : List Nat) (expSeq : UInt64) :
      List StreamMsg → Option (List UInt8 × List Nat × UInt64 × UInt64)
    | [StreamMsg.eof totalBytes totalChunks] =>
      some (accBytes, accSizes.reverse, totalBytes, totalChunks)
    | StreamMsg.chunk seq data :: rest =>
      if seq != expSeq then none
      else go (accBytes ++ data.data.toList) (data.size :: accSizes) (expSeq + 1) rest
    | _ => none
  go [] [] 0 msgs

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  -- 1. Pure `tailAll` edge cases: n=0, n=1, n=2, n > totalLines, empty file, no trailing \n
  let fiveLines := toBytes "line1\nline2\nline3\nline4\nline5\n"
  let trailingPartial := toBytes "alpha\nbeta\ngamma"
  let soloNoNl := toBytes "only-one-line-no-newline"
  let emptyLines := toBytes "\n\n\n"

  check "IxOS.Util.Tail n=0 emits empty output on multi-line, partial, and empty inputs"
    (tailAll 0 fiveLines == [] &&
     tailAll 0 trailingPartial == [] &&
     tailAll 0 soloNoNl == [] &&
     tailAll 0 [] == [])

  check "IxOS.Util.Tail n=1, n=2, n > totalLines on \\n-terminated stream"
    (tailAll 1 fiveLines == toBytes "line5\n" &&
     tailAll 2 fiveLines == toBytes "line4\nline5\n" &&
     tailAll 5 fiveLines == fiveLines &&
     tailAll 99 fiveLines == fiveLines)

  check "IxOS.Util.Tail empty file, single line without \\n, and empty lines"
    (tailAll 1 [] == [] &&
     tailAll 10 [] == [] &&
     tailAll 1 soloNoNl == soloNoNl &&
     tailAll 5 soloNoNl == soloNoNl &&
     tailAll 1 emptyLines == toBytes "\n" &&
     tailAll 2 emptyLines == toBytes "\n\n" &&
     tailAll 5 emptyLines == emptyLines)

  check "IxOS.Util.Tail trailing partial line without \\n is counted as the last line"
    (tailAll 1 trailingPartial == toBytes "gamma" &&
     tailAll 2 trailingPartial == toBytes "beta\ngamma" &&
     tailAll 3 trailingPartial == trailingPartial &&
     tailAll 8 trailingPartial == trailingPartial)

  -- 2. Chunk-boundary invariance across 2-chunk and 3-chunk mid-line splits + window bound
  let splitInput := toBytes "first line\nsecond line\nthird line\nfourth partial"
  let p1 := splitInput.take 14   -- splits inside "second"
  let p2 := splitInput.drop 14
  let (w2a, c2a) := tailStepChunk 2 [] [] p1
  let (w2b, c2b) := tailStepChunk 2 w2a c2a p2
  let out2 := tailFlush 2 w2b c2b

  let q1 := splitInput.take 7    -- splits inside "first line"
  let q2 := (splitInput.drop 7).take 19 -- splits inside "third line"
  let q3 := splitInput.drop 26   -- carries through "fourth partial"
  let (w3a, c3a) := tailStepChunk 2 [] [] q1
  let (w3b, c3b) := tailStepChunk 2 w3a c3a q2
  let (w3c, c3c) := tailStepChunk 2 w3b c3b q3
  let out3 := tailFlush 2 w3c c3c
  let expectedSplit := toBytes "third line\nfourth partial"

  check "IxOS.Util.Tail mid-line chunk splits (2 chunks & 3 chunks) match tailAll + window ≤ n"
    (out2 == expectedSplit &&
     out3 == expectedSplit &&
     tailAll 2 splitInput == expectedSplit &&
     w2a.length ≤ 2 && w2b.length ≤ 2 &&
     w3a.length ≤ 2 && w3b.length ≤ 2 && w3c.length ≤ 2)

  -- 3. `runStreamTailDyn` positive 3-chunk streaming test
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
      outBs == expectedSplit &&
      sizes == [expectedSplit.length] &&
      totB == UInt64.ofNat expectedSplit.length &&
      totC == 1 &&
      res3.logs == [(704, totB, totC)]
    | none => false
  check "IxOS.Util.Tail.runStreamTailDyn streams 3 mid-line chunks, logs tag=704, exits 0" ok3

  -- 4. `runStreamTailDyn` large output (> 4,093B) splits into ≤ maxChunkBytes slabs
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
      outBs == expectedBig &&
      sizes == [4093, 1027] &&
      sizes.all (· ≤ maxChunkBytes.toNat) &&
      totB == 5120 && totC == 2 &&
      resBig.logs == [(704, 5120, 2)]
    | none => false
  check "IxOS.Util.Tail.runStreamTailDyn splits 5,120B output into [4093, 1027] chunks + exact eof"
    okBig

  -- 5. `runStreamTailDyn` n=0 and empty input (`eof` with 0 chunks)
  let resZero := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "0") 0) in3
  let resEmpty := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "5") 0)
    [StreamMsg.eof 0 0]
  let okZeroEmpty :=
    (match extractStreamData resZero.sentMsgs with
     | some (bs, sizes, b, c) =>
       resZero.exitCode == some 0 && bs == [] && sizes == [] && b == 0 && c == 0 &&
       resZero.logs == [(704, 0, 0)]
     | none => false) &&
    (match extractStreamData resEmpty.sentMsgs with
     | some (bs, sizes, b, c) =>
       resEmpty.exitCode == some 0 && bs == [] && sizes == [] && b == 0 && c == 0 &&
       resEmpty.logs == [(704, 0, 0)]
     | none => false)
  check "IxOS.Util.Tail.runStreamTailDyn handles n=0 and empty input with eof(0,0) + log 704"
    okZeroEmpty

  -- 6. Adversarial: invalid nStr & wrong config variants fail closed with `errInval` (22)
  let badConfigs : List StreamActorEvent :=
    [ StreamActorEvent.okCfg (StreamConfig.pattern "") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "abc") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "-1") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "12x") 0
    , StreamActorEvent.okCfg (StreamConfig.file "foo.txt") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "1" "2") 0
    , StreamActorEvent.init
    ]
  let allInvalidRejected := badConfigs.all fun ev =>
    let r := simTailActor ev []
    r.exitCode == some errInval && r.sentMsgs.isEmpty && r.logs.isEmpty
  check "IxOS.Util.Tail.runStreamTailDyn rejects invalid nStr & wrong config with errInval (22)"
    allInvalidRejected

  -- 7. Adversarial: upstream `StreamMsg.err` propagation (log tag=709, exit errno)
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

  -- 8. Adversarial: downstream EPIPE on chunk send (sendFlush), eof send (afterEof), and recv err
  let resEpipeChunk := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "80") 0)
    bigMsgs (epipeOnSend := some 0)
  let resEpipeEof := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "2") 0)
    in3 (epipeOnSend := some 1)
  let resUpstreamPipe := simTailActor (StreamActorEvent.okCfg (StreamConfig.pattern "2") 0) []
  check "IxOS.Util.Tail.runStreamTailDyn exits 32 (EPIPE) on downstream close or upstream break"
    (resEpipeChunk.exitCode == some 32 &&
     resEpipeEof.exitCode == some 32 &&
     resUpstreamPipe.exitCode == some 32)

end IxOSTests.Util.TailTest
