import IxOS.Util.Grepv

/-!
# `IxOSTests.Util.GrepvTest` — Axiom Fences & Positive/Adversarial Tests for `ix-grepv`

1. Exact `#guard_msgs in #print axioms` fences for every public theorem in `IxOS.Util.Grepv`
   and for the shipped actor driver `IxOS.Util.Grepv.runStreamGrepvDyn`.
2. Positive and adversarial tests covering inverted pattern filtering, exact duality with
   `IxOS.Stream.grepAll`, empty needle, empty input, missing trailing newline (matching and
   non-matching carry), mid-token 2-chunk & 3-chunk splits, > 4,093B multi-slab `sendPending`
   and `sendFlush`, empty mid-stream chunks, upstream `StreamMsg.err` propagation, downstream
   `EPIPE`, and fail-closed `errInval` (`22`) rejection of non-`.pattern` configs / unexpected
   startup events.
-/

set_option autoImplicit false

namespace IxOSTests.Util.GrepvTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Grepv

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Grepv.grepvFlushCarry_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvFlushCarry_nil

/-- info: 'IxOS.Util.Grepv.grepvFlushCarry_empty_needle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvFlushCarry_empty_needle

/-- info: 'IxOS.Util.Grepv.grepvAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvAll_nil

/-- info: 'IxOS.Util.Grepv.grepvStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvStepChunk_append

/-- info: 'IxOS.Util.Grepv.grepvAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvAll_append

/-- info: 'IxOS.Util.Grepv.grepvAll_empty_needle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvAll_empty_needle

/-- info: 'IxOS.Util.Grepv.grepAll_empty_needle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepAll_empty_needle

/-- info: 'IxOS.Util.Grepv.grepStepChunk_grepvStepChunk_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepStepChunk_grepvStepChunk_carry

/-- info: 'IxOS.Util.Grepv.grepStepChunk_grepvStepChunk_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepStepChunk_grepvStepChunk_length

/-- info: 'IxOS.Util.Grepv.grepFlushCarry_grepvFlushCarry_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepFlushCarry_grepvFlushCarry_partition

/-- info: 'IxOS.Util.Grepv.grepFlushCarry_grepvFlushCarry_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepFlushCarry_grepvFlushCarry_length

/-- info: 'IxOS.Util.Grepv.grepAll_grepvAll_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepAll_grepvAll_length

/-- info: 'IxOS.Util.Grepv.grepvAll_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvAll_length_le

/-- info: 'IxOS.Util.Grepv.grepvAll_single_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvAll_single_line

/-- info: 'IxOS.Util.Grepv.grepAll_single_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepAll_single_line

/-- info: 'IxOS.Util.Grepv.grepAll_grepvAll_single_line_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepAll_grepvAll_single_line_partition

/-- info: 'IxOS.Util.Grepv.grepvAll_no_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvAll_no_newline

/-- info: 'IxOS.Util.Grepv.grepAll_grepvAll_no_newline_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepAll_grepvAll_no_newline_partition

/-- info: 'IxOS.Util.Grepv.grepvAll_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvAll_idem

/-- info: 'IxOS.Util.Grepv.grepAll_grepvAll_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepAll_grepvAll_eq_nil

/-- info: 'IxOS.Util.Grepv.grepvAll_grepAll_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvAll_grepAll_eq_nil

/-- info: 'IxOS.Util.Grepv.grepvStepChunkBounded_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvStepChunkBounded_eq_some

/-- info: 'IxOS.Util.Grepv.grepvStepChunkBounded_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvStepChunkBounded_append

/-- info: 'IxOS.Util.Grepv.grepvStepChunkBounded_none_of_long_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.grepvStepChunkBounded_none_of_long_line

/-- info: 'IxOS.Util.Grepv.runStreamGrepvDyn_invalid_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.runStreamGrepvDyn_invalid_cfg

/-- info: 'IxOS.Util.Grepv.runStreamGrepvDyn_unexpected_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.runStreamGrepvDyn_unexpected_init

/-- info: 'IxOS.Util.Grepv.runStreamGrepvDyn_errNoMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.runStreamGrepvDyn_errNoMem

/-- info: 'IxOS.Util.Grepv.runStreamGrepvDyn_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.runStreamGrepvDyn_chunk_bounded

/-- info: 'IxOS.Util.Grepv.runStreamGrepvDyn_stream_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.runStreamGrepvDyn_stream_err

/-- info: 'IxOS.Util.Grepv.runStreamGrepvDyn_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.runStreamGrepvDyn_epipe

/-- info: 'IxOS.Util.Grepv.runStreamGrepvDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Grepv.runStreamGrepvDyn

/-! ## 2. Actor Simulator & Test Helpers -/

private def check (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"  [PASS] {name}"
  else
    throw <| IO.userError s!"GREPV TEST FAILED: {name}"

private def toBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def toBA (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private structure SimResult where
  exitCode   : Option UInt64
  sentMsgs   : List StreamMsg
  logs       : List (UInt64 × UInt64 × UInt64)
  drainedAll : Bool

private def simGrepvActor (initEv : StreamActorEvent) (inMsgs : List StreamMsg)
    (epipeOnSend : Option Nat := none) (maxSteps : Nat := 2048) : SimResult :=
  let rec go (fuel : Nat) (st : GrepvState) (ev : StreamActorEvent)
      (inbox : List StreamMsg) (sentCount : Nat)
      (sentRev : List StreamMsg) (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
    match fuel with
    | 0 => { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse,
             drainedAll := inbox.isEmpty }
    | fuel' + 1 =>
      match runStreamGrepvDyn st ev with
      | StreamActorStep.exit code =>
        { exitCode := some code, sentMsgs := sentRev.reverse, logs := logsRev.reverse,
          drainedAll := inbox.isEmpty }
      | StreamActorStep.yield next =>
        go fuel' next (StreamActorEvent.okWord 0) inbox sentCount sentRev logsRev
      | StreamActorStep.log tag v0 v1 next =>
        go fuel' next (StreamActorEvent.okWord 0) inbox sentCount sentRev
          ((tag, v0, v1) :: logsRev)
      | StreamActorStep.recv chanIdx next =>
        if chanIdx != 0 then
          { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse,
            drainedAll := inbox.isEmpty }
        else
          match inbox with
          | [] => go fuel' next (StreamActorEvent.err 32) [] sentCount sentRev logsRev
          | msg :: rest =>
            go fuel' next (StreamActorEvent.okObj msg 0) rest sentCount sentRev logsRev
      | StreamActorStep.sendFrozen chanIdx msg next =>
        if chanIdx != 1 then
          { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse,
            drainedAll := inbox.isEmpty }
        else
          let nextEv :=
            match epipeOnSend with
            | some k => if k == sentCount then StreamActorEvent.err 32 else StreamActorEvent.okWord 0
            | none => StreamActorEvent.okWord 0
          go fuel' next nextEv inbox (sentCount + 1) (msg :: sentRev) logsRev
      | _ =>
        { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse,
          drainedAll := inbox.isEmpty }
  go maxSteps GrepvState.init initEv inMsgs 0 [] []

private def simGrepvStream (needle : String) (chunks : List ByteArray) : SimResult :=
  let totalBytes : UInt64 := chunks.foldl (fun acc c => acc + byteArrayLenU64 c) 0
  let totalChunks : UInt64 := listLenU64 chunks
  let rec mkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes totalChunks]
    | c :: rest => StreamMsg.chunk seq c :: mkMsgs (seq + 1) rest
  simGrepvActor (StreamActorEvent.okCfg (StreamConfig.pattern needle) 0) (mkMsgs 0 chunks)

private def collectOutBytes (msgs : List StreamMsg) :
    Option (List UInt8 × List Nat × UInt64 × UInt64) :=
  let rec go (acc : List UInt8) (sizesRev : List Nat) (seq : UInt64) :
      List StreamMsg → Option (List UInt8 × List Nat × UInt64 × UInt64)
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

private def isExit (step : StreamActorStep GrepvState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  -- 1. Basic filtering, duality with `IxOS.Stream.grepAll`, idempotence & mutual orthogonality
  let mixed := toBytes "alpha line\nIxOS chunk one\nbeta line\nfinal chunk"
  let needle := toBytes "chunk"
  let gKeep := IxOS.Stream.grepAll needle mixed
  let gvKeep := grepvAll needle mixed
  check "ix-grepv basic filtering, duality with grepAll, idempotence & orthogonality"
    (gvKeep == toBytes "alpha line\nbeta line\n" &&
     gKeep == toBytes "IxOS chunk one\nfinal chunk" &&
     gKeep.length + gvKeep.length == mixed.length &&
     grepvAll needle gvKeep == gvKeep &&
     IxOS.Stream.grepAll needle gvKeep == [] &&
     grepvAll needle gKeep == [])

  -- 2. Empty needle, empty input, no-match needle, all-match needle
  let linesNl := toBytes "one\ntwo\nthree\n"
  check "ix-grepv empty needle emits [], dual to grepAll [] bs == bs, and empty input emits []"
    (grepvAll [] mixed == [] &&
     IxOS.Stream.grepAll [] mixed == mixed &&
     grepvFlushCarry [] (toBytes "carry") == [] &&
     grepvAll needle [] == [] &&
     grepvAll [] [] == [] &&
     grepvFlushCarry needle [] == [] &&
     grepvAll (toBytes "ABSENT") mixed == mixed &&
     grepvAll (toBytes "e") (toBytes "one\nthree\nfive\n") == [])

  -- 3. Missing trailing newline: non-matching carry kept, matching carry dropped, single-line & `\n` needle
  let tailKeep := toBytes "skip me\nkeep tail"
  let tailDrop := toBytes "keep head\nskip tail"
  let singleLine := toBytes "solo partial line"
  check "ix-grepv handles missing trailing newline (keep/drop carry), solo line & newline needle"
    (grepvAll (toBytes "skip") tailKeep == toBytes "keep tail" &&
     grepvAll (toBytes "skip") tailDrop == toBytes "keep head\n" &&
     grepvAll (toBytes "partial") singleLine == [] &&
     grepvAll (toBytes "other") singleLine == singleLine &&
     grepvAll (toBytes "\n") tailKeep == toBytes "keep tail" &&
     grepvAll (toBytes "\n") linesNl == [] &&
     (IxOS.Stream.grepAll (toBytes "\n") tailKeep).length +
       (grepvAll (toBytes "\n") tailKeep).length == tailKeep.length)

  -- 4. Mid-token & mid-line 2-chunk and 3-chunk splits
  let c2a := mixed.take 17 -- splits right inside "chunk"
  let c2b := mixed.drop 17
  let (o21, k21) := grepvStepChunk needle [] c2a
  let (o22, k22) := grepvStepChunk needle k21 c2b
  let res2 := o21 ++ o22 ++ grepvFlushCarry needle k22

  let c3a := mixed.take 5          -- splits inside "alpha"
  let c3b := (mixed.drop 5).take 13 -- crosses `\n` and splits inside "chunk"
  let c3c := mixed.drop 18          -- carries through "beta line\nfinal chunk"
  let (o31, k31) := grepvStepChunk needle [] c3a
  let (o32, k32) := grepvStepChunk needle k31 c3b
  let (o33, k33) := grepvStepChunk needle k32 c3c
  let res3 := o31 ++ o32 ++ o33 ++ grepvFlushCarry needle k33

  let (go31, gk31) := IxOS.Stream.grepStepChunk needle [] c3a
  let (go32, gk32) := IxOS.Stream.grepStepChunk needle gk31 c3b
  let (go33, gk33) := IxOS.Stream.grepStepChunk needle gk32 c3c
  let gres3 := go31 ++ go32 ++ go33 ++ IxOS.Stream.grepFlushCarry needle gk33

  check "ix-grepv mid-token 2-chunk & 3-chunk splits match grepvAll + share exact carry with grep"
    (res2 == gvKeep &&
     res3 == gvKeep &&
     k31 == gk31 && k32 == gk32 && k33 == gk33 &&
     gres3.length + res3.length == mixed.length)

  -- 5. `runStreamGrepvDyn` positive 3-chunk + empty-chunk streaming test
  let sim3 := simGrepvStream "chunk" [toBA c3a, ByteArray.empty, toBA c3b, toBA c3c]
  check "runStreamGrepvDyn streams 3 mid-token chunks (+ empty chunk), logs tag=707, exits 0"
    (sim3.exitCode == some 0 &&
     sim3.drainedAll &&
     match collectOutBytes sim3.sentMsgs with
     | some (bs, _, totB, totC) =>
       bs == gvKeep &&
       totB == UInt64.ofNat gvKeep.length &&
       sim3.logs == [(707, totB, totC)]
     | none => false)

  -- 6. Multi-slab > 4,093B streaming tests (`sendPending` and `sendFlush`)
  let keepLine := toBytes "KEEP-0123456789abcdef0123456789abcdef0123456789abcdef0123456789\n" -- 64B
  let dropLine := toBytes "DROP-secret-0123456789abcdef0123456789abcdef0123456789abcdef012\n" -- 64B
  let pairLines := keepLine ++ dropLine -- 128B
  let bigInput := repeatBytes 100 pairLines -- 12,800B (100 keep + 100 drop = 6,400B emitted)
  let simBig := simGrepvStream "secret" (splitChunks bigInput)
  let expectedBig := repeatBytes 100 keepLine -- 6,400B
  check "runStreamGrepvDyn filters 12,800B multi-chunk stream into ≤ 4,093B slabs with exact eof"
    (simBig.exitCode == some 0 &&
     simBig.drainedAll &&
     match collectOutBytes simBig.sentMsgs with
     | some (bs, sizes, totB, totC) =>
       bs == expectedBig &&
       totB == 6400 &&
       sizes.all (· ≤ maxChunkBytes.toNat) &&
       simBig.logs == [(707, 6400, totC)]
     | none => false)

  -- Long non-matching complete line (> 4,093B) exercises `sendPending` multi-slab splitting
  let longKeep := repeatBytes 5000 (toBytes "k")
  let longComplete := longKeep ++ toBytes "\nskip this\n"
  let simLongPending := simGrepvStream "skip" (splitChunks longComplete)
  check "runStreamGrepvDyn splits > 4,093B complete non-matching line in sendPending ([4093, 908])"
    (simLongPending.exitCode == some 0 &&
     simLongPending.drainedAll &&
     match collectOutBytes simLongPending.sentMsgs with
     | some (bs, sizes, totB, totC) =>
       bs == (longKeep ++ toBytes "\n") &&
       sizes == [4093, 908] &&
       totB == 5001 && totC == 2 &&
       simLongPending.logs == [(707, 5001, 2)]
     | none => false)

  -- Long non-matching trailing partial line (> 4,093B without `\n`) exercises `sendFlush` splitting
  let simLongFlush := simGrepvStream "skip" (splitChunks longKeep)
  check "runStreamGrepvDyn splits > 4,093B trailing non-matching carry in sendFlush ([4093, 907])"
    (simLongFlush.exitCode == some 0 &&
     simLongFlush.drainedAll &&
     match collectOutBytes simLongFlush.sentMsgs with
     | some (bs, sizes, totB, totC) =>
       bs == longKeep &&
       sizes == [4093, 907] &&
       totB == 5000 && totC == 2 &&
       simLongFlush.logs == [(707, 5000, 2)]
     | none => false)

  -- Long matching line (> 4,093B) is completely dropped
  let longMatch := longKeep ++ toBytes "skip"
  let simLongDrop := simGrepvStream "skip" (splitChunks longMatch)
  check "runStreamGrepvDyn drops > 4,093B matching carry cleanly with eof(0,0) + log 707"
    (simLongDrop.exitCode == some 0 &&
     simLongDrop.drainedAll &&
     simLongDrop.logs == [(707, 0, 0)] &&
     match collectOutBytes simLongDrop.sentMsgs with
     | some (bs, sizes, 0, 0) => bs == [] && sizes == []
     | _ => false)

  -- 7. Empty input (0 chunks) and empty needle (`""`) through `runStreamGrepvDyn`
  let simEmptyIn := simGrepvStream "anything" []
  let simEmptyNeedle := simGrepvStream "" [toBA c3a, toBA c3b, toBA c3c]
  check "runStreamGrepvDyn handles empty input and empty needle with eof(0,0) + log 707"
    (simEmptyIn.exitCode == some 0 && simEmptyIn.drainedAll &&
     simEmptyIn.logs == [(707, 0, 0)] &&
     simEmptyNeedle.exitCode == some 0 && simEmptyNeedle.drainedAll &&
     simEmptyNeedle.logs == [(707, 0, 0)] &&
     match collectOutBytes simEmptyIn.sentMsgs, collectOutBytes simEmptyNeedle.sentMsgs with
     | some ([], [], 0, 0), some ([], [], 0, 0) => true
     | _, _ => false)

  -- 8. Adversarial: non-`.pattern` config and unexpected startup events fail closed with `errInval` (22)
  let badInitEvents : List StreamActorEvent :=
    [ StreamActorEvent.okCfg (StreamConfig.file "foo.txt") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "a" "b") 0
    , StreamActorEvent.init
    , StreamActorEvent.okWord 0
    , StreamActorEvent.err 1
    ]
  let allRejected := badInitEvents.all fun ev =>
    let r := simGrepvActor ev []
    r.exitCode == some errInval && r.sentMsgs.isEmpty && r.logs.isEmpty
  check "runStreamGrepvDyn rejects non-pattern configs and bad init events with errInval (22)"
    allRejected

  -- 9. Adversarial: upstream `StreamMsg.err` propagation (log tag=709, exit errno)
  let resErr := simGrepvActor (StreamActorEvent.okCfg (StreamConfig.pattern "skip") 0)
    [ StreamMsg.chunk 0 (toBA (toBytes "keep\n"))
    , StreamMsg.err errAcces
    ]
  check "runStreamGrepvDyn propagates upstream StreamMsg.err 13, logs tag=709(13,0), exits 13"
    (resErr.exitCode == some errAcces &&
     resErr.logs == [(709, errAcces, 0)] &&
     match resErr.sentMsgs with
     | [StreamMsg.chunk 0 _, StreamMsg.err 13] => true
     | _ => false)

  -- 10. Adversarial: downstream EPIPE (32) in sendPending, sendFlush, afterEof, and waitIn
  let resEpipePending := simGrepvActor (StreamActorEvent.okCfg (StreamConfig.pattern "skip") 0)
    [ StreamMsg.chunk 0 (toBA longComplete)
    , StreamMsg.eof (UInt64.ofNat longComplete.length) 1
    ] (epipeOnSend := some 0)
  let resEpipeFlush := simGrepvActor (StreamActorEvent.okCfg (StreamConfig.pattern "skip") 0)
    [ StreamMsg.chunk 0 (toBA longKeep)
    , StreamMsg.eof (UInt64.ofNat longKeep.length) 1
    ] (epipeOnSend := some 0)
  let resEpipeEof := simGrepvActor (StreamActorEvent.okCfg (StreamConfig.pattern "skip") 0)
    [ StreamMsg.eof 0 0 ] (epipeOnSend := some 0)
  check "runStreamGrepvDyn exits 32 (EPIPE) on downstream close in all send/wait states"
    (resEpipePending.exitCode == some 32 &&
     resEpipeFlush.exitCode == some 32 &&
     resEpipeEof.exitCode == some 32 &&
     isExit (runStreamGrepvDyn (GrepvState.waitIn needle [] 0 0 0) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamGrepvDyn (GrepvState.sendPending needle [] 0 [] 3 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamGrepvDyn (GrepvState.sendFlush [] 3 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamGrepvDyn (GrepvState.afterEof 3 1) (StreamActorEvent.err 32)) 32)

  -- 11. 1-byte chunk splits, NUL/binary bytes 0x00..0xFF, and bounded maxLineBytes (64 KiB) cap!
  let sim1B := simGrepvStream "chunk" (mixed.map fun b => toBA [b])
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let simBin := simGrepvStream "A" (all256.map fun b => toBA [b])
  check "runStreamGrepvDyn handles 1-byte chunks & NUL/binary 0x00..0xFF verbatim"
    (sim1B.exitCode == some 0 && sim1B.drainedAll &&
     simBin.exitCode == some 0 && simBin.drainedAll &&
     match collectOutBytes sim1B.sentMsgs, collectOutBytes simBin.sentMsgs with
     | some (b1, _, _, _), some (b2, _, _, _) =>
       b1 == gvKeep && b2 == grepvAll (toBytes "A") all256
     | _, _ => false)

  let chunk4k := ByteArray.mk (Array.replicate 4096 (97 : UInt8))
  let exact64kChunks : List ByteArray := List.replicate 16 chunk4k -- 65,536B
  let over64kChunks : List ByteArray := exact64kChunks ++ [ByteArray.mk #[97]] -- 65,537B
  let simExact64k := simGrepvStream "z" exact64kChunks
  let simOver64k := simGrepvStream "z" over64kChunks
  check "runStreamGrepvDyn accepts exact maxLineBytes (65,536B) & rejects 65,537B with errNoMem (12)"
    (simExact64k.exitCode == some 0 && simExact64k.drainedAll &&
     (match collectOutBytes simExact64k.sentMsgs with
      | some (bs, _, 65536, 17) => bs.length == 65536 && bs.all (· == 97)
      | _ => false) &&
     simOver64k.exitCode == some errNoMem &&
     simOver64k.logs == [(709, errNoMem, 0)] &&
     match simOver64k.sentMsgs with
     | [StreamMsg.err e] => e == errNoMem
     | _ => false)

  IO.println "ALL IX-GREPV TESTS PASSED!"

end IxOSTests.Util.GrepvTest
