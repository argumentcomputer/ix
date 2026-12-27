import IxOS.Util.Lower

/-!
# `IxOSTests.Util.LowerTest` — Axiom Fences & Positive/Adversarial Tests for `ix-lower`

1. Exact `#guard_msgs in #print axioms` fences for every public theorem in `IxOS.Util.Lower`
   and for the executed actor driver `IxOS.Util.Lower.runStreamLower`.
2. Exhaustive 256-byte verification (bounds, idempotence, upper/lower duality, whitespace and
   newline preservation) plus positive and adversarial actor simulation tests covering normal
   multi-slab streams, empty input, missing trailing newline, empty intermediate chunks,
   exact `4,093B` / `4,094B` slab boundaries, adversarial `10,000B` and `270,000B` (`> 64 * 4,093B`)
   oversized incoming chunks with zero truncation, unexpected startup `StreamConfig` rejection,
   upstream `StreamMsg.err` propagation, and downstream `EPIPE`.
-/

set_option autoImplicit false

namespace IxOSTests.Util.LowerTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Lower

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Lower.asciiLowerByte_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerByte_upper

/-- info: 'IxOS.Util.Lower.asciiLowerByte_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerByte_other

/-- info: 'IxOS.Util.Lower.asciiLowerByte_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerByte_idem

/-- info: 'IxOS.Util.Lower.asciiLowerByte_asciiUpperByte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerByte_asciiUpperByte

/-- info: 'IxOS.Util.Lower.asciiUpperByte_asciiLowerByte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiUpperByte_asciiLowerByte

/-- info: 'IxOS.Util.Lower.asciiLowerList_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerList_eq_map

/-- info: 'IxOS.Util.Lower.asciiLowerList_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerList_length

/-- info: 'IxOS.Util.Lower.asciiLowerList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerList_append

/-- info: 'IxOS.Util.Lower.asciiLowerList_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerList_idem

/-- info: 'IxOS.Util.Lower.asciiLowerList_asciiUpperList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerList_asciiUpperList

/-- info: 'IxOS.Util.Lower.asciiUpperList_asciiLowerList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiUpperList_asciiLowerList

/-- info: 'IxOS.Util.Lower.asciiLowerBytes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerBytes_size

/-- info: 'IxOS.Util.Lower.asciiLowerBytes_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerBytes_idem

/-- info: 'IxOS.Util.Lower.asciiLowerBytes_asciiUpperBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerBytes_asciiUpperBytes

/-- info: 'IxOS.Util.Lower.asciiUpperBytes_asciiLowerBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiUpperBytes_asciiLowerBytes

/-- info: 'IxOS.Util.Lower.asciiLowerByte_preserves_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerByte_preserves_space

/-- info: 'IxOS.Util.Lower.asciiLowerByte_preserves_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.asciiLowerByte_preserves_newline

/-- info: 'IxOS.Util.Lower.textStats_updateList_asciiLowerList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.textStats_updateList_asciiLowerList

/-- info: 'IxOS.Util.Lower.takeLowerChunk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.takeLowerChunk_spec

/-- info: 'IxOS.Util.Lower.takeLowerChunk_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.takeLowerChunk_length_le

/-- info: 'IxOS.Util.Lower.takeLowerChunk_lossless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.takeLowerChunk_lossless

/-- info: 'IxOS.Util.Lower.takeLowerChunk_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.takeLowerChunk_count

/-- info: 'IxOS.Util.Lower.takeLowerChunk_tail_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.takeLowerChunk_tail_lt

/-- info: 'IxOS.Util.Lower.runStreamLower_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_init

/-- info: 'IxOS.Util.Lower.runStreamLower_rejects_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_rejects_cfg

/-- info: 'IxOS.Util.Lower.runStreamLower_empty_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_empty_chunk

/-- info: 'IxOS.Util.Lower.runStreamLower_waitIn_chunk_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_waitIn_chunk_size_le

/-- info: 'IxOS.Util.Lower.runStreamLower_sendPending_chunk_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_sendPending_chunk_size_le

/-- info: 'IxOS.Util.Lower.runStreamLower_err_propagates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_err_propagates

/-- info: 'IxOS.Util.Lower.runStreamLower_eof_emits_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_eof_emits_counts

/-- info: 'IxOS.Util.Lower.runStreamLower_epipe_sendPending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_epipe_sendPending

/-- info: 'IxOS.Util.Lower.runStreamLower_epipe_afterEof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_epipe_afterEof

/-- info: 'IxOS.Util.Lower.runStreamLower_epipe_waitIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower_epipe_waitIn

/-- info: 'IxOS.Util.Lower.runStreamLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Lower.runStreamLower

/-! ## 2. Actor Simulator & Positive / Adversarial Test Suite -/

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"LOWER TEST FAILED: {name}"
  IO.println s!"  [PASS] {name}"

private def toBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def toBA (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private structure SimResult where
  exitCode : Option UInt64
  sentMsgs : List StreamMsg
  logs     : List (UInt64 × UInt64 × UInt64)

/-- Deterministic actor simulator matching `IxOS/tender/tender.c` `ixos_actor_entry`:
delivers `StreamActorEvent.init` after `yield` and `log` (`tender.c:2948,2964`), `okWord 0`
after `sendFrozen` (or `err 32` on `epipeOnSend`), and `okObj msg 0` on `recv 0`. -/
private def simLowerActor (initEv : StreamActorEvent) (inMsgs : List StreamMsg)
    (epipeOnSend : Option Nat := none) (maxSteps : Nat := 1024) : SimResult :=
  let rec go (fuel : Nat) (st : LowerState) (ev : StreamActorEvent)
      (inbox : List StreamMsg) (sentCount : Nat)
      (sentRev : List StreamMsg) (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
    match fuel with
    | 0 => { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse }
    | fuel' + 1 =>
      match runStreamLower st ev with
      | StreamActorStep.exit code =>
        { exitCode := some code, sentMsgs := sentRev.reverse, logs := logsRev.reverse }
      | StreamActorStep.yield next =>
        go fuel' next StreamActorEvent.init inbox sentCount sentRev logsRev
      | StreamActorStep.log tag v0 v1 next =>
        go fuel' next StreamActorEvent.init inbox sentCount sentRev ((tag, v0, v1) :: logsRev)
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
  go maxSteps LowerState.init initEv inMsgs 0 [] []

private def extractStreamData (msgs : List StreamMsg) :
    Option (List UInt8 × List Nat × UInt64 × UInt64) :=
  let rec go (accRev : List (List UInt8)) (accSizes : List Nat) (accLen : UInt64) (expSeq : UInt64) :
      List StreamMsg → Option (List UInt8 × List Nat × UInt64 × UInt64)
    | [StreamMsg.eof totalBytes totalChunks] =>
      if totalBytes == accLen && totalChunks == expSeq then
        some (accRev.reverse.flatten, accSizes.reverse, totalBytes, totalChunks)
      else none
    | StreamMsg.chunk seq data :: rest =>
      if seq != expSeq || data.size > maxChunkBytes.toNat then none
      else go (data.data.toList :: accRev) (data.size :: accSizes)
              (accLen + UInt64.ofNat data.size) (expSeq + 1) rest
    | _ => none
  go [] [] 0 0 msgs

private def isExit (step : StreamActorStep LowerState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

def runTests : IO Unit := do
  -- 1. Exhaustive 256-byte verification: exact mapping, boundaries, idempotence, duality,
  --    whitespace and newline preservation
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let exhaustiveOk := all256.all fun b =>
    let lb := asciiLowerByte b
    let expected := if 65 ≤ b.toNat && b.toNat ≤ 90 then b + 32 else b
    lb == expected &&
    asciiLowerByte lb == lb &&
    asciiLowerByte (asciiUpperByte b) == lb &&
    asciiUpperByte lb == asciiUpperByte b &&
    isSpaceByte lb == isSpaceByte b &&
    isNewlineByte lb == isNewlineByte b
  check "ix-lower exhaustive 256-byte spec, boundaries (@/A/Z/[), idempotence, duality & space/nl"
    (exhaustiveOk &&
     asciiLowerByte 64 == 64 && asciiLowerByte 65 == 97 &&
     asciiLowerByte 90 == 122 && asciiLowerByte 91 == 91 &&
     asciiLowerByte 0 == 0 && asciiLowerByte 128 == 128 && asciiLowerByte 255 == 255)

  -- 2. Mixed ASCII, non-ASCII UTF-8 bytes, empty input, duality & chunk invariance
  let mixed : List UInt8 :=
    toBytes "Hello, IxOS Capability Shell 0123! @[`{\t\r\n" ++ [0x00, 0x7F, 0x80, 0xC3, 0x89, 0xFF]
  let expectedMixed : List UInt8 :=
    toBytes "hello, ixos capability shell 0123! @[`{\t\r\n" ++ [0x00, 0x7F, 0x80, 0xC3, 0x89, 0xFF]
  let p1 := mixed.take 11
  let p2 := (mixed.drop 11).take 15
  let p3 := mixed.drop 26
  check "ix-lower mixed ASCII + non-ASCII + empty + 3-chunk append + upper/lower duality"
    (asciiLowerList mixed == expectedMixed &&
     asciiLowerList [] == [] &&
     asciiLowerList (asciiLowerList mixed) == expectedMixed &&
     asciiLowerList (asciiUpperList mixed) == expectedMixed &&
     asciiUpperList (asciiLowerList mixed) == asciiUpperList mixed &&
     asciiLowerList p1 ++ asciiLowerList p2 ++ asciiLowerList p3 == expectedMixed &&
     (asciiLowerBytes (toBA mixed)).data.toList == expectedMixed &&
     (asciiLowerBytes (asciiUpperBytes (toBA mixed))).data.toList == expectedMixed &&
     (asciiUpperBytes (asciiLowerBytes (toBA mixed))).data.toList == asciiUpperList mixed)

  -- 3. Multi-slab 10,000B `TextStats` preservation & streaming actor end-to-end
  let pat := toBytes "IxOS PF_R Chunk 42!\n"
  let bigBytes := repeatBytes 500 pat -- 10,000 bytes
  let bigChunks := splitChunks bigBytes -- [4093, 4093, 1814]
  let rawStats := TextStats.updateList TextStats.empty bigBytes
  let lowStats := TextStats.updateList TextStats.empty (asciiLowerList bigBytes)
  let bigMsgs : List StreamMsg :=
    (bigChunks.zipIdx.map fun (ba, i) => StreamMsg.chunk (UInt64.ofNat i) ba) ++
    [StreamMsg.eof (UInt64.ofNat bigBytes.length) (UInt64.ofNat bigChunks.length)]
  let resBig := simLowerActor StreamActorEvent.init bigMsgs
  let expectedBig := asciiLowerList bigBytes
  let okBig :=
    rawStats.bytes == lowStats.bytes &&
    rawStats.words == lowStats.words &&
    rawStats.lines == lowStats.lines &&
    rawStats.inW == lowStats.inW &&
    match extractStreamData resBig.sentMsgs with
    | some (outBs, sizes, totB, totC) =>
      resBig.exitCode == some 0 &&
      outBs == expectedBig &&
      sizes == [4093, 4093, 1814] &&
      totB == 10000 && totC == 3 &&
      resBig.logs == [(708, 10000, 3)]
    | none => false
  check "runStreamLower 10,000B 3-chunk stream preserves TextStats, emits [4093,4093,1814], tag=708"
    okBig

  -- 4. Exact slab-boundary tests: 4,093B (1 chunk [4093]) and 4,094B (2 chunks [4093, 1])
  let exact4093 := bigBytes.take 4093
  let exact4094 := bigBytes.take 4094
  let res4093 := simLowerActor StreamActorEvent.init
    [StreamMsg.chunk 0 (toBA exact4093), StreamMsg.eof 4093 1]
  let res4094 := simLowerActor StreamActorEvent.init
    [StreamMsg.chunk 0 (toBA exact4094), StreamMsg.eof 4094 1]
  let okBoundary :=
    (match extractStreamData res4093.sentMsgs with
     | some (bs, sizes, 4093, 1) =>
       res4093.exitCode == some 0 && bs == asciiLowerList exact4093 &&
       sizes == [4093] && res4093.logs == [(708, 4093, 1)]
     | _ => false) &&
    (match extractStreamData res4094.sentMsgs with
     | some (bs, sizes, 4094, 2) =>
       res4094.exitCode == some 0 && bs == asciiLowerList exact4094 &&
       sizes == [4093, 1] && res4094.logs == [(708, 4094, 2)]
     | _ => false)
  check "runStreamLower exact slab boundaries: 4,093B -> [4093] and 4,094B -> [4093, 1]"
    okBoundary

  -- 5. Empty stream (0 chunks) + missing trailing newline + skipped empty intermediate chunk
  let resEmpty := simLowerActor StreamActorEvent.init [StreamMsg.eof 0 0]
  let resNoNl := simLowerActor StreamActorEvent.init
    [ StreamMsg.chunk 0 (toBA (toBytes "HEL"))
    , StreamMsg.chunk 1 ByteArray.empty
    , StreamMsg.chunk 2 (toBA (toBytes "LO WORLD"))
    , StreamMsg.eof 11 3
    ]
  let okEmptyNoNl :=
    (match extractStreamData resEmpty.sentMsgs with
     | some (bs, sizes, 0, 0) =>
       resEmpty.exitCode == some 0 && bs == [] && sizes == [] && resEmpty.logs == [(708, 0, 0)]
     | _ => false) &&
    (match extractStreamData resNoNl.sentMsgs with
     | some (bs, sizes, 11, 2) =>
       resNoNl.exitCode == some 0 && bs == toBytes "hello world" &&
       sizes == [3, 8] && resNoNl.logs == [(708, 11, 2)]
     | _ => false)
  check "runStreamLower empty stream, missing trailing \\n, and empty intermediate chunk skip"
    okEmptyNoNl

  -- 6. Adversarial oversized single incoming chunks: 10,000B and 270,000B (> 64 * 4,093B = 261,952B!)
  let resOversized := simLowerActor StreamActorEvent.init
    [ StreamMsg.chunk 0 (toBA bigBytes)
    , StreamMsg.eof (UInt64.ofNat bigBytes.length) 1
    ]
  let okOversized :=
    match extractStreamData resOversized.sentMsgs with
    | some (outBs, sizes, totB, totC) =>
      resOversized.exitCode == some 0 &&
      outBs == expectedBig &&
      sizes == [4093, 4093, 1814] &&
      sizes.all (· ≤ maxChunkBytes.toNat) &&
      totB == 10000 && totC == 3 &&
      resOversized.logs == [(708, 10000, 3)]
    | none => false
  check "runStreamLower splits adversarial 10,000B single chunk into [4093,4093,1814] (≤ 4093B)"
    okOversized

  let hugeBytes := repeatBytes 13500 pat -- 270,000 bytes (> 64 * 4,093 = 261,952B!)
  let expectedHuge := asciiLowerList hugeBytes
  let expectedHugeSizes := List.replicate 65 4093 ++ [3955]
  let resHuge := simLowerActor StreamActorEvent.init
    [ StreamMsg.chunk 0 (toBA hugeBytes)
    , StreamMsg.eof 270000 1
    ]
  let okHuge :=
    match extractStreamData resHuge.sentMsgs with
    | some (outBs, sizes, totB, totC) =>
      resHuge.exitCode == some 0 &&
      outBs == expectedHuge &&
      sizes == expectedHugeSizes &&
      sizes.all (· ≤ maxChunkBytes.toNat) &&
      totB == 270000 && totC == 66 &&
      resHuge.logs == [(708, 270000, 66)]
    | none => false
  check "runStreamLower splits adversarial 270,000B single chunk into 65x4093 + 3955 (0 truncation)"
    okHuge

  -- 7. Adversarial: unexpected startup events (okCfg / okWord / err) fail closed with errInval (22)
  let badStarts : List StreamActorEvent :=
    [ StreamActorEvent.okCfg (StreamConfig.pattern "10") 0
    , StreamActorEvent.okCfg (StreamConfig.file "foo.txt") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "a" "b") 0
    , StreamActorEvent.okWord 0
    , StreamActorEvent.err 1
    ]
  let allBadRejected := badStarts.all fun ev =>
    let r := simLowerActor ev []
    r.exitCode == some errInval && r.sentMsgs.isEmpty && r.logs.isEmpty
  check "runStreamLower rejects unexpected startup events/StreamConfig with errInval (22)"
    allBadRejected

  -- 8. Adversarial: upstream `StreamMsg.err` propagation (log tag=709, exit errno)
  let resErr := simLowerActor StreamActorEvent.init
    [ StreamMsg.chunk 0 (toBA (toBytes "ABC\n"))
    , StreamMsg.err errAcces
    ]
  let okErr :=
    resErr.exitCode == some errAcces &&
    resErr.logs == [(709, errAcces, 0)] &&
    (match resErr.sentMsgs with
     | [StreamMsg.chunk 0 ba, StreamMsg.err e] =>
       ba.data.toList == toBytes "abc\n" && e == errAcces
     | _ => false)
  check "runStreamLower propagates StreamMsg.err 13, logs tag=709(13,0), exits 13"
    okErr

  -- 9. Adversarial: downstream EPIPE on normal send, oversized split send, eof send, and recv err
  let resEpipeFirst := simLowerActor StreamActorEvent.init bigMsgs (epipeOnSend := some 0)
  let resEpipeSplit := simLowerActor StreamActorEvent.init
    [StreamMsg.chunk 0 (toBA bigBytes), StreamMsg.eof 10000 1] (epipeOnSend := some 1)
  let resEpipeEof := simLowerActor StreamActorEvent.init
    [StreamMsg.chunk 0 (toBA (toBytes "HI")), StreamMsg.eof 2 1] (epipeOnSend := some 1)
  let resUpstreamPipe := simLowerActor StreamActorEvent.init []
  check "runStreamLower exits 32 (EPIPE) on downstream close (chunk/split/eof) and recv error"
    (resEpipeFirst.exitCode == some 32 &&
     resEpipeSplit.exitCode == some 32 &&
     resEpipeEof.exitCode == some 32 &&
     resUpstreamPipe.exitCode == some 32 &&
     isExit (runStreamLower (LowerState.sendPending [] 1 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamLower (LowerState.sendPending [65, 66] 1 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamLower (LowerState.afterEof 1 1) (StreamActorEvent.err 32)) 32)

  IO.println "ALL IX-LOWER TESTS PASSED!"

end IxOSTests.Util.LowerTest
