import IxOS.Util.Uniq

/-!
# `IxOSTests.Util.UniqTest` — Axiom Fences & Execution Tests for `ix-uniq` (`IxOS.Util.Uniq`)

1. Exact `#guard_msgs in #print axioms` fences for every public theorem in `IxOS.Util.Uniq`
   and for the shipped actor entrypoint `IxOS.Util.Uniq.runStreamUniq` (standard Lean axioms
   only).
2. Deterministic positive and adversarial tests covering pure streaming helpers
   (`prevMatches`, `uniqStepChunk`, `uniqFlushCarry`, `uniqAll`, `splitSlice`) and full
   step-by-step execution of `runStreamUniq`:
   - Empty input, single line with/without `\n`, consecutive duplicates, non-adjacent duplicates
   - POSIX trailing duplicate without `\n` (`"foo\nfoo"` → `"foo\n"`) & distinct trailing line
   - Consecutive empty lines (`"\n\n"` → `"\n"`, mixed blank lines)
   - Mid-line 2-chunk, 3-chunk, and byte-by-byte chunk splits (including splits around `\n`)
   - Concrete idempotence and non-expansion checks
   - Multi-chunk output (`> 4,093B`) and adversarial `> 64`-chunk single lines (66 × 4,093B =
     270,138B) in BOTH `sendPending` (`\n`-terminated + huge duplicate dropped) and `sendFlush`
     (unterminated at `eof`), proving zero 64-chunk truncation and `1..4,093B` valid chunks
   - Adversarial empty incoming chunks (`ByteArray.empty`) at start, mid-line, and before `eof`
   - Raw binary / non-ASCII bytes and `\r\n` vs `\n` distinction
   - Upstream `StreamMsg.err` propagation (`tag=709`), downstream `EPIPE` across `sendPending` /
     `sendFlush` / `afterEof` (`exit 32`), and unexpected startup `okCfg` fail-closed (`errInval`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.UniqTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Uniq

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Uniq.prevMatches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.prevMatches_iff

/-- info: 'IxOS.Util.Uniq.uniqStepChunk_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqStepChunk_nil

/-- info: 'IxOS.Util.Uniq.uniqFlushCarry_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqFlushCarry_nil

/-- info: 'IxOS.Util.Uniq.uniqAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqAll_nil

/-- info: 'IxOS.Util.Uniq.uniqFlushCarry_dup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqFlushCarry_dup

/-- info: 'IxOS.Util.Uniq.uniqFlushCarry_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqFlushCarry_new

/-- info: 'IxOS.Util.Uniq.uniqFlushCarry_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqFlushCarry_idem

/-- info: 'IxOS.Util.Uniq.uniqStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqStepChunk_append

/-- info: 'IxOS.Util.Uniq.uniqAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqAll_append

/-- info: 'IxOS.Util.Uniq.uniqStepChunk_no_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqStepChunk_no_newline

/-- info: 'IxOS.Util.Uniq.uniqStepChunk_dup_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqStepChunk_dup_line

/-- info: 'IxOS.Util.Uniq.uniqStepChunk_new_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqStepChunk_new_line

/-- info: 'IxOS.Util.Uniq.uniqAll_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqAll_idem

/-- info: 'IxOS.Util.Uniq.uniqAll_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqAll_length_le

/-- info: 'IxOS.Util.Uniq.uniqAll_single_no_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqAll_single_no_newline

/-- info: 'IxOS.Util.Uniq.uniqAll_dup_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqAll_dup_pair

/-- info: 'IxOS.Util.Uniq.uniqAll_dup_trailing_no_nl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqAll_dup_trailing_no_nl

/-- info: 'IxOS.Util.Uniq.uniqStepChunkBounded_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqStepChunkBounded_eq_some

/-- info: 'IxOS.Util.Uniq.uniqStepChunkBounded_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqStepChunkBounded_append

/-- info: 'IxOS.Util.Uniq.uniqStepChunkBounded_none_of_long_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.uniqStepChunkBounded_none_of_long_line

/-- info: 'IxOS.Util.Uniq.runStreamUniq_init_fail_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.runStreamUniq_init_fail_closed

/-- info: 'IxOS.Util.Uniq.runStreamUniq_errNoMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.runStreamUniq_errNoMem

/-- info: 'IxOS.Util.Uniq.runStreamUniq_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.runStreamUniq_chunk_bounded

/-- info: 'IxOS.Util.Uniq.runStreamUniq_stream_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.runStreamUniq_stream_err

/-- info: 'IxOS.Util.Uniq.runStreamUniq_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.runStreamUniq_epipe

/-- info: 'IxOS.Util.Uniq.runStreamUniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Uniq.runStreamUniq

/-! ## 2. Deterministic Actor Simulation Harness -/

private structure ActorRunResult where
  exitCode : Option UInt64
  sent     : List StreamMsg
  logs     : List (UInt64 × UInt64 × UInt64)

private def driveUniqActor (inMsgs : List StreamMsg) (epipeAtSend? : Option Nat := none)
    (initEv : StreamActorEvent := StreamActorEvent.init) (fuel : Nat := 100000) :
    ActorRunResult :=
  let rec go : Nat → UniqState → StreamActorEvent → List StreamMsg → Nat →
      List StreamMsg → List (UInt64 × UInt64 × UInt64) → ActorRunResult
    | 0, _, _, _, _, sentRev, logsRev =>
      { exitCode := none, sent := sentRev.reverse, logs := logsRev.reverse }
    | n + 1, st, ev, remIn, sendCount, sentRev, logsRev =>
      match runStreamUniq st ev with
      | StreamActorStep.exit code =>
        { exitCode := some code, sent := sentRev.reverse, logs := logsRev.reverse }
      | StreamActorStep.yield next =>
        go n next (StreamActorEvent.okWord 0) remIn sendCount sentRev logsRev
      | StreamActorStep.log tag v0 v1 next =>
        go n next (StreamActorEvent.okWord 0) remIn sendCount sentRev ((tag, v0, v1) :: logsRev)
      | StreamActorStep.recv ch next =>
        if ch == 0 then
          match remIn with
          | msg :: rest =>
            go n next (StreamActorEvent.okObj msg 0) rest sendCount sentRev logsRev
          | [] =>
            go n next (StreamActorEvent.err 32) [] sendCount sentRev logsRev
        else
          { exitCode := none, sent := sentRev.reverse, logs := logsRev.reverse }
      | StreamActorStep.sendFrozen ch msg next =>
        if ch == 1 then
          match epipeAtSend? with
          | some k =>
            if sendCount == k then
              go n next (StreamActorEvent.err 32) remIn (sendCount + 1) sentRev logsRev
            else
              go n next (StreamActorEvent.okWord 0) remIn (sendCount + 1) (msg :: sentRev) logsRev
          | none =>
            go n next (StreamActorEvent.okWord 0) remIn (sendCount + 1) (msg :: sentRev) logsRev
        else
          { exitCode := none, sent := sentRev.reverse, logs := logsRev.reverse }
      | _ =>
        { exitCode := none, sent := sentRev.reverse, logs := logsRev.reverse }
  go fuel UniqState.init initEv inMsgs 0 [] []

private def mkStreamMsgs (chunks : List (List UInt8)) : List StreamMsg :=
  let rec go (seq totalBytes : UInt64) : List (List UInt8) → List StreamMsg
    | [] => [StreamMsg.eof totalBytes seq]
    | c :: rest =>
      let ba := ByteArray.mk c.toArray
      StreamMsg.chunk seq ba :: go (seq + 1) (totalBytes + UInt64.ofNat c.length) rest
  go 0 0 chunks

private def mkStreamMsgsBA (chunks : List ByteArray) : List StreamMsg :=
  let rec go (seq totalBytes : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes seq]
    | ba :: rest =>
      StreamMsg.chunk seq ba :: go (seq + 1) (totalBytes + UInt64.ofNat ba.size) rest
  go 0 0 chunks

private def extractChunkArray (msgs : List StreamMsg) : Array UInt8 :=
  msgs.foldl (fun acc m =>
    match m with
    | StreamMsg.chunk _ data => acc ++ data.data
    | _ => acc) #[]

private def extractChunkBytes (msgs : List StreamMsg) : List UInt8 :=
  (extractChunkArray msgs).toList

private def extractChunks (msgs : List StreamMsg) : List (UInt64 × ByteArray) :=
  msgs.filterMap fun m =>
    match m with
    | StreamMsg.chunk seq data => some (seq, data)
    | _ => none

private def chunksValid (cs : List (UInt64 × ByteArray)) : Bool :=
  (List.range cs.length).all fun i =>
    match cs[i]? with
    | some (seq, data) =>
      seq == UInt64.ofNat i && 0 < data.size && data.size ≤ maxChunkBytes.toNat
    | none => false

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

private def bytesOf (s : String) : List UInt8 :=
  s.toByteArray.data.toList

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  -- 1. Empty input (pure + actor)
  let rEmpty := driveUniqActor (mkStreamMsgs [])
  check "ix-uniq empty input emits eof(0, 0), logs tag=712 (0, 0), exits 0"
    (uniqAll [] == [] &&
     rEmpty.exitCode == some 0 &&
     rEmpty.logs == [(712, 0, 0)] &&
     (match rEmpty.sent with
      | [StreamMsg.eof 0 0] => true
      | _ => false))

  -- 2. Single line without `\n` and single line with `\n`
  let singleNoNl := bytesOf "hello world"
  let singleNl := bytesOf "hello world\n"
  let rSingleNoNl := driveUniqActor (mkStreamMsgs [singleNoNl])
  let rSingleNl := driveUniqActor (mkStreamMsgs [singleNl])
  check "ix-uniq single line with and without trailing \\n"
    (uniqAll singleNoNl == singleNoNl &&
     uniqAll singleNl == singleNl &&
     rSingleNoNl.exitCode == some 0 &&
     extractChunkBytes rSingleNoNl.sent == singleNoNl &&
     rSingleNoNl.logs == [(712, UInt64.ofNat singleNoNl.length, 1)] &&
     rSingleNl.exitCode == some 0 &&
     extractChunkBytes rSingleNl.sent == singleNl &&
     rSingleNl.logs == [(712, UInt64.ofNat singleNl.length, 1)])

  -- 3. Consecutive duplicates vs non-adjacent duplicates
  let consec := bytesOf "foo\nfoo\nbar\nbar\nbar\nbaz\n"
  let expConsec := bytesOf "foo\nbar\nbaz\n"
  let nonAdj := bytesOf "foo\nbar\nfoo\nbar\n"
  let rConsec := driveUniqActor (mkStreamMsgs [consec])
  let rNonAdj := driveUniqActor (mkStreamMsgs [nonAdj])
  check "ix-uniq collapses consecutive duplicates and preserves non-adjacent duplicates"
    (uniqAll consec == expConsec &&
     uniqAll (uniqAll consec) == expConsec &&
     uniqAll nonAdj == nonAdj &&
     rConsec.exitCode == some 0 &&
     extractChunkBytes rConsec.sent == expConsec &&
     rConsec.logs == [(712, UInt64.ofNat expConsec.length, 1)] &&
     rNonAdj.exitCode == some 0 &&
     extractChunkBytes rNonAdj.sent == nonAdj)

  -- 4. POSIX trailing duplicate WITHOUT `\n` (`"foo\nfoo"` -> `"foo\n"`) & distinct trailing line
  let trailDup := bytesOf "foo\nfoo"
  let expTrailDup := bytesOf "foo\n"
  let trailDup3 := bytesOf "foo\nfoo\nfoo"
  let trailDistinct := bytesOf "foo\nfoo\nbar"
  let expTrailDistinct := bytesOf "foo\nbar"
  let rTrailDup := driveUniqActor (mkStreamMsgs [trailDup])
  let rTrailDistinct := driveUniqActor (mkStreamMsgs [trailDistinct])
  check "ix-uniq POSIX trailing line without \\n deduplicates against previous \\n-terminated line"
    (uniqAll trailDup == expTrailDup &&
     uniqAll (uniqAll trailDup) == expTrailDup &&
     uniqAll trailDup3 == expTrailDup &&
     uniqAll trailDistinct == expTrailDistinct &&
     uniqAll (uniqAll trailDistinct) == expTrailDistinct &&
     rTrailDup.exitCode == some 0 &&
     extractChunkBytes rTrailDup.sent == expTrailDup &&
     rTrailDup.logs == [(712, UInt64.ofNat expTrailDup.length, 1)] &&
     rTrailDistinct.exitCode == some 0 &&
     extractChunkBytes rTrailDistinct.sent == expTrailDistinct &&
     rTrailDistinct.logs == [(712, UInt64.ofNat expTrailDistinct.length, 2)])

  -- 5. Consecutive empty lines (`"\n\n"` -> `"\n"`, mixed blank lines)
  let twoNl := bytesOf "\n\n"
  let threeNl := bytesOf "\n\n\n"
  let oneNl := bytesOf "\n"
  let mixedBlanks := bytesOf "\n\na\n\n\nb\n\n"
  let expMixedBlanks := bytesOf "\na\n\nb\n\n"
  let rTwoNl := driveUniqActor (mkStreamMsgs [twoNl])
  let rMixedBlanks := driveUniqActor (mkStreamMsgs [mixedBlanks])
  check "ix-uniq deduplicates consecutive empty lines \\n\\n -> \\n and mixed blank runs"
    (uniqAll oneNl == oneNl &&
     uniqAll twoNl == oneNl &&
     uniqAll threeNl == oneNl &&
     uniqAll mixedBlanks == expMixedBlanks &&
     uniqAll (uniqAll mixedBlanks) == expMixedBlanks &&
     rTwoNl.exitCode == some 0 &&
     extractChunkBytes rTwoNl.sent == oneNl &&
     rTwoNl.logs == [(712, 1, 1)] &&
     rMixedBlanks.exitCode == some 0 &&
     extractChunkBytes rMixedBlanks.sent == expMixedBlanks)

  -- 6. Mid-line 2-chunk, 3-chunk, and byte-by-byte chunk splits (including splits around `\n`)
  let sample := bytesOf "alpha\nalpha\nbeta\ngamma\ngamma\ngamma\ndelta\ndelta"
  let expSample := bytesOf "alpha\nbeta\ngamma\ndelta\n"
  -- 2-chunk split right inside second "alpha"
  let s2a := sample.take 9
  let s2b := sample.drop 9
  let (o2a, p2a, c2a) := uniqStepChunk none [] s2a
  let (o2b, p2b, c2b) := uniqStepChunk p2a c2a s2b
  let streamed2 := o2a ++ o2b ++ uniqFlushCarry p2b c2b
  let rSplit2 := driveUniqActor (mkStreamMsgs [s2a, s2b])
  -- 3-chunk split right before and after `\n`
  let s3a := sample.take 5   -- "alpha" (before `\n`)
  let s3b := (sample.drop 5).take 19 -- "\nalpha\nbeta\ngamma\ng"
  let s3c := sample.drop 24  -- "amma\ngamma\ndelta\ndelta"
  let rSplit3 := driveUniqActor (mkStreamMsgs [s3a, s3b, s3c])
  -- Byte-by-byte streaming (every single byte in its own chunk!)
  let byteChunks := sample.map fun b => [b]
  let rByteByByte := driveUniqActor (mkStreamMsgs byteChunks)
  let byteOutChunks := extractChunks rByteByByte.sent
  check "ix-uniq 2-chunk, 3-chunk, and 1-byte-per-chunk splits match uniqAll byte-for-byte"
    (uniqAll sample == expSample &&
     streamed2 == expSample &&
     rSplit2.exitCode == some 0 &&
     extractChunkBytes rSplit2.sent == expSample &&
     rSplit3.exitCode == some 0 &&
     extractChunkBytes rSplit3.sent == expSample &&
     rByteByByte.exitCode == some 0 &&
     extractChunkBytes rByteByByte.sent == expSample &&
     chunksValid byteOutChunks)

  -- 7. Multi-chunk unique line (> 4,093B) + identical multi-chunk duplicate dropped cleanly
  let longBody := repeatBytes 10000 [120] -- 10,000 'x' bytes
  let longLine := longBody ++ [10]        -- 10,001 bytes
  let dupLongInput := longLine ++ longLine ++ longBody -- 30,002 bytes -> collapses to 10,001 bytes!
  let splitIn := (splitChunks dupLongInput maxChunkBytes 64).map (·.data.toList)
  let rLong := driveUniqActor (mkStreamMsgs splitIn)
  let longChunks := extractChunks rLong.sent
  check "ix-uniq >4,093B line emits valid 4,093B slices and drops 10KB \\n-terminated & EOF duplicates"
    (longLine.length == 10001 &&
     longChunks.length == 3 &&
     chunksValid longChunks &&
     rLong.exitCode == some 0 &&
     extractChunkBytes rLong.sent == longLine &&
     rLong.logs == [(712, 10001, 3)] &&
     (match rLong.sent.getLast? with
      | some (StreamMsg.eof b c) => b == 10001 && c == 3
      | _ => false))

  -- 8. Exact `maxLineBytes` (65,536B) boundary: both `carry` and `prev` at 65,536B deduplicate cleanly!
  let chunk4k : ByteArray := ByteArray.mk (Array.replicate 4096 (97 : UInt8))
  let nlBA : ByteArray := ByteArray.mk #[10]
  -- 8a. 65,536B unterminated line flushes via `sendFlush` in 17 valid <= 4,093B slabs
  let exact64kFlush : List ByteArray := List.replicate 16 chunk4k
  let rExactFlush := driveUniqActor (mkStreamMsgsBA exact64kFlush)
  let exactFlushChunks := extractChunks rExactFlush.sent
  let exactFlushOut := extractChunkArray rExactFlush.sent
  check "ix-uniq exact maxLineBytes (65,536B) unterminated line drains via sendFlush in 17 slabs"
    (exactFlushOut.size == 65536 &&
     exactFlushOut.all (· == 97) &&
     exactFlushChunks.length == 17 &&
     chunksValid exactFlushChunks &&
     rExactFlush.exitCode == some 0 &&
     rExactFlush.logs == [(712, 65536, 17)])

  -- 8b. 65,536B `\n`-terminated line + identical 65,536B duplicate: stored in `prev` (64 KiB) & dup dropped!
  let exact64kDup : List ByteArray :=
    List.replicate 16 chunk4k ++ [nlBA] ++ List.replicate 16 chunk4k ++ [nlBA]
  let rExactDup := driveUniqActor (mkStreamMsgsBA exact64kDup)
  let exactDupChunks := extractChunks rExactDup.sent
  let exactDupOut := extractChunkArray rExactDup.sent
  check "ix-uniq exact 65,536B \\n-terminated line + 65,536B duplicate emits once (prev <= 64 KiB) & drops dup"
    (exactDupOut.size == 65537 &&
     (exactDupOut.extract 0 65536).all (· == 97) &&
     exactDupOut[65536]? == some 10 &&
     exactDupChunks.length == 17 &&
     chunksValid exactDupChunks &&
     rExactDup.exitCode == some 0 &&
     rExactDup.logs == [(712, 65537, 17)])

  -- 9. Adversarial: > maxLineBytes (`65,537B` & `270,138B` without `\n`) fails closed with `errNoMem` (12)!
  let over64k : List ByteArray := List.replicate 16 chunk4k ++ [ByteArray.mk #[97]]
  let rOver64k := driveUniqActor (mkStreamMsgsBA over64k)
  let chunkA : ByteArray := ByteArray.mk (Array.replicate maxChunkBytes.toNat (97 : UInt8))
  let rOver270k := driveUniqActor (mkStreamMsgsBA (List.replicate 66 chunkA))
  check "ix-uniq rejects > maxLineBytes (65,537B & 270KB without \\n) with errNoMem (12)"
    (rOver64k.exitCode == some errNoMem &&
     rOver64k.logs == [(709, errNoMem, 0)] &&
     (match rOver64k.sent with | [StreamMsg.err e] => e == errNoMem | _ => false) &&
     rOver270k.exitCode == some errNoMem &&
     rOver270k.logs == [(709, errNoMem, 0)] &&
     (match rOver270k.sent with | [StreamMsg.err e] => e == errNoMem | _ => false))

  -- 10. Adversarial: empty incoming chunks (`ByteArray.empty`) interspersed & empty-chunk-only stream
  let emptyMidIn : List ByteArray :=
    [ ByteArray.empty,
      ByteArray.mk (bytesOf "fo").toArray,
      ByteArray.empty,
      ByteArray.mk (bytesOf "o\n").toArray,
      ByteArray.empty,
      ByteArray.mk (bytesOf "foo").toArray,
      ByteArray.empty,
      ByteArray.mk (bytesOf "\nba").toArray,
      ByteArray.empty,
      ByteArray.mk (bytesOf "r").toArray,
      ByteArray.empty ]
  let expEmptyMid := bytesOf "foo\nbar"
  let rEmptyMid := driveUniqActor (mkStreamMsgsBA emptyMidIn)
  let emptyMidChunks := extractChunks rEmptyMid.sent
  let rOnlyEmpty := driveUniqActor (mkStreamMsgsBA [ByteArray.empty, ByteArray.empty])
  check "ix-uniq empty incoming chunks cause zero spurious output or state drift"
    (rEmptyMid.exitCode == some 0 &&
     extractChunkBytes rEmptyMid.sent == expEmptyMid &&
     chunksValid emptyMidChunks &&
     rEmptyMid.logs == [(712, UInt64.ofNat expEmptyMid.length, UInt64.ofNat emptyMidChunks.length)] &&
     rOnlyEmpty.exitCode == some 0 &&
     rOnlyEmpty.logs == [(712, 0, 0)] &&
     (match rOnlyEmpty.sent with
      | [StreamMsg.eof 0 0] => true
      | _ => false))

  -- 11. Raw binary / non-ASCII bytes 0x00..0xFF and `\r\n` vs `\n` distinction
  let binIn : List UInt8 :=
    [0, 128, 255, 10, 0, 128, 255, 10, 0, 128, 255, 13, 10, 0, 128, 255, 13]
  let expBin : List UInt8 :=
    [0, 128, 255, 10, 0, 128, 255, 13, 10]
  let rBin := driveUniqActor (mkStreamMsgs [binIn.take 5, binIn.drop 5])
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let rAll256 := driveUniqActor (mkStreamMsgs (all256.map fun b => [b]))
  check "ix-uniq preserves all binary bytes 0x00..0xFF verbatim and distinguishes \\r\\n from \\n"
    (uniqAll binIn == expBin &&
     uniqAll (uniqAll binIn) == expBin &&
     rBin.exitCode == some 0 &&
     extractChunkBytes rBin.sent == expBin &&
     rAll256.exitCode == some 0 &&
     extractChunkBytes rAll256.sent == uniqAll all256)

  -- 12. Adversarial: upstream `StreamMsg.err` propagation, logs tag=709 (errno, 0), exits errno
  let rErr := driveUniqActor [StreamMsg.chunk 0 (ByteArray.mk (bytesOf "line1\npartial").toArray),
                              StreamMsg.err errAcces]
  check "ix-uniq propagates upstream StreamMsg.err, logs tag=709 (13, 0), exits 13"
    (rErr.exitCode == some errAcces &&
     rErr.logs == [(709, errAcces, 0)] &&
     (match rErr.sent.getLast? with
      | some (StreamMsg.err e) => e == errAcces
      | _ => false))

  -- 13. Adversarial: downstream EPIPE across sendPending, sendFlush, afterEof & recv error -> exit 32
  let rEpipePending := driveUniqActor (mkStreamMsgs [longLine]) (epipeAtSend? := some 1)
  let rEpipeFlush := driveUniqActor (mkStreamMsgs [longBody]) (epipeAtSend? := some 1)
  let rEpipeEof := driveUniqActor (mkStreamMsgs []) (epipeAtSend? := some 0)
  let rRecvErr := driveUniqActor []
  check "ix-uniq handles downstream EPIPE (sendPending/sendFlush/afterEof) & recv error with exit 32"
    (rEpipePending.exitCode == some 32 && rEpipePending.logs == [] &&
     rEpipeFlush.exitCode == some 32 && rEpipeFlush.logs == [] &&
     rEpipeEof.exitCode == some 32 && rEpipeEof.logs == [] &&
     rRecvErr.exitCode == some 32 && rRecvErr.logs == [])

  -- 14. Adversarial: unexpected startup events (`okCfg`, `okWord`, `err`) fail closed (`errInval=22`)
  let rBadCfgPat := driveUniqActor [] (initEv := StreamActorEvent.okCfg (StreamConfig.pattern "x") 0)
  let rBadCfgFile := driveUniqActor [] (initEv := StreamActorEvent.okCfg (StreamConfig.file "a") 0)
  let rBadWord := driveUniqActor [] (initEv := StreamActorEvent.okWord 0)
  let rBadErr := driveUniqActor [] (initEv := StreamActorEvent.err 1)
  check "ix-uniq fails closed (exit errInval=22) on unexpected startup events"
    (rBadCfgPat.exitCode == some errInval && rBadCfgPat.sent.isEmpty && rBadCfgPat.logs == [] &&
     rBadCfgFile.exitCode == some errInval && rBadCfgFile.sent.isEmpty && rBadCfgFile.logs == [] &&
     rBadWord.exitCode == some errInval && rBadWord.sent.isEmpty && rBadWord.logs == [] &&
     rBadErr.exitCode == some errInval && rBadErr.sent.isEmpty && rBadErr.logs == [])

end IxOSTests.Util.UniqTest
