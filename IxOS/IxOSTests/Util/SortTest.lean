import IxOS.Util.Sort
import IxOS.Util.Uniq

/-!
# `IxOSTests.Util.SortTest` — Axiom Fences & Execution Tests for `ix-sort` (`IxOS.Util.Sort`)

1. Exact `#guard_msgs in #print axioms` fences for every public theorem in `IxOS.Util.Sort`
   and for the shipped actor entrypoint `IxOS.Util.Sort.runStreamSort` (standard Lean axioms
   only).
2. Deterministic positive and adversarial tests covering pure sorting helpers
   (`mergeSortLines`, `splitLines`, `joinLines`, `sortAll`, `ingestChunk`, `flushLines`) and
   full step-by-step execution of `runStreamSort`:
   - Empty input (`eof 0 0`, `tag=732 (0, 0)`, `exit 0`)
   - Single line with and without trailing `\n` (POSIX `\n` normalization)
   - Reverse-sorted lines, duplicates, empty lines, prefix ordering, and raw binary bytes (`0x00`..`0xFF`)
   - 1-byte and arbitrary multi-chunk splits (plus empty chunks) matching `sortAll`
   - Concrete idempotence (`sortAll (sortAll bs) == sortAll bs`)
   - Composition with `IxOS.Util.Uniq.uniqAll` and end-to-end actor piping (`ix-sort -> ix-uniq`)
   - Exact 2,048-line cap succeeds while 2,049 `\n`-terminated lines and 2,048 lines + trailing
     partial line both fail closed with `StreamMsg.err 12`, `tag=709 (12, 0)`, `exit 12`
   - Exact 131,072B cap succeeds (33 valid `1..4,093B` chunks: 32 × 4,093B + 1 × 96B) while
     131,073B fails closed with `StreamMsg.err 12`, `tag=709 (12, 0)`, `exit 12`; also exact
     simultaneous 2,048-line × 64B = 131,072B cap succeeds
   - Upstream `StreamMsg.err 13` propagation (`tag=709 (13, 0)`, `exit 13`)
   - Downstream `EPIPE` during `sendOut` and `afterEof` (`exit 32`) and upstream `EPIPE` (`exit 32`)
   - Bad startup events (`okCfg`, `okWord`, `err`) fail closed with `errInval` (`exit 22`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.SortTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Sort

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Sort.bytesLexLt_asymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.bytesLexLt_asymm

/-- info: 'IxOS.Util.Sort.bytesLexLt_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.bytesLexLt_trans

/-- info: 'IxOS.Util.Sort.bytesLexLt_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.bytesLexLt_trichotomy

/-- info: 'IxOS.Util.Sort.lineLe_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.lineLe_refl

/-- info: 'IxOS.Util.Sort.lineLe_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.lineLe_total

/-- info: 'IxOS.Util.Sort.lineLe_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.lineLe_antisymm

/-- info: 'IxOS.Util.Sort.lineLe_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.lineLe_trans

/-- info: 'IxOS.Util.Sort.mergeTwo_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.mergeTwo_perm

/-- info: 'IxOS.Util.Sort.mergeTwo_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.mergeTwo_sorted

/-- info: 'IxOS.Util.Sort.mergeSortLines_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.mergeSortLines_sorted

/-- info: 'IxOS.Util.Sort.mergeSortLines_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.mergeSortLines_perm

/-- info: 'IxOS.Util.Sort.mergeSortLines_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.mergeSortLines_length

/-- info: 'IxOS.Util.Sort.mergeSortLines_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.mergeSortLines_idem

/-- info: 'IxOS.Util.Sort.splitLines_no_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.splitLines_no_newline

/-- info: 'IxOS.Util.Sort.splitLines_joinLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.splitLines_joinLines

/-- info: 'IxOS.Util.Sort.sortAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.sortAll_nil

/-- info: 'IxOS.Util.Sort.sortAll_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.sortAll_idem

/-- info: 'IxOS.Util.Sort.ingestChunk_eq_splitStepRev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.ingestChunk_eq_splitStepRev

/-- info: 'IxOS.Util.Sort.ingestChunk_exceeds_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.ingestChunk_exceeds_bytes

/-- info: 'IxOS.Util.Sort.ingestChunk_exceeds_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.ingestChunk_exceeds_lines

/-- info: 'IxOS.Util.Sort.flushLines_exceeds_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.flushLines_exceeds_cap

/-- info: 'IxOS.Util.Sort.streaming_two_chunks_eq_sortAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.streaming_two_chunks_eq_sortAll

/-- info: 'IxOS.Util.Sort.runStreamSort_rejects_bad_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.runStreamSort_rejects_bad_init

/-- info: 'IxOS.Util.Sort.runStreamSort_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.runStreamSort_chunk_bounded

/-- info: 'IxOS.Util.Sort.runStreamSort_cap_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.runStreamSort_cap_fails_closed

/-- info: 'IxOS.Util.Sort.runStreamSort_eof_cap_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.runStreamSort_eof_cap_fails_closed

/-- info: 'IxOS.Util.Sort.runStreamSort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Sort.runStreamSort

/-! ## 2. Deterministic Actor Simulation Harness -/

private structure ActorRunResult where
  exitCode : Option UInt64
  sent     : List StreamMsg
  logs     : List (UInt64 × UInt64 × UInt64)

private def driveStreamActor {S : Type} (step : S → StreamActorEvent → StreamActorStep S)
    (initState : S) (inMsgs : List StreamMsg) (epipeAtSend? : Option Nat := none)
    (initEv : StreamActorEvent := StreamActorEvent.init) (fuel : Nat := 200000) :
    ActorRunResult :=
  let rec go : Nat → S → StreamActorEvent → List StreamMsg → Nat →
      List StreamMsg → List (UInt64 × UInt64 × UInt64) → ActorRunResult
    | 0, _, _, _, _, sentRev, logsRev =>
      { exitCode := none, sent := sentRev.reverse, logs := logsRev.reverse }
    | n + 1, st, ev, remIn, sendCount, sentRev, logsRev =>
      match step st ev with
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
  go fuel initState initEv inMsgs 0 [] []

private def driveSortActor (inMsgs : List StreamMsg) (epipeAtSend? : Option Nat := none)
    (initEv : StreamActorEvent := StreamActorEvent.init) (fuel : Nat := 200000) :
    ActorRunResult :=
  driveStreamActor runStreamSort SortState.init inMsgs epipeAtSend? initEv fuel

private def mkStreamMsgs (chunks : List (List UInt8)) : List StreamMsg :=
  let rec go (seq totalBytes : UInt64) : List (List UInt8) → List StreamMsg
    | [] => [StreamMsg.eof totalBytes seq]
    | c :: rest =>
      let ba := ByteArray.mk c.toArray
      StreamMsg.chunk seq ba :: go (seq + 1) (totalBytes + UInt64.ofNat c.length) rest
  go 0 0 chunks

private def chunkBytes (chunkSize : Nat) (bs : List UInt8) : List (List UInt8) :=
  let rec go (fuel : Nat) (rem : List UInt8) (acc : List (List UInt8)) : List (List UInt8) :=
    match fuel, rem with
    | 0, _ => acc.reverse
    | _, [] => acc.reverse
    | f + 1, _ =>
      let hd := rem.take chunkSize
      let tl := rem.drop chunkSize
      go f tl (hd :: acc)
  go (bs.length + 1) bs []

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
      seq == UInt64.ofNat i && 1 ≤ data.size && data.size ≤ maxChunkBytes.toNat
    | none => false

private def lastIsEof (msgs : List StreamMsg) (expBytes expChunks : UInt64) : Bool :=
  match msgs.getLast? with
  | some (StreamMsg.eof tb tc) => tb == expBytes && tc == expChunks
  | _ => false

private def isSingleErr (msgs : List StreamMsg) (errno : UInt64) : Bool :=
  match msgs with
  | [StreamMsg.err e] => e == errno
  | _ => false

private def bytesOf (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def pad4 (n : Nat) : String :=
  let d3 := Char.ofNat (48 + (n / 1000) % 10)
  let d2 := Char.ofNat (48 + (n / 100) % 10)
  let d1 := Char.ofNat (48 + (n / 10) % 10)
  let d0 := Char.ofNat (48 + n % 10)
  String.ofList [d3, d2, d1, d0]

private def mkNumberedLines (count : Nat) (padLen : Nat) (reverseOrder : Bool) : List UInt8 :=
  let padding := List.replicate padLen (97 : UInt8) -- 'a'
  let rec go (i : Nat) (acc : Array UInt8) : Array UInt8 :=
    match i with
    | 0 => acc
    | k + 1 =>
      let idx := if reverseOrder then k else count - 1 - k
      let tag := (pad4 idx).toByteArray.data
      let acc' := (acc ++ tag) ++ padding.toArray |>.push 10
      go k acc'
  (go count #[]).toList

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  -- 1. Empty input: emits 0 chunks + eof(0, 0), logs tag=732 (0, 0), exits 0
  let rEmpty := driveSortActor (mkStreamMsgs [])
  check "ix-sort empty input emits eof(0, 0), logs tag=732 (0, 0), exits 0"
    (sortAll [] == [] &&
     rEmpty.exitCode == some 0 &&
     rEmpty.logs == [(732, 0, 0)] &&
     (match rEmpty.sent with
      | [StreamMsg.eof 0 0] => true
      | _ => false))

  -- 2. Single line with and without trailing `\n` (POSIX `\n` normalization)
  let singleNoNl := bytesOf "hello world"
  let singleNl := bytesOf "hello world\n"
  let rSingleNoNl := driveSortActor (mkStreamMsgs [singleNoNl])
  let rSingleNl := driveSortActor (mkStreamMsgs [singleNl])
  check "ix-sort single line normalizes trailing \\n and preserves existing \\n"
    (sortAll singleNoNl == singleNl &&
     sortAll singleNl == singleNl &&
     sortAll (sortAll singleNoNl) == singleNl &&
     rSingleNoNl.exitCode == some 0 &&
     extractChunkBytes rSingleNoNl.sent == singleNl &&
     chunksValid (extractChunks rSingleNoNl.sent) &&
     lastIsEof rSingleNoNl.sent (UInt64.ofNat singleNl.length) 1 &&
     rSingleNoNl.logs == [(732, UInt64.ofNat singleNl.length, 1)] &&
     rSingleNl.exitCode == some 0 &&
     extractChunkBytes rSingleNl.sent == singleNl &&
     rSingleNl.logs == [(732, UInt64.ofNat singleNl.length, 1)])

  -- 3. Reverse-sorted, duplicates, empty lines, prefixes, and raw binary bytes
  let revDup := bytesOf "zebra\napple\nbanana\napple\n\na\naa\nab\n\ncherry"
  let expRevDup := bytesOf "\n\na\naa\nab\napple\napple\nbanana\ncherry\nzebra\n"
  let rRevDup := driveSortActor (mkStreamMsgs [revDup])
  let binIn : List UInt8 :=
    [0xFF, 0x01, 10, 0x00, 0x02, 10, 0x80, 10, 0x00, 10, 0x7F, 0xFF]
  let expBin : List UInt8 :=
    [0x00, 10, 0x00, 0x02, 10, 0x7F, 0xFF, 10, 0x80, 10, 0xFF, 0x01, 10]
  let rBin := driveSortActor (mkStreamMsgs [binIn])
  check "ix-sort sorts reverse-ordered, duplicate, empty, prefix, and binary lines"
    (sortAll revDup == expRevDup &&
     sortAll (sortAll revDup) == expRevDup &&
     rRevDup.exitCode == some 0 &&
     extractChunkBytes rRevDup.sent == expRevDup &&
     chunksValid (extractChunks rRevDup.sent) &&
     lastIsEof rRevDup.sent (UInt64.ofNat expRevDup.length) 1 &&
     rRevDup.logs == [(732, UInt64.ofNat expRevDup.length, 1)] &&
     sortAll binIn == expBin &&
     sortAll (sortAll binIn) == expBin &&
     rBin.exitCode == some 0 &&
     extractChunkBytes rBin.sent == expBin)

  -- 4. 1-byte and multi-chunk splits (including empty chunks) match `sortAll`
  let sample := bytesOf "delta\nalpha\ngamma\nbeta\nalpha\n\nepsilon"
  let expSample := sortAll sample
  let oneByteChunks := sample.map fun b => [b]
  let rOneByte := driveSortActor (mkStreamMsgs oneByteChunks)
  let multiWithEmpty := [[], sample.take 7, [], sample.drop 7 |>.take 11, [], sample.drop 18, []]
  let rMultiEmpty := driveSortActor (mkStreamMsgs multiWithEmpty)
  check "ix-sort 1-byte splits and multi-chunk splits with empty chunks match sortAll"
    (rOneByte.exitCode == some 0 &&
     extractChunkBytes rOneByte.sent == expSample &&
     chunksValid (extractChunks rOneByte.sent) &&
     rOneByte.logs == [(732, UInt64.ofNat expSample.length, 1)] &&
     rMultiEmpty.exitCode == some 0 &&
     extractChunkBytes rMultiEmpty.sent == expSample &&
     rMultiEmpty.logs == [(732, UInt64.ofNat expSample.length, 1)])

  -- 5. Idempotence across varied inputs & composition with `Uniq.uniqAll` (`ix-sort -> ix-uniq`)
  let compIn := bytesOf "banana\napple\ncherry\napple\nbanana\n\napple\n\ndate"
  let expSorted := bytesOf "\n\napple\napple\napple\nbanana\nbanana\ncherry\ndate\n"
  let expSortUniq := bytesOf "\napple\nbanana\ncherry\ndate\n"
  let rSortPipe := driveSortActor (mkStreamMsgs [compIn.take 13, compIn.drop 13])
  let rUniqPipe := driveStreamActor IxOS.Util.Uniq.runStreamUniq IxOS.Util.Uniq.UniqState.init
    rSortPipe.sent
  check "ix-sort idempotence and composition with ix-uniq (sort -> uniq)"
    (sortAll compIn == expSorted &&
     sortAll (sortAll compIn) == expSorted &&
     IxOS.Util.Uniq.uniqAll (sortAll compIn) == expSortUniq &&
     rSortPipe.exitCode == some 0 &&
     extractChunkBytes rSortPipe.sent == expSorted &&
     rUniqPipe.exitCode == some 0 &&
     extractChunkBytes rUniqPipe.sent == expSortUniq &&
     rUniqPipe.logs == [(712, UInt64.ofNat expSortUniq.length, 1)])

  -- 6. Exact 2,048-line cap succeeds while 2,049 lines fails closed (both `\n`-ended & partial EOF)
  let lines2048Rev := mkNumberedLines 2048 0 true   -- 2048 * 5 = 10,240 bytes
  let lines2048Asc := mkNumberedLines 2048 0 false
  let r2048 := driveSortActor (mkStreamMsgs (chunkBytes 4093 lines2048Rev))
  let cs2048 := extractChunks r2048.sent
  let expChunks2048 : UInt64 := 3 -- 4093 + 4093 + 2054 = 10240
  let lines2049 := lines2048Rev ++ bytesOf "9999\n"
  let r2049 := driveSortActor (mkStreamMsgs (chunkBytes 4093 lines2049))
  let lines2048PlusPartial := lines2048Rev ++ bytesOf "9999"
  let r2048Partial := driveSortActor (mkStreamMsgs (chunkBytes 4093 lines2048PlusPartial))
  check "ix-sort 2,048-line exact cap succeeds; 2,049 lines (and 2,048+partial) fail closed exit 12"
    (r2048.exitCode == some 0 &&
     extractChunkBytes r2048.sent == lines2048Asc &&
     cs2048.length == 3 &&
     chunksValid cs2048 &&
     lastIsEof r2048.sent 10240 expChunks2048 &&
     r2048.logs == [(732, 10240, expChunks2048)] &&
     r2049.exitCode == some errNoMem &&
     isSingleErr r2049.sent errNoMem &&
     r2049.logs == [(709, errNoMem, 0)] &&
     r2048Partial.exitCode == some errNoMem &&
     isSingleErr r2048Partial.sent errNoMem &&
     r2048Partial.logs == [(709, errNoMem, 0)])

  -- 7. Exact 131,072B cap succeeds (33 chunks ≤ 4,093B: 32 × 4,093B + 1 × 96B) while 131,073B fails closed
  -- 1,024 lines × 128 bytes (4-byte index + 123 'a's + '\n') = 131,072 bytes exact!
  let bytes128kRev := mkNumberedLines 1024 123 true
  let bytes128kAsc := mkNumberedLines 1024 123 false
  let r128k := driveSortActor (mkStreamMsgs (chunkBytes 4093 bytes128kRev))
  let cs128k := extractChunks r128k.sent
  -- Also exact simultaneous 2,048 lines × 64 bytes = 131,072 bytes
  let bothExactRev := mkNumberedLines 2048 59 true
  let bothExactAsc := mkNumberedLines 2048 59 false
  let rBothExact := driveSortActor (mkStreamMsgs (chunkBytes 4093 bothExactRev))
  let csBothExact := extractChunks rBothExact.sent
  -- 131,073 bytes (1 byte over maxSortBytes) fails closed with exit 12
  let bytes128kPlus1 := bytes128kRev ++ [65]
  let r128kOver := driveSortActor (mkStreamMsgs (chunkBytes 4093 bytes128kPlus1))
  check "ix-sort 131,072B exact cap succeeds (33 valid chunks ≤ 4,093B); 131,073B fails closed exit 12"
    (bytes128kRev.length == 131072 &&
     r128k.exitCode == some 0 &&
     extractChunkBytes r128k.sent == bytes128kAsc &&
     cs128k.length == 33 &&
     chunksValid cs128k &&
     lastIsEof r128k.sent 131072 33 &&
     r128k.logs == [(732, 131072, 33)] &&
     bothExactRev.length == 131072 &&
     rBothExact.exitCode == some 0 &&
     extractChunkBytes rBothExact.sent == bothExactAsc &&
     csBothExact.length == 33 &&
     chunksValid csBothExact &&
     rBothExact.logs == [(732, 131072, 33)] &&
     r128kOver.exitCode == some errNoMem &&
     isSingleErr r128kOver.sent errNoMem &&
     r128kOver.logs == [(709, errNoMem, 0)])

  -- 8. Upstream `StreamMsg.err 13` propagation (`tag=709`, `exit 13`)
  let rUpErr := driveSortActor [StreamMsg.chunk 0 (ByteArray.mk (bytesOf "b\na\n").toArray),
    StreamMsg.err errAcces]
  check "ix-sort propagates upstream StreamMsg.err 13 with tag=709 and exit 13"
    (rUpErr.exitCode == some errAcces &&
     isSingleErr rUpErr.sent errAcces &&
     rUpErr.logs == [(709, errAcces, 0)])

  -- 9. Downstream `EPIPE` during `sendOut` & `afterEof` and upstream `EPIPE` during `waitIn` (`exit 32`)
  let rEpipeSend := driveSortActor (mkStreamMsgs (chunkBytes 4093 lines2048Rev)) (epipeAtSend? := some 1)
  let rEpipeEof := driveSortActor (mkStreamMsgs [bytesOf "b\na\n"]) (epipeAtSend? := some 1)
  let rEpipeUp := driveSortActor [StreamMsg.chunk 0 (ByteArray.mk (bytesOf "abc").toArray)]
  check "ix-sort exits 32 on downstream EPIPE (sendOut / afterEof) and upstream EPIPE"
    (rEpipeSend.exitCode == some 32 &&
     rEpipeSend.logs == [] &&
     rEpipeEof.exitCode == some 32 &&
     rEpipeEof.logs == [] &&
     rEpipeUp.exitCode == some 32 &&
     rEpipeUp.logs == [])

  -- 10. Bad startup events fail closed with `errInval` (`exit 22`)
  let rBadCfg := driveSortActor [] (initEv := StreamActorEvent.okCfg (StreamConfig.pattern "x") 0)
  let rBadWord := driveSortActor [] (initEv := StreamActorEvent.okWord 0)
  let rBadErr := driveSortActor [] (initEv := StreamActorEvent.err 5)
  check "ix-sort rejects bad startup events (okCfg / okWord / err) with errInval (22)"
    (rBadCfg.exitCode == some errInval &&
     rBadCfg.sent.isEmpty &&
     rBadCfg.logs.isEmpty &&
     rBadWord.exitCode == some errInval &&
     rBadErr.exitCode == some errInval)

  IO.println "ALL IxOSTests.Util.SortTest TESTS PASSED!"

end IxOSTests.Util.SortTest
