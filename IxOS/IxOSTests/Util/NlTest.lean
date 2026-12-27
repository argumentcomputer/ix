import IxOS.Util.Nl

/-!
# `IxOSTests.Util.NlTest` — Axiom Fences & Execution Tests for `ix-nl` (`IxOS.Util.Nl`)

1. Exact `#guard_msgs in #print axioms` fences for every public theorem in `IxOS.Util.Nl` and
   for the shipped actor entrypoint `IxOS.Util.Nl.runStreamNl` (standard Lean axioms only).
2. Deterministic positive and adversarial tests covering pure streaming helpers
   (`u64DecBytes`, `formatLinePrefix`, `nlStepChunk`, `nlAll`) and full step-by-step execution
   of `runStreamNl`:
   - Decimal boundaries (`0`, `1`, `9`, `10`, `99`, `100`, `UINT64_MAX`) & canonical form
   - Empty input, single line without `\n`, multi-line with `\n`, blank lines `\n\n`
   - Mid-line chunk splits across 2 and 3 chunks, plus splits immediately before/after `\n`
   - `> 4,093B` line-number expansion via `splitChunks`
   - Adversarial `> 64`-chunk single line without `\n` (70 × 4,093B = 286,510B) proving zero
     truncation, O(1) state, exact prefix `"1: "`, valid chunk sizes `1..4093`, sequential `seq`
   - Adversarial `> 64`-chunk `\n`-terminated line followed by `"line2\n"` verifying zero lost
     bytes and exact `"2: line2\n"` suffix
   - Adversarial empty incoming chunks (`ByteArray.empty`) both at line start and mid-line
   - Raw binary / non-ASCII byte preservation
   - Upstream `StreamMsg.err` propagation (`tag=709`), downstream `EPIPE` (`exit 32`), and
     unexpected startup `okCfg` fail-closed (`errInval = 22`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.NlTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Nl

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Nl.formatLinePrefix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.formatLinePrefix_eq

/-- info: 'IxOS.Util.Nl.u64DecBytes_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.u64DecBytes_digits

/-- info: 'IxOS.Util.Nl.u64DecBytes_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.u64DecBytes_nonempty

/-- info: 'IxOS.Util.Nl.u64DecBytes_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.u64DecBytes_length_le

/-- info: 'IxOS.Util.Nl.formatLinePrefix_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.formatLinePrefix_length_le

/-- info: 'IxOS.Util.Nl.u64DecBytes_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.u64DecBytes_zero

/-- info: 'IxOS.Util.Nl.u64DecBytes_head_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.u64DecBytes_head_ne_zero

/-- info: 'IxOS.Util.Nl.u64DecBytes_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.u64DecBytes_val

/-- info: 'IxOS.Util.Nl.formatLinePrefix_no_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.formatLinePrefix_no_newline

/-- info: 'IxOS.Util.Nl.nlStepChunk_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlStepChunk_nil

/-- info: 'IxOS.Util.Nl.nlAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlAll_nil

/-- info: 'IxOS.Util.Nl.nlStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlStepChunk_append

/-- info: 'IxOS.Util.Nl.nlAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlAll_append

/-- info: 'IxOS.Util.Nl.nlStepChunk_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlStepChunk_length_le

/-- info: 'IxOS.Util.Nl.nlStepChunk_maxChunk_fits_splitChunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlStepChunk_maxChunk_fits_splitChunks

/-- info: 'IxOS.Util.Nl.nlStepChunk_no_newline_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlStepChunk_no_newline_mid

/-- info: 'IxOS.Util.Nl.nlStepChunk_no_newline_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlStepChunk_no_newline_start

/-- info: 'IxOS.Util.Nl.nlStepChunk_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlStepChunk_newline

/-- info: 'IxOS.Util.Nl.nlStepChunk_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlStepChunk_line

/-- info: 'IxOS.Util.Nl.nlAll_no_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlAll_no_newline

/-- info: 'IxOS.Util.Nl.nlAll_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlAll_line

/-- info: 'IxOS.Util.Nl.nlStepChunk_lineNo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.nlStepChunk_lineNo

/-- info: 'IxOS.Util.Nl.runStreamNl_init_fail_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.runStreamNl_init_fail_closed

/-- info: 'IxOS.Util.Nl.runStreamNl_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.runStreamNl_chunk_bounded

/-- info: 'IxOS.Util.Nl.runStreamNl_stream_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.runStreamNl_stream_err

/-- info: 'IxOS.Util.Nl.runStreamNl_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.runStreamNl_epipe

/-- info: 'IxOS.Util.Nl.runStreamNl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Nl.runStreamNl

/-! ## 2. Deterministic Actor Simulation Harness -/

private structure ActorRunResult where
  exitCode : Option UInt64
  sent     : List StreamMsg
  logs     : List (UInt64 × UInt64 × UInt64)

private def driveNlActor (inMsgs : List StreamMsg) (epipeAtSend? : Option Nat := none)
    (initEv : StreamActorEvent := StreamActorEvent.init) (fuel : Nat := 100000) :
    ActorRunResult :=
  let rec go : Nat → NlState → StreamActorEvent → List StreamMsg → Nat →
      List StreamMsg → List (UInt64 × UInt64 × UInt64) → ActorRunResult
    | 0, _, _, _, _, sentRev, logsRev =>
      { exitCode := none, sent := sentRev.reverse, logs := logsRev.reverse }
    | n + 1, st, ev, remIn, sendCount, sentRev, logsRev =>
      match runStreamNl st ev with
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
  go fuel NlState.init initEv inMsgs 0 [] []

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
  -- 1. Decimal encoder boundary cases (`0`, `1`, `9`, `10`, `99`, `100`, `2^64 - 1`)
  check "ix-nl u64DecBytes boundary cases (0, 1, 9, 10, 99, 100, UINT64_MAX)"
    (u64DecBytes 0 == bytesOf "0" &&
     u64DecBytes 1 == bytesOf "1" &&
     u64DecBytes 9 == bytesOf "9" &&
     u64DecBytes 10 == bytesOf "10" &&
     u64DecBytes 99 == bytesOf "99" &&
     u64DecBytes 100 == bytesOf "100" &&
     u64DecBytes (UInt64.ofNat (2 ^ 64 - 1)) == bytesOf "18446744073709551615" &&
     formatLinePrefix 1 == bytesOf "1: " &&
     formatLinePrefix 42 == bytesOf "42: ")

  -- 2. Empty input (pure + actor)
  let rEmpty := driveNlActor (mkStreamMsgs [])
  check "ix-nl empty input emits eof(0, 0), logs tag=702 (0, 0), exits 0"
    (nlAll [] == [] &&
     rEmpty.exitCode == some 0 &&
     rEmpty.logs == [(702, 0, 0)] &&
     (match rEmpty.sent with
      | [StreamMsg.eof 0 0] => true
      | _ => false))

  -- 3. Single line without trailing `\n` (prefix emitted immediately on first byte)
  let singleNoNl := bytesOf "hello world"
  let expSingleNoNl := bytesOf "1: hello world"
  let rSingle := driveNlActor (mkStreamMsgs [singleNoNl])
  check "ix-nl single line without \\n emits immediately and finishes cleanly on eof"
    (nlAll singleNoNl == expSingleNoNl &&
     rSingle.exitCode == some 0 &&
     extractChunkBytes rSingle.sent == expSingleNoNl &&
     rSingle.logs == [(702, UInt64.ofNat expSingleNoNl.length, 1)] &&
     (match rSingle.sent.getLast? with
      | some (StreamMsg.eof b c) => b == UInt64.ofNat expSingleNoNl.length && c == 1
      | _ => false))

  -- 4. Multi-line with trailing `\n`
  let multiNl := bytesOf "first line\nsecond line\nthird line\n"
  let expMultiNl := bytesOf "1: first line\n2: second line\n3: third line\n"
  let rMulti := driveNlActor (mkStreamMsgs [multiNl])
  check "ix-nl multi-line with trailing \\n"
    (nlAll multiNl == expMultiNl &&
     rMulti.exitCode == some 0 &&
     extractChunkBytes rMulti.sent == expMultiNl &&
     rMulti.logs == [(702, UInt64.ofNat expMultiNl.length, 1)])

  -- 5. Blank lines `\n\n` and mixed blank lines
  let blanks := bytesOf "\n\n"
  let expBlanks := bytesOf "1: \n2: \n"
  let mixedBlanks := bytesOf "\n\na\n\nb"
  let expMixedBlanks := bytesOf "1: \n2: \n3: a\n4: \n5: b"
  let rBlanks := driveNlActor (mkStreamMsgs [blanks])
  check "ix-nl blank lines \\n\\n and mixed blank/trailing lines"
    (nlAll blanks == expBlanks &&
     nlAll mixedBlanks == expMixedBlanks &&
     rBlanks.exitCode == some 0 &&
     extractChunkBytes rBlanks.sent == expBlanks &&
     rBlanks.logs == [(702, UInt64.ofNat expBlanks.length, 1)])

  -- 6. Mid-line chunk splits across 2 and 3 chunks (and right before/after `\n`)
  let sample := bytesOf "alpha beta\ngamma delta\nepsilon zeta"
  let expSample := bytesOf "1: alpha beta\n2: gamma delta\n3: epsilon zeta"
  -- 2-chunk mid-line split
  let s2a := sample.take 16
  let s2b := sample.drop 16
  let (o2a, l2a, s2st) := nlStepChunk 1 true s2a
  let (o2b, _, _) := nlStepChunk l2a s2st s2b
  let streamed2 := o2a ++ o2b
  let rSplit2 := driveNlActor (mkStreamMsgs [s2a, s2b])
  -- 3-chunk mid-line split (first chunk has no `\n`, second spans 2 `\n`s, third finishes line)
  let s3a := sample.take 5
  let s3b := (sample.drop 5).take 20
  let s3c := sample.drop 25
  let (o3a, l3a, s3st1) := nlStepChunk 1 true s3a
  let (o3b, l3b, s3st2) := nlStepChunk l3a s3st1 s3b
  let (o3c, _, _) := nlStepChunk l3b s3st2 s3c
  let streamed3 := o3a ++ o3b ++ o3c
  let rSplit3 := driveNlActor (mkStreamMsgs [s3a, s3b, s3c])
  -- Split immediately before `\n` and immediately after `\n`
  let rBeforeNl := driveNlActor (mkStreamMsgs [bytesOf "abc", bytesOf "\ndef"])
  let rAfterNl := driveNlActor (mkStreamMsgs [bytesOf "abc\n", bytesOf "def"])
  check "ix-nl 2-chunk & 3-chunk mid-line splits match nlAll byte-for-byte"
    (nlAll sample == expSample &&
     streamed2 == nlAll sample &&
     streamed3 == nlAll sample &&
     rSplit2.exitCode == some 0 &&
     extractChunkBytes rSplit2.sent == expSample &&
     rSplit3.exitCode == some 0 &&
     extractChunkBytes rSplit3.sent == expSample &&
     extractChunkBytes rBeforeNl.sent == bytesOf "1: abc\n2: def" &&
     extractChunkBytes rAfterNl.sent == bytesOf "1: abc\n2: def")

  -- 7. > 4,093B line-number expansion split via `splitChunks`
  --    1,500 lines of "a\n" = 3,000 input bytes (1 chunk <= 4,093B) expands to 11,393B (3 chunks)!
  let smallLines := repeatBytes 1500 (bytesOf "a\n")
  let expExpanded := nlAll smallLines
  let rExp := driveNlActor (mkStreamMsgs [smallLines])
  let expChunks := extractChunks rExp.sent
  check "ix-nl >4,093B line-number expansion splits cleanly via splitChunks with exact seq/eof/log"
    (smallLines.length == 3000 &&
     expExpanded.length > maxChunkBytes.toNat &&
     expChunks.length == 3 &&
     chunksValid expChunks &&
     rExp.exitCode == some 0 &&
     extractChunkBytes rExp.sent == expExpanded &&
     rExp.logs == [(702, UInt64.ofNat expExpanded.length, UInt64.ofNat expChunks.length)] &&
     (match rExp.sent.getLast? with
      | some (StreamMsg.eof b c) =>
        b == UInt64.ofNat expExpanded.length && c == UInt64.ofNat expChunks.length
      | _ => false))

  -- 8. Adversarial: > 64-chunk single line without `\n` (70 chunks × 4,093B = 286,510B)
  let chunkX : ByteArray := ByteArray.mk (Array.replicate maxChunkBytes.toNat (120 : UInt8))
  let seventyChunksX : List ByteArray := List.replicate 70 chunkX
  let rHugeLine := driveNlActor (mkStreamMsgsBA seventyChunksX)
  let hugeChunks := extractChunks rHugeLine.sent
  let hugeOut := extractChunkArray rHugeLine.sent
  let hugeExpectedLen : Nat := 3 + 70 * maxChunkBytes.toNat -- 3 + 286,510 = 286,513
  let hugeBodyOk : Bool :=
    (hugeOut.extract 0 3).toList == bytesOf "1: " &&
    (hugeOut.extract 3 hugeOut.size).all (· == 120)
  check "ix-nl >64-chunk single line without \\n (70x4093B = 286,510B): zero truncation, O(1) state"
    (hugeOut.size == hugeExpectedLen &&
     hugeExpectedLen == 286513 &&
     hugeBodyOk &&
     hugeChunks.length == 71 &&
     chunksValid hugeChunks &&
     rHugeLine.exitCode == some 0 &&
     rHugeLine.logs == [(702, UInt64.ofNat hugeExpectedLen, UInt64.ofNat hugeChunks.length)] &&
     (match rHugeLine.sent.getLast? with
      | some (StreamMsg.eof b c) =>
        b == UInt64.ofNat hugeExpectedLen && c == UInt64.ofNat hugeChunks.length
      | _ => false))

  -- 9. Adversarial: > 64-chunk line terminated by `\n` followed by a second line (`"line2\n"`)
  let chunkA : ByteArray := ByteArray.mk (Array.replicate maxChunkBytes.toNat (97 : UInt8))
  let tailLine2 : ByteArray := ByteArray.mk (bytesOf "\nline2\n").toArray
  let seventyPlusLine2 : List ByteArray := List.replicate 70 chunkA ++ [tailLine2]
  let rHugeTwo := driveNlActor (mkStreamMsgsBA seventyPlusLine2)
  let hugeTwoChunks := extractChunks rHugeTwo.sent
  let hugeTwoOut := extractChunkArray rHugeTwo.sent
  let hugeLine1BodyLen : Nat := 70 * maxChunkBytes.toNat -- 286,510
  let hugeTwoSuffix := bytesOf "\n2: line2\n"
  let hugeTwoExpectedLen : Nat := 3 + hugeLine1BodyLen + hugeTwoSuffix.length -- 286,523
  let hugeTwoContentOk : Bool :=
    (hugeTwoOut.extract 0 3).toList == bytesOf "1: " &&
    (hugeTwoOut.extract 3 (3 + hugeLine1BodyLen)).all (· == 97) &&
    (hugeTwoOut.extract (3 + hugeLine1BodyLen) hugeTwoOut.size).toList == hugeTwoSuffix
  check "ix-nl >64-chunk \\n-terminated line + second line: zero lost bytes & exact \"2: line2\\n\""
    (hugeTwoOut.size == hugeTwoExpectedLen &&
     hugeTwoExpectedLen == 286523 &&
     hugeTwoContentOk &&
     chunksValid hugeTwoChunks &&
     rHugeTwo.exitCode == some 0 &&
     rHugeTwo.logs == [(702, UInt64.ofNat hugeTwoExpectedLen, UInt64.ofNat hugeTwoChunks.length)] &&
     (match rHugeTwo.sent.getLast? with
      | some (StreamMsg.eof b c) =>
        b == UInt64.ofNat hugeTwoExpectedLen && c == UInt64.ofNat hugeTwoChunks.length
      | _ => false))

  -- 10. Adversarial: empty incoming chunks (`ByteArray.empty`) at line start and mid-line
  let emptyMidIn : List ByteArray :=
    [ ByteArray.empty,                       -- empty at initial line start (lineNo=1, atLineStart=true)
      ByteArray.mk (bytesOf "fir").toArray,  -- starts line 1 -> mid-line
      ByteArray.empty,                       -- empty mid-line (lineNo=1, atLineStart=false)
      ByteArray.empty,                       -- consecutive empty mid-line
      ByteArray.mk (bytesOf "st\n").toArray, -- ends line 1 -> (lineNo=2, atLineStart=true)
      ByteArray.empty,                       -- empty at line 2 start (no spurious "2: "!)
      ByteArray.mk (bytesOf "sec").toArray,  -- starts line 2
      ByteArray.empty,                       -- empty mid-line 2
      ByteArray.mk (bytesOf "ond").toArray,  -- finishes line 2 without `\n`
      ByteArray.empty ]                      -- trailing empty chunk before eof
  let expEmptyMid := bytesOf "1: first\n2: second"
  let rEmptyMid := driveNlActor (mkStreamMsgsBA emptyMidIn)
  let emptyMidChunks := extractChunks rEmptyMid.sent
  -- Also test stream consisting solely of empty chunks -> must emit [] (no spurious "1: "!)
  let rOnlyEmpty := driveNlActor (mkStreamMsgsBA [ByteArray.empty, ByteArray.empty])
  check "ix-nl empty incoming chunks at line start & mid-line emit no spurious prefix or state drift"
    (nlStepChunk 1 true [] == ([], 1, true) &&
     nlStepChunk 7 false [] == ([], 7, false) &&
     rEmptyMid.exitCode == some 0 &&
     extractChunkBytes rEmptyMid.sent == expEmptyMid &&
     chunksValid emptyMidChunks &&
     rEmptyMid.logs == [(702, UInt64.ofNat expEmptyMid.length, UInt64.ofNat emptyMidChunks.length)] &&
     rOnlyEmpty.exitCode == some 0 &&
     rOnlyEmpty.logs == [(702, 0, 0)] &&
     (match rOnlyEmpty.sent with
      | [StreamMsg.eof 0 0] => true
      | _ => false))

  -- 11. Raw binary / non-ASCII bytes 0x00..0xFF & 1-byte chunk splits
  let binIn : List UInt8 := [0, 128, 255, 10, 0xFE, 0x01]
  let expBin : List UInt8 := bytesOf "1: " ++ [0, 128, 255, 10] ++ bytesOf "2: " ++ [0xFE, 0x01]
  let rBin := driveNlActor (mkStreamMsgs [binIn.take 3, binIn.drop 3])
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let rAll256 := driveNlActor (mkStreamMsgs (all256.map fun b => [b]))
  let r1B := driveNlActor (mkStreamMsgs (sample.map fun b => [b]))
  -- Oversized single chunk whose expanded output exceeds 262 KiB (> 64 chunks) proves zero truncation!
  let giantSingle := ByteArray.mk (Array.replicate 270000 (120 : UInt8))
  let rGiantSingle := driveNlActor (mkStreamMsgsBA [giantSingle])
  let giantChunks := extractChunks rGiantSingle.sent
  let giantOut := extractChunkArray rGiantSingle.sent
  check "ix-nl preserves 0x00..0xFF binary bytes, 1-byte chunks, and 270KB single slab (0 truncation)"
    (nlAll binIn == expBin &&
     rBin.exitCode == some 0 &&
     extractChunkBytes rBin.sent == expBin &&
     rAll256.exitCode == some 0 &&
     extractChunkBytes rAll256.sent == nlAll all256 &&
     r1B.exitCode == some 0 &&
     extractChunkBytes r1B.sent == expSample &&
     rGiantSingle.exitCode == some 0 &&
     giantOut.size == 270003 &&
     giantChunks.length == 66 &&
     chunksValid giantChunks &&
     (giantOut.extract 0 3).toList == bytesOf "1: " &&
     (giantOut.extract 3 giantOut.size).all (· == 120))

  -- 12. Adversarial: upstream `StreamMsg.err` propagation, logs tag=709 (errno, 0), exits errno
  let rErr := driveNlActor [StreamMsg.chunk 0 (ByteArray.mk (bytesOf "partial").toArray),
                            StreamMsg.err errAcces]
  check "ix-nl propagates upstream StreamMsg.err, logs tag=709 (13, 0), exits 13"
    (rErr.exitCode == some errAcces &&
     rErr.logs == [(709, errAcces, 0)] &&
     (match rErr.sent.getLast? with
      | some (StreamMsg.err e) => e == errAcces
      | _ => false))

  -- 13. Adversarial: downstream EPIPE during sendPending and afterEof + recv error -> exit 32
  let rEpipePending := driveNlActor (mkStreamMsgs [smallLines]) (epipeAtSend? := some 1)
  let rEpipeEof := driveNlActor (mkStreamMsgs []) (epipeAtSend? := some 0)
  let rRecvErr := driveNlActor [] -- immediate recv error (no eof sent)
  check "ix-nl handles downstream EPIPE (sendPending/afterEof) & recv error with exit 32"
    (rEpipePending.exitCode == some 32 && rEpipePending.logs == [] &&
     rEpipeEof.exitCode == some 32 && rEpipeEof.logs == [] &&
     rRecvErr.exitCode == some 32 && rRecvErr.logs == [])

  -- 14. Adversarial: unexpected startup config (`okCfg`) to 0-arg `ix-nl` fails closed (`errInval`)
  let rBadInit := driveNlActor [] (initEv := StreamActorEvent.okCfg (StreamConfig.pattern "x") 0)
  check "ix-nl fails closed (exit errInval=22) on unexpected startup event"
    (rBadInit.exitCode == some errInval && rBadInit.sent.isEmpty && rBadInit.logs == [])

end IxOSTests.Util.NlTest
