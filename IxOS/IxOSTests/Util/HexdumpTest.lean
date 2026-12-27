import IxOS.Util.Hexdump

/-!
# `IxOSTests.Util.HexdumpTest` — Axiom Fences & Execution Tests for `ix-hexdump` (`IxOS.Util.Hexdump`)

1. Exact `#guard_msgs in #print axioms` fences for every public theorem in `IxOS.Util.Hexdump`
   and for the shipped actor entrypoint `IxOS.Util.Hexdump.runStreamHexdump` (standard Lean
   axioms only).
2. Deterministic positive and adversarial tests covering `formatHexRow`, `hexdumpStepChunk`,
   `hexdumpFlushCarry`, `hexdumpAll`, and full step-by-step execution of `runStreamHexdump`:
   - Empty input (`0` bytes -> 0 chunks, `eof(0, 0)`, `tag=722 (0, 0)`, `exit 0`)
   - `"Hello!\n"` exact canonical `hexdump -C` output
   - Exact 16-byte boundary (`0x00..0x0F`, 79B, zero partial row)
   - 17-byte boundary (`0x00..0x10`, 1 full 79B row + 1 partial 64B row = 143B)
   - All 256 byte values (`0x00..0xFF`, verifying printable `0x20..0x7E` vs `'.'` across all
     16 rows `00000000`..`000000f0`)
   - 1-byte-per-chunk and odd-split (`7B / 13B / 19B`) chunk invariance matching `hexdumpAll`
     and empty incoming chunks interleaved with partial rows
   - 4,093B `PF_R` chunk expansion (`> 20 KiB` -> 5 output chunks from the chunk + 1 flush
     chunk = 6 chunks total, all `1..4093`B, exact byte-for-byte match to `hexdumpAll`)
   - Adversarial `> 64` output chunks: `60,000B` input (`3,750` full rows = `296,250B` ->
     `73` output chunks in both single-chunk and multi-chunk delivery, zero truncation!)
   - Upstream `StreamMsg.err` propagation (`tag=709`, exits `errno`)
   - Downstream `EPIPE` in `sendPending`, `sendFlush`, `afterEof` + upstream `recv` error in
     `waitIn` (`exit 32`)
   - Unexpected startup events (`okCfg`, `okWord`, `err`) fail closed (`errInval = 22`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.HexdumpTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Hexdump

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Hexdump.asciiPrintByte_printable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.asciiPrintByte_printable

/-- info: 'IxOS.Util.Hexdump.asciiPrintByte_nonprintable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.asciiPrintByte_nonprintable

/-- info: 'IxOS.Util.Hexdump.formatHexRow_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.formatHexRow_length

/-- info: 'IxOS.Util.Hexdump.formatHexRow_full_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.formatHexRow_full_length

/-- info: 'IxOS.Util.Hexdump.hexdumpFlushCarry_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.hexdumpFlushCarry_nil

/-- info: 'IxOS.Util.Hexdump.hexdumpStepChunk_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.hexdumpStepChunk_nil

/-- info: 'IxOS.Util.Hexdump.hexdumpAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.hexdumpAll_nil

/-- info: 'IxOS.Util.Hexdump.hexdumpStep_carry_lt_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.hexdumpStep_carry_lt_16

/-- info: 'IxOS.Util.Hexdump.hexdumpStep_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.hexdumpStep_append

/-- info: 'IxOS.Util.Hexdump.hexdumpAll_chunk_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.hexdumpAll_chunk_invariant

/-- info: 'IxOS.Util.Hexdump.runStreamHexdump_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.runStreamHexdump_init

/-- info: 'IxOS.Util.Hexdump.runStreamHexdump_rejects_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.runStreamHexdump_rejects_cfg

/-- info: 'IxOS.Util.Hexdump.runStreamHexdump_err_propagates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.runStreamHexdump_err_propagates

/-- info: 'IxOS.Util.Hexdump.runStreamHexdump_epipe_waitIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.runStreamHexdump_epipe_waitIn

/-- info: 'IxOS.Util.Hexdump.runStreamHexdump_epipe_sendPending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.runStreamHexdump_epipe_sendPending

/-- info: 'IxOS.Util.Hexdump.runStreamHexdump_epipe_sendFlush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.runStreamHexdump_epipe_sendFlush

/-- info: 'IxOS.Util.Hexdump.runStreamHexdump_epipe_afterEof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.runStreamHexdump_epipe_afterEof

/-- info: 'IxOS.Util.Hexdump.runStreamHexdump_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.runStreamHexdump_chunk_bounded

/-- info: 'IxOS.Util.Hexdump.runStreamHexdump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Hexdump.runStreamHexdump

/-! ## 2. Deterministic Actor Simulation Harness -/

private structure ActorRunResult where
  exitCode : Option UInt64
  sent     : List StreamMsg
  logs     : List (UInt64 × UInt64 × UInt64)

private def driveHexdumpActor (inMsgs : List StreamMsg) (epipeAtSend? : Option Nat := none)
    (initEv : StreamActorEvent := StreamActorEvent.init) (fuel : Nat := 100000) :
    ActorRunResult :=
  let rec go : Nat → HexdumpState → StreamActorEvent → List StreamMsg → Nat →
      List StreamMsg → List (UInt64 × UInt64 × UInt64) → ActorRunResult
    | 0, _, _, _, _, sentRev, logsRev =>
      { exitCode := none, sent := sentRev.reverse, logs := logsRev.reverse }
    | n + 1, st, ev, remIn, sendCount, sentRev, logsRev =>
      match runStreamHexdump st ev with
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
  go fuel HexdumpState.init initEv inMsgs 0 [] []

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

private def splitBySizes (sizes : List Nat) (bs : List UInt8) : List (List UInt8) :=
  let rec go (rem : List UInt8) (pat : List Nat) (fuel : Nat) (acc : List (List UInt8)) :
      List (List UInt8) :=
    match fuel, rem with
    | 0, _ | _, [] => acc.reverse
    | n + 1, _ =>
      let sz := match pat with | s :: _ => s | [] => 7
      let nextPat := match pat with | _ :: ps => if ps.isEmpty then sizes else ps | [] => sizes
      go (rem.drop sz) nextPat n (rem.take sz :: acc)
  go bs sizes (bs.length + 1) []

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  -- 1. Empty input: 0 chunks, eof(0, 0), tag=722 (0, 0), exit 0
  let rEmpty := driveHexdumpActor (mkStreamMsgs [])
  check "ix-hexdump empty input emits 0 chunks + eof(0, 0), logs tag=722 (0, 0), exits 0"
    (hexdumpAll [] == [] &&
     rEmpty.exitCode == some 0 &&
     rEmpty.logs == [(722, 0, 0)] &&
     (match rEmpty.sent with
      | [StreamMsg.eof 0 0] => true
      | _ => false))

  -- 2. `"Hello!\n"` exact canonical `hexdump -C` output (7 bytes -> 70 bytes)
  let helloIn := bytesOf "Hello!\n"
  let expHello :=
    bytesOf "00000000  48 65 6c 6c 6f 21 0a                              |Hello!.|\n"
  let rHello := driveHexdumpActor (mkStreamMsgs [helloIn])
  let helloChunks := extractChunks rHello.sent
  check "ix-hexdump \"Hello!\\n\" exact canonical hexdump -C alignment (70B)"
    (expHello.length == 70 &&
     formatHexRow 0 helloIn == expHello &&
     hexdumpAll helloIn == expHello &&
     rHello.exitCode == some 0 &&
     extractChunkBytes rHello.sent == expHello &&
     helloChunks.length == 1 &&
     chunksValid helloChunks &&
     rHello.logs == [(722, 70, 1)] &&
     (match rHello.sent.getLast? with
      | some (StreamMsg.eof 70 1) => true
      | _ => false))

  -- 3. Exact 16-byte boundary `0x00..0x0F` (79B, no partial row)
  let bytes16 : List UInt8 := (List.range 16).map UInt8.ofNat
  let exp16 :=
    bytesOf "00000000  00 01 02 03 04 05 06 07  08 09 0a 0b 0c 0d 0e 0f  |................|\n"
  let r16 := driveHexdumpActor (mkStreamMsgs [bytes16])
  let (_, off16, carry16, len16) := hexdumpStepChunk 0 [] 0 bytes16
  check "ix-hexdump 16-byte exact boundary (79B, empty carry, no partial row)"
    (exp16.length == 79 &&
     off16 == 16 && carry16 == [] && len16 == 0 &&
     hexdumpAll bytes16 == exp16 &&
     r16.exitCode == some 0 &&
     extractChunkBytes r16.sent == exp16 &&
     (extractChunks r16.sent).length == 1 &&
     r16.logs == [(722, 79, 1)])

  -- 4. 17-byte boundary `0x00..0x10` (1 full 79B row + 1 partial 64B row = 143B)
  let bytes17 : List UInt8 := (List.range 17).map UInt8.ofNat
  let exp17 :=
    bytesOf
      ("00000000  00 01 02 03 04 05 06 07  08 09 0a 0b 0c 0d 0e 0f  |................|\n" ++
       "00000010  10                                                |.|\n")
  let r17 := driveHexdumpActor (mkStreamMsgs [bytes17])
  let r17Chunks := extractChunks r17.sent
  check "ix-hexdump 17-byte boundary (1 full 79B row + 1 partial 64B row = 143B)"
    (exp17.length == 143 &&
     hexdumpAll bytes17 == exp17 &&
     r17.exitCode == some 0 &&
     extractChunkBytes r17.sent == exp17 &&
     chunksValid r17Chunks &&
     r17.logs == [(722, 143, UInt64.ofNat r17Chunks.length)])

  -- 5. All 256 byte values `0x00..0xFF` (printable 0x20..0x7E verbatim vs '.')
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let expAll256 := bytesOf (
    "00000000  00 01 02 03 04 05 06 07  08 09 0a 0b 0c 0d 0e 0f  |................|\n" ++
    "00000010  10 11 12 13 14 15 16 17  18 19 1a 1b 1c 1d 1e 1f  |................|\n" ++
    "00000020  20 21 22 23 24 25 26 27  28 29 2a 2b 2c 2d 2e 2f  | !\"#$%&'()*+,-./|\n" ++
    "00000030  30 31 32 33 34 35 36 37  38 39 3a 3b 3c 3d 3e 3f  |0123456789:;<=>?|\n" ++
    "00000040  40 41 42 43 44 45 46 47  48 49 4a 4b 4c 4d 4e 4f  |@ABCDEFGHIJKLMNO|\n" ++
    "00000050  50 51 52 53 54 55 56 57  58 59 5a 5b 5c 5d 5e 5f  |PQRSTUVWXYZ[\\]^_|\n" ++
    "00000060  60 61 62 63 64 65 66 67  68 69 6a 6b 6c 6d 6e 6f  |`abcdefghijklmno|\n" ++
    "00000070  70 71 72 73 74 75 76 77  78 79 7a 7b 7c 7d 7e 7f  |pqrstuvwxyz{|}~.|\n" ++
    "00000080  80 81 82 83 84 85 86 87  88 89 8a 8b 8c 8d 8e 8f  |................|\n" ++
    "00000090  90 91 92 93 94 95 96 97  98 99 9a 9b 9c 9d 9e 9f  |................|\n" ++
    "000000a0  a0 a1 a2 a3 a4 a5 a6 a7  a8 a9 aa ab ac ad ae af  |................|\n" ++
    "000000b0  b0 b1 b2 b3 b4 b5 b6 b7  b8 b9 ba bb bc bd be bf  |................|\n" ++
    "000000c0  c0 c1 c2 c3 c4 c5 c6 c7  c8 c9 ca cb cc cd ce cf  |................|\n" ++
    "000000d0  d0 d1 d2 d3 d4 d5 d6 d7  d8 d9 da db dc dd de df  |................|\n" ++
    "000000e0  e0 e1 e2 e3 e4 e5 e6 e7  e8 e9 ea eb ec ed ee ef  |................|\n" ++
    "000000f0  f0 f1 f2 f3 f4 f5 f6 f7  f8 f9 fa fb fc fd fe ff  |................|\n")
  let rAll256 := driveHexdumpActor (mkStreamMsgs [all256])
  let printCheck := (List.range 256).all fun i =>
    let b := UInt8.ofNat i
    asciiPrintByte b == (if 32 ≤ i && i ≤ 126 then b else 46)
  check "ix-hexdump all 256 byte values 0x00..0xFF exact hex & ASCII printable classification"
    (printCheck &&
     expAll256.length == 1264 &&
     hexdumpAll all256 == expAll256 &&
     rAll256.exitCode == some 0 &&
     extractChunkBytes rAll256.sent == expAll256 &&
     rAll256.logs == [(722, 1264, 1)])

  -- 6. 1-byte-per-chunk and odd-split (7B/13B/19B) chunk invariance + empty interleaved chunks
  let sample100 : List UInt8 := (List.range 100).map fun i => UInt8.ofNat ((i * 7 + 13) % 256)
  let expSample100 := hexdumpAll sample100
  let oneByteChunks : List (List UInt8) := sample100.map fun b => [b]
  let oddChunks : List (List UInt8) := splitBySizes [7, 13, 19] sample100
  let interleavedEmpty : List (List UInt8) :=
    [[]] ++ oddChunks.flatMap (fun c => [c, []])
  let rOneByte := driveHexdumpActor (mkStreamMsgs oneByteChunks)
  let rOdd := driveHexdumpActor (mkStreamMsgs oddChunks)
  let rInterleaved := driveHexdumpActor (mkStreamMsgs interleavedEmpty)
  let rOnlyEmpty := driveHexdumpActor (mkStreamMsgs [[], [], []])
  check "ix-hexdump 1B-per-chunk, odd-split (7/13/19B), and interleaved empty chunks match hexdumpAll"
    (rOneByte.exitCode == some 0 &&
     extractChunkBytes rOneByte.sent == expSample100 &&
     chunksValid (extractChunks rOneByte.sent) &&
     rOdd.exitCode == some 0 &&
     extractChunkBytes rOdd.sent == expSample100 &&
     chunksValid (extractChunks rOdd.sent) &&
     rInterleaved.exitCode == some 0 &&
     extractChunkBytes rInterleaved.sent == expSample100 &&
     rOnlyEmpty.exitCode == some 0 &&
     rOnlyEmpty.logs == [(722, 0, 0)] &&
     (match rOnlyEmpty.sent with
      | [StreamMsg.eof 0 0] => true
      | _ => false))

  -- 7. 4,093B chunk expansion (>20KB -> 5 output chunks from chunk + 1 flush chunk, all <= 4,093B)
  --    4,093 = 255 * 16 + 13:
  --      chunk step emits 255 * 79 = 20,145B -> 5 chunks (4093, 4093, 4093, 4093, 3773)
  --      eof flush emits 63 + 13 = 76B -> 1 chunk (76)
  --      total = 20,221B across 6 chunks!
  let chunk4093 : List UInt8 := (List.range maxChunkBytes.toNat).map fun i => UInt8.ofNat (i % 256)
  let exp4093 := hexdumpAll chunk4093
  let r4093 := driveHexdumpActor (mkStreamMsgs [chunk4093])
  let chunks4093 := extractChunks r4093.sent
  let sizes4093 := chunks4093.map fun (_, ba) => ba.size
  -- Also check 4,080B (= 255 * 16) -> exact 5 output chunks (20,145B) with 0 flush chunk
  let chunk4080 : List UInt8 := chunk4093.take 4080
  let r4080 := driveHexdumpActor (mkStreamMsgs [chunk4080])
  let chunks4080 := extractChunks r4080.sent
  check "ix-hexdump 4,093B chunk expansion (>20KB -> 5 chunk slices + 1 flush slice, all <= 4,093B)"
    (exp4093.length == 20221 &&
     sizes4093 == [4093, 4093, 4093, 4093, 3773, 76] &&
     chunks4080.length == 5 &&
     chunksValid chunks4093 &&
     chunksValid chunks4080 &&
     r4093.exitCode == some 0 &&
     extractChunkBytes r4093.sent == exp4093 &&
     r4093.logs == [(722, 20221, 6)] &&
     (match r4093.sent.getLast? with
      | some (StreamMsg.eof 20221 6) => true
      | _ => false) &&
     r4080.exitCode == some 0 &&
     r4080.logs == [(722, 20145, 5)])

  -- 8. Adversarial: > 64 output chunks (60,000B input -> 3,750 rows = 296,250B -> 73 chunks,
  --    zero truncation!). Tested BOTH as one 60,000B chunk (73 lazy sendPending slices) AND as
  --    4,093B PF_R slabs!
  let huge60kArr : Array UInt8 := Array.replicate 60000 (0x41 : UInt8) -- 'A'
  let huge60kBA : ByteArray := ByteArray.mk huge60kArr
  let rHugeSingle := driveHexdumpActor (mkStreamMsgsBA [huge60kBA])
  let hugeSingleChunks := extractChunks rHugeSingle.sent
  let hugeSingleOut := extractChunkArray rHugeSingle.sent
  -- Also slice 60,000B into 4,093B chunks (14 * 4,093 + 2,698 = 60,000B)
  let fullSlab : ByteArray := ByteArray.mk (Array.replicate maxChunkBytes.toNat (0x41 : UInt8))
  let remSlab : ByteArray := ByteArray.mk (Array.replicate (60000 - 14 * maxChunkBytes.toNat) (0x41 : UInt8))
  let rHugeMulti := driveHexdumpActor (mkStreamMsgsBA (List.replicate 14 fullSlab ++ [remSlab]))
  let hugeMultiChunks := extractChunks rHugeMulti.sent
  let hugeMultiOut := extractChunkArray rHugeMulti.sent
  let expFirstRow :=
    bytesOf "00000000  41 41 41 41 41 41 41 41  41 41 41 41 41 41 41 41  |AAAAAAAAAAAAAAAA|\n"
  let expLastRow :=
    bytesOf "0000ea50  41 41 41 41 41 41 41 41  41 41 41 41 41 41 41 41  |AAAAAAAAAAAAAAAA|\n"
  check "ix-hexdump 60,000B input -> 296,250B -> 73 chunks (>64, zero truncation, exact first/last row)"
    (hugeSingleOut.size == 296250 &&
     hugeSingleChunks.length == 73 &&
     chunksValid hugeSingleChunks &&
     (hugeSingleOut.extract 0 79).toList == expFirstRow &&
     (hugeSingleOut.extract (296250 - 79) 296250).toList == expLastRow &&
     rHugeSingle.exitCode == some 0 &&
     rHugeSingle.logs == [(722, 296250, 73)] &&
     (match rHugeSingle.sent.getLast? with
      | some (StreamMsg.eof 296250 73) => true
      | _ => false) &&
     hugeMultiOut == hugeSingleOut &&
     hugeMultiChunks.length > 64 &&
     chunksValid hugeMultiChunks &&
     rHugeMulti.exitCode == some 0 &&
     rHugeMulti.logs == [(722, 296250, UInt64.ofNat hugeMultiChunks.length)])

  -- 9. Adversarial: upstream `StreamMsg.err` propagation, logs tag=709 (errno, 0), exits errno
  let rErr := driveHexdumpActor
    [StreamMsg.chunk 0 (ByteArray.mk (bytesOf "partial").toArray),
     StreamMsg.err errAcces]
  check "ix-hexdump propagates upstream StreamMsg.err, logs tag=709 (13, 0), exits 13"
    (rErr.exitCode == some errAcces &&
     rErr.logs == [(709, errAcces, 0)] &&
     (match rErr.sent.getLast? with
      | some (StreamMsg.err e) => e == errAcces
      | _ => false))

  -- 10. Adversarial: downstream EPIPE (sendPending, sendFlush, afterEof) & recv error -> exit 32
  let rEpipePending := driveHexdumpActor (mkStreamMsgs [chunk4093]) (epipeAtSend? := some 2)
  let rEpipeFlush := driveHexdumpActor (mkStreamMsgs [helloIn]) (epipeAtSend? := some 0)
  let rEpipeEof := driveHexdumpActor (mkStreamMsgs []) (epipeAtSend? := some 0)
  let rRecvErr := driveHexdumpActor []
  check "ix-hexdump handles downstream EPIPE (sendPending/sendFlush/afterEof) & recv err -> exit 32"
    (rEpipePending.exitCode == some 32 && rEpipePending.logs == [] &&
     rEpipeFlush.exitCode == some 32 && rEpipeFlush.logs == [] &&
     rEpipeEof.exitCode == some 32 && rEpipeEof.logs == [] &&
     rRecvErr.exitCode == some 32 && rRecvErr.logs == [])

  -- 11. Adversarial: unexpected startup events (`okCfg`, `okWord`, `err`) fail closed (`errInval=22`)
  let rBadCfg := driveHexdumpActor [] (initEv := StreamActorEvent.okCfg (StreamConfig.pattern "x") 0)
  let rBadWord := driveHexdumpActor [] (initEv := StreamActorEvent.okWord 0)
  let rBadErr := driveHexdumpActor [] (initEv := StreamActorEvent.err 1)
  check "ix-hexdump fails closed (exit errInval=22) on unexpected startup events"
    (rBadCfg.exitCode == some errInval && rBadCfg.sent.isEmpty && rBadCfg.logs == [] &&
     rBadWord.exitCode == some errInval && rBadWord.sent.isEmpty && rBadWord.logs == [] &&
     rBadErr.exitCode == some errInval && rBadErr.sent.isEmpty && rBadErr.logs == [])

end IxOSTests.Util.HexdumpTest
