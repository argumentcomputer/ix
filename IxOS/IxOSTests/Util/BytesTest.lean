import IxOS.Util.Bytes

/-!
# `IxOSTests.Util.BytesTest` — Axiom Fences & Positive/Adversarial Tests for `ix-bytes`

1. Exact `#guard_msgs in #print axioms` fences for `IxOS.Util.Bytes.runStreamBytesPair` and
   every public theorem in `IxOS.Util.Bytes`.
2. Positive and adversarial `StreamActorStep` simulation tests covering:
   - Offset `0` prefix, mid-stream slice, offset past EOF (0 chunks + `eof 0 0`), empty stream
   - `len = 0` zero-allocation fast drain (at offset `0` and offset `> 0`, `eof 0 0`, `tag=730`)
   - Full binary `0x00..0xFF` fidelity (NUL, control bytes, `\n`, high bytes `0x80..0xFF`)
   - 1-byte chunk splits, odd variable chunk splits (with empty chunks interspersed), matching
     `(bs.drop off).take len` bit-for-bit
   - `> 10KB` multi-chunk extraction spanning 4,093B `PF_R` boundaries
   - `> 64-chunk` single slice (`270,000B` -> exact `66` chunks = `65 × 4,093B + 3,955B`,
     zero 64-chunk truncation!)
   - Boundary `2^63` config validation: `startOff + len = 2^63 - 1` accepted vs
     `startOff + len = 2^63` rejected (`exit 22`)
   - Adversarial bad args (`""`, `"abc"`, `"-1"`, `2^63`, `2^64`, `2^64 + 1`, non-`.pair`,
     non-`okCfg` -> `exit 22`), upstream `StreamMsg.err` (`tag=709`), downstream `EPIPE` (`exit 32`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.BytesTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Bytes

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Bytes.runStreamBytesPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.runStreamBytesPair

/-- info: 'IxOS.Util.Bytes.parseBytesRange_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.parseBytesRange_bounds

/-- info: 'IxOS.Util.Bytes.parseBytesRange_overflow_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.parseBytesRange_overflow_none

/-- info: 'IxOS.Util.Bytes.bytesStep_pos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.bytesStep_pos_le

/-- info: 'IxOS.Util.Bytes.bytesStep_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.bytesStep_append

/-- info: 'IxOS.Util.Bytes.bytesAll_chunk_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.bytesAll_chunk_invariant

/-- info: 'IxOS.Util.Bytes.bytesAll_zero_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.bytesAll_zero_len

/-- info: 'IxOS.Util.Bytes.bytesAll_eq_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.bytesAll_eq_extract

/-- info: 'IxOS.Util.Bytes.bytesAll_eq_extract_of_parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.bytesAll_eq_extract_of_parsed

/-- info: 'IxOS.Util.Bytes.bytesAll_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.bytesAll_length_le

/-- info: 'IxOS.Util.Bytes.bytesAll_length_le_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.bytesAll_length_le_input

/-- info: 'IxOS.Util.Bytes.runStreamBytesPair_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.runStreamBytesPair_rejects_bad_cfg

/-- info: 'IxOS.Util.Bytes.runStreamBytesPair_drain_at_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.runStreamBytesPair_drain_at_end

/-- info: 'IxOS.Util.Bytes.runStreamBytesPair_drain_zero_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.runStreamBytesPair_drain_zero_len

/-- info: 'IxOS.Util.Bytes.runStreamBytesPair_err_propagates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.runStreamBytesPair_err_propagates

/-- info: 'IxOS.Util.Bytes.runStreamBytesPair_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.runStreamBytesPair_epipe

/-- info: 'IxOS.Util.Bytes.runStreamBytesPair_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Bytes.runStreamBytesPair_chunk_bounded

/-! ## 2. Actor Simulator & Test Helpers -/

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"BYTES TEST FAILED: {name}"
  IO.println s!"  [PASS] {name}"

private def toBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def toBA (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private def mkBinary256 : List UInt8 :=
  let rec go (i : Nat) (acc : List UInt8) : List UInt8 :=
    match i with
    | 0 => acc
    | k + 1 => go k (UInt8.ofNat k :: acc)
  go 256 []

private def mkPatternBytes (n : Nat) : List UInt8 :=
  let rec go (i : Nat) (acc : List UInt8) : List UInt8 :=
    match i with
    | 0 => acc
    | k + 1 => go k (UInt8.ofNat (k % 251) :: acc)
  go n []

private def splitByCap (cap : Nat) (bs : List UInt8) : List ByteArray :=
  let capU64 : UInt64 := UInt64.ofNat cap
  let rec go (fuel : Nat) (rem : List UInt8) (accRev : List ByteArray) : List ByteArray :=
    match fuel, rem with
    | 0, _ => accRev.reverse
    | _, [] => accRev.reverse
    | k + 1, _ :: _ =>
      let (hd, tl) := splitBytesSlice capU64 rem
      go k tl (ByteArray.mk hd.toArray :: accRev)
  go (bs.length + 1) bs []

private def splitByPattern (sizes : List Nat) (bs : List UInt8) : List ByteArray :=
  let rec go (fuel : Nat) (szs : List Nat) (rem : List UInt8) (accRev : List ByteArray) :
      List ByteArray :=
    match fuel, rem with
    | 0, _ => accRev.reverse
    | _, [] => accRev.reverse
    | k + 1, _ =>
      match szs with
      | [] => go k sizes rem accRev
      | 0 :: restSzs => go k restSzs rem (ByteArray.empty :: accRev)
      | s :: restSzs =>
        let (hd, tl) := splitBytesSlice (UInt64.ofNat s) rem
        go k restSzs tl (ByteArray.mk hd.toArray :: accRev)
  go (bs.length * 2 + sizes.length + 2) sizes bs []

private structure SimResult where
  exitCode   : Option UInt64
  emitted    : List StreamMsg
  logs       : List (UInt64 × UInt64 × UInt64)
  drainedAll : Bool

private def driveBytes (fuel : Nat) (st : BytesState) (ev : StreamActorEvent)
    (inbox : List StreamMsg) (emittedRev : List StreamMsg)
    (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
  match fuel with
  | 0 => { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
           drainedAll := inbox.isEmpty }
  | k + 1 =>
    match runStreamBytesPair st ev with
    | StreamActorStep.exit code =>
      { exitCode := some code, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }
    | StreamActorStep.recv 0 next =>
      match inbox with
      | [] =>
        { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
          drainedAll := true }
      | msg :: rest =>
        driveBytes k next (StreamActorEvent.okObj msg 0) rest emittedRev logsRev
    | StreamActorStep.sendFrozen 1 msg next =>
      driveBytes k next (StreamActorEvent.okWord 0) inbox (msg :: emittedRev) logsRev
    | StreamActorStep.log tag v0 v1 next =>
      driveBytes k next (StreamActorEvent.okWord 0) inbox emittedRev ((tag, v0, v1) :: logsRev)
    | _ =>
      { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := inbox.isEmpty }

private def simBytesStream (offStr lenStr : String) (chunks : List ByteArray)
    (fuel : Nat := 4096) : SimResult :=
  let totalBytes : UInt64 := chunks.foldl (fun acc c => acc + byteArrayLenU64 c) 0
  let totalChunks : UInt64 := listLenU64 chunks
  let rec mkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes totalChunks]
    | c :: rest => StreamMsg.chunk seq c :: mkMsgs (seq + 1) rest
  let inbox := mkMsgs 0 chunks
  driveBytes fuel BytesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair offStr lenStr) 0) inbox [] []

private def collectOutBytes (msgs : List StreamMsg) :
    Option (List UInt8 × List Nat × UInt64 × UInt64) :=
  let rec go (chunksRev : List (List UInt8)) (sizesRev : List Nat) (bytesAcc : Nat)
      (seq : UInt64) : List StreamMsg → Option (List UInt8 × List Nat × UInt64 × UInt64)
    | [] => none
    | [StreamMsg.eof totBytes totChunks] =>
      if totBytes.toNat == bytesAcc && totChunks == seq then
        some (chunksRev.reverse.flatten, sizesRev.reverse, totBytes, totChunks)
      else none
    | StreamMsg.chunk s data :: rest =>
      if s == seq && 1 ≤ data.size && data.size ≤ maxChunkBytes.toNat then
        go (data.data.toList :: chunksRev) (data.size :: sizesRev) (bytesAcc + data.size)
          (seq + 1) rest
      else none
    | _ => none
  go [] [] 0 0 msgs

private def isExit (step : StreamActorStep BytesState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  -- 1. Core offset 0 prefix, mid-stream slice, past-EOF, and empty stream
  let sample := toBytes "0123456789abcdefghijklmnopqrstuvwxyz"
  let simPrefix := simBytesStream "0" "10" [toBA sample]
  let simMid := simBytesStream "10" "8" [toBA sample]
  let simTailClip := simBytesStream "30" "50" [toBA sample]
  let simPastEof := simBytesStream "100" "10" [toBA sample]
  let simExactEof := simBytesStream "36" "5" [toBA sample]
  let simEmptyIn := simBytesStream "0" "10" []

  check "ix-bytes offset 0 prefix (0, 10) emits exact 10 bytes and logs tag=730"
    (simPrefix.exitCode == some 0 && simPrefix.drainedAll &&
     simPrefix.logs == [(730, 10, 1)] &&
     match collectOutBytes simPrefix.emitted with
     | some (bs, [10], 10, 1) => bs == toBytes "0123456789"
     | _ => false)

  check "ix-bytes mid-stream slice (10, 8) and EOF-clipped tail (30, 50) match (drop off).take len"
    (simMid.exitCode == some 0 && simMid.drainedAll &&
     simMid.logs == [(730, 8, 1)] &&
     simTailClip.exitCode == some 0 && simTailClip.drainedAll &&
     simTailClip.logs == [(730, 6, 1)] &&
     match collectOutBytes simMid.emitted, collectOutBytes simTailClip.emitted with
     | some (bMid, [8], 8, 1), some (bTail, [6], 6, 1) =>
       bMid == toBytes "abcdefgh" && bTail == toBytes "uvwxyz"
     | _, _ => false)

  check "ix-bytes offset at/past EOF and empty stream emit 0 chunks + eof(0,0) + tag=730(0,0)"
    (simPastEof.exitCode == some 0 && simPastEof.drainedAll &&
     simPastEof.logs == [(730, 0, 0)] &&
     simExactEof.exitCode == some 0 && simExactEof.drainedAll &&
     simExactEof.logs == [(730, 0, 0)] &&
     simEmptyIn.exitCode == some 0 && simEmptyIn.drainedAll &&
     simEmptyIn.logs == [(730, 0, 0)] &&
     match collectOutBytes simPastEof.emitted,
           collectOutBytes simExactEof.emitted,
           collectOutBytes simEmptyIn.emitted with
     | some ([], [], 0, 0), some ([], [], 0, 0), some ([], [], 0, 0) => true
     | _, _, _ => false)

  -- 2. len = 0 (zero-alloc drain at offset 0 and offset > 0)
  let simZero0 := simBytesStream "0" "0" [toBA sample, toBA sample]
  let simZeroOff := simBytesStream "15" "0" [toBA sample, toBA sample]
  let zeroDrainStep :=
    match runStreamBytesPair (BytesState.waitIn 15 15 0 0 0)
        (StreamActorEvent.okObj (StreamMsg.chunk 0 (toBA sample)) 0) with
    | StreamActorStep.recv 0 (BytesState.waitIn 15 15 0 0 0) => true
    | _ => false
  let atEndDrainStep :=
    match runStreamBytesPair (BytesState.waitIn 5 12 12 7 1)
        (StreamActorEvent.okObj (StreamMsg.chunk 1 (toBA sample)) 0) with
    | StreamActorStep.recv 0 (BytesState.waitIn 5 12 12 7 1) => true
    | _ => false
  check "ix-bytes len=0 and pos=endOff zero-alloc fast drain emit eof(0,0) and keep state unchanged"
    (zeroDrainStep && atEndDrainStep &&
     simZero0.exitCode == some 0 && simZero0.drainedAll &&
     simZero0.logs == [(730, 0, 0)] &&
     simZeroOff.exitCode == some 0 && simZeroOff.drainedAll &&
     simZeroOff.logs == [(730, 0, 0)] &&
     match collectOutBytes simZero0.emitted, collectOutBytes simZeroOff.emitted with
     | some ([], [], 0, 0), some ([], [], 0, 0) => true
     | _, _ => false)

  -- 3. Full binary 0x00..0xFF fidelity
  let bin256 := mkBinary256
  let simBinFull := simBytesStream "0" "256" [toBA bin256]
  let simBinMid := simBytesStream "127" "129" (splitByCap 37 bin256)
  check "ix-bytes preserves binary 0x00..0xFF bit-for-bit (full & mid-stream split)"
    (simBinFull.exitCode == some 0 && simBinFull.drainedAll &&
     simBinMid.exitCode == some 0 && simBinMid.drainedAll &&
     match collectOutBytes simBinFull.emitted, collectOutBytes simBinMid.emitted with
     | some (bFull, _, 256, 1), some (bMid, _, 129, _) =>
       bFull == bin256 && bMid == (bin256.drop 127).take 129
     | _, _ => false)

  -- 4. 1-byte and odd chunk splits (including empty chunks) matching (bs.drop off).take len
  let oneByteChunks := bin256.map fun b => ByteArray.mk #[b]
  let oddChunks := splitByPattern [3, 0, 7, 1, 13, 0, 2, 11, 5] bin256
  let sim1B := simBytesStream "19" "73" oneByteChunks
  let simOdd := simBytesStream "19" "73" oddChunks
  let expectedBinSlice := (bin256.drop 19).take 73
  check "ix-bytes 1-byte and odd/empty-interspersed chunk splits match (bs.drop 19).take 73"
    (sim1B.exitCode == some 0 && sim1B.drainedAll &&
     sim1B.logs == [(730, 73, 73)] &&
     simOdd.exitCode == some 0 && simOdd.drainedAll &&
     match collectOutBytes sim1B.emitted, collectOutBytes simOdd.emitted with
     | some (b1, sz1, 73, 73), some (bOdd, szOdd, 73, cOdd) =>
       b1 == expectedBinSlice && sz1.all (· == 1) &&
       bOdd == expectedBinSlice && szOdd.all (fun s => 1 ≤ s && s ≤ maxChunkBytes.toNat) &&
       simOdd.logs == [(730, 73, cOdd)]
     | _, _ => false)

  -- 5. > 10KB multi-chunk extraction spanning 4,093B PF_R boundaries
  let big15k := mkPatternBytes 15000
  let big15kChunks := splitByCap 4093 big15k -- 4 chunks: 4093, 4093, 4093, 2721
  let sim15k := simBytesStream "2123" "10500" big15kChunks
  let expected15k := (big15k.drop 2123).take 10500
  check "ix-bytes >10KB extraction (off=2123, len=10500) across 4,093B slabs matches exact slice"
    (sim15k.exitCode == some 0 && sim15k.drainedAll &&
     match collectOutBytes sim15k.emitted with
     | some (bs, sizes, 10500, c) =>
       bs == expected15k &&
       sizes == [1970, 4093, 4093, 344] &&
       c == 4 &&
       sim15k.logs == [(730, 10500, 4)]
     | _ => false)

  -- 6. > 64-chunk single slice (270,000B -> exact 66 chunks = 65*4093 + 3955, zero truncation!)
  let huge270k := mkPatternBytes 270000
  let sim270k := simBytesStream "0" "270000" [toBA huge270k] 2048
  check "ix-bytes >64-chunk single slice (270,000B) emits 66 chunks (65*4093 + 3955), 0 truncation"
    (sim270k.exitCode == some 0 && sim270k.drainedAll &&
     sim270k.logs == [(730, 270000, 66)] &&
     match collectOutBytes sim270k.emitted with
     | some (bs, sizes, 270000, 66) =>
       bs == huge270k &&
       sizes.length == 66 &&
       (sizes.take 65).all (· == 4093) &&
       sizes.drop 65 == [3955]
     | _ => false)

  -- 7. Boundary 2^63 config tests: startOff + len = 2^63 - 1 OK vs startOff + len = 2^63 REJECTED
  let simMaxOffZero := simBytesStream "9223372036854775807" "0" [toBA sample]
  let simZeroMaxLen := simBytesStream "0" "9223372036854775807" [toBA sample]
  let simHalfSumOk := simBytesStream "4611686018427387903" "4611686018427387904" [toBA sample]
  check "ix-bytes accepts startOff + len = 2^63 - 1 (all boundary splits)"
    (parseBytesRange "9223372036854775807" "0" == some (9223372036854775807, 9223372036854775807) &&
     parseBytesRange "0" "9223372036854775807" == some (0, 9223372036854775807) &&
     parseBytesRange "4611686018427387903" "4611686018427387904" ==
       some (4611686018427387903, 9223372036854775807) &&
     simMaxOffZero.exitCode == some 0 && simMaxOffZero.drainedAll &&
     simMaxOffZero.logs == [(730, 0, 0)] &&
     simZeroMaxLen.exitCode == some 0 && simZeroMaxLen.drainedAll &&
     simZeroMaxLen.logs == [(730, 36, 1)] &&
     simHalfSumOk.exitCode == some 0 && simHalfSumOk.drainedAll &&
     simHalfSumOk.logs == [(730, 0, 0)] &&
     match collectOutBytes simZeroMaxLen.emitted with
     | some (bs, [36], 36, 1) => bs == sample
     | _ => false)

  let sumOverflowPairs : List (String × String) :=
    [ ("9223372036854775807", "1")                     -- (2^63 - 1) + 1 = 2^63
    , ("1", "9223372036854775807")                     -- 1 + (2^63 - 1) = 2^63
    , ("4611686018427387904", "4611686018427387904")   -- 2^62 + 2^62 = 2^63
    , ("5000000000000000000", "5000000000000000000")   -- 5*10^18 + 5*10^18 = 10^19 > 2^63
    , ("9223372036854775806", "2")                     -- (2^63 - 2) + 2 = 2^63
    , ("9223372036854775807", "9223372036854775807")   -- 2^64 - 2
    ]
  check "ix-bytes rejects startOff + len >= 2^63 with exit errInval (22)"
    (sumOverflowPairs.all fun (a, b) =>
      parseBytesRange a b == none &&
      isExit (runStreamBytesPair BytesState.init
        (StreamActorEvent.okCfg (StreamConfig.pair a b) 0)) errInval)

  -- 8. Adversarial bad args, non-.pair configs, and non-okCfg startup events -> exit 22
  let badNums : List String :=
    [ ""
    , "abc"
    , "-1"
    , "12a"
    , " 5"
    , "5 "
    , "9223372036854775808"       -- 2^63
    , "18446744073709551616"      -- 2^64
    , "18446744073709551617"      -- 2^64 + 1
    , "99999999999999999999999"   -- huge decimal overflow
    ]
  let badStartupEvents : List StreamActorEvent :=
    (badNums.map fun s => StreamActorEvent.okCfg (StreamConfig.pair s "10") 0) ++
    (badNums.map fun s => StreamActorEvent.okCfg (StreamConfig.pair "0" s) 0) ++
    [ StreamActorEvent.okCfg (StreamConfig.file "a.txt") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "abc") 0
    , StreamActorEvent.init
    , StreamActorEvent.okWord 0
    , StreamActorEvent.okObj (StreamMsg.eof 0 0) 0
    , StreamActorEvent.err 1
    , StreamActorEvent.okReply (StreamMsg.eof 0 0) 0
    ]
  check "ix-bytes rejects empty/non-digit/negative/>=2^63/non-.pair/non-okCfg with exit 22"
    (badNums.all (fun s => parseU64StrBound63 s == none) &&
     badStartupEvents.all fun ev => isExit (runStreamBytesPair BytesState.init ev) errInval)

  -- 9. Adversarial: upstream StreamMsg.err propagation (in-range, during drain, and len=0)
  let simErrMid := driveBytes 64 BytesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair "2" "10") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "abcdef")), StreamMsg.err errAcces] [] []
  let simErrDrain := driveBytes 64 BytesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair "0" "3") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "abcdef")), StreamMsg.chunk 1 (toBA (toBytes "ghij")),
     StreamMsg.err errNoEnt] [] []
  let simErrZero := driveBytes 64 BytesState.init
    (StreamActorEvent.okCfg (StreamConfig.pair "5" "0") 0)
    [StreamMsg.chunk 0 (toBA (toBytes "abcdef")), StreamMsg.err errInval] [] []
  check "ix-bytes propagates StreamMsg.err (mid-stream, draining, len=0), logs tag=709, exits errno"
    (simErrMid.exitCode == some errAcces &&
     simErrMid.logs == [(709, errAcces, 0)] &&
     (match simErrMid.emitted with
      | [StreamMsg.chunk 0 c, StreamMsg.err 13] => c.data.toList == toBytes "cdef"
      | _ => false) &&
     simErrDrain.exitCode == some errNoEnt &&
     simErrDrain.logs == [(709, errNoEnt, 0)] &&
     (match simErrDrain.emitted with
      | [StreamMsg.chunk 0 c, StreamMsg.err 2] => c.data.toList == toBytes "abc"
      | _ => false) &&
     simErrZero.exitCode == some errInval &&
     simErrZero.logs == [(709, errInval, 0)] &&
     (match simErrZero.emitted with
      | [StreamMsg.err 22] => true
      | _ => false))

  -- 10. Adversarial: downstream EPIPE (exit 32) across waitIn, sendPending, afterEof
  check "ix-bytes exits 32 on downstream EPIPE in waitIn, sendPending, and afterEof"
    (isExit (runStreamBytesPair (BytesState.waitIn 0 10 0 0 0) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamBytesPair (BytesState.sendPending 0 10 4 [65, 66] 4 1)
       (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamBytesPair (BytesState.afterEof 4 1) (StreamActorEvent.err 32)) 32)

  IO.println "ALL IX-BYTES TESTS PASSED!"

end IxOSTests.Util.BytesTest
