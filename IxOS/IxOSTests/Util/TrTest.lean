import IxOS.Util.Tr

/-!
# `IxOSTests.Util.TrTest` — Axiom Fences & Positive/Adversarial Tests for `ix-tr`

1. Exact `#guard_msgs in #print axioms` fences for `IxOS.Util.Tr.runStreamTrPair` and every
   public theorem in `IxOS.Util.Tr`.
2. Positive and adversarial `StreamActorStep` simulation tests covering:
   - basic character mapping (`"abc"` → `"XYZ"`),
   - escape-sequence mapping (`\s` → `_`, `\n` → `\s`, `\t\r` → `\s\s`, `\0` → `?`, `\\` → `/`),
   - duplicate `from` key first-match semantics,
   - identity mapping (`"abc"` → `"abc"` leaves input untouched),
   - full binary `0x00..0xFF` byte domain,
   - empty input (`eof 0 0`, `tag=731 (0, 0)`),
   - empty intermediate chunk skipping,
   - 1-byte, multi-chunk, and `4,093B`/`4,094B` slab-boundary invariance,
   - adversarial `270,000B` single incoming chunk (`> 64 × 4,093B` → 66 slices `≤ 4,093B`,
     zero truncation),
   - exact `256`-pair boundary accept (including 256-escape 512-raw-byte string) vs
     `257`-pair reject (`exit 22`, zero sends),
   - mismatched length, empty `from`/`to`, invalid escape (`\z`, trailing `\`), non-`.pair`
     `StreamConfig`, and non-`okCfg` startup rejection (`exit 22`, zero sends),
   - upstream `StreamMsg.err` propagation (`tag=709`, exit `errno`), and
   - downstream `EPIPE` (`exit 32`) across chunk send, oversized split send, `eof`, and `recv`.
-/

set_option autoImplicit false

namespace IxOSTests.Util.TrTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Tr

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Tr.runStreamTrPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair

/-- info: 'IxOS.Util.Tr.zipTrPairs_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.zipTrPairs_some_iff

/-- info: 'IxOS.Util.Tr.zipTrPairs_none_of_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.zipTrPairs_none_of_nil

/-- info: 'IxOS.Util.Tr.zipTrPairs_none_of_len_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.zipTrPairs_none_of_len_ne

/-- info: 'IxOS.Util.Tr.zipTrPairs_none_of_gt_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.zipTrPairs_none_of_gt_max

/-- info: 'IxOS.Util.Tr.parseTrPairs_none_of_bad_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.parseTrPairs_none_of_bad_from

/-- info: 'IxOS.Util.Tr.parseTrPairs_none_of_bad_to' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.parseTrPairs_none_of_bad_to

/-- info: 'IxOS.Util.Tr.parseTrPairs_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.parseTrPairs_some_iff

/-- info: 'IxOS.Util.Tr.trByte_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trByte_nil

/-- info: 'IxOS.Util.Tr.trByte_cons_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trByte_cons_hit

/-- info: 'IxOS.Util.Tr.trByte_cons_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trByte_cons_miss

/-- info: 'IxOS.Util.Tr.trByte_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trByte_not_mem

/-- info: 'IxOS.Util.Tr.trByte_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trByte_identity

/-- info: 'IxOS.Util.Tr.trList_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trList_eq_map

/-- info: 'IxOS.Util.Tr.trList_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trList_length

/-- info: 'IxOS.Util.Tr.trList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trList_append

/-- info: 'IxOS.Util.Tr.trList_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trList_identity

/-- info: 'IxOS.Util.Tr.trList_zip_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trList_zip_self

/-- info: 'IxOS.Util.Tr.trList_splitBytesSlice_lossless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.trList_splitBytesSlice_lossless

/-- info: 'IxOS.Util.Tr.runStreamTrPair_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_chunk_bounded

/-- info: 'IxOS.Util.Tr.runStreamTrPair_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_rejects_bad_cfg

/-- info: 'IxOS.Util.Tr.runStreamTrPair_rejects_empty_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_rejects_empty_from

/-- info: 'IxOS.Util.Tr.runStreamTrPair_rejects_bad_escape_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_rejects_bad_escape_z

/-- info: 'IxOS.Util.Tr.runStreamTrPair_rejects_trailing_backslash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_rejects_trailing_backslash

/-- info: 'IxOS.Util.Tr.runStreamTrPair_empty_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_empty_chunk

/-- info: 'IxOS.Util.Tr.runStreamTrPair_eof_emits_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_eof_emits_counts

/-- info: 'IxOS.Util.Tr.runStreamTrPair_err_propagates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_err_propagates

/-- info: 'IxOS.Util.Tr.runStreamTrPair_sendPending_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_sendPending_progress

/-- info: 'IxOS.Util.Tr.runStreamTrPair_epipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Tr.runStreamTrPair_epipe

/-! ## 2. Actor Simulator & Positive / Adversarial Test Suite -/

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"TR TEST FAILED: {name}"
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
delivers `StreamActorEvent.init` after `yield`/`log`, `okWord 0` (or `err 32` on
`epipeOnSend`) after `sendFrozen 1`, and `okObj msg 0` (or `err 32` when inbox empty) on
`recv 0`. -/
private def simTrActor (initEv : StreamActorEvent) (inMsgs : List StreamMsg)
    (epipeOnSend : Option Nat := none) (maxSteps : Nat := 4096) : SimResult :=
  let rec go (fuel : Nat) (st : TrState) (ev : StreamActorEvent)
      (inbox : List StreamMsg) (sentCount : Nat)
      (sentRev : List StreamMsg) (logsRev : List (UInt64 × UInt64 × UInt64)) : SimResult :=
    match fuel with
    | 0 => { exitCode := none, sentMsgs := sentRev.reverse, logs := logsRev.reverse }
    | fuel' + 1 =>
      match runStreamTrPair st ev with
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
  go maxSteps TrState.init initEv inMsgs 0 [] []

private def simTrPair (fromStr toStr : String) (chunks : List ByteArray)
    (epipeOnSend : Option Nat := none) (maxSteps : Nat := 4096) : SimResult :=
  let totalBytes : UInt64 := chunks.foldl (fun acc c => acc + byteArrayLenU64 c) 0
  let totalChunks : UInt64 := listLenU64 chunks
  let rec mkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes totalChunks]
    | c :: rest => StreamMsg.chunk seq c :: mkMsgs (seq + 1) rest
  simTrActor (StreamActorEvent.okCfg (StreamConfig.pair fromStr toStr) 0)
    (mkMsgs 0 chunks) epipeOnSend maxSteps

/-- Verify sequential `seq`, non-empty `1 ≤ data.size ≤ maxChunkBytes.toNat`, and exact `eof`
accounting, returning `(reassembledBytes, chunkSizes, totalBytes, totalChunks)`. -/
private def extractStreamData (msgs : List StreamMsg) :
    Option (List UInt8 × List Nat × UInt64 × UInt64) :=
  let rec go (accRev : List (List UInt8)) (accSizes : List Nat) (accLen : UInt64) (expSeq : UInt64) :
      List StreamMsg → Option (List UInt8 × List Nat × UInt64 × UInt64)
    | [StreamMsg.eof totalBytes totalChunks] =>
      if totalBytes == accLen && totalChunks == expSeq then
        some (accRev.reverse.flatten, accSizes.reverse, totalBytes, totalChunks)
      else none
    | StreamMsg.chunk seq data :: rest =>
      if seq != expSeq || data.size < 1 || data.size > maxChunkBytes.toNat then none
      else go (data.data.toList :: accRev) (data.size :: accSizes)
              (accLen + UInt64.ofNat data.size) (expSeq + 1) rest
    | _ => none
  go [] [] 0 0 msgs

private def isExit (step : StreamActorStep TrState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

def runTests : IO Unit := do
  -- 1. Basic character map ("abc" -> "XYZ")
  let resBasic := simTrPair "abc" "XYZ" [toBA (toBytes "a-b-c-d-ABC-cba\n")]
  let okBasic :=
    match extractStreamData resBasic.sentMsgs with
    | some (outBs, sizes, totB, totC) =>
      resBasic.exitCode == some 0 &&
      outBs == toBytes "X-Y-Z-d-ABC-ZYX\n" &&
      sizes == [16] && totB == 16 && totC == 1 &&
      resBasic.logs == [(731, 16, 1)]
    | none => false
  check "ix-tr basic char map (abc -> XYZ) emits exact bytes & tag=731(16,1)" okBasic

  -- 2. Escape-sequence maps: \s -> _, \n -> \s, \t\r -> \s\s, \0 -> ?, \\ -> /
  let resSpace := simTrPair "\\s" "_" [toBA (toBytes "hello world  ix")]
  let resNl := simTrPair "\\n" "\\s" [toBA (toBytes "line1\nline2\n")]
  let resTabCr := simTrPair "\\t\\r" "\\s\\s" [toBA (toBytes "a\tb\rc\t\r")]
  let resNul := simTrPair "\\0" "?" [toBA [65, 0, 66, 0, 67]]
  let resBs := simTrPair "\\\\" "/" [toBA (toBytes "a\\b\\\\c")]
  let resCombo := simTrPair "\\s\\n\\t\\r\\0\\\\" "_.,:?/"
    [toBA ([32, 10, 9, 13, 0, 92, 65])]
  let okEscapes :=
    (match extractStreamData resSpace.sentMsgs with
     | some (bs, _, 15, 1) => resSpace.exitCode == some 0 && bs == toBytes "hello_world__ix"
     | _ => false) &&
    (match extractStreamData resNl.sentMsgs with
     | some (bs, _, 12, 1) => resNl.exitCode == some 0 && bs == toBytes "line1 line2 "
     | _ => false) &&
    (match extractStreamData resTabCr.sentMsgs with
     | some (bs, _, 7, 1) => resTabCr.exitCode == some 0 && bs == toBytes "a b c  "
     | _ => false) &&
    (match extractStreamData resNul.sentMsgs with
     | some (bs, _, 5, 1) => resNul.exitCode == some 0 && bs == toBytes "A?B?C"
     | _ => false) &&
    (match extractStreamData resBs.sentMsgs with
     | some (bs, _, 6, 1) => resBs.exitCode == some 0 && bs == toBytes "a/b//c"
     | _ => false) &&
    (match extractStreamData resCombo.sentMsgs with
     | some (bs, _, 7, 1) => resCombo.exitCode == some 0 && bs == toBytes "_.,:?/A"
     | _ => false)
  check "ix-tr escape-sequence maps (\\s->_, \\n->\\s, \\t\\r->\\s\\s, \\0->?, \\\\->/, combo)"
    okEscapes

  -- 3. Duplicate `from` key first-match semantics
  let resDup := simTrPair "aba" "XYZ" [toBA (toBytes "abacaba")]
  let resDup3 := simTrPair "aaa" "123" [toBA (toBytes "a!a")]
  let okDup :=
    (match extractStreamData resDup.sentMsgs with
     | some (bs, _, 7, 1) =>
       resDup.exitCode == some 0 && bs == toBytes "XYXcXYX" && resDup.logs == [(731, 7, 1)]
     | _ => false) &&
    (match extractStreamData resDup3.sentMsgs with
     | some (bs, _, 3, 1) =>
       resDup3.exitCode == some 0 && bs == toBytes "1!1" && resDup3.logs == [(731, 3, 1)]
     | _ => false)
  check "ix-tr duplicate from-key uses first-match semantics (aba->XYZ maps a->X, not Z)" okDup

  -- 4. Identity map ("abc" -> "abc" leaves input untouched)
  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let resId := simTrPair "abc" "abc" [toBA (toBytes "abcXYZ123\n" ++ all256)]
  let okId :=
    match extractStreamData resId.sentMsgs with
    | some (bs, _, totB, 1) =>
      let expected := toBytes "abcXYZ123\n" ++ all256
      resId.exitCode == some 0 && bs == expected &&
      totB == 266 && resId.logs == [(731, 266, 1)] &&
      trList (all256.zip all256) all256 == all256
    | _ => false
  check "ix-tr identity map (abc -> abc & 0x00..0xFF self-zip) leaves bytes untouched" okId

  -- 5. Full binary 0x00..0xFF domain test
  let resBin := simTrPair "\\0aZ" "!@#" [toBA all256]
  let expectedBin := all256.map fun b =>
    if b == 0 then 33       -- '!'
    else if b == 97 then 64 -- '@'
    else if b == 90 then 35 -- '#'
    else b
  let okBin :=
    match extractStreamData resBin.sentMsgs with
    | some (bs, sizes, 256, 1) =>
      resBin.exitCode == some 0 &&
      bs == expectedBin &&
      sizes == [256] &&
      resBin.logs == [(731, 256, 1)]
    | _ => false
  check "ix-tr binary 0x00..0xFF stream transliterates exact keys & preserves 0x80..0xFF verbatim"
    okBin

  -- 6. Empty input (eof 0 0) & empty intermediate chunks skipped
  let resEmpty := simTrPair "abc" "XYZ" []
  let resSkipEmpty := simTrActor
    (StreamActorEvent.okCfg (StreamConfig.pair "abc" "XYZ") 0)
    [ StreamMsg.chunk 0 ByteArray.empty
    , StreamMsg.chunk 1 (toBA (toBytes "ab"))
    , StreamMsg.chunk 2 ByteArray.empty
    , StreamMsg.chunk 3 (toBA (toBytes "cd"))
    , StreamMsg.chunk 4 ByteArray.empty
    , StreamMsg.eof 4 5
    ]
  let okEmptySkip :=
    (match extractStreamData resEmpty.sentMsgs with
     | some (bs, sizes, 0, 0) =>
       resEmpty.exitCode == some 0 && bs == [] && sizes == [] && resEmpty.logs == [(731, 0, 0)]
     | _ => false) &&
    (match extractStreamData resSkipEmpty.sentMsgs with
     | some (bs, sizes, 4, 2) =>
       resSkipEmpty.exitCode == some 0 &&
       bs == toBytes "XYZd" && sizes == [2, 2] && resSkipEmpty.logs == [(731, 4, 2)]
     | _ => false)
  check "ix-tr empty input (eof 0 0) and empty intermediate chunks skipped cleanly" okEmptySkip

  -- 7. 1-byte and multi-chunk boundary invariance + exact 4,093B / 4,094B boundaries
  let sample := toBytes "Alpha beta gamma 0123!\n\t\r\\abcABC\x00end"
  let oneByteChunks := sample.map fun b => toBA [b]
  let res1B := simTrPair "abc\\n\\t\\r\\0\\\\" "XYZ.,:?/" oneByteChunks
  let res3C := simTrPair "abc\\n\\t\\r\\0\\\\" "XYZ.,:?/"
    [toBA (sample.take 7), toBA ((sample.drop 7).take 13), toBA (sample.drop 20)]
  let resWhole := simTrPair "abc\\n\\t\\r\\0\\\\" "XYZ.,:?/" [toBA sample]
  let okInvar :=
    match extractStreamData res1B.sentMsgs,
          extractStreamData res3C.sentMsgs,
          extractStreamData resWhole.sentMsgs with
    | some (b1, _, tb1, tc1), some (b3, _, tb3, tc3), some (bw, _, tbw, tcw) =>
      res1B.exitCode == some 0 && res3C.exitCode == some 0 && resWhole.exitCode == some 0 &&
      b1 == bw && b3 == bw &&
      tb1 == tbw && tb3 == tbw &&
      tc1 == listLenU64 sample && tc3 == 3 && tcw == 1 &&
      res1B.logs == [(731, tb1, tc1)] &&
      res3C.logs == [(731, tb3, 3)] &&
      resWhole.logs == [(731, tbw, 1)]
    | _, _, _ => false
  check "ix-tr 1-byte and 3-chunk splits match single-chunk output identically" okInvar

  let pat := toBytes "abc-IxOS-tr-012345!\n" -- 20 bytes
  let raw4094 := (repeatBytes 205 pat).take 4094
  let raw4093 := raw4094.take 4093
  let res4093 := simTrPair "abc" "XYZ" [toBA raw4093]
  let res4094 := simTrPair "abc" "XYZ" [toBA raw4094]
  let okSlab :=
    (match extractStreamData res4093.sentMsgs with
     | some (bs, sizes, 4093, 1) =>
       res4093.exitCode == some 0 && sizes == [4093] &&
       bs == trList [(97, 88), (98, 89), (99, 90)] raw4093 &&
       res4093.logs == [(731, 4093, 1)]
     | _ => false) &&
    (match extractStreamData res4094.sentMsgs with
     | some (bs, sizes, 4094, 2) =>
       res4094.exitCode == some 0 && sizes == [4093, 1] &&
       bs == trList [(97, 88), (98, 89), (99, 90)] raw4094 &&
       res4094.logs == [(731, 4094, 2)]
     | _ => false)
  check "ix-tr exact slab boundaries: 4,093B -> [4093] and 4,094B -> [4093, 1]" okSlab

  -- 8. > 64-chunk single incoming chunk: 270,000B -> 66 slices (65 x 4,093 + 3,955), 0 truncation!
  let hugeRaw := repeatBytes 13500 pat -- 270,000 bytes (> 64 * 4,093 = 261,952B!)
  let hugeExpected := trList [(97, 88), (98, 89), (99, 90), (10, 32)] hugeRaw
  let expectedHugeSizes := List.replicate 65 4093 ++ [3955]
  let resHuge := simTrPair "abc\\n" "XYZ\\s" [toBA hugeRaw]
  let okHuge :=
    match extractStreamData resHuge.sentMsgs with
    | some (outBs, sizes, totB, totC) =>
      resHuge.exitCode == some 0 &&
      outBs == hugeExpected &&
      sizes == expectedHugeSizes &&
      sizes.all (fun s => 1 ≤ s && s ≤ maxChunkBytes.toNat) &&
      totB == 270000 && totC == 66 &&
      resHuge.logs == [(731, 270000, 66)]
    | none => false
  check "ix-tr splits adversarial 270,000B single chunk into 66 slices (65x4093 + 3955, 0 truncation)"
    okHuge

  -- 9. Exact 256-pair accept vs 257-pair reject (exit 22, 0 sends, 0 logs)
  -- Put distinct sentinels at index 0 ('!') and index 255 ('@') to verify both ends apply.
  let from256Str : String := String.ofList ('!' :: List.replicate 254 'x' ++ ['@'])
  let to256Str   : String := String.ofList ('?' :: List.replicate 254 'y' ++ ['#'])
  let from257Str : String := String.ofList (List.replicate 257 'a')
  let to257Str   : String := String.ofList (List.replicate 257 'b')
  -- Escaped 256 pairs (512 raw bytes -> 256 decoded) accepted; escaped 257 pairs rejected!
  let esc256From : String := String.join (List.replicate 256 "\\s")
  let esc256To   : String := String.ofList (List.replicate 256 '_')
  let esc257From : String := String.join (List.replicate 257 "\\s")
  let esc257To   : String := String.ofList (List.replicate 257 '_')
  let res256 := simTrPair from256Str to256Str [toBA (toBytes "!x@")]
  let res257 := simTrPair from257Str to257Str [toBA (toBytes "a")]
  let resEsc256 := simTrPair esc256From esc256To [toBA (toBytes " a ")]
  let resEsc257 := simTrPair esc257From esc257To [toBA (toBytes " a ")]
  let okCap :=
    (match parseTrPairs from256Str to256Str with
     | some ps => ps.length == 256
     | none => false) &&
    (parseTrPairs from257Str to257Str).isNone &&
    (match extractStreamData res256.sentMsgs with
     | some (bs, _, 3, 1) => res256.exitCode == some 0 && bs == toBytes "?y#"
     | _ => false) &&
    (res257.exitCode == some errInval && res257.sentMsgs.isEmpty && res257.logs.isEmpty) &&
    (match extractStreamData resEsc256.sentMsgs with
     | some (bs, _, 3, 1) => resEsc256.exitCode == some 0 && bs == toBytes "_a_"
     | _ => false) &&
    (resEsc257.exitCode == some errInval && resEsc257.sentMsgs.isEmpty && resEsc257.logs.isEmpty)
  check "ix-tr accepts exact 256 pairs (plain & escaped) and rejects 257 pairs with exit 22 (0 sends)"
    okCap

  -- 10. Adversarial config/startup rejection: mismatched length, empty, invalid escapes, non-.pair, non-okCfg
  let badEvents : List StreamActorEvent :=
    [ StreamActorEvent.okCfg (StreamConfig.pair "" "") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "" "a") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "a" "") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "abc" "XY") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "ab" "XYZ") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "\\n\\t" "X") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "ab" "\\s") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "\\z" "a") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "a" "\\z") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "a\\" "ab") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "ab" "a\\") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "\\" "a") 0
    , StreamActorEvent.okCfg (StreamConfig.file "foo.txt") 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "abc") 0
    , StreamActorEvent.init
    , StreamActorEvent.okWord 0
    , StreamActorEvent.okObj (StreamMsg.eof 0 0) 0
    , StreamActorEvent.err 1
    , StreamActorEvent.okReply (StreamMsg.eof 0 0) 0
    ]
  let allBadRejected := badEvents.all fun ev =>
    let r := simTrActor ev [StreamMsg.eof 0 0]
    r.exitCode == some errInval && r.sentMsgs.isEmpty && r.logs.isEmpty
  check "ix-tr rejects empty/mismatched/bad-escape/non-pair/non-okCfg with exit 22 & 0 sends"
    allBadRejected

  -- 11. Adversarial: upstream `StreamMsg.err` propagation (log tag=709, exit errno)
  let resErrAfter := simTrActor
    (StreamActorEvent.okCfg (StreamConfig.pair "ab" "XY") 0)
    [ StreamMsg.chunk 0 (toBA (toBytes "ab\n"))
    , StreamMsg.err errAcces
    ]
  let resErrImm := simTrActor
    (StreamActorEvent.okCfg (StreamConfig.pair "ab" "XY") 0)
    [ StreamMsg.err errNoEnt ]
  let okErr :=
    resErrAfter.exitCode == some errAcces &&
    resErrAfter.logs == [(709, errAcces, 0)] &&
    (match resErrAfter.sentMsgs with
     | [StreamMsg.chunk 0 ba, StreamMsg.err e] =>
       ba.data.toList == toBytes "XY\n" && e == errAcces
     | _ => false) &&
    resErrImm.exitCode == some errNoEnt &&
    resErrImm.logs == [(709, errNoEnt, 0)] &&
    (match resErrImm.sentMsgs with
     | [StreamMsg.err e] => e == errNoEnt
     | _ => false)
  check "ix-tr propagates StreamMsg.err (13 & 2), logs tag=709(errno,0), exits errno" okErr

  -- 12. Adversarial: downstream EPIPE (exit 32) on first send, split send, eof send, and recv err
  let resEpipeFirst := simTrPair "abc" "XYZ" [toBA (toBytes "abc")] (epipeOnSend := some 0)
  let resEpipeSplit := simTrPair "abc" "XYZ" [toBA raw4094] (epipeOnSend := some 1)
  let resEpipeEof := simTrPair "abc" "XYZ" [toBA (toBytes "abc")] (epipeOnSend := some 1)
  let resEpipeRecv := simTrActor (StreamActorEvent.okCfg (StreamConfig.pair "a" "b") 0) []
  check "ix-tr exits 32 (EPIPE) on downstream close (chunk/split/eof) and upstream recv error"
    (resEpipeFirst.exitCode == some 32 &&
     resEpipeSplit.exitCode == some 32 &&
     resEpipeEof.exitCode == some 32 &&
     resEpipeRecv.exitCode == some 32 &&
     isExit (runStreamTrPair (TrState.waitIn [(97, 98)] 0 0) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamTrPair (TrState.sendPending [(97, 98)] [] 1 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamTrPair (TrState.sendPending [(97, 98)] [97, 98] 1 1) (StreamActorEvent.err 32)) 32 &&
     isExit (runStreamTrPair (TrState.afterEof 1 1) (StreamActorEvent.err 32)) 32)

  IO.println "ALL IX-TR TESTS PASSED!"

end IxOSTests.Util.TrTest
