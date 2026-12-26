import IxOS.Util.Cut

/-!
# `IxOSTests.Util.CutTest` — Axiom Fences & Positive/Adversarial Tests for `ix-cut`

1. Exact `#guard_msgs in #print axioms` fences for every public theorem in `IxOS.Util.Cut`
   and for the shipped actor driver `IxOS.Util.Cut.runStreamCutPair`.
2. Comprehensive positive and adversarial tests covering:
   - Basic delimiter extraction (`':'`, `','`, `'\t'`, `' '`), 1-indexed fields (`1`, `2`, `3`,
     out-of-range), empty fields (`"a::c"`, `"::"`), delimiter-free lines, blank lines
   - Empty input, trailing partial lines without `\n` (both matching and out-of-range),
     raw binary/non-ASCII payload bytes
   - Mid-field and mid-delimiter 2-chunk, 3-chunk, and 4-chunk splits matching `cutAll`
   - Empty incoming chunks and all-dropped-bytes chunks (zero empty output chunks emitted)
   - Multi-slab > 4,093B CSV stream and > 64-chunk single line (70 × 4,093B = 286,510B)
     verifying strictly O(1) persistent state with zero line buffering
   - Adversarial 270,000-byte single incoming chunk (`> 64 × 4,093B`) verifying lazy
     `takeChunkSlice maxChunkBytes` emits all 66 slabs with zero silent truncation
   - Fail-closed startup (`exit errInval = 22`) on empty, multi-byte ASCII, multi-byte UTF-8,
     and `\n` delimiters, `field = 0`/`"00"`, invalid fields, `UInt64` decimal overflows
     (`≥ 2^64`), non-`.pair` configs, and unexpected startup events
   - Boundary valid field indices (`2^64 - 1`, `2^63`, long leading-zero `"000...001"`) and
     direct unit tests of `nextField`'s absorbing `curField = 0` overflow sentinel
   - Upstream `StreamMsg.err` propagation (`tag=709`) and downstream `EPIPE` (`exit 32`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.CutTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Cut

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Cut.parseFieldBytes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.parseFieldBytes_iff

/-- info: 'IxOS.Util.Cut.parseFieldBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.parseFieldBytes_sound

/-- info: 'IxOS.Util.Cut.parseFieldBytes_overflow_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.parseFieldBytes_overflow_none

/-- info: 'IxOS.Util.Cut.parseFieldBytes_zero_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.parseFieldBytes_zero_none

/-- info: 'IxOS.Util.Cut.parseFieldStr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.parseFieldStr_iff

/-- info: 'IxOS.Util.Cut.parseFieldStr_overflow_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.parseFieldStr_overflow_none

/-- info: 'IxOS.Util.Cut.takeChunkSlice_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.takeChunkSlice_eq

/-- info: 'IxOS.Util.Cut.takeChunkSlice_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.takeChunkSlice_append

/-- info: 'IxOS.Util.Cut.takeChunkSlice_fst_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.takeChunkSlice_fst_le

/-- info: 'IxOS.Util.Cut.takeChunkSlice_fst_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.takeChunkSlice_fst_ne_nil

/-- info: 'IxOS.Util.Cut.takeChunkSlice_snd_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.takeChunkSlice_snd_lt

/-- info: 'IxOS.Util.Cut.takeChunkSlice_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.takeChunkSlice_of_le

/-- info: 'IxOS.Util.Cut.cutStepChunk_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutStepChunk_nil

/-- info: 'IxOS.Util.Cut.cutAll_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutAll_nil

/-- info: 'IxOS.Util.Cut.cutStepChunk_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutStepChunk_append

/-- info: 'IxOS.Util.Cut.cutAll_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutAll_append

/-- info: 'IxOS.Util.Cut.cutStepChunk_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutStepChunk_length_le

/-- info: 'IxOS.Util.Cut.cutAll_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutAll_length_le

/-- info: 'IxOS.Util.Cut.cutStepChunk_newlines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutStepChunk_newlines

/-- info: 'IxOS.Util.Cut.cutAll_newlines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutAll_newlines

/-- info: 'IxOS.Util.Cut.cutAll_no_delim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutAll_no_delim

/-- info: 'IxOS.Util.Cut.cutAll_no_delim_field1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutAll_no_delim_field1

/-- info: 'IxOS.Util.Cut.cutAll_field1_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutAll_field1_idem

/-- info: 'IxOS.Util.Cut.cutStepChunk_content' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutStepChunk_content

/-- info: 'IxOS.Util.Cut.cutStepChunk_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutStepChunk_line

/-- info: 'IxOS.Util.Cut.cutAll_partial_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutAll_partial_line

/-- info: 'IxOS.Util.Cut.cutAll_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.cutAll_line

/-- info: 'IxOS.Util.Cut.runStreamCutPair_invalid_empty_delim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_invalid_empty_delim

/-- info: 'IxOS.Util.Cut.runStreamCutPair_invalid_multibyte_delim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_invalid_multibyte_delim

/-- info: 'IxOS.Util.Cut.runStreamCutPair_invalid_newline_delim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_invalid_newline_delim

/-- info: 'IxOS.Util.Cut.runStreamCutPair_invalid_field_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_invalid_field_zero

/-- info: 'IxOS.Util.Cut.runStreamCutPair_invalid_field' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_invalid_field

/-- info: 'IxOS.Util.Cut.runStreamCutPair_overflow_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_overflow_field

/-- info: 'IxOS.Util.Cut.runStreamCutPair_invalid_file' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_invalid_file

/-- info: 'IxOS.Util.Cut.runStreamCutPair_invalid_pattern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_invalid_pattern

/-- info: 'IxOS.Util.Cut.runStreamCutPair_invalid_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_invalid_init

/-- info: 'IxOS.Util.Cut.runStreamCutPair_chunk_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair_chunk_bounded

/-- info: 'IxOS.Util.Cut.runStreamCutPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cut.runStreamCutPair

/-! ## 2. Deterministic Actor Simulator Harness -/

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"CUT TEST FAILED: {name}"
  IO.println s!"  [PASS] {name}"

private def toBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def toBA (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private structure SimResult where
  exitCode   : Option UInt64
  emitted    : List StreamMsg
  logs       : List (UInt64 × UInt64 × UInt64)
  drainedAll : Bool

private def driveCut (inMsgs : List StreamMsg) (initEv : StreamActorEvent)
    (epipeAtSend? : Option Nat := none) (fuel : Nat := 100000) : SimResult :=
  let rec go : Nat → CutState → StreamActorEvent → List StreamMsg → Nat →
      List StreamMsg → List (UInt64 × UInt64 × UInt64) → SimResult
    | 0, _, _, remIn, _, emittedRev, logsRev =>
      { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
        drainedAll := remIn.isEmpty }
    | k + 1, st, ev, remIn, sendCount, emittedRev, logsRev =>
      match runStreamCutPair st ev with
      | StreamActorStep.exit code =>
        { exitCode := some code, emitted := emittedRev.reverse, logs := logsRev.reverse,
          drainedAll := remIn.isEmpty }
      | StreamActorStep.yield next =>
        go k next (StreamActorEvent.okWord 0) remIn sendCount emittedRev logsRev
      | StreamActorStep.log tag v0 v1 next =>
        go k next (StreamActorEvent.okWord 0) remIn sendCount emittedRev
          ((tag, v0, v1) :: logsRev)
      | StreamActorStep.recv ch next =>
        if ch == 0 then
          match remIn with
          | msg :: rest =>
            go k next (StreamActorEvent.okObj msg 0) rest sendCount emittedRev logsRev
          | [] =>
            go k next (StreamActorEvent.err 32) [] sendCount emittedRev logsRev
        else
          { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
            drainedAll := remIn.isEmpty }
      | StreamActorStep.sendFrozen ch msg next =>
        if ch == 1 then
          match epipeAtSend? with
          | some target =>
            if sendCount == target then
              go k next (StreamActorEvent.err 32) remIn (sendCount + 1) emittedRev logsRev
            else
              go k next (StreamActorEvent.okWord 0) remIn (sendCount + 1)
                (msg :: emittedRev) logsRev
          | none =>
            go k next (StreamActorEvent.okWord 0) remIn (sendCount + 1)
              (msg :: emittedRev) logsRev
        else
          { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
            drainedAll := remIn.isEmpty }
      | _ =>
        { exitCode := none, emitted := emittedRev.reverse, logs := logsRev.reverse,
          drainedAll := remIn.isEmpty }
  go fuel CutState.init initEv inMsgs 0 [] []

private def mkMsgsBA (chunks : List ByteArray) : List StreamMsg :=
  let rec go (seq totalBytes : UInt64) : List ByteArray → List StreamMsg
    | [] => [StreamMsg.eof totalBytes seq]
    | c :: rest =>
      StreamMsg.chunk seq c :: go (seq + 1) (totalBytes + UInt64.ofNat c.size) rest
  go 0 0 chunks

private def simCutStream (delimStr fieldStr : String) (chunks : List ByteArray)
    (epipeAtSend? : Option Nat := none) : SimResult :=
  driveCut (mkMsgsBA chunks)
    (StreamActorEvent.okCfg (StreamConfig.pair delimStr fieldStr) 0)
    (epipeAtSend? := epipeAtSend?)

private def collectOutArray (msgs : List StreamMsg) :
    Option (Array UInt8 × UInt64 × UInt64) :=
  let rec go (acc : Array UInt8) (seq : UInt64) :
      List StreamMsg → Option (Array UInt8 × UInt64 × UInt64)
    | [] => none
    | [StreamMsg.eof totBytes totChunks] =>
      if totBytes == UInt64.ofNat acc.size && totChunks == seq then
        some (acc, totBytes, totChunks)
      else none
    | StreamMsg.chunk s data :: rest =>
      if s == seq && 0 < data.size && data.size ≤ maxChunkBytes.toNat then
        go (acc ++ data.data) (seq + 1) rest
      else none
    | _ => none
  go #[] 0 msgs

private def isExit (step : StreamActorStep CutState) (expected : UInt64) : Bool :=
  match step with
  | StreamActorStep.exit code => code == expected
  | _ => false

/-! ## 3. Positive & Adversarial Test Suite -/

def runTests : IO Unit := do
  let colon : UInt8 := 58 -- ':'
  let comma : UInt8 := 44 -- ','
  let tab   : UInt8 := 9  -- '\t'

  -- 1. Basic multi-line field extraction (`':'`, `','`, `'\t'`) + out-of-range fields
  let passwd := toBytes "root:x:0:0:root\nbin:x:1:1\nnobody\n"
  check "ix-cut basic 1-indexed fields 1, 2, 3, 5, 9 on colon-delimited rows"
    (cutAll colon 1 passwd == toBytes "root\nbin\nnobody\n" &&
     cutAll colon 2 passwd == toBytes "x\nx\n\n" &&
     cutAll colon 3 passwd == toBytes "0\n1\n\n" &&
     cutAll colon 5 passwd == toBytes "root\n\n\n" &&
     cutAll colon 9 passwd == toBytes "\n\n\n")

  let csv := toBytes "alice,30,eng\nbob,25,ops\n"
  let tsv := toBytes "k1\tv1\tw1\nk2\tv2\tw2\n"
  check "ix-cut comma & tab delimiters match exact 1-indexed columns"
    (cutAll comma 2 csv == toBytes "30\n25\n" &&
     cutAll comma 3 csv == toBytes "eng\nops\n" &&
     cutAll tab 2 tsv == toBytes "v1\nv2\n")

  -- 2. Empty fields, consecutive delimiters, blank lines, and `extractField` spec
  let empties := toBytes "a::c\n:b:\n::\n:\n\n"
  check "ix-cut consecutive delimiters, leading/trailing delimiters, and blank lines"
    (cutAll colon 1 empties == toBytes "a\n\n\n\n\n" &&
     cutAll colon 2 empties == toBytes "\nb\n\n\n\n" &&
     cutAll colon 3 empties == toBytes "c\n\n\n\n\n" &&
     extractField colon 0 (toBytes "a:b:c") == [] &&
     extractField colon 1 (toBytes "a::c") == toBytes "a" &&
     extractField colon 2 (toBytes "a::c") == [] &&
     extractField colon 3 (toBytes "a::c") == toBytes "c" &&
     extractField colon 4 (toBytes "a::c") == [] &&
     extractField colon 1 (toBytes "nodelim") == toBytes "nodelim" &&
     extractField colon 2 (toBytes "nodelim") == [])

  -- 3. Empty input & missing trailing newline (matching and out-of-range)
  let simEmpty := simCutStream ":" "2" []
  let noNl := toBytes "a:b:c"
  let noNlMulti := toBytes "k1:v1\nk2:v2"
  let simNoNl := simCutStream ":" "2" [toBA noNl]
  let simNoNlOor := simCutStream ":" "5" [toBA noNl]
  check "ix-cut empty input and missing trailing \\n (matching & out-of-range)"
    (cutAll colon 1 [] == [] &&
     cutAll colon 2 [] == [] &&
     cutAll colon 2 noNl == toBytes "b" &&
     cutAll colon 5 noNl == [] &&
     cutAll colon 2 noNlMulti == toBytes "v1\nv2" &&
     simEmpty.exitCode == some 0 && simEmpty.drainedAll &&
     simEmpty.logs == [(711, 0, 0)] &&
     (match collectOutArray simEmpty.emitted with
      | some (a, 0, 0) => a.isEmpty
      | _ => false) &&
     simNoNl.exitCode == some 0 && simNoNl.drainedAll &&
     simNoNl.logs == [(711, 1, 1)] &&
     (match collectOutArray simNoNl.emitted with
      | some (a, 1, 1) => a.toList == toBytes "b"
      | _ => false) &&
     simNoNlOor.exitCode == some 0 && simNoNlOor.drainedAll &&
     simNoNlOor.logs == [(711, 0, 0)] &&
     (match collectOutArray simNoNlOor.emitted with
      | some (a, 0, 0) => a.isEmpty
      | _ => false))

  -- 4. Mid-field, before-delim, after-delim, and before/after-\n 2-, 3-, 4-chunk splits
  let splitSample := toBytes "alpha:beta-mid:gamma\ndelta:eps-ilon:zeta\nno-del\ntail:end-val"
  let expectedSplit := cutAll colon 2 splitSample
  -- 2-chunk split right inside "beta-mid"
  let s2a := splitSample.take 11
  let s2b := splitSample.drop 11
  let (o2a, cf2a) := cutStepChunk colon 2 1 s2a
  let (o2b, _) := cutStepChunk colon 2 cf2a s2b
  -- 4-chunk split hitting before ':', after ':', before '\n', mid-field
  let s4a := splitSample.take 5              -- "alpha" (right before ':')
  let s4b := (splitSample.drop 5).take 15    -- ":beta-mid:gamma" (right before '\n')
  let s4c := (splitSample.drop 20).take 10   -- "\ndelta:eps" (right after '\n', mid-field)
  let s4d := splitSample.drop 30             -- "-ilon:zeta\nno-del\ntail:end-val"
  let simSplit2 := simCutStream ":" "2" [toBA s2a, toBA s2b]
  let simSplit4 := simCutStream ":" "2" [toBA s4a, toBA s4b, toBA s4c, toBA s4d]
  check "ix-cut 2-chunk & 4-chunk splits across delim/field/\\n boundaries match cutAll"
    (expectedSplit == toBytes "beta-mid\neps-ilon\n\nend-val" &&
     o2a ++ o2b == expectedSplit &&
     simSplit2.exitCode == some 0 && simSplit2.drainedAll &&
     simSplit4.exitCode == some 0 && simSplit4.drainedAll &&
     (match collectOutArray simSplit2.emitted, collectOutArray simSplit4.emitted with
      | some (a2, b2, c2), some (a4, b4, c4) =>
        a2.toList == expectedSplit && a4.toList == expectedSplit &&
        simSplit2.logs == [(711, b2, c2)] && simSplit4.logs == [(711, b4, c4)]
      | _, _ => false))

  -- 5. Adversarial: empty incoming chunks & all-dropped-bytes chunks emit zero empty slabs
  let emptyAndDropped : List ByteArray :=
    [ ByteArray.empty,
      toBA (toBytes "skip-entire-field1"), -- field 1 only (all dropped when target=2)
      ByteArray.empty,
      toBA (toBytes ":"),                   -- delimiter only (all dropped, curField -> 2)
      ByteArray.empty,
      toBA (toBytes "KEEP"),                -- field 2 (emitted)
      ByteArray.empty,
      toBA (toBytes ":drop-field3"),        -- field 3 (all dropped)
      toBA (toBytes "\n"),                  -- newline (emitted, curField -> 1)
      ByteArray.empty ]
  let simDrop := simCutStream ":" "2" emptyAndDropped
  let simOnlyEmpty := simCutStream ":" "1" [ByteArray.empty, ByteArray.empty]
  check "ix-cut empty & all-dropped chunks emit zero empty StreamMsg.chunk slabs"
    (simDrop.exitCode == some 0 && simDrop.drainedAll &&
     (match collectOutArray simDrop.emitted with
      | some (a, 5, 2) => a.toList == toBytes "KEEP\n" && simDrop.logs == [(711, 5, 2)]
      | _ => false) &&
     simOnlyEmpty.exitCode == some 0 && simOnlyEmpty.logs == [(711, 0, 0)] &&
     (match collectOutArray simOnlyEmpty.emitted with
      | some (a, 0, 0) => a.isEmpty
      | _ => false))

  -- 6. Multi-slab > 4,093B CSV stream (500 rows = 14,500B across 4 PF_R chunks)
  let rowPat := toBytes "user42:secret_col:active:999\n"
  let big500 := repeatBytes 500 rowPat
  let bigChunks := splitChunks big500
  let expectedBig := repeatBytes 500 (toBytes "secret_col\n")
  let simBig := simCutStream ":" "2" bigChunks
  check "ix-cut 500-row > 14KiB 4-chunk stream matches exact field 2 & tag=711 totals"
    (bigChunks.length == 4 &&
     simBig.exitCode == some 0 && simBig.drainedAll &&
     (match collectOutArray simBig.emitted with
      | some (a, totB, totC) =>
        a.toList == expectedBig &&
        totB == UInt64.ofNat expectedBig.length &&
        simBig.logs == [(711, totB, totC)]
      | none => false))

  -- 7. Adversarial: > 64-chunk single line (70 × 4,093B = 286,510B in field 2!)
  --    Proves strictly O(1) state, zero line buffering, zero truncation!
  let chunkX : ByteArray := ByteArray.mk (Array.replicate maxChunkBytes.toNat (120 : UInt8))
  let hugeLineChunks : List ByteArray :=
    [toBA (toBytes "drop-f1:")] ++ List.replicate 70 chunkX ++ [toBA (toBytes ":drop-f3\na:ok\n")]
  let simHugeLine := simCutStream ":" "2" hugeLineChunks
  let hugeExpectedLen : Nat := 70 * maxChunkBytes.toNat + 4 -- 286,510 'x' + "\nok\n" = 286,514
  check "ix-cut >64-chunk single line (286,510B field 2): strictly O(1) state, zero truncation"
    (simHugeLine.exitCode == some 0 && simHugeLine.drainedAll &&
     (match collectOutArray simHugeLine.emitted with
      | some (a, totB, totC) =>
        a.size == hugeExpectedLen &&
        totB == UInt64.ofNat hugeExpectedLen &&
        simHugeLine.logs == [(711, totB, totC)] &&
        (a.extract 0 (70 * maxChunkBytes.toNat)).all (· == 120) &&
        (a.extract (70 * maxChunkBytes.toNat) a.size).toList == toBytes "\nok\n"
      | none => false))

  -- 8. Adversarial: single oversized 270,000-byte incoming chunk (> 64 × 4,093 = 261,952B!)
  --    Verifies lazy `takeChunkSlice maxChunkBytes` emits all 66 slabs with ZERO silent truncation!
  let giantBytes : Array UInt8 :=
    Array.replicate 270000 (97 : UInt8) -- 270,000 'a' bytes (no delim, field 1 -> 270,000B output!)
  let giantBA : ByteArray := ByteArray.mk giantBytes
  let simGiant := simCutStream ":" "1" [giantBA]
  -- 270,000 / 4,093 = 65 remainder 3,955 -> 66 chunks (65 × 4,093 + 1 × 3,955 = 270,000)!
  check "ix-cut adversarial 270,000B single incoming chunk emits all 66 slabs (0 silent truncation)"
    (simGiant.exitCode == some 0 && simGiant.drainedAll &&
     (match collectOutArray simGiant.emitted with
      | some (a, totB, totC) =>
        a.size == 270000 && totB == 270000 && totC == 66 &&
        a.all (· == 97) &&
        simGiant.logs == [(711, 270000, 66)]
      | none => false))

  -- 9. Raw binary / non-ASCII payload preservation + field-1 idempotence
  let binIn : List UInt8 := [1, 2, 58, 0, 128, 255, 58, 9, 10, 0xFE, 58, 0xAB]
  let expectedBin2 : List UInt8 := [0, 128, 255, 10, 0xAB]
  let simBin := simCutStream ":" "2" [toBA (binIn.take 5), toBA (binIn.drop 5)]
  check "ix-cut preserves binary/non-ASCII payload bytes & field-1 is idempotent"
    (cutAll colon 2 binIn == expectedBin2 &&
     cutAll colon 1 (cutAll colon 1 binIn) == cutAll colon 1 binIn &&
     simBin.exitCode == some 0 &&
     (match collectOutArray simBin.emitted with
      | some (a, 5, 2) => a.toList == expectedBin2
      | _ => false))

  -- 10. Adversarial fail-closed startup rejection (`exit errInval = 22`)
  check "ix-cut fails closed (errInval=22) on empty, multi-byte ASCII/UTF-8, and \\n delims"
    (isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair "" "1") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair "::" "1") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair "abc" "1") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair "é" "1") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair "€" "1") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair "\n" "1") 0)) errInval)

  check "ix-cut fails closed (errInval=22) on field=0, invalid fields, non-.pair cfg, bad init"
    (isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair ":" "0") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair ":" "00") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair ":" "") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair ":" "abc") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair ":" "-1") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair ":" "1a") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pair ":" " 2") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.file "a.txt") 0)) errInval &&
     isExit (runStreamCutPair CutState.init
       (StreamActorEvent.okCfg (StreamConfig.pattern ":") 0)) errInval &&
     isExit (runStreamCutPair CutState.init StreamActorEvent.init) errInval &&
     isExit (runStreamCutPair CutState.init (StreamActorEvent.okWord 0)) errInval &&
     isExit (runStreamCutPair CutState.init (StreamActorEvent.err 1)) errInval)

  -- 10b. Adversarial decimal overflow rejection (`≥ 2^64` -> `none` & `exit errInval = 22`)
  --      and boundary valid `UInt64` field acceptance (`2^64 - 1`, `2^63`, leading zeros)
  let overflowStrs : List String :=
    [ "18446744073709551616",
      "18446744073709551617",
      "18446744073709551618",
      "184467440737095516150",
      "92233720368547758080",
      "999999999999999999999999999999" ]
  let u64Max : UInt64 := (0 : UInt64) - 1
  let u64Bit63 : UInt64 := (1 : UInt64) <<< (63 : UInt64)
  let simMaxField := simCutStream ":" "18446744073709551615" [toBA (toBytes "a:b:c\n")]
  let simBit63Field := simCutStream ":" "9223372036854775808" [toBA (toBytes "a:b:c\n")]
  let simLeadZeros := simCutStream ":" "00000000000000000000001" [toBA (toBytes "alpha:beta\n")]
  check "ix-cut rejects decimal overflows >= 2^64 (errInval=22) with zero UInt64 wraparound"
    (overflowStrs.all fun s =>
      parseFieldStr s == none &&
      isExit (runStreamCutPair CutState.init
        (StreamActorEvent.okCfg (StreamConfig.pair ":" s) 0)) errInval)

  check "ix-cut accepts boundary fields (2^64-1, 2^63, 22 leading zeros -> 1)"
    (parseFieldStr "18446744073709551615" == some u64Max &&
     parseFieldStr "9223372036854775808" == some u64Bit63 &&
     parseFieldStr "00000000000000000000001" == some 1 &&
     simMaxField.exitCode == some 0 &&
     (match collectOutArray simMaxField.emitted with
      | some (a, 1, 1) => a.toList == toBytes "\n"
      | _ => false) &&
     simBit63Field.exitCode == some 0 &&
     (match collectOutArray simBit63Field.emitted with
      | some (a, 1, 1) => a.toList == toBytes "\n"
      | _ => false) &&
     simLeadZeros.exitCode == some 0 &&
     (match collectOutArray simLeadZeros.emitted with
      | some (a, 6, 1) => a.toList == toBytes "alpha\n"
      | _ => false))

  -- 10c. Direct unit tests for `nextField`'s absorbing `curField = 0` overflow sentinel
  check "ix-cut curField=0 absorbing overflow sentinel never wraps onto targetField=1 or 2^64-1"
    (cutStepChunk colon 1 u64Max (toBytes "a:b:c\nx:y\n") == (toBytes "\nx\n", 1) &&
     cutStepChunk colon u64Max u64Max (toBytes "a:b:c\nx:y\n") == (toBytes "a\n\n", 1) &&
     cutStepChunk colon 1 0 (toBytes "a:b:c") == ([], 0) &&
     cutStepChunk colon 0 0 (toBytes "a:b:c\nx:y\n") == (toBytes "\n\n", 1))

  -- 11. Adversarial: upstream `StreamMsg.err` propagation (`tag=709`) & downstream `EPIPE` (`32`)
  let simErr := driveCut
    [StreamMsg.chunk 0 (toBA (toBytes "a:b\n")), StreamMsg.err errAcces]
    (StreamActorEvent.okCfg (StreamConfig.pair ":" "2") 0)
  let simEpipeMid := simCutStream ":" "1" [giantBA] (epipeAtSend? := some 2)
  let simEpipeEof := simCutStream ":" "1" [] (epipeAtSend? := some 0)
  let simRecvErr := driveCut [] (StreamActorEvent.okCfg (StreamConfig.pair ":" "1") 0)
  check "ix-cut propagates upstream StreamMsg.err (tag=709) and handles EPIPE/recv err (exit 32)"
    (simErr.exitCode == some errAcces &&
     simErr.logs == [(709, errAcces, 0)] &&
     (match simErr.emitted with
      | [StreamMsg.chunk 0 d, StreamMsg.err e] =>
        d.data.toList == toBytes "b\n" && e == errAcces
      | _ => false) &&
     simEpipeMid.exitCode == some 32 && simEpipeMid.logs == [] &&
     simEpipeEof.exitCode == some 32 && simEpipeEof.logs == [] &&
     simRecvErr.exitCode == some 32 && simRecvErr.logs == [])

  IO.println "ALL IX-CUT TESTS PASSED!"

end IxOSTests.Util.CutTest
