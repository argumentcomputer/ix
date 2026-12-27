import IxOS.Util.Print

/-!
# `IxOSTests.Util.PrintTest` — Axiom Fences & Execution Tests for `ix-print` (`IxOS.Util.Print`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Print.runStreamPrint` and
   every formal theorem in `IxOS.Util.Print` (zero `sorry`, zero `native_decide`, standard
   axioms only).
2. **Positive & adversarial actor-driver tests** simulating `tender.c` `ixos_actor_entry`
   verbatim (including enforcing `text.toByteArray.size ≤ maxChunkBytes` on every
   `consoleWrite` and omitting failed writes from stdout, matching `tender.c:3278`) across:
   - empty stream (`eof 0 0` -> zero writes, `tag=701 v0=0 v1=1`, exit `0`),
   - single chunk without `\n` (trailing `"\n"` appended),
   - single chunk with `\n` (no duplicate `"\n"`),
   - multi-chunk splits (including empty intermediate chunks, trailing empty chunk after `\n`,
     and > 4,093B `splitChunks` streams),
   - adversarial **unsplit oversized single chunks** (10,000B in a single `StreamMsg.chunk`,
     both `\n`-terminated and unterminated with non-ASCII bytes, verifying `≤ 4,093B` slicing,
     exact output preservation, and `totalChunks = 1`),
   - non-ASCII byte sanitization (`≥ 128` -> `'?'`),
   - adversarial `eof` byte-count & chunk-count mismatches (`okFlag=0`, exit `5`),
   - adversarial upstream `StreamMsg.err 13` (`tag=709 v0=13 v1=0`, exit `13`),
   - adversarial unexpected events & `consoleWrite` errors (fail-closed exit `91`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.PrintTest

open IxOS.Fs
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Print

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Print.runStreamPrint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.runStreamPrint

/-- info: 'IxOS.Util.Print.lastByteOf_append' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Util.Print.lastByteOf_append

/-- info: 'IxOS.Util.Print.lastByteOf_snoc' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Util.Print.lastByteOf_snoc

/-- info: 'IxOS.Util.Print.formatChunkForConsole_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.formatChunkForConsole_bytes

/-- info: 'IxOS.Util.Print.formatChunkForConsole_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.formatChunkForConsole_length

/-- info: 'IxOS.Util.Print.formatChunkForConsole_append_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.formatChunkForConsole_append_bytes

/-- info: 'IxOS.Util.Print.needsTrailingNewline_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.needsTrailingNewline_iff

/-- info: 'IxOS.Util.Print.needsTrailingNewline_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.needsTrailingNewline_empty

/-- info: 'IxOS.Util.Print.needsTrailingNewline_ends_nl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.needsTrailingNewline_ends_nl

/-- info: 'IxOS.Util.Print.needsTrailingNewline_stream_ends_nl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.needsTrailingNewline_stream_ends_nl

/-- info: 'IxOS.Util.Print.runStreamPrint_init_fail_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.runStreamPrint_init_fail_closed

/-- info: 'IxOS.Util.Print.runStreamPrint_eof_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.runStreamPrint_eof_empty

/-- info: 'IxOS.Util.Print.runStreamPrint_eof_ends_nl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.runStreamPrint_eof_ends_nl

/-- info: 'IxOS.Util.Print.runStreamPrint_eof_needs_nl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.runStreamPrint_eof_needs_nl

/-- info: 'IxOS.Util.Print.runStreamPrint_empty_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.runStreamPrint_empty_chunk

/-- info: 'IxOS.Util.Print.runStreamPrint_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.runStreamPrint_err

/-- info: 'IxOS.Util.Print.runStreamPrint_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Print.runStreamPrint_consoleWrite_bounded

/-! ## 2. Faithful `tender.c` `ConsoleStreamStep` Actor Harness -/

private structure PrintTrace where
  printed  : List String
  logs     : List (UInt64 × UInt64 × UInt64)
  exitCode : Option UInt64
  deriving BEq, Repr

/-- Simulate `ixos_actor_entry` driving `runStreamPrint` against a queue of `ch0` events.
- Enforces `text.toByteArray.size ≤ maxChunkBytes.toNat` on every `consoleWrite` (aborts
  with `exitCode = none` if exceeded, catching class-57 slab overflow / silent truncation).
- If `failWriteAt? = some k`, the `k`-th `consoleWrite` returns `StreamActorEvent.err 1`
  WITHOUT appending `text` to stdout (matching `tender.c:3278`). -/
private def drivePrint (inbox : List StreamActorEvent)
    (failWriteAt? : Option Nat := none) (fuel : Nat := 2048)
    (initEv : StreamActorEvent := StreamActorEvent.init) : PrintTrace :=
  let rec go (rem : Nat) (st : PrintState) (ev : StreamActorEvent)
      (q : List StreamActorEvent) (wIdx : Nat)
      (outRev : List String) (logRev : List (UInt64 × UInt64 × UInt64)) : PrintTrace :=
    match rem with
    | 0 => { printed := outRev.reverse, logs := logRev.reverse, exitCode := none }
    | k + 1 =>
      match runStreamPrint st ev with
      | ConsoleStreamStep.exit code =>
        { printed := outRev.reverse, logs := logRev.reverse, exitCode := some code }
      | ConsoleStreamStep.yield next =>
        go k next StreamActorEvent.init q wIdx outRev logRev
      | ConsoleStreamStep.log tag v0 v1 next =>
        go k next StreamActorEvent.init q wIdx outRev ((tag, v0, v1) :: logRev)
      | ConsoleStreamStep.recv ch next =>
        if ch == 0 then
          match q with
          | evNext :: qRest => go k next evNext qRest wIdx outRev logRev
          | [] => go k next (StreamActorEvent.err 1) [] wIdx outRev logRev
        else
          { printed := outRev.reverse, logs := logRev.reverse, exitCode := none }
      | ConsoleStreamStep.consoleWrite text next =>
        if text.toByteArray.size > maxChunkBytes.toNat then
          { printed := outRev.reverse, logs := logRev.reverse, exitCode := none }
        else if failWriteAt? == some wIdx then
          go k next (StreamActorEvent.err 1) q (wIdx + 1) outRev logRev
        else
          go k next (StreamActorEvent.okWord 0) q (wIdx + 1) (text :: outRev) logRev
      | _ =>
        { printed := outRev.reverse, logs := logRev.reverse, exitCode := none }
  go fuel PrintState.init initEv inbox 0 [] []

private def mkMsgEvents (msgs : List StreamMsg) : List StreamActorEvent :=
  msgs.map fun m => StreamActorEvent.okObj m 0

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-print]: {name}")
  IO.println s!"PASS [ix-print]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Empty stream (`eof 0 0`): zero consoleWrite calls (no spurious newline), tag=701, exit 0.
  let tEmpty := drivePrint (mkMsgEvents [StreamMsg.eof 0 0])
  check "empty stream (eof 0 0) writes nothing, logs (701,0,1), exits 0"
    (tEmpty.printed == [] && tEmpty.logs == [(701, 0, 1)] && tEmpty.exitCode == some 0)

  -- 2. Single chunk without trailing `\n`: appends clean `\n`, logs (701,10,1), exits 0.
  let cNoNl := "hello ixos".toByteArray
  let tNoNl := drivePrint (mkMsgEvents [StreamMsg.chunk 0 cNoNl, StreamMsg.eof 10 1])
  check "single chunk without trailing newline emits chunk then \\n, logs (701,10,1), exits 0"
    (tNoNl.printed == ["hello ixos", "\n"] &&
     tNoNl.logs == [(701, 10, 1)] &&
     tNoNl.exitCode == some 0)

  -- 3. Single chunk ending with `\n`: emits chunk once, NO duplicate `\n`, logs (701,11,1), exits 0.
  let cWithNl := "hello ixos\n".toByteArray
  let tWithNl := drivePrint (mkMsgEvents [StreamMsg.chunk 0 cWithNl, StreamMsg.eof 11 1])
  check "single chunk ending with \\n emits no duplicate newline, logs (701,11,1), exits 0"
    (tWithNl.printed == ["hello ixos\n"] &&
     tWithNl.logs == [(701, 11, 1)] &&
     tWithNl.exitCode == some 0)

  -- 4a. Multi-chunk split without trailing `\n`.
  let tMultiNoNl := drivePrint (mkMsgEvents
    [ StreamMsg.chunk 0 "alpha ".toByteArray
    , StreamMsg.chunk 1 "beta".toByteArray
    , StreamMsg.chunk 2 " gamma".toByteArray
    , StreamMsg.eof 16 3 ])
  check "multi-chunk split without \\n streams all chunks + trailing \\n, logs (701,16,1), exits 0"
    (tMultiNoNl.printed == ["alpha ", "beta", " gamma", "\n"] &&
     tMultiNoNl.logs == [(701, 16, 1)] &&
     tMultiNoNl.exitCode == some 0)

  -- 4b. Multi-chunk split ending with `\n`.
  let tMultiNl := drivePrint (mkMsgEvents
    [ StreamMsg.chunk 0 "line1\n".toByteArray
    , StreamMsg.chunk 1 "line2\n".toByteArray
    , StreamMsg.eof 12 2 ])
  check "multi-chunk split ending with \\n emits no duplicate newline, logs (701,12,1), exits 0"
    (tMultiNl.printed == ["line1\n", "line2\n"] &&
     tMultiNl.logs == [(701, 12, 1)] &&
     tMultiNl.exitCode == some 0)

  -- 4c. Empty intermediate chunk skips `consoleWrite` while preserving `lastByte` and counting chunk.
  let tEmptyMid := drivePrint (mkMsgEvents
    [ StreamMsg.chunk 0 "hi".toByteArray
    , StreamMsg.chunk 1 ByteArray.empty
    , StreamMsg.chunk 2 "!".toByteArray
    , StreamMsg.eof 3 3 ])
  check "empty intermediate chunk skips consoleWrite, preserves counts/lastByte, exits 0"
    (tEmptyMid.printed == ["hi", "!", "\n"] &&
     tEmptyMid.logs == [(701, 3, 1)] &&
     tEmptyMid.exitCode == some 0)

  -- 4d. Trailing empty chunk after a `\n`-terminated chunk: preserves `lastByte = 10` (no duplicate `\n`).
  let tTrailEmpty := drivePrint (mkMsgEvents
    [ StreamMsg.chunk 0 "hi\n".toByteArray
    , StreamMsg.chunk 1 ByteArray.empty
    , StreamMsg.eof 3 2 ])
  check "trailing empty chunk after \\n-terminated chunk emits no duplicate \\n, logs (701,3,1), exits 0"
    (tTrailEmpty.printed == ["hi\n"] &&
     tTrailEmpty.logs == [(701, 3, 1)] &&
     tTrailEmpty.exitCode == some 0)

  -- 4e. Stream containing only an empty chunk (`eof 0 1`): zero writes, no spurious newline.
  let tOnlyEmpty := drivePrint (mkMsgEvents [StreamMsg.chunk 0 ByteArray.empty, StreamMsg.eof 0 1])
  check "single empty chunk + eof 0 1 emits no consoleWrite and exits 0"
    (tOnlyEmpty.printed == [] && tOnlyEmpty.logs == [(701, 0, 1)] && tOnlyEmpty.exitCode == some 0)

  -- 4f. Large multi-slab (> 4,093B) `splitChunks` stream matches single-pass formatting.
  let bigBytes := repeatBytes 500 "IxOS print line 01!\n".toByteArray.data.toList
  let bigChunks := splitChunks bigBytes
  let bigMsgs :=
    (bigChunks.zipIdx.map fun (c, i) => StreamMsg.chunk (UInt64.ofNat i) c) ++
    [StreamMsg.eof (UInt64.ofNat bigBytes.length) (UInt64.ofNat bigChunks.length)]
  let tBig := drivePrint (mkMsgEvents bigMsgs)
  let bigOutBytes := tBig.printed.foldl (fun acc s => acc ++ s.toByteArray.data.toList) []
  check "10,000B 3-chunk stream matches single-pass formatChunkForConsole with zero extra \\n"
    (bigChunks.length == 3 &&
     tBig.printed.length == 3 &&
     bigOutBytes == (formatChunkForConsole bigBytes).toByteArray.data.toList &&
     tBig.logs == [(701, 10000, 1)] &&
     tBig.exitCode == some 0)

  -- 4g. Adversarial unsplit oversized single chunk (10,000B in ONE `StreamMsg.chunk`, `\n`-terminated):
  --     sliced into 3 `consoleWrite` calls (4093 + 4093 + 1814B), chunk count stays 1, no truncation.
  let bigSingleBa := ByteArray.mk bigBytes.toArray
  let tOverNl := drivePrint (mkMsgEvents [StreamMsg.chunk 0 bigSingleBa, StreamMsg.eof 10000 1])
  let overNlOutBytes := tOverNl.printed.foldl (fun acc s => acc ++ s.toByteArray.data.toList) []
  check "adversarial unsplit 10,000B single chunk (\\n-terminated) slices <=4093B, chunk count=1, exits 0"
    (tOverNl.printed.length == 3 &&
     tOverNl.printed.map (fun s => s.toByteArray.size) == [4093, 4093, 1814] &&
     tOverNl.printed.all (fun s => s.toByteArray.size ≤ maxChunkBytes.toNat) &&
     overNlOutBytes == (formatChunkForConsole bigBytes).toByteArray.data.toList &&
     tOverNl.logs == [(701, 10000, 1)] &&
     tOverNl.exitCode == some 0)

  -- 4h. Adversarial unsplit oversized single chunk (10,000B NOT ending with `\n`, with non-ASCII bytes):
  --     sliced into 3 `consoleWrite` calls <= 4093B + 1 trailing `"\n"`, chunk count stays 1.
  let bigNoNlBytes := repeatBytes 1000 [65, 66, 67, 68, 69, 70, 71, 72, 200, 73]
  let bigNoNlBa := ByteArray.mk bigNoNlBytes.toArray
  let tOverNoNl := drivePrint (mkMsgEvents [StreamMsg.chunk 0 bigNoNlBa, StreamMsg.eof 10000 1])
  let overNoNlOutBytes := tOverNoNl.printed.foldl (fun acc s => acc ++ s.toByteArray.data.toList) []
  check "adversarial unsplit 10,000B single chunk (no \\n, non-ASCII) slices <=4093B + \\n, chunk count=1"
    (tOverNoNl.printed.length == 4 &&
     tOverNoNl.printed.map (fun s => s.toByteArray.size) == [4093, 4093, 1814, 1] &&
     tOverNoNl.printed.all (fun s => s.toByteArray.size ≤ maxChunkBytes.toNat) &&
     overNoNlOutBytes == (formatChunkForConsole bigNoNlBytes).toByteArray.data.toList ++ [10] &&
     tOverNoNl.logs == [(701, 10000, 1)] &&
     tOverNoNl.exitCode == some 0)

  -- 5. Non-ASCII byte sanitization (`≥ 128` -> `'?'`, ASCII preserved verbatim).
  let nonAscii1 := ByteArray.mk #[65, 128, 255, 66]
  let tSan1 := drivePrint (mkMsgEvents [StreamMsg.chunk 0 nonAscii1, StreamMsg.eof 4 1])
  let nonAscii2 := ByteArray.mk #[0xC3, 0xA9, 10]
  let tSan2 := drivePrint (mkMsgEvents [StreamMsg.chunk 0 nonAscii2, StreamMsg.eof 3 1])
  check "non-ASCII bytes (>= 128) sanitized to '?' while ASCII and \\n handling stay exact"
    (tSan1.printed == ["A??B", "\n"] && tSan1.logs == [(701, 4, 1)] && tSan1.exitCode == some 0 &&
     tSan2.printed == ["??\n"] && tSan2.logs == [(701, 3, 1)] && tSan2.exitCode == some 0)

  -- 6. Adversarial: `eof` byte count mismatch -> logs (701, actualBytes, 0), exits 5.
  let tBadBytes := drivePrint (mkMsgEvents [StreamMsg.chunk 0 "abcde".toByteArray, StreamMsg.eof 99 1])
  check "adversarial eof byte mismatch logs okFlag=0 and exits 5"
    (tBadBytes.printed == ["abcde", "\n"] &&
     tBadBytes.logs == [(701, 5, 0)] &&
     tBadBytes.exitCode == some 5)

  -- 7. Adversarial: `eof` chunk count mismatch -> logs (701, actualBytes, 0), exits 5.
  let tBadChunks := drivePrint (mkMsgEvents [StreamMsg.chunk 0 "abcd\n".toByteArray, StreamMsg.eof 5 2])
  check "adversarial eof chunk mismatch logs okFlag=0 and exits 5"
    (tBadChunks.printed == ["abcd\n"] &&
     tBadChunks.logs == [(701, 5, 0)] &&
     tBadChunks.exitCode == some 5)

  -- 8. Adversarial: `eof` count mismatch on empty stream -> no spurious newline, exits 5.
  let tBadEmpty := drivePrint (mkMsgEvents [StreamMsg.eof 1 0])
  check "adversarial empty-stream eof mismatch writes nothing, logs (701,0,0), exits 5"
    (tBadEmpty.printed == [] && tBadEmpty.logs == [(701, 0, 0)] && tBadEmpty.exitCode == some 5)

  -- 9. Adversarial: upstream `StreamMsg.err 13` (EACCES) -> logs (709, 13, 0), exits 13.
  let tErrImmediate := drivePrint (mkMsgEvents [StreamMsg.err 13])
  let tErrMid := drivePrint (mkMsgEvents [StreamMsg.chunk 0 "ok".toByteArray, StreamMsg.err 13])
  check "adversarial StreamMsg.err 13 logs (709,13,0) and exits 13"
    (tErrImmediate.printed == [] &&
     tErrImmediate.logs == [(709, 13, 0)] &&
     tErrImmediate.exitCode == some 13 &&
     tErrMid.printed == ["ok"] &&
     tErrMid.logs == [(709, 13, 0)] &&
     tErrMid.exitCode == some 13)

  -- 10. Adversarial: unexpected events & consoleWrite failure fail closed with exit 91
  --     (and failed writes do not appear in stdout).
  let tRecvErr := drivePrint [StreamActorEvent.err 1]
  let tBadEv := drivePrint [StreamActorEvent.okWord 7]
  let tWriteFail := drivePrint
    (mkMsgEvents [StreamMsg.chunk 0 "hi".toByteArray, StreamMsg.eof 2 1])
    (failWriteAt? := some 0)
  let tNlWriteFail := drivePrint
    (mkMsgEvents [StreamMsg.chunk 0 "hi".toByteArray, StreamMsg.eof 2 1])
    (failWriteAt? := some 1)
  let tOverMidFail := drivePrint
    (mkMsgEvents [StreamMsg.chunk 0 bigSingleBa, StreamMsg.eof 10000 1])
    (failWriteAt? := some 1)
  check "adversarial unexpected events and consoleWrite errors fail closed with exit 91"
    (tRecvErr.exitCode == some 91 &&
     tBadEv.exitCode == some 91 &&
     tWriteFail.exitCode == some 91 && tWriteFail.printed == [] &&
     tNlWriteFail.exitCode == some 91 && tNlWriteFail.printed == ["hi"] &&
     tOverMidFail.exitCode == some 91 && tOverMidFail.printed.length == 1)

  -- 11. Pure helper edge checks (`lastByteOf`, `needsTrailingNewline`, `formatChunkForConsole`, `splitBytesSlice`).
  check "pure helpers lastByteOf / needsTrailingNewline / formatChunkForConsole / splitBytesSlice exactness"
    (lastByteOf [] 42 == 42 &&
     lastByteOf [1, 2, 10] 0 == 10 &&
     lastByteOf ([1, 2] ++ [3, 4]) 9 == lastByteOf [3, 4] (lastByteOf [1, 2] 9) &&
     needsTrailingNewline 0 65 == false &&
     needsTrailingNewline 5 10 == false &&
     needsTrailingNewline 5 65 == true &&
     formatChunkForConsole [73, 120, 200, 10] == "Ix?\n" &&
     splitBytesSlice 4 [1, 2, 3] == ([1, 2, 3], []) &&
     splitBytesSlice 2 [1, 2, 3, 4, 5] == ([1, 2], [3, 4, 5]) &&
     splitBytesSlice 0 [1, 2] == ([], [1, 2]))

  -- 12. Adversarial startup negative controls: PrintState.init accepts ONLY StreamActorEvent.init!
  let badStartupEvents : List StreamActorEvent :=
    [ StreamActorEvent.okCfg (IxOS.Abi.StreamConfig.pattern "x") 0
    , StreamActorEvent.okCfg (IxOS.Abi.StreamConfig.file "a.txt") 0
    , StreamActorEvent.okCfg (IxOS.Abi.StreamConfig.pair "a" "b") 0
    , StreamActorEvent.okWord 0
    , StreamActorEvent.okObj (StreamMsg.eof 0 0) 0
    , StreamActorEvent.okReply (StreamMsg.eof 0 0) 0
    , StreamActorEvent.err 1
    ]
  check "adversarial unexpected startup events fail closed with exit errInval (22)"
    (badStartupEvents.all fun ev =>
      let t := drivePrint [] (initEv := ev)
      t.exitCode == some errInval && t.printed.isEmpty && t.logs.isEmpty)

  -- 13. 1-byte chunk splits (with `\n`, without `\n`, and all 256 NUL/binary bytes 0x00..0xFF)
  let bytes1NoNl := "hello\nworld".toByteArray.data.toList
  let msgs1NoNl := (bytes1NoNl.zipIdx.map fun (b, i) => StreamMsg.chunk (UInt64.ofNat i) (ByteArray.mk #[b])) ++
    [StreamMsg.eof (UInt64.ofNat bytes1NoNl.length) (UInt64.ofNat bytes1NoNl.length)]
  let t1NoNl := drivePrint (mkMsgEvents msgs1NoNl)
  let out1NoNl := t1NoNl.printed.foldl (fun acc s => acc ++ s.toByteArray.data.toList) []

  let all256 : List UInt8 := (List.range 256).map UInt8.ofNat
  let msgs256 := (all256.zipIdx.map fun (b, i) => StreamMsg.chunk (UInt64.ofNat i) (ByteArray.mk #[b])) ++
    [StreamMsg.eof 256 256]
  let t256 := drivePrint (mkMsgEvents msgs256) (fuel := 4096)
  let out256 := t256.printed.foldl (fun acc s => acc ++ s.toByteArray.data.toList) []
  check "1-byte chunk splits (text & all 256 NUL/binary bytes 0x00..0xFF) match single-pass format"
    (t1NoNl.exitCode == some 0 &&
     t1NoNl.logs == [(701, 11, 1)] &&
     out1NoNl == (formatChunkForConsole bytes1NoNl).toByteArray.data.toList ++ [10] &&
     t256.exitCode == some 0 &&
     t256.logs == [(701, 256, 1)] &&
     out256 == (formatChunkForConsole all256).toByteArray.data.toList ++ [10])

end IxOSTests.Util.PrintTest
