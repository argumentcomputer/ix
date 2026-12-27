import IxOS.Util.Echo

/-!
# `IxOSTests.Util.EchoTest` — Axiom Fences & Execution Tests for `ix-echo` (`IxOS.Util.Echo`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Echo.runStreamEchoLit`,
   `echoSlices`, `echoTraceSending`, `echoTraceInit`, and every public theorem in
   `IxOS.Util.Echo` (zero `sorry`, zero `native_decide`, standard Lean axioms only).
2. **Positive & adversarial `StreamActorStep` actor-driver tests** simulating `tender.c`
   `ixos_actor_entry` verbatim (enforcing `chan == 0` on every `sendFrozen`, forbidding `recv`
   and all non-`sendFrozen`/`log`/`exit` steps, enforcing `data.size ≤ maxChunkBytes` on every
   `StreamMsg.chunk`, and omitting failed sends on `EPIPE`) across:
   - empty string (`""` -> `eof 0 0`, 0 chunks, `tag=717 v0=0 v1=0`, exit `0`),
   - plain ASCII (`"hello ixos"` -> 1 chunk, `eof 10 1`, `tag=717`, exit `0`),
   - all 6 supported escapes (`\n`, `\r`, `\t`, `\s`, `\0`, `\\`), consecutive escapes, and
     literal `\\n` (`\` followed by `n`),
   - exact slab boundaries (`4,093B` -> 1 chunk `[4093]`; `4,094B` -> 2 chunks `[4093, 1]`),
   - multi-chunk `10,000B` payload (3 chunks `[4093, 4093, 1814]`, exact reassembly + `eof 10000 3`),
   - **> 64 chunks (`270,000B` -> 66 chunks, zero truncation!)**, verifying all 66 chunks
     `≤ 4,093B`, sequential `seq = 0..65`, exact reassembly, `eof 270000 66`, `tag=717`, exit `0`,
   - escape sequences spanning chunk boundaries (`> 4,093B`),
   - adversarial invalid escapes (`\z`, trailing `\`, bare `\`, `\x`, `\\\`) emitting
     `StreamMsg.err 22` + `tag=709 v0=22 v1=0` + exit `22` (including under downstream close),
   - adversarial downstream `EPIPE` during `sending` (chunk 0, mid-stream) and `afterEof` (`exit 32`),
   - adversarial bad `StreamConfig` (`.file`, `.pair`) and non-`okCfg` startup events (`init`,
     `okWord`, `okObj`, `err`, `okReply`) failing closed with `exit 22` and zero messages/logs.
-/

set_option autoImplicit false

namespace IxOSTests.Util.EchoTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Echo

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Echo.runStreamEchoLit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit

/-- info: 'IxOS.Util.Echo.echoSlices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoSlices

/-- info: 'IxOS.Util.Echo.echoTraceSending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoTraceSending

/-- info: 'IxOS.Util.Echo.echoTraceInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoTraceInit

/-- info: 'IxOS.Util.Echo.echoSlices_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoSlices_nil

/-- info: 'IxOS.Util.Echo.echoSlices_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoSlices_flatten

/-- info: 'IxOS.Util.Echo.echoSlices_chunk_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoSlices_chunk_length_le

/-- info: 'IxOS.Util.Echo.echoSlices_chunk_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoSlices_chunk_ne_nil

/-- info: 'IxOS.Util.Echo.echoSlices_flatten_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoSlices_flatten_length

/-- info: 'IxOS.Util.Echo.echoSlices_unescape_no_backslash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoSlices_unescape_no_backslash

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_chunk_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_chunk_bounded

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_chan_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_chan_zero

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_never_recv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_never_recv

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_rejects_bad_cfg

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_invalid_escape_emits_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_invalid_escape_emits_err

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_empty_emits_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_empty_emits_eof

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_afterErr_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_afterErr_logs

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_afterEof_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_afterEof_logs

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_done_exits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_done_exits

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_epipe_sending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_epipe_sending

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_epipe_afterEof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_epipe_afterEof

/-- info: 'IxOS.Util.Echo.echoTraceSending_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.echoTraceSending_spec

/-- info: 'IxOS.Util.Echo.runStreamEchoLit_reassembles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Echo.runStreamEchoLit_reassembles

/-! ## 2. Faithful `tender.c` `StreamActorStep` Actor Harness (`capStreamSrcLit`) -/

private structure EchoTrace where
  sent     : List StreamMsg
  logs     : List (UInt64 × UInt64 × UInt64)
  exitCode : Option UInt64

/-- Simulate `ixos_actor_entry` driving `runStreamEchoLit` on a `capStreamSrcLit` channel
layout (`ch0 = StreamOut` ONLY):
- Rejects any `sendFrozen` with `chan ≠ 0` (aborts with `exitCode = none`).
- Rejects any `StreamMsg.chunk` with `data.size > maxChunkBytes.toNat` (aborts with `none`).
- Rejects `recv`, `sendOwned`, `callWord`, `callFrozen`, `callOwned` (aborts with `none`).
- If `failSendAt? = some k`, the `k`-th `sendFrozen` fails with `failEv` (default
  `StreamActorEvent.err 32` / `EPIPE`) WITHOUT appending `msg` to `sent`. -/
private def driveEcho (startEv : StreamActorEvent)
    (failSendAt? : Option Nat := none)
    (failEv : StreamActorEvent := StreamActorEvent.err 32)
    (fuel : Nat := 1024) : EchoTrace :=
  let rec go (rem : Nat) (st : EchoState) (ev : StreamActorEvent) (sIdx : Nat)
      (sentRev : List StreamMsg) (logRev : List (UInt64 × UInt64 × UInt64)) : EchoTrace :=
    match rem with
    | 0 => { sent := sentRev.reverse, logs := logRev.reverse, exitCode := none }
    | k + 1 =>
      match runStreamEchoLit st ev with
      | StreamActorStep.exit code =>
        { sent := sentRev.reverse, logs := logRev.reverse, exitCode := some code }
      | StreamActorStep.yield next =>
        go k next StreamActorEvent.init sIdx sentRev logRev
      | StreamActorStep.log tag v0 v1 next =>
        go k next StreamActorEvent.init sIdx sentRev ((tag, v0, v1) :: logRev)
      | StreamActorStep.sendFrozen chan msg next =>
        if chan != 0 then
          { sent := sentRev.reverse, logs := logRev.reverse, exitCode := none }
        else
          let sizeOk :=
            match msg with
            | StreamMsg.chunk _ data => data.size ≤ maxChunkBytes.toNat
            | _ => true
          if !sizeOk then
            { sent := sentRev.reverse, logs := logRev.reverse, exitCode := none }
          else if failSendAt? == some sIdx then
            go k next failEv (sIdx + 1) sentRev logRev
          else
            go k next (StreamActorEvent.okWord 0) (sIdx + 1) (msg :: sentRev) logRev
      | _ =>
        { sent := sentRev.reverse, logs := logRev.reverse, exitCode := none }
  go fuel EchoState.init startEv 0 [] []

/-- Extract `(chunkBytes, seqs, sizes, eofBytes, eofChunks)` from a well-formed
`chunk* ++ [eof]` message stream (returns `none` if malformed or missing `eof`). -/
private def extractStream (msgs : List StreamMsg) :
    Option (List (List UInt8) × List UInt64 × List Nat × UInt64 × UInt64) :=
  let rec go (csRev : List (List UInt8)) (seqsRev : List UInt64) (szRev : List Nat) :
      List StreamMsg → Option (List (List UInt8) × List UInt64 × List Nat × UInt64 × UInt64)
    | [StreamMsg.eof tb tc] =>
      some (csRev.reverse, seqsRev.reverse, szRev.reverse, tb, tc)
    | StreamMsg.chunk seq data :: rest =>
      go (data.data.toList :: csRev) (seq :: seqsRev) (data.size :: szRev) rest
    | _ => none
  go [] [] [] msgs

private def isSingleErr (msgs : List StreamMsg) (expected : UInt64) : Bool :=
  match msgs with
  | [StreamMsg.err e] => e == expected
  | _ => false

/-- Tail-recursive ASCII `String` repeater (`n` copies of `unit`). -/
private def repeatStr (n : Nat) (unit : String) : String :=
  let rec go (rem : Nat) (acc : List String) : List String :=
    match rem with
    | 0 => acc
    | k + 1 => go k (unit :: acc)
  String.join (go n [])

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-echo]: {name}")
  IO.println s!"PASS [ix-echo]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Empty string (`""`): zero chunks, immediate `eof 0 0`, logs (717, 0, 0), exits 0.
  let tEmpty := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "") 0)
  let okEmpty :=
    match extractStream tEmpty.sent with
    | some ([], [], [], 0, 0) =>
      tEmpty.logs == [(717, 0, 0)] && tEmpty.exitCode == some 0
    | _ => false
  check "empty string emits eof 0 0 (0 chunks), logs (717,0,0), exits 0" okEmpty

  -- 2. Plain ASCII (`"hello ixos"`): single chunk, exact bytes, `eof 10 1`, `tag=717`, exits 0.
  let tPlain := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "hello ixos") 0)
  let okPlain :=
    match extractStream tPlain.sent with
    | some ([bs], [0], [10], 10, 1) =>
      bs == "hello ixos".toByteArray.data.toList &&
      tPlain.logs == [(717, 10, 1)] &&
      tPlain.exitCode == some 0
    | _ => false
  check "plain ASCII emits 1 chunk, eof 10 1, logs (717,10,1), exits 0" okPlain

  -- 3. All 6 escapes (`\n`, `\r`, `\t`, `\s`, `\0`, `\\`) + consecutive + literal `\\n`.
  let tEscAll := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "a\\nb\\rc\\td\\se\\0f\\\\g") 0)
  let expectedEscAll : List UInt8 := [97, 10, 98, 13, 99, 9, 100, 32, 101, 0, 102, 92, 103]
  let tEscOnly := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "\\n\\r\\t\\s\\0\\\\") 0)
  let expectedEscOnly : List UInt8 := [10, 13, 9, 32, 0, 92]
  let tEscLitN := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "\\\\n") 0)
  let expectedEscLitN : List UInt8 := [92, 110]
  let okEsc :=
    (match extractStream tEscAll.sent with
     | some ([bs], [0], [13], 13, 1) =>
       bs == expectedEscAll && tEscAll.logs == [(717, 13, 1)] && tEscAll.exitCode == some 0
     | _ => false) &&
    (match extractStream tEscOnly.sent with
     | some ([bs], [0], [6], 6, 1) =>
       bs == expectedEscOnly && tEscOnly.logs == [(717, 6, 1)] && tEscOnly.exitCode == some 0
     | _ => false) &&
    (match extractStream tEscLitN.sent with
     | some ([bs], [0], [2], 2, 1) =>
       bs == expectedEscLitN && tEscLitN.logs == [(717, 2, 1)] && tEscLitN.exitCode == some 0
     | _ => false)
  check "all 6 escapes (\\n, \\r, \\t, \\s, \\0, \\\\), consecutive escapes, and literal \\\\n" okEsc

  -- 4. Exact slab-boundary payloads: 4,093B -> 1 chunk [4093]; 4,094B -> 2 chunks [4093, 1].
  let s4093 := repeatStr 4093 "A"
  let s4094 := s4093 ++ "B"
  let t4093 := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern s4093) 0)
  let t4094 := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern s4094) 0)
  let okBoundary :=
    (match extractStream t4093.sent with
     | some (cs, [0], [4093], 4093, 1) =>
       cs.flatten == s4093.toByteArray.data.toList &&
       t4093.logs == [(717, 4093, 1)] && t4093.exitCode == some 0
     | _ => false) &&
    (match extractStream t4094.sent with
     | some (cs, [0, 1], [4093, 1], 4094, 2) =>
       cs.flatten == s4094.toByteArray.data.toList &&
       t4094.logs == [(717, 4094, 2)] && t4094.exitCode == some 0
     | _ => false)
  check "exact slab boundaries: 4,093B -> [4093] and 4,094B -> [4093, 1]" okBoundary

  -- 5. Multi-chunk 10,000B payload: 3 chunks [4093, 4093, 1814], seq [0, 1, 2], exact reassembly.
  let s10k := repeatStr 500 "IxOS echo line 012!\n" -- 500 * 20 = 10,000B
  let b10k := s10k.toByteArray.data.toList
  let t10k := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern s10k) 0)
  let ok10k :=
    match extractStream t10k.sent with
    | some (cs, seqs, sizes, 10000, 3) =>
      b10k.length == 10000 &&
      seqs == [0, 1, 2] &&
      sizes == [4093, 4093, 1814] &&
      sizes.all (fun sz => sz ≤ maxChunkBytes.toNat) &&
      cs == echoSlices b10k &&
      cs.flatten == b10k &&
      t10k.logs == [(717, 10000, 3)] &&
      t10k.exitCode == some 0
    | _ => false
  check "multi-chunk 10,000B payload -> 3 chunks [4093,4093,1814], exact reassembly & eof 10000 3" ok10k

  -- 6. > 64 chunks (270,000B -> 66 chunks: 65 × 4,093B + 1 × 3,955B, ZERO truncation!).
  let s270k := repeatStr 27000 "0123456789" -- 270,000B
  let b270k := s270k.toByteArray.data.toList
  let t270k := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern s270k) 0) (fuel := 256)
  let expectedSeqs66 : List UInt64 := (List.range 66).map UInt64.ofNat
  let expectedSizes66 : List Nat := List.replicate 65 4093 ++ [3955]
  let ok270k :=
    match extractStream t270k.sent with
    | some (cs, seqs, sizes, 270000, 66) =>
      b270k.length == 270000 &&
      cs.length == 66 &&
      seqs == expectedSeqs66 &&
      sizes == expectedSizes66 &&
      sizes.all (fun sz => sz ≤ maxChunkBytes.toNat) &&
      cs.flatten == b270k &&
      t270k.logs == [(717, 270000, 66)] &&
      t270k.exitCode == some 0
    | _ => false
  check "> 64 chunks (270,000B -> 66 chunks <= 4,093B each), exact reassembly, zero truncation" ok270k

  -- 7. Escapes spanning chunk boundary (> 4,093B decoded): decode before slicing.
  let sEscBig := repeatStr 500 "line\\s\\t\\0\\\\\\n" -- each decoded = 9B -> 4,500B total ([4093, 407])
  let expectedEscUnit : List UInt8 := [108, 105, 110, 101, 32, 9, 0, 92, 10]
  let expectedEscBig := repeatBytes 500 expectedEscUnit
  let tEscBig := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern sEscBig) 0)
  let okEscBig :=
    match extractStream tEscBig.sent with
    | some (cs, [0, 1], [4093, 407], 4500, 2) =>
      cs.flatten == expectedEscBig &&
      tEscBig.logs == [(717, 4500, 2)] &&
      tEscBig.exitCode == some 0
    | _ => false
  check "multi-chunk escaped payload (4,500B decoded) slices [4093, 407] with exact reassembly" okEscBig

  -- 8. Adversarial invalid escapes (`\z`, trailing `\`, bare `\`, `\x`, `\\\`) emit `StreamMsg.err 22`
  --    + `tag=709 v0=22 v1=0` + exit `22` (including when downstream already closed on send 0).
  let badEscapes := ["hello\\zworld", "trailing\\", "\\", "abc\\xdef", "\\\\\\"]
  let okBadEsc := badEscapes.all fun s =>
    let t := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern s) 0)
    isSingleErr t.sent errInval && t.logs == [(709, errInval, 0)] && t.exitCode == some errInval
  let tBadEscEpipe := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "\\z") 0)
    (failSendAt? := some 0)
  let okBadEscEpipe :=
    tBadEscEpipe.sent.isEmpty &&
    tBadEscEpipe.logs == [(709, errInval, 0)] &&
    tBadEscEpipe.exitCode == some errInval
  check "adversarial invalid escapes emit StreamMsg.err 22, log (709,22,0), exit 22"
    (okBadEsc && okBadEscEpipe)

  -- 9. Adversarial downstream `EPIPE` (`exit 32`) during `sending` and `afterEof`, plus non-`okWord`.
  let tEpipe0 := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "hello") 0)
    (failSendAt? := some 0)
  let tEpipeMid := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern s10k) 0)
    (failSendAt? := some 1)
  let tEpipeEof := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "hello") 0)
    (failSendAt? := some 1)
  let tEpipeEmptyEof := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "") 0)
    (failSendAt? := some 0)
  let tNonOkWordSending := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "hello") 0)
    (failSendAt? := some 0) (failEv := StreamActorEvent.init)
  let tNonOkWordAfterEof := driveEcho (StreamActorEvent.okCfg (StreamConfig.pattern "") 0)
    (failSendAt? := some 0) (failEv := StreamActorEvent.init)
  check "adversarial downstream EPIPE / non-okWord during sending & afterEof exits 32"
    (tEpipe0.sent.isEmpty && tEpipe0.logs == [] && tEpipe0.exitCode == some 32 &&
     tEpipeMid.sent.length == 1 && tEpipeMid.logs == [] && tEpipeMid.exitCode == some 32 &&
     tEpipeEof.sent.length == 1 && tEpipeEof.logs == [] && tEpipeEof.exitCode == some 32 &&
     tEpipeEmptyEof.sent.isEmpty && tEpipeEmptyEof.logs == [] && tEpipeEmptyEof.exitCode == some 32 &&
     tNonOkWordSending.exitCode == some 32 &&
     tNonOkWordAfterEof.exitCode == some 32)

  -- 10. Adversarial bad `StreamConfig` (`.file`, `.pair`) and non-`okCfg` startup events
  --     fail closed immediately with `exit 22`, zero messages sent, zero logs.
  let badStarts : List StreamActorEvent :=
    [ StreamActorEvent.okCfg (StreamConfig.file "notes.txt") 0
    , StreamActorEvent.okCfg (StreamConfig.pair "a" "b") 0
    , StreamActorEvent.init
    , StreamActorEvent.okWord 0
    , StreamActorEvent.okObj (StreamMsg.eof 0 0) 0
    , StreamActorEvent.err 1
    , StreamActorEvent.okReply (StreamMsg.eof 0 0) 0
    ]
  let okBadStarts := badStarts.all fun ev =>
    let t := driveEcho ev
    t.sent.isEmpty && t.logs == [] && t.exitCode == some errInval
  check "adversarial bad StreamConfig (.file, .pair) & non-okCfg startup exit 22 with 0 sends/logs"
    okBadStarts

  -- 11. Direct verification of `echoTraceInit` & `echoSlices` consistency on valid & invalid inputs.
  let okTrace :=
    (match echoTraceInit "" 0 with
     | some ([], 0, 0) => true
     | _ => false) &&
    (match echoTraceInit s10k 0 with
     | some (cs, 10000, 3) =>
       cs.map (fun ba => ba.data.toList) == echoSlices b10k &&
       (cs.map (fun ba => ba.data.toList)).flatten == b10k
     | _ => false) &&
    (echoTraceInit "bad\\z" 0).isNone
  check "echoTraceInit & echoSlices match runStreamEchoLit on empty, 10,000B, and invalid escape"
    okTrace

end IxOSTests.Util.EchoTest
