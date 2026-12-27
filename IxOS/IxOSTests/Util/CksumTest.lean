import IxOS.Util.Cksum

/-!
# `IxOSTests.Util.CksumTest` — Axiom Fences & Execution Tests for `ix-cksum` (`IxOS.Util.Cksum`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Cksum.runStreamCksum` and
   every public formal theorem in `IxOS.Util.Cksum` (zero `sorry`, zero `native_decide`,
   standard Lean axioms only).
2. **Positive & adversarial actor-driver tests** simulating `tender.c` `ixos_actor_entry`
   verbatim (enforcing `text.toByteArray.size ≤ maxChunkBytes` on every `consoleWrite` and
   omitting failed writes from stdout) across:
   - standard IETF 64-bit FNV-1a test vectors (`""` → `cbf29ce484222325`, `"a"` →
     `af63dc4c8601ec8c`, `"foobar"` → `85944171f73967e8`),
   - multi-chunk & single-byte chunk-boundary invariance (including empty intermediate and
     trailing chunks),
   - missing trailing newline vs `\n`-terminated multi-line streams & exact agreement with
     `IxOS.Fs.TextStats`,
   - large multi-slab (`> 4,093B`) 10,000B streams across 3 different chunking granularities,
   - arbitrary binary bytes (`0x00`, `0x80`, `0xFF`) confirming `< 2^32` limb invariant and
     exact agreement with full 64-bit `fnvHashList`,
   - decimal encoder parity with `IxOS.Util.u64ToDecBytes` and worst-case `UInt64` max-value
     output length bounds (`≤ 78 ≤ 4,093B`),
   - adversarial `eof` byte-count & chunk-count mismatches (`[eof-mismatch]\n`, `okFlag=0`,
     exit `5`),
   - adversarial upstream `StreamMsg.err 13` (`tag=709 v0=13 v1=0`, exit `13`),
   - adversarial unexpected startup events (fail-closed `exit errInval = 22`),
   - adversarial `waitIn` recv errors & `consoleWrite` failures (fail-closed `exit 91`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.CksumTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Cksum

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Cksum.runStreamCksum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum

/-- info: 'IxOS.Util.Cksum.fnvOffsetBasis_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.fnvOffsetBasis_toNat

/-- info: 'IxOS.Util.Cksum.fnvPrime_toNat' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Util.Cksum.fnvPrime_toNat

/-- info: 'IxOS.Util.Cksum.fnvUpdateList_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.fnvUpdateList_nil

/-- info: 'IxOS.Util.Cksum.fnvUpdateList_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.fnvUpdateList_cons

/-- info: 'IxOS.Util.Cksum.fnvUpdateList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.fnvUpdateList_append

/-- info: 'IxOS.Util.Cksum.fnvHashList_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.fnvHashList_empty

/-- info: 'IxOS.Util.Cksum.fnvHashList_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.fnvHashList_a

/-- info: 'IxOS.Util.Cksum.fnvHashList_foobar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.fnvHashList_foobar

/-- info: 'IxOS.Util.Cksum.Fnv64.init_valid' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Util.Cksum.Fnv64.init_valid

/-- info: 'IxOS.Util.Cksum.Fnv64.init_toUInt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.Fnv64.init_toUInt64

/-- info: 'IxOS.Util.Cksum.Fnv64.step_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.Fnv64.step_valid

/-- info: 'IxOS.Util.Cksum.Fnv64.step_intermediates_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.Fnv64.step_intermediates_lt

/-- info: 'IxOS.Util.Cksum.Fnv64.step_toUInt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.Fnv64.step_toUInt64

/-- info: 'IxOS.Util.Cksum.Fnv64.updateList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.Fnv64.updateList_append

/-- info: 'IxOS.Util.Cksum.Fnv64.updateList_toUInt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.Fnv64.updateList_toUInt64

/-- info: 'IxOS.Util.Cksum.cksumStepList_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumStepList_nil

/-- info: 'IxOS.Util.Cksum.cksumStepList_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumStepList_cons

/-- info: 'IxOS.Util.Cksum.cksumStepList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumStepList_append

/-- info: 'IxOS.Util.Cksum.cksumStepList_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumStepList_valid

/-- info: 'IxOS.Util.Cksum.cksumStepList_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumStepList_hash

/-- info: 'IxOS.Util.Cksum.cksumStepList_hash64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumStepList_hash64

/-- info: 'IxOS.Util.Cksum.cksumAllList_hash64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumAllList_hash64

/-- info: 'IxOS.Util.Cksum.cksumStepList_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumStepList_bytes

/-- info: 'IxOS.Util.Cksum.cksumStepList_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumStepList_lines

/-- info: 'IxOS.Util.Cksum.cksumAllList_eq_textStats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumAllList_eq_textStats

/-- info: 'IxOS.Util.Cksum.u64DecBytes_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.u64DecBytes_digits

/-- info: 'IxOS.Util.Cksum.u64DecBytes_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.u64DecBytes_nonempty

/-- info: 'IxOS.Util.Cksum.u64DecBytes_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.u64DecBytes_length_le

/-- info: 'IxOS.Util.Cksum.u64DecBytes_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.u64DecBytes_zero

/-- info: 'IxOS.Util.Cksum.u64DecBytes_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.u64DecBytes_val

/-- info: 'IxOS.Util.Cksum.formatCksumLineBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.formatCksumLineBytes_eq

/-- info: 'IxOS.Util.Cksum.formatCksumLineBytes_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.formatCksumLineBytes_length_le

/-- info: 'IxOS.Util.Cksum.formatCksumLine_size_le_78' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.formatCksumLine_size_le_78

/-- info: 'IxOS.Util.Cksum.formatCksumLine_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.formatCksumLine_size_le

/-- info: 'IxOS.Util.Cksum.cksumAllList_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumAllList_empty

/-- info: 'IxOS.Util.Cksum.cksumAllList_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumAllList_a

/-- info: 'IxOS.Util.Cksum.cksumAllList_foobar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.cksumAllList_foobar

/-- info: 'IxOS.Util.Cksum.runStreamCksum_init_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum_init_ok

/-- info: 'IxOS.Util.Cksum.runStreamCksum_init_fail_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum_init_fail_closed

/-- info: 'IxOS.Util.Cksum.runStreamCksum_empty_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum_empty_chunk

/-- info: 'IxOS.Util.Cksum.runStreamCksum_eof_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum_eof_empty

/-- info: 'IxOS.Util.Cksum.runStreamCksum_eof_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum_eof_mismatch

/-- info: 'IxOS.Util.Cksum.runStreamCksum_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum_err

/-- info: 'IxOS.Util.Cksum.runStreamCksum_afterWrite_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum_afterWrite_ok

/-- info: 'IxOS.Util.Cksum.runStreamCksum_afterWrite_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum_afterWrite_err

/-- info: 'IxOS.Util.Cksum.runStreamCksum_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Cksum.runStreamCksum_consoleWrite_bounded

/-! ## 2. Faithful `tender.c` `ConsoleStreamStep` Actor Harness -/

private structure CksumTrace where
  printed  : List String
  logs     : List (UInt64 × UInt64 × UInt64)
  exitCode : Option UInt64
  deriving BEq, Repr

/-- Simulate `ixos_actor_entry` driving `runStreamCksum` against a queue of `ch0` events.
- Enforces `text.toByteArray.size ≤ maxChunkBytes.toNat` on every `consoleWrite`.
- If `failWriteAt? = some k`, the `k`-th `consoleWrite` returns `StreamActorEvent.err 1`
  without appending `text` to stdout (matching `tender.c:3278`). -/
private def driveCksum (inbox : List StreamActorEvent)
    (initEv : StreamActorEvent := StreamActorEvent.init)
    (failWriteAt? : Option Nat := none) (fuel : Nat := 2048) : CksumTrace :=
  let rec go (rem : Nat) (st : CksumState) (ev : StreamActorEvent)
      (q : List StreamActorEvent) (wIdx : Nat)
      (outRev : List String) (logRev : List (UInt64 × UInt64 × UInt64)) : CksumTrace :=
    match rem with
    | 0 => { printed := outRev.reverse, logs := logRev.reverse, exitCode := none }
    | k + 1 =>
      match runStreamCksum st ev with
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
  go fuel CksumState.init initEv inbox 0 [] []

private def mkMsgEvents (msgs : List StreamMsg) : List StreamActorEvent :=
  msgs.map fun m => StreamActorEvent.okObj m 0

private def sliceEvery (n : Nat) (bs : List UInt8) : List (List UInt8) :=
  let rec go (fuel : Nat) (rest : List UInt8) (acc : List (List UInt8)) : List (List UInt8) :=
    match fuel, rest with
    | 0, _ => acc.reverse
    | _, [] => acc.reverse
    | k + 1, xs => go k (xs.drop n) (xs.take n :: acc)
  go (bs.length + 1) bs []

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-cksum]: {name}")
  IO.println s!"PASS [ix-cksum]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Standard IETF FNV-1a 64-bit vector: "" -> cbf29ce484222325, 0B, 0L.
  let tEmpty := driveCksum (mkMsgEvents [StreamMsg.eof 0 0])
  check "IETF FNV-1a 64-bit vector \"\" (eof 0 0) -> cbf29ce484222325  0B  0L, log (713,0,1), exit 0"
    (tEmpty.printed == ["cbf29ce484222325  0B  0L\n"] &&
     tEmpty.logs == [(713, 0, 1)] &&
     tEmpty.exitCode == some 0)

  -- 2. Standard IETF FNV-1a 64-bit vector: "a" -> af63dc4c8601ec8c, 1B, 0L.
  let tA := driveCksum (mkMsgEvents [StreamMsg.chunk 0 "a".toByteArray, StreamMsg.eof 1 1])
  check "IETF FNV-1a 64-bit vector \"a\" -> af63dc4c8601ec8c  1B  0L, log (713,1,1), exit 0"
    (tA.printed == ["af63dc4c8601ec8c  1B  0L\n"] &&
     tA.logs == [(713, 1, 1)] &&
     tA.exitCode == some 0)

  -- 3. Standard IETF FNV-1a 64-bit vector: "foobar" -> 85944171f73967e8, 6B, 0L.
  let tFoobar := driveCksum (mkMsgEvents
    [StreamMsg.chunk 0 "foobar".toByteArray, StreamMsg.eof 6 1])
  check "IETF FNV-1a 64-bit vector \"foobar\" -> 85944171f73967e8  6B  0L, log (713,6,1), exit 0"
    (tFoobar.printed == ["85944171f73967e8  6B  0L\n"] &&
     tFoobar.logs == [(713, 6, 1)] &&
     tFoobar.exitCode == some 0)

  -- 4. Chunk-boundary invariance: "foobar" split into 6 1-byte chunks + empty chunks.
  let foobar1B :=
    [ StreamMsg.chunk 0 "f".toByteArray
    , StreamMsg.chunk 1 "o".toByteArray
    , StreamMsg.chunk 2 "o".toByteArray
    , StreamMsg.chunk 3 "b".toByteArray
    , StreamMsg.chunk 4 "a".toByteArray
    , StreamMsg.chunk 5 "r".toByteArray
    , StreamMsg.eof 6 6 ]
  let tFoobar1B := driveCksum (mkMsgEvents foobar1B)
  let foobarWithEmpty :=
    [ StreamMsg.chunk 0 ByteArray.empty
    , StreamMsg.chunk 1 "fo".toByteArray
    , StreamMsg.chunk 2 ByteArray.empty
    , StreamMsg.chunk 3 "oba".toByteArray
    , StreamMsg.chunk 4 "r".toByteArray
    , StreamMsg.chunk 5 ByteArray.empty
    , StreamMsg.eof 6 6 ]
  let tFoobarEmpty := driveCksum (mkMsgEvents foobarWithEmpty)
  check "chunk-boundary invariance on \"foobar\" (1B chunks & empty intermediate/trailing chunks)"
    (tFoobar1B.printed == ["85944171f73967e8  6B  0L\n"] &&
     tFoobar1B.logs == [(713, 6, 1)] &&
     tFoobar1B.exitCode == some 0 &&
     tFoobarEmpty.printed == ["85944171f73967e8  6B  0L\n"] &&
     tFoobarEmpty.logs == [(713, 6, 1)] &&
     tFoobarEmpty.exitCode == some 0)

  -- 5. Line counting semantics: `\n` count matches `IxOS.Fs.TextStats.lines` (with/without trailing `\n`).
  let sTwoNl := "line1\nline2\n"
  let sOneNl := "line1\nline2"
  let sOnlyNl := "\n\n\n"
  let tTwoNl := driveCksum (mkMsgEvents
    [StreamMsg.chunk 0 "line1\n".toByteArray, StreamMsg.chunk 1 "line2\n".toByteArray,
     StreamMsg.eof 12 2])
  let tOneNl := driveCksum (mkMsgEvents
    [StreamMsg.chunk 0 "line1\n".toByteArray, StreamMsg.chunk 1 "line2".toByteArray,
     StreamMsg.eof 11 2])
  let tOnlyNl := driveCksum (mkMsgEvents
    [StreamMsg.chunk 0 sOnlyNl.toByteArray, StreamMsg.eof 3 1])
  let accTwo := cksumAllBytes sTwoNl.toByteArray
  let accOne := cksumAllBytes sOneNl.toByteArray
  let accOnly := cksumAllBytes sOnlyNl.toByteArray
  let tsTwo := TextStats.ofBytes sTwoNl.toByteArray
  let tsOne := TextStats.ofBytes sOneNl.toByteArray
  let tsOnly := TextStats.ofBytes sOnlyNl.toByteArray
  check "newline counting matches TextStats.lines (with trailing \\n, missing trailing \\n, only \\n)"
    (accTwo.bytes == tsTwo.bytes && accTwo.lines == tsTwo.lines && accTwo.lines == 2 &&
     accOne.bytes == tsOne.bytes && accOne.lines == tsOne.lines && accOne.lines == 1 &&
     accOnly.bytes == tsOnly.bytes && accOnly.lines == tsOnly.lines && accOnly.lines == 3 &&
     tTwoNl.printed == [formatCksumLine accTwo.hashHi accTwo.hashLo 12 2 true] &&
     tTwoNl.logs == [(713, 12, 1)] && tTwoNl.exitCode == some 0 &&
     tOneNl.printed == [formatCksumLine accOne.hashHi accOne.hashLo 11 1 true] &&
     tOneNl.logs == [(713, 11, 1)] && tOneNl.exitCode == some 0 &&
     tOnlyNl.printed == [formatCksumLine accOnly.hashHi accOnly.hashLo 3 3 true] &&
     tOnlyNl.logs == [(713, 3, 1)] && tOnlyNl.exitCode == some 0)

  -- 6. Large multi-slab (> 4,093B) 10,000B stream across 3 chunking layouts (splitChunks, unsplit, 17B).
  let bigBytes := repeatBytes 500 "IxOS cksum line 01!\n".toByteArray.data.toList
  let bigDirect := cksumAllList bigBytes
  let bigExpectedLine := formatCksumLine bigDirect.hashHi bigDirect.hashLo 10000 500 true
  let bigChunks := splitChunks bigBytes
  let bigMsgsSplit :=
    (bigChunks.zipIdx.map fun (c, i) => StreamMsg.chunk (UInt64.ofNat i) c) ++
    [StreamMsg.eof (UInt64.ofNat bigBytes.length) (UInt64.ofNat bigChunks.length)]
  let tBigSplit := driveCksum (mkMsgEvents bigMsgsSplit)
  let bigSingle := ByteArray.mk bigBytes.toArray
  let tBigUnsplit := driveCksum (mkMsgEvents [StreamMsg.chunk 0 bigSingle, StreamMsg.eof 10000 1])
  let small17 := sliceEvery 17 bigBytes
  let bigMsgs17 :=
    (small17.zipIdx.map fun (c, i) => StreamMsg.chunk (UInt64.ofNat i) (ByteArray.mk c.toArray)) ++
    [StreamMsg.eof (UInt64.ofNat bigBytes.length) (UInt64.ofNat small17.length)]
  let tBig17 := driveCksum (mkMsgEvents bigMsgs17) (fuel := 4096)
  check "10,000B multi-slab stream invariant across 3-chunk splitChunks, 1-chunk unsplit, and 589x17B chunks"
    (bigChunks.length == 3 &&
     bigDirect.hash.toUInt64 == fnvHashList bigBytes &&
     bigDirect.bytes == 10000 && bigDirect.lines == 500 &&
     tBigSplit.printed == [bigExpectedLine] &&
     tBigSplit.logs == [(713, 10000, 1)] && tBigSplit.exitCode == some 0 &&
     tBigUnsplit.printed == [bigExpectedLine] &&
     tBigUnsplit.logs == [(713, 10000, 1)] && tBigUnsplit.exitCode == some 0 &&
     tBig17.printed == [bigExpectedLine] &&
     tBig17.logs == [(713, 10000, 1)] && tBig17.exitCode == some 0)

  -- 7. Arbitrary binary bytes (0x00, 0x7F, 0x80, 0xFF) & limb-vs-UInt64 exact agreement.
  let binBytes : List UInt8 := [0, 1, 10, 127, 128, 200, 254, 255, 10, 0, 255]
  let accBin := cksumAllList binBytes
  let fullHashBin := fnvHashList binBytes
  let hexFromLimbs := strOfBytes (listApp (u32ToHex8Bytes accBin.hashHi) (u32ToHex8Bytes accBin.hashLo))
  let hexFromU64 := strOfBytes (u64ToHex16Bytes fullHashBin)
  let tBin := driveCksum (mkMsgEvents
    [StreamMsg.chunk 0 (ByteArray.mk binBytes.toArray), StreamMsg.eof 11 1])
  check "arbitrary binary bytes (0x00..0xFF) preserve <2^32 limbs and match full 64-bit FNV-1a hex"
    (accBin.hashHi.toNat < 2 ^ 32 && accBin.hashLo.toNat < 2 ^ 32 &&
     accBin.hash.toUInt64 == fullHashBin &&
     hexFromLimbs == hexFromU64 &&
     accBin.bytes == 11 && accBin.lines == 2 &&
     tBin.printed == [s!"{hexFromU64}  11B  2L\n"] &&
     tBin.logs == [(713, 11, 1)] && tBin.exitCode == some 0)

  -- 8. Decimal encoder parity with `IxOS.Util.u64ToDecBytes` & worst-case max-UInt64 line bound.
  let sampleU64s : List UInt64 :=
    [0, 1, 9, 10, 42, 999999, 0xFFFFFFFF, 0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]
  let decParity := sampleU64s.all fun n => u64DecBytes n == u64ToDecBytes n
  let maxOkLine := formatCksumLine 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF true
  let maxMisLine := formatCksumLine 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF false
  check "u64DecBytes matches Common.u64ToDecBytes & worst-case UInt64 max line fits <= 78 <= 4093B"
    (decParity &&
     maxOkLine == "ffffffffffffffff  18446744073709551615B  18446744073709551615L\n" &&
     maxOkLine.toByteArray.size == 63 &&
     maxMisLine == "ffffffffffffffff  18446744073709551615B  18446744073709551615L [eof-mismatch]\n" &&
     maxMisLine.toByteArray.size == 78 &&
     maxMisLine.toByteArray.size ≤ maxChunkBytes.toNat)

  -- 9. Adversarial: `eof` byte-count mismatch -> prints `[eof-mismatch]\n`, logs (713, actual, 0), exits 5.
  let tBadBytes := driveCksum (mkMsgEvents
    [StreamMsg.chunk 0 "foobar".toByteArray, StreamMsg.eof 99 1])
  check "adversarial eof byte-count mismatch prints [eof-mismatch], logs (713,6,0), exits 5"
    (tBadBytes.printed == ["85944171f73967e8  6B  0L [eof-mismatch]\n"] &&
     tBadBytes.logs == [(713, 6, 0)] &&
     tBadBytes.exitCode == some 5)

  -- 10. Adversarial: `eof` chunk-count mismatch -> prints `[eof-mismatch]\n`, logs (713, actual, 0), exits 5.
  let tBadChunks := driveCksum (mkMsgEvents
    [StreamMsg.chunk 0 "a".toByteArray, StreamMsg.eof 1 2])
  check "adversarial eof chunk-count mismatch prints [eof-mismatch], logs (713,1,0), exits 5"
    (tBadChunks.printed == ["af63dc4c8601ec8c  1B  0L [eof-mismatch]\n"] &&
     tBadChunks.logs == [(713, 1, 0)] &&
     tBadChunks.exitCode == some 5)

  -- 11. Adversarial: empty-stream `eof` mismatch (`eof 1 0` and `eof 0 1`) -> exits 5.
  let tBadEmpty1 := driveCksum (mkMsgEvents [StreamMsg.eof 1 0])
  let tBadEmpty2 := driveCksum (mkMsgEvents [StreamMsg.eof 0 1])
  check "adversarial empty-stream eof mismatch prints offset basis + [eof-mismatch], logs (713,0,0), exits 5"
    (tBadEmpty1.printed == ["cbf29ce484222325  0B  0L [eof-mismatch]\n"] &&
     tBadEmpty1.logs == [(713, 0, 0)] && tBadEmpty1.exitCode == some 5 &&
     tBadEmpty2.printed == ["cbf29ce484222325  0B  0L [eof-mismatch]\n"] &&
     tBadEmpty2.logs == [(713, 0, 0)] && tBadEmpty2.exitCode == some 5)

  -- 12. Adversarial: upstream `StreamMsg.err 13` (immediate and mid-stream) -> no stdout, logs (709,13,0), exits 13.
  let tErrImm := driveCksum (mkMsgEvents [StreamMsg.err 13])
  let tErrMid := driveCksum (mkMsgEvents [StreamMsg.chunk 0 "foobar".toByteArray, StreamMsg.err 13])
  check "adversarial StreamMsg.err 13 emits zero stdout, logs (709,13,0), exits 13"
    (tErrImm.printed == [] && tErrImm.logs == [(709, 13, 0)] && tErrImm.exitCode == some 13 &&
     tErrMid.printed == [] && tErrMid.logs == [(709, 13, 0)] && tErrMid.exitCode == some 13)

  -- 13. Adversarial: unexpected startup events fail closed with `exit errInval` (22).
  let badStarts : List StreamActorEvent :=
    [ StreamActorEvent.okWord 0
    , StreamActorEvent.okObj (StreamMsg.eof 0 0) 0
    , StreamActorEvent.err 1
    , StreamActorEvent.okReply (StreamMsg.eof 0 0) 0
    , StreamActorEvent.okCfg (StreamConfig.pattern "x") 0 ]
  let badStartOk := badStarts.all fun ev =>
    let t := driveCksum [] (initEv := ev)
    t.printed == [] && t.logs == [] && t.exitCode == some errInval
  check "adversarial unexpected startup events fail closed with exit errInval (22)"
    badStartOk

  -- 14. Adversarial: recv error, unexpected waitIn event, and consoleWrite failure fail closed with exit 91.
  let tRecvErr := driveCksum [StreamActorEvent.err 1]
  let tWaitBadEv := driveCksum [StreamActorEvent.okWord 7]
  let tWriteFail := driveCksum
    (mkMsgEvents [StreamMsg.chunk 0 "foobar".toByteArray, StreamMsg.eof 6 1])
    (failWriteAt? := some 0)
  let tWriteFailEmpty := driveCksum
    (mkMsgEvents [StreamMsg.eof 0 0])
    (failWriteAt? := some 0)
  check "adversarial recv error, unexpected event, and consoleWrite failure fail closed with exit 91"
    (tRecvErr.printed == [] && tRecvErr.logs == [] && tRecvErr.exitCode == some 91 &&
     tWaitBadEv.printed == [] && tWaitBadEv.logs == [] && tWaitBadEv.exitCode == some 91 &&
     tWriteFail.printed == [] && tWriteFail.logs == [] && tWriteFail.exitCode == some 91 &&
     tWriteFailEmpty.printed == [] && tWriteFailEmpty.logs == [] && tWriteFailEmpty.exitCode == some 91)

end IxOSTests.Util.CksumTest
