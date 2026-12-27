import IxOS.Util.Concat

/-!
# `IxOSTests.Util.ConcatTest` — Axiom Fences, Non-Vacuity & Execution Tests for `ix-concat`

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Concat.runFsConcatPair` and
   every public theorem in `IxOS.Util.Concat` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Concrete non-vacuity witness** instantiating `runFsConcatPair_byte_conservation` on a
   two-file multi-chunk virtual FS oracle.
3. **Full virtual-FS + stream actor harness (`runTests : IO Unit`)** simulating `tender.c`
   `ixos_actor_entry` verbatim (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as
   `BridgeActorEvent.okReply` tag 4, `ch2` = `StreamMsg` sent via `BridgeActorStep.sendStream`
   tag 9, `log` tag 2 delivering `BridgeActorEvent.init`) covering:
   - two small files,
   - two multi-chunk (>10 KB) files,
   - exact `maxChunkBytes` (`4,093B`) and `4,094B` / `8,186B` slab-boundary files,
   - empty A + non-empty B (zero empty chunks emitted),
   - non-empty A + empty B (zero empty chunks emitted),
   - both empty (`StreamMsg.eof 0 0`, `log 715 0 0`),
   - same file twice (`ix-concat a.txt a.txt`),
   - mid-read truncation on A returning `got == 0` transitioning cleanly to B,
   - `FsResp.err errNoEnt` and `FsResp.err errAcces` on A (`StreamMsg.err`, `log 709`, exit `e`),
   - `FsResp.err errNoEnt` and `FsResp.err errAcces` on B after partial A chunks,
   - downstream `EPIPE` (`exit 32`) on Phase A chunk send, Phase B chunk send, and `eof` send,
   - fail-closed `exit errInval` (`22`) on empty `pathA`, empty `pathB`, both empty, non-`.pair`
     configs (`file`, `pattern`), and all non-`okCfg` startup events,
   - fail-closed non-zero exits on bad FS send ack (`81`), unexpected `FsResp` (`82`), and bad FS
     recv (`83`) in both Phase A and Phase B.
-/

set_option autoImplicit false

namespace IxOSTests.Util.ConcatTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Concat

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Concat.runFsConcatPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair

/-- info: 'IxOS.Util.Concat.isEmptyPath_empty' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Util.Concat.isEmptyPath_empty

/-- info: 'IxOS.Util.Concat.isEmptyPath_eq_true_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Concat.isEmptyPath_eq_true_iff

/-- info: 'IxOS.Util.Concat.concatList_eq_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Concat.concatList_eq_append

/-- info: 'IxOS.Util.Concat.concatList_nil_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Concat.concatList_nil_left

/-- info: 'IxOS.Util.Concat.concatList_nil_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Concat.concatList_nil_right

/-- info: 'IxOS.Util.Concat.concatList_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Util.Concat.concatList_length

/-- info: 'IxOS.Util.Concat.runFsConcatPair_init_non_pair_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_init_non_pair_file

/-- info: 'IxOS.Util.Concat.runFsConcatPair_init_non_pair_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_init_non_pair_pattern

/-- info: 'IxOS.Util.Concat.runFsConcatPair_init_non_okCfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_init_non_okCfg

/-- info: 'IxOS.Util.Concat.runFsConcatPair_init_empty_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_init_empty_first

/-- info: 'IxOS.Util.Concat.runFsConcatPair_init_empty_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_init_empty_second

/-- info: 'IxOS.Util.Concat.runFsConcatPair_init_invalid_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_init_invalid_path

/-- info: 'IxOS.Util.Concat.runFsConcatPair_init_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_init_valid

/-- info: 'IxOS.Util.Concat.runFsConcatPair_u63_overflow_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_u63_overflow_fails_closed

/-- info: 'IxOS.Util.Concat.runFsConcatPair_chunk_phaseA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_chunk_phaseA

/-- info: 'IxOS.Util.Concat.runFsConcatPair_chunk_phaseB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_chunk_phaseB

/-- info: 'IxOS.Util.Concat.runFsConcatPair_phaseA_empty_to_phaseB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_phaseA_empty_to_phaseB

/-- info: 'IxOS.Util.Concat.runFsConcatPair_phaseA_done_to_phaseB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_phaseA_done_to_phaseB

/-- info: 'IxOS.Util.Concat.runFsConcatPair_phaseB_empty_to_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_phaseB_empty_to_eof

/-- info: 'IxOS.Util.Concat.runFsConcatPair_phaseB_done_to_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_phaseB_done_to_eof

/-- info: 'IxOS.Util.Concat.runFsConcatPair_eof_log_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_eof_log_exit

/-- info: 'IxOS.Util.Concat.runFsConcatPair_err_phaseA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_err_phaseA

/-- info: 'IxOS.Util.Concat.runFsConcatPair_err_phaseB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_err_phaseB

/-- info: 'IxOS.Util.Concat.runFsConcatPair_epipe_phaseA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_epipe_phaseA

/-- info: 'IxOS.Util.Concat.runFsConcatPair_epipe_phaseB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_epipe_phaseB

/-- info: 'IxOS.Util.Concat.runFsConcatPair_epipe_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_epipe_eof

/-- info: 'IxOS.Util.Concat.runFsConcatPair_read_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_read_bounded

/-- info: 'IxOS.Util.Concat.runFsConcatPair_byte_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Concat.runFsConcatPair_byte_conservation

/-! ## 2. Concrete Non-Vacuity Witness for `runFsConcatPair_byte_conservation` -/

private def witnessChunkA1 : ByteArray := ByteArray.mk #[65, 66]
private def witnessChunkA2 : ByteArray := ByteArray.mk #[67]
private def witnessChunkB1 : ByteArray := ByteArray.mk #[68, 69]

private def witnessFs (path : String) (off : UInt64) : FsResp :=
  if path == "a.txt" then
    if off == 0 then FsResp.okBytes 3 0 witnessChunkA1
    else FsResp.okBytes 3 0 witnessChunkA2
  else
    FsResp.okBytes 2 0 witnessChunkB1

private theorem witness_byte_conservation :
    ConcatTrace witnessFs ConcatState.init
      (BridgeActorEvent.okCfg (StreamConfig.pair "a.txt" "b.txt") 0) none
      (mkConcatMsgs [witnessChunkA1, witnessChunkA2] [witnessChunkB1])
      [(715, 5, 3)] 0 ∧
    streamMsgBytes (mkConcatMsgs [witnessChunkA1, witnessChunkA2] [witnessChunkB1]) =
      [65, 66, 67, 68, 69] := by
  have hFsA : ChunkOracle witnessFs "a.txt" [witnessChunkA1, witnessChunkA2] := by
    refine ⟨by decide, ⟨0, rfl⟩, by decide, ⟨0, rfl⟩, trivial⟩
  have hFsB : ChunkOracle witnessFs "b.txt" [witnessChunkB1] := by
    refine ⟨by decide, ⟨0, rfl⟩, trivial⟩
  exact runFsConcatPair_byte_conservation witnessFs "a.txt" "b.txt" 0
    [witnessChunkA1, witnessChunkA2] [witnessChunkB1]
    (by decide) (by decide) hFsA hFsB (by decide)

/-! ## 3. Faithful Virtual-FS + Stream Actor Harness -/

private structure ConcatSimResult where
  exitCode     : Option UInt64
  emitted      : List StreamMsg
  readReqs     : List (String × UInt64 × UInt64)
  logs         : List (UInt64 × UInt64 × UInt64)
  maxChunkSize : Nat

/-- Build a standard virtual-FS handler from a `(path, bytes)` table:
returns `FsResp.err errNoEnt` for missing files and positional `FsResp.okBytes totalSize 0 slice`
for present files. -/
private def mkVirtualFs (files : List (String × List UInt8)) :
    String → UInt64 → UInt64 → FsResp :=
  fun path off len =>
    match files.find? (fun p => p.1 == path) with
    | none => FsResp.err errNoEnt
    | some (_, bs) =>
      let totalSize := UInt64.ofNat bs.length
      let slice := (bs.drop off.toNat).take len.toNat
      FsResp.okBytes totalSize 0 (ByteArray.mk slice.toArray)

/-- Drive `runFsConcatPair` against a virtual FS handler `fs : String → UInt64 → UInt64 → FsResp`
matching `tender.c` `ixos_actor_entry`:
- `sendFs 0 (FsReq.read path off len)` records `(path, off, len)`, queries `fs path off len`,
  and delivers `BridgeActorEvent.okWord 0` (or `err 1` if `failFsSendAt? == some sIdx`).
- `recv 1` delivers `BridgeActorEvent.okReply rep 0` (or `err 1` if `failFsRecvAt? == some rIdx`).
- `sendStream 2 msg` records `msg` and delivers `BridgeActorEvent.okWord 0` (or `err errPipe`
  if `failStreamAt? == some mIdx`).
- `log tag v0 v1` records `(tag, v0, v1)` and delivers `BridgeActorEvent.init`. -/
private def driveConcat
    (fs : String → UInt64 → UInt64 → FsResp)
    (initEv : BridgeActorEvent)
    (failFsSendAt? : Option Nat := none)
    (failFsRecvAt? : Option Nat := none)
    (failStreamAt? : Option Nat := none)
    (fuel : Nat := 4096) : ConcatSimResult :=
  let rec go (rem : Nat) (st : ConcatState) (ev : BridgeActorEvent)
      (pendingResp? : Option FsResp) (sIdx rIdx mIdx : Nat)
      (msgRev : List StreamMsg) (reqRev : List (String × UInt64 × UInt64))
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxC : Nat) : ConcatSimResult :=
    match rem with
    | 0 =>
      { exitCode := none, emitted := msgRev.reverse, readReqs := reqRev.reverse,
        logs := logRev.reverse, maxChunkSize := maxC }
    | k + 1 =>
      match runFsConcatPair st ev with
      | BridgeActorStep.exit code =>
        { exitCode := some code, emitted := msgRev.reverse, readReqs := reqRev.reverse,
          logs := logRev.reverse, maxChunkSize := maxC }
      | BridgeActorStep.yield next =>
        go k next BridgeActorEvent.init pendingResp? sIdx rIdx mIdx msgRev reqRev logRev maxC
      | BridgeActorStep.log tag v0 v1 next =>
        go k next BridgeActorEvent.init pendingResp? sIdx rIdx mIdx msgRev reqRev
          ((tag, v0, v1) :: logRev) maxC
      | BridgeActorStep.sendFs ch req next =>
        if ch != 0 then
          { exitCode := none, emitted := msgRev.reverse, readReqs := reqRev.reverse,
            logs := logRev.reverse, maxChunkSize := maxC }
        else if failFsSendAt? == some sIdx then
          go k next (BridgeActorEvent.err 1) pendingResp? (sIdx + 1) rIdx mIdx
            msgRev reqRev logRev maxC
        else
          match req with
          | FsReq.read path off len =>
            let rep := fs path off len
            go k next (BridgeActorEvent.okWord 0) (some rep) (sIdx + 1) rIdx mIdx
              msgRev ((path, off, len) :: reqRev) logRev maxC
          | _ =>
            { exitCode := none, emitted := msgRev.reverse, readReqs := reqRev.reverse,
              logs := logRev.reverse, maxChunkSize := maxC }
      | BridgeActorStep.recv ch next =>
        if ch != 1 then
          { exitCode := none, emitted := msgRev.reverse, readReqs := reqRev.reverse,
            logs := logRev.reverse, maxChunkSize := maxC }
        else if failFsRecvAt? == some rIdx then
          go k next (BridgeActorEvent.err 1) none sIdx (rIdx + 1) mIdx
            msgRev reqRev logRev maxC
        else
          match pendingResp? with
          | some rep =>
            go k next (BridgeActorEvent.okReply rep 0) none sIdx (rIdx + 1) mIdx
              msgRev reqRev logRev maxC
          | none =>
            go k next (BridgeActorEvent.err 1) none sIdx (rIdx + 1) mIdx
              msgRev reqRev logRev maxC
      | BridgeActorStep.sendStream ch msg next =>
        if ch != 2 then
          { exitCode := none, emitted := msgRev.reverse, readReqs := reqRev.reverse,
            logs := logRev.reverse, maxChunkSize := maxC }
        else
          let maxC' :=
            match msg with
            | StreamMsg.chunk _ data => max maxC data.size
            | _ => maxC
          if failStreamAt? == some mIdx then
            go k next (BridgeActorEvent.err errPipe) pendingResp? sIdx rIdx (mIdx + 1)
              (msg :: msgRev) reqRev logRev maxC'
          else
            go k next (BridgeActorEvent.okWord 0) pendingResp? sIdx rIdx (mIdx + 1)
              (msg :: msgRev) reqRev logRev maxC'
      | _ =>
        { exitCode := none, emitted := msgRev.reverse, readReqs := reqRev.reverse,
          logs := logRev.reverse, maxChunkSize := maxC }
  go fuel ConcatState.init initEv none 0 0 0 [] [] [] 0

private def simPair (fs : String → UInt64 → UInt64 → FsResp) (pathA pathB : String)
    (failFsSendAt? : Option Nat := none)
    (failFsRecvAt? : Option Nat := none)
    (failStreamAt? : Option Nat := none) : ConcatSimResult :=
  driveConcat fs (BridgeActorEvent.okCfg (StreamConfig.pair pathA pathB) 0)
    failFsSendAt? failFsRecvAt? failStreamAt?

/-- Strictly validate an emitted stream:
- Every chunk is non-empty (`data.size > 0`), bounded (`data.size ≤ maxChunkBytes`),
  and carries exact consecutive sequence number `0, 1, 2, ...`.
- Stream terminates with exact `StreamMsg.eof totBytes totChunks` matching accumulated bytes
  and chunk count, with no trailing messages. -/
private def collectCheckedStream (msgs : List StreamMsg) :
    Option (List UInt8 × UInt64 × UInt64) :=
  let rec go (accRev : List UInt8) (seq : UInt64) :
      List StreamMsg → Option (List UInt8 × UInt64 × UInt64)
    | [] => none
    | [StreamMsg.eof totBytes totChunks] =>
      let bs := accRev.reverse
      if totBytes == UInt64.ofNat bs.length && totChunks == seq then
        some (bs, totBytes, totChunks)
      else none
    | StreamMsg.chunk s data :: rest =>
      if s == seq && 0 < data.size && data.size ≤ maxChunkBytes.toNat then
        go (revAcc accRev data.data.toList) (seq + 1) rest
      else none
    | _ => none
  go [] 0 msgs

/-- Validate an error-terminated stream: consecutive non-empty chunks `0..k-1` followed by
exact `StreamMsg.err expectedErr` and no trailing messages. -/
private def collectErrStream (msgs : List StreamMsg) (expectedErr : UInt64) :
    Option (List UInt8 × UInt64) :=
  let rec go (accRev : List UInt8) (seq : UInt64) :
      List StreamMsg → Option (List UInt8 × UInt64)
    | [] => none
    | [StreamMsg.err e] =>
      if e == expectedErr then some (accRev.reverse, seq) else none
    | StreamMsg.chunk s data :: rest =>
      if s == seq && 0 < data.size && data.size ≤ maxChunkBytes.toNat then
        go (revAcc accRev data.data.toList) (seq + 1) rest
      else none
    | _ => none
  go [] 0 msgs

private def toBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL [ix-concat]: {name}"
  IO.println s!"PASS [ix-concat]: {name}"

/-! ## 4. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Two small files
  let smallA := toBytes "hello, "
  let smallB := toBytes "ixos!\n"
  let fsSmall := mkVirtualFs [("a.txt", smallA), ("b.txt", smallB)]
  let rSmall := simPair fsSmall "a.txt" "b.txt"
  check "two small files concatenate verbatim with seq 0..1, eof(13,2), log(715,13,2), exit 0"
    (rSmall.exitCode == some 0 &&
     rSmall.logs == [(715, 13, 2)] &&
     rSmall.readReqs == [("a.txt", 0, maxChunkBytes), ("b.txt", 0, maxChunkBytes)] &&
     match collectCheckedStream rSmall.emitted with
     | some (bs, 13, 2) => bs == concatList smallA smallB
     | _ => false)

  -- 2. Two multi-chunk (>10 KB) files (10,500B + 12,345B = 22,845B across 3 + 4 = 7 chunks)
  let bigA := repeatBytes 525 (toBytes "AAAA-0123456789-aaa\n")   -- 525 * 20 = 10,500B (3 chunks)
  let bigB := repeatBytes 823 (toBytes "BBBB-987654321\n")        -- 823 * 15 = 12,345B (4 chunks)
  let fsBig := mkVirtualFs [("bigA.dat", bigA), ("bigB.dat", bigB)]
  let rBig := simPair fsBig "bigA.dat" "bigB.dat"
  check "two multi-chunk (>10KB) files conserve all 22,845B across 7 chunks (seq 0..6)"
    (rBig.exitCode == some 0 &&
     rBig.logs == [(715, 22845, 7)] &&
     rBig.maxChunkSize == maxChunkBytes.toNat &&
     rBig.readReqs ==
       [("bigA.dat", 0, 4093), ("bigA.dat", 4093, 4093), ("bigA.dat", 8186, 4093),
        ("bigB.dat", 0, 4093), ("bigB.dat", 4093, 4093), ("bigB.dat", 8186, 4093),
        ("bigB.dat", 12279, 4093)] &&
     match collectCheckedStream rBig.emitted with
     | some (bs, 22845, 7) => bs == concatList bigA bigB
     | _ => false)

  -- 3. Exact slab boundaries: 4,093B (1 chunk) + 4,094B (2 chunks) and 8,186B (2 full chunks)
  let exact1 := repeatBytes 4093 [65]
  let plus1  := repeatBytes 4094 [66]
  let exact2 := repeatBytes 8186 [67]
  let fsBound := mkVirtualFs [("e1", exact1), ("p1", plus1), ("e2", exact2)]
  let rBound1 := simPair fsBound "e1" "p1"
  let rBound2 := simPair fsBound "e2" "e1"
  check "exact 4,093B / 4,094B / 8,186B slab boundaries transition with zero extra reads"
    (rBound1.exitCode == some 0 &&
     rBound1.logs == [(715, 8187, 3)] &&
     rBound1.readReqs == [("e1", 0, 4093), ("p1", 0, 4093), ("p1", 4093, 4093)] &&
     (match collectCheckedStream rBound1.emitted with
      | some (bs, 8187, 3) => bs == concatList exact1 plus1
      | _ => false) &&
     rBound2.exitCode == some 0 &&
     rBound2.logs == [(715, 12279, 3)] &&
     rBound2.readReqs == [("e2", 0, 4093), ("e2", 4093, 4093), ("e1", 0, 4093)] &&
     (match collectCheckedStream rBound2.emitted with
      | some (bs, 12279, 3) => bs == concatList exact2 exact1
      | _ => false))

  -- 4. Empty A + non-empty B (NO empty chunk emitted!)
  let fsEmptyA := mkVirtualFs [("empty", []), ("b.txt", smallB)]
  let rEmptyA := simPair fsEmptyA "empty" "b.txt"
  check "empty A + non-empty B emits NO empty chunk, starts B at off=0 with seq=0"
    (rEmptyA.exitCode == some 0 &&
     rEmptyA.logs == [(715, 6, 1)] &&
     rEmptyA.readReqs == [("empty", 0, 4093), ("b.txt", 0, 4093)] &&
     match collectCheckedStream rEmptyA.emitted with
     | some (bs, 6, 1) => bs == smallB
     | _ => false)

  -- 5. Non-empty A + empty B (NO empty chunk emitted!)
  let fsEmptyB := mkVirtualFs [("a.txt", smallA), ("empty", [])]
  let rEmptyB := simPair fsEmptyB "a.txt" "empty"
  check "non-empty A + empty B preserves A's (totBytes, seq) and emits eof(7,1)"
    (rEmptyB.exitCode == some 0 &&
     rEmptyB.logs == [(715, 7, 1)] &&
     rEmptyB.readReqs == [("a.txt", 0, 4093), ("empty", 0, 4093)] &&
     match collectCheckedStream rEmptyB.emitted with
     | some (bs, 7, 1) => bs == smallA
     | _ => false)

  -- 6. Both empty -> eof(0, 0), log(715, 0, 0), exit 0
  let fsBothEmpty := mkVirtualFs [("eA", []), ("eB", [])]
  let rBothEmpty := simPair fsBothEmpty "eA" "eB"
  check "both empty files emit [eof 0 0], log(715,0,0), exit 0"
    (rBothEmpty.exitCode == some 0 &&
     rBothEmpty.logs == [(715, 0, 0)] &&
     rBothEmpty.readReqs == [("eA", 0, 4093), ("eB", 0, 4093)] &&
     match collectCheckedStream rBothEmpty.emitted with
     | some (bs, 0, 0) => bs == []
     | _ => false)

  -- 7. Same file twice (both small and multi-chunk!)
  let rSameSmall := simPair fsSmall "a.txt" "a.txt"
  let rSameBig   := simPair fsBig "bigA.dat" "bigA.dat"
  check "same file twice (small & multi-chunk) doubles file content and chunk count cleanly"
    (rSameSmall.exitCode == some 0 &&
     rSameSmall.logs == [(715, 14, 2)] &&
     (match collectCheckedStream rSameSmall.emitted with
      | some (bs, 14, 2) => bs == concatList smallA smallA
      | _ => false) &&
     rSameBig.exitCode == some 0 &&
     rSameBig.logs == [(715, 21000, 6)] &&
     (match collectCheckedStream rSameBig.emitted with
      | some (bs, 21000, 6) => bs == concatList bigA bigA
      | _ => false))

  -- 8. Mid-read truncation on A returning got == 0 on second read -> switches to B preserving (totBytes, seq)
  let truncFs : String → UInt64 → UInt64 → FsResp := fun path off _ =>
    if path == "truncA" then
      if off == 0 then FsResp.okBytes 9000 0 (ByteArray.mk (toBytes "part1").toArray)
      else FsResp.okBytes 5 0 ByteArray.empty
    else if path == "b.txt" then
      FsResp.okBytes 6 0 (ByteArray.mk smallB.toArray)
    else FsResp.err errNoEnt
  let rTrunc := simPair truncFs "truncA" "b.txt"
  check "mid-read got==0 on A immediately starts B at off=0 preserving (totBytes=5, seq=1)"
    (rTrunc.exitCode == some 0 &&
     rTrunc.logs == [(715, 11, 2)] &&
     rTrunc.readReqs == [("truncA", 0, 4093), ("truncA", 5, 4093), ("b.txt", 0, 4093)] &&
     match collectCheckedStream rTrunc.emitted with
     | some (bs, 11, 2) => bs == concatList (toBytes "part1") smallB
     | _ => false)

  -- 9. FsResp.err errNoEnt on A (fails immediately before touching B)
  let rErrA := simPair fsSmall "missing.txt" "b.txt"
  check "FsResp.err errNoEnt on A emits [StreamMsg.err 2], logs (709,2,0), exits 2, never reads B"
    (rErrA.exitCode == some errNoEnt &&
     rErrA.logs == [(709, errNoEnt, 0)] &&
     rErrA.readReqs == [("missing.txt", 0, 4093)] &&
     match collectErrStream rErrA.emitted errNoEnt with
     | some (bs, 0) => bs == []
     | _ => false)

  -- 10. FsResp.err errNoEnt on B after partial (multi-chunk) A chunks
  let rErrB := simPair fsBig "bigA.dat" "missingB.txt"
  check "FsResp.err errNoEnt on B after 3 chunks of A emits chunks 0..2 then err 2, logs (709,2,0), exits 2"
    (rErrB.exitCode == some errNoEnt &&
     rErrB.logs == [(709, errNoEnt, 0)] &&
     rErrB.readReqs ==
       [("bigA.dat", 0, 4093), ("bigA.dat", 4093, 4093), ("bigA.dat", 8186, 4093),
        ("missingB.txt", 0, 4093)] &&
     match collectErrStream rErrB.emitted errNoEnt with
     | some (bs, 3) => bs == bigA
     | _ => false)

  -- 11. FsResp.err errAcces (13) on A and on B (permission denied fail-closed)
  let eaccesFs : String → UInt64 → UInt64 → FsResp := fun path off len =>
    if path == "secret.txt" then FsResp.err errAcces
    else fsSmall path off len
  let rAccA := simPair eaccesFs "secret.txt" "b.txt"
  let rAccB := simPair eaccesFs "a.txt" "secret.txt"
  check "FsResp.err errAcces (13) on either file emits StreamMsg.err 13, logs (709,13,0), exits 13"
    (rAccA.exitCode == some errAcces && rAccA.logs == [(709, errAcces, 0)] &&
     rAccB.exitCode == some errAcces && rAccB.logs == [(709, errAcces, 0)] &&
     (match collectErrStream rAccA.emitted errAcces with | some ([], 0) => true | _ => false) &&
     (match collectErrStream rAccB.emitted errAcces with | some (bs, 1) => bs == smallA | _ => false))

  -- 12. Downstream EPIPE (exit 32) on Phase A chunk, Phase B chunk, and eof send
  let rPipeA   := simPair fsBig "bigA.dat" "bigB.dat" (failStreamAt? := some 1)
  let rPipeB   := simPair fsBig "bigA.dat" "bigB.dat" (failStreamAt? := some 4)
  let rPipeEof := simPair fsSmall "a.txt" "b.txt" (failStreamAt? := some 2)
  check "downstream EPIPE exits errPipe (32) cleanly on Phase A chunk, Phase B chunk, and eof"
    (rPipeA.exitCode == some errPipe && rPipeA.logs == [] && rPipeA.emitted.length == 2 &&
     rPipeB.exitCode == some errPipe && rPipeB.logs == [] && rPipeB.emitted.length == 5 &&
     rPipeEof.exitCode == some errPipe && rPipeEof.logs == [] && rPipeEof.emitted.length == 3)

  -- 13. Fail-closed startup (exit errInval = 22): empty paths, non-.pair configs, bad init events
  let rEmpty1   := simPair fsSmall "" "b.txt"
  let rEmpty2   := simPair fsSmall "a.txt" ""
  let rEmpty12  := simPair fsSmall "" ""
  let rCfgFile  := driveConcat fsSmall (BridgeActorEvent.okCfg (StreamConfig.file "a.txt") 0)
  let rCfgPat   := driveConcat fsSmall (BridgeActorEvent.okCfg (StreamConfig.pattern "abc") 0)
  let rBadInit  := driveConcat fsSmall BridgeActorEvent.init
  let rBadWord  := driveConcat fsSmall (BridgeActorEvent.okWord 0)
  let rBadObj   := driveConcat fsSmall (BridgeActorEvent.okObj (StreamMsg.eof 0 0) 0)
  let rBadErr   := driveConcat fsSmall (BridgeActorEvent.err 1)
  let rBadRep   := driveConcat fsSmall (BridgeActorEvent.okReply (FsResp.okUnit 0) 0)
  check "fail-closed startup rejects empty paths, non-.pair configs, and bad init events with errInval (22)"
    (rEmpty1.exitCode == some errInval && rEmpty1.readReqs == [] && rEmpty1.emitted.isEmpty &&
     rEmpty2.exitCode == some errInval && rEmpty2.readReqs == [] && rEmpty2.emitted.isEmpty &&
     rEmpty12.exitCode == some errInval && rEmpty12.readReqs == [] && rEmpty12.emitted.isEmpty &&
     rCfgFile.exitCode == some errInval && rCfgFile.readReqs == [] && rCfgFile.emitted.isEmpty &&
     rCfgPat.exitCode == some errInval && rCfgPat.readReqs == [] && rCfgPat.emitted.isEmpty &&
     rBadInit.exitCode == some errInval && rBadInit.readReqs == [] && rBadInit.emitted.isEmpty &&
     rBadWord.exitCode == some errInval && rBadWord.readReqs == [] && rBadWord.emitted.isEmpty &&
     rBadObj.exitCode == some errInval && rBadObj.readReqs == [] && rBadObj.emitted.isEmpty &&
     rBadErr.exitCode == some errInval && rBadErr.readReqs == [] && rBadErr.emitted.isEmpty &&
     rBadRep.exitCode == some errInval && rBadRep.readReqs == [] && rBadRep.emitted.isEmpty)

  -- 14. Adversarial FS IPC errors (bad send ack -> 81, unexpected FsResp -> 82, bad recv -> 83)
  let rSendFailA := simPair fsSmall "a.txt" "b.txt" (failFsSendAt? := some 0)
  let rSendFailB := simPair fsSmall "a.txt" "b.txt" (failFsSendAt? := some 1)
  let rRecvFailA := simPair fsSmall "a.txt" "b.txt" (failFsRecvAt? := some 0)
  let rRecvFailB := simPair fsSmall "a.txt" "b.txt" (failFsRecvAt? := some 1)
  let badRespFsA : String → UInt64 → UInt64 → FsResp := fun _ _ _ => FsResp.okUnit 0
  let badRespFsB : String → UInt64 → UInt64 → FsResp := fun p o l =>
    if p == "a.txt" then fsSmall p o l else FsResp.okStat kindFile 10 0
  let rBadRepA := simPair badRespFsA "a.txt" "b.txt"
  let rBadRepB := simPair badRespFsB "a.txt" "b.txt"
  check "adversarial FS send/recv/reply failures fail closed with non-zero exits (81/82/83) on both phases"
    (rSendFailA.exitCode == some 81 && rSendFailB.exitCode == some 81 &&
     rRecvFailA.exitCode == some 83 && rRecvFailB.exitCode == some 83 &&
     rBadRepA.exitCode == some 82 && rBadRepB.exitCode == some 82)

  -- 15. Client-side path validation: 249B ok; 250B, traversal, slashes, backslash, control,
  --     and non-ASCII rejected upfront with errInval (22), 0 FS RPCs, 0 stream messages.
  let p249a := String.ofList (List.replicate 249 'a')
  let p249b := String.ofList (List.replicate 249 'b')
  let p250  := String.ofList (List.replicate 250 'c')
  let fs249 := mkVirtualFs [(p249a, smallA), (p249b, smallB)]
  let r249Ok := simPair fs249 p249a p249b
  let badPaths : List String :=
    [ p250, ".", "..", "./a.txt", "../a.txt", "sub/../a.txt", "sub/./a.txt",
      "/a.txt", "a.txt/", "sub//a.txt", "sub\\a.txt",
      "bad\nname", "bad\rname", "bad\tname", String.ofList ['a', Char.ofNat 0, 'b'],
      String.ofList ['a', Char.ofNat 127], "café.txt" ]
  let allBadPathA := badPaths.all fun p =>
    let r := simPair fsSmall p "b.txt"
    r.exitCode == some errInval && r.readReqs.isEmpty && r.emitted.isEmpty && r.logs.isEmpty
  let allBadPathB := badPaths.all fun p =>
    let r := simPair fsSmall "a.txt" p
    r.exitCode == some errInval && r.readReqs.isEmpty && r.emitted.isEmpty && r.logs.isEmpty
  check "client-side path validation (249B ok; 250B/traversal/control/backslash/non-ASCII -> exit 22, 0 RPCs)"
    (r249Ok.exitCode == some 0 && r249Ok.logs == [(715, 13, 2)] &&
     allBadPathA && allBadPathB)

  -- 16. Pre-addition >= 2^63 overflow & totalSize >= 2^63 fail closed with StreamMsg.err 22,
  --     log (709, 22, 0), exit 22 (both Phase A and Phase B).
  let u63Bit : UInt64 := (1 : UInt64) <<< 63
  let hugeSzFsA : String → UInt64 → UInt64 → FsResp := fun _ _ _ =>
    FsResp.okBytes u63Bit 0 (ByteArray.mk smallA.toArray)
  let hugeSzFsB : String → UInt64 → UInt64 → FsResp := fun path off len =>
    if path == "a.txt" then fsSmall path off len
    else FsResp.okBytes u63Bit 0 (ByteArray.mk smallB.toArray)
  let rHugeSzA := simPair hugeSzFsA "a.txt" "b.txt"
  let rHugeSzB := simPair hugeSzFsB "a.txt" "b.txt"
  -- Direct step-level sum-overflow test (`u63Bit - 3 + 7 >= 2^63` in off and totBytes on both phases)
  let sOverOffA := runFsConcatPair
    (ConcatState.waitFsRespA "a.txt" "b.txt" (u63Bit - 3) 0 1)
    (BridgeActorEvent.okReply (FsResp.okBytes (u63Bit - 1) 0 (ByteArray.mk smallA.toArray)) 0)
  let sOverTotA := runFsConcatPair
    (ConcatState.waitFsRespA "a.txt" "b.txt" 0 (u63Bit - 3) 1)
    (BridgeActorEvent.okReply (FsResp.okBytes (u63Bit - 1) 0 (ByteArray.mk smallA.toArray)) 0)
  let sOverOffB := runFsConcatPair
    (ConcatState.waitFsRespB "b.txt" (u63Bit - 3) 10 1)
    (BridgeActorEvent.okReply (FsResp.okBytes (u63Bit - 1) 0 (ByteArray.mk smallB.toArray)) 0)
  let sOverTotB := runFsConcatPair
    (ConcatState.waitFsRespB "b.txt" 0 (u63Bit - 3) 1)
    (BridgeActorEvent.okReply (FsResp.okBytes (u63Bit - 1) 0 (ByteArray.mk smallB.toArray)) 0)
  let isErrInvalStep : BridgeActorStep ConcatState → Bool
    | BridgeActorStep.sendStream 2 (StreamMsg.err 22) (ConcatState.waitErrSend 22) => true
    | _ => false
  let fiveE18 : UInt64 := 5000000000000000000
  check "adversarial >= 2^63 totalSize and off/totBytes sum overflow fail closed with errInval (22)"
    (rHugeSzA.exitCode == some errInval && rHugeSzA.logs == [(709, errInval, 0)] &&
     (match collectErrStream rHugeSzA.emitted errInval with | some ([], 0) => true | _ => false) &&
     rHugeSzB.exitCode == some errInval && rHugeSzB.logs == [(709, errInval, 0)] &&
     (match collectErrStream rHugeSzB.emitted errInval with | some (bs, 1) => bs == smallA | _ => false) &&
     isErrInvalStep sOverOffA && isErrInvalStep sOverTotA &&
     isErrInvalStep sOverOffB && isErrInvalStep sOverTotB &&
     u64AddChecked63 fiveE18 fiveE18 == none)

  IO.println "ALL IX-CONCAT TESTS PASSED!"

end IxOSTests.Util.ConcatTest
