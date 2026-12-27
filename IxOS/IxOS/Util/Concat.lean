import IxOS.Util.Common

/-!
# `IxOS.Util.Concat` — Pure-Ix Multi-File Pair Concatenation Source (`ix-concat`)

Provides the 100% pure-Ix, zero-`NatLib`, `Init`-only two-file FS-to-stream concatenation
source actor (`ix-concat`, capability profile `capStreamSrcPair`), together with machine-checked
soundness and end-to-end byte-conservation theorems (standard Lean axioms only):

- **Channel ABI (`BridgeActorStep` / `BridgeActorEvent`):**
  - `ch0`: `DirCap.reqChan` (`FsReq`, read-only capability)
  - `ch1`: `DirCap.respChan` (`FsResp`, delivered as `BridgeActorEvent.okReply` tag 4)
  - `ch2`: `StreamOut` (`StreamMsg`, emitted via `BridgeActorStep.sendStream` tag 9)
  - Startup config: `BridgeActorEvent.okCfg (StreamConfig.pair pathA pathB) _` (tag 5).
- **Execution flow:**
  1. Validates `StreamConfig.pair pathA pathB` with non-empty `pathA` and `pathB` (zero-`NatLib`
     byte-list check); fails closed with `exit errInval` (`22`) on any invalid startup event,
     non-`.pair` config, or empty path.
  2. **Phase 0 (`pathA`):** reads `pathA` in `maxChunkBytes` (4,093-byte) chunks via
     `DirCap.readReq pathA off maxChunkBytes`, emitting `StreamMsg.chunk seq data` with
     cumulative `(totBytes, seq)`. When `pathA` ends (`got == 0` or `¬ u64Lt off' totalSize`),
     immediately begins reading `pathB` at offset `0` without emitting an empty chunk and
     without resetting `(totBytes, seq)`.
  3. **Phase 1 (`pathB`):** reads `pathB` in `maxChunkBytes` chunks starting at offset `0`,
     continuing the exact cumulative `(totBytes, seq)` stream. When `pathB` ends, emits
     `StreamMsg.eof totBytes seq`, logs `tag=715 (totBytes, seq)`, and exits `0`.
  4. **Errors & backpressure:** on `FsResp.err e` in either phase, propagates
     `StreamMsg.err e` on `ch2`, logs `tag=709 (e, 0)`, and exits `e`. On downstream `EPIPE`
     (non-`okWord` after `sendStream 2` for chunk/eof), exits `errPipe` (`32`). On unexpected
     FS IPC events/replies, fails closed with a non-zero exit code (`81`/`82`/`83`).
- **Machine-checked theorems (standard Lean axioms only):**
  - `concatList_eq_append`, `concatList_nil_left`, `concatList_nil_right`, `concatList_length`
  - `runFsConcatPair_init_non_pair_file`, `runFsConcatPair_init_non_pair_pattern`,
    `runFsConcatPair_init_non_okCfg`, `runFsConcatPair_init_empty_first`,
    `runFsConcatPair_init_empty_second`, `runFsConcatPair_init_valid`
  - `runFsConcatPair_chunk_phaseA`, `runFsConcatPair_chunk_phaseB`
  - `runFsConcatPair_phaseA_empty_to_phaseB`, `runFsConcatPair_phaseA_done_to_phaseB`
  - `runFsConcatPair_phaseB_empty_to_eof`, `runFsConcatPair_phaseB_done_to_eof`,
    `runFsConcatPair_eof_log_exit`
  - `runFsConcatPair_err_phaseA`, `runFsConcatPair_err_phaseB`
  - `runFsConcatPair_epipe_phaseA`, `runFsConcatPair_epipe_phaseB`, `runFsConcatPair_epipe_eof`
  - `runFsConcatPair_read_bounded`
  - `runFsConcatPair_byte_conservation` (end-to-end multi-chunk byte & sequence conservation
    against `concatList a b = a ++ b` across arbitrary chunk splits and empty/non-empty files)
-/

set_option autoImplicit false

namespace IxOS.Util.Concat

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Constants & Pure Zero-`NatLib` Helpers -/

/-- POSIX `EPIPE` exit code when the downstream `StreamOut` channel closes early. -/
def errPipe : UInt64 := 32

/-- Maximum permitted relative path length (`maxSafeFsPathBytes = 249`). -/
def maxConcatPathBytes : UInt64 := maxSafeFsPathBytes

/-- Check whether a path string is empty via structural byte-list inspection (zero `NatLib`). -/
def isEmptyPath (path : String) : Bool :=
  match path.toByteArray.data.toList with
  | [] => true
  | _ :: _ => false

/-- Client-side relative path validation (`1..249` printable ASCII bytes, rejecting `.`/`..`,
leading/trailing `/`, `//`, `\`, control bytes, and non-ASCII `≥ 128`). -/
def validConcatPath (path : String) : Bool :=
  validRelPathBytes maxConcatPathBytes path.toByteArray.data.toList

/-- Pure tail-recursive byte-list concatenation specification (`concatList a b = a ++ b`). -/
def concatList (a b : List UInt8) : List UInt8 :=
  listApp a b

theorem isEmptyPath_empty : isEmptyPath "" = true := rfl

theorem isEmptyPath_eq_true_iff (path : String) :
    isEmptyPath path = true ↔ path.toByteArray.data.toList = [] := by
  unfold isEmptyPath
  cases path.toByteArray.data.toList <;> simp

theorem concatList_eq_append (a b : List UInt8) :
    concatList a b = a ++ b :=
  listApp_eq a b

theorem concatList_nil_left (b : List UInt8) : concatList [] b = b := by
  simp [concatList_eq_append]

theorem concatList_nil_right (a : List UInt8) : concatList a [] = a := by
  simp [concatList_eq_append]

theorem concatList_length (a b : List UInt8) :
    (concatList a b).length = a.length + b.length := by
  simp [concatList_eq_append, List.length_append]

/-! ## 2. Pure-Ix Actor State Machine & Driver (`runFsConcatPair`) -/

/-- State machine for `runFsConcatPair`.
Constructor 0 (`init`) is nullary (`ctor0Word 0 = 1`), matching `ixos_actor_entry`'s startup
state word. -/
inductive ConcatState where
  | init
  | waitFsSendA    (pathA pathB : String) (off totBytes seq : UInt64)
  | waitFsRespA    (pathA pathB : String) (off totBytes seq : UInt64)
  | waitChunkSendA (pathA pathB : String) (off totBytes seq : UInt64) (more : Bool)
  | waitFsSendB    (pathB : String) (off totBytes seq : UInt64)
  | waitFsRespB    (pathB : String) (off totBytes seq : UInt64)
  | waitChunkSendB (pathB : String) (off totBytes seq : UInt64) (more : Bool)
  | waitEofSend    (totBytes seq : UInt64)
  | waitErrSend    (errno : UInt64)
  | done           (code : UInt64)

/-- Pure-Ix **Two-File Concatenation FS → Stream Source** actor driver (`ix-concat`,
`capStreamSrcPair`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`),
  `ch2` = `StreamOut` (`StreamMsg`).
- Starts on `BridgeActorEvent.okCfg (StreamConfig.pair pathA pathB) _` with non-empty
  `pathA` and `pathB`; fails closed with `errInval` (`22`) on any other event or empty path.
- Streams all chunks of `pathA` followed seamlessly by all chunks of `pathB` with cumulative
  `(totBytes, seq)`, emits `StreamMsg.eof totBytes seq`, logs `tag=715 (totBytes, seq)`, and
  exits `0`.
- On `FsResp.err e` in either phase, emits `StreamMsg.err e`, logs `tag=709 (e, 0)`, and
  exits `e`. Exits `errPipe` (`32`) on downstream `EPIPE`. -/
def runFsConcatPair (st : ConcatState) (ev : BridgeActorEvent) :
    BridgeActorStep ConcatState :=
  match st with
  | ConcatState.init =>
    match ev with
    | BridgeActorEvent.okCfg (StreamConfig.pair pathA pathB) _ =>
      if !validConcatPath pathA || !validConcatPath pathB then
        BridgeActorStep.exit errInval
      else
        BridgeActorStep.sendFs 0 (DirCap.readReq pathA 0 maxChunkBytes)
          (ConcatState.waitFsSendA pathA pathB 0 0 0)
    | _ => BridgeActorStep.exit errInval
  | ConcatState.waitFsSendA pathA pathB off totBytes seq =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (ConcatState.waitFsRespA pathA pathB off totBytes seq)
    | _ => BridgeActorStep.exit 81
  | ConcatState.waitFsRespA pathA pathB off totBytes seq =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okBytes totalSize _ data =>
        let got := byteArrayLenU64 data
        if u64Eq got 0 then
          BridgeActorStep.sendFs 0 (DirCap.readReq pathB 0 maxChunkBytes)
            (ConcatState.waitFsSendB pathB 0 totBytes seq)
        else
          match u64AddChecked63 off got, u64AddChecked63 totBytes got with
          | some off', some totBytes' =>
            if !u64Fits63 totalSize then
              BridgeActorStep.sendStream 2 (StreamMsg.err errInval) (ConcatState.waitErrSend errInval)
            else
              let seq' := seq + 1
              let more := u64Lt off' totalSize
              BridgeActorStep.sendStream 2 (StreamMsg.chunk seq data)
                (ConcatState.waitChunkSendA pathA pathB off' totBytes' seq' more)
          | _, _ =>
            BridgeActorStep.sendStream 2 (StreamMsg.err errInval) (ConcatState.waitErrSend errInval)
      | FsResp.err e =>
        BridgeActorStep.sendStream 2 (StreamMsg.err e) (ConcatState.waitErrSend e)
      | _ => BridgeActorStep.exit 82
    | _ => BridgeActorStep.exit 83
  | ConcatState.waitChunkSendA pathA pathB off totBytes seq more =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      if more then
        BridgeActorStep.sendFs 0 (DirCap.readReq pathA off maxChunkBytes)
          (ConcatState.waitFsSendA pathA pathB off totBytes seq)
      else
        BridgeActorStep.sendFs 0 (DirCap.readReq pathB 0 maxChunkBytes)
          (ConcatState.waitFsSendB pathB 0 totBytes seq)
    | _ => BridgeActorStep.exit errPipe
  | ConcatState.waitFsSendB pathB off totBytes seq =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (ConcatState.waitFsRespB pathB off totBytes seq)
    | _ => BridgeActorStep.exit 81
  | ConcatState.waitFsRespB pathB off totBytes seq =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okBytes totalSize _ data =>
        let got := byteArrayLenU64 data
        if u64Eq got 0 then
          BridgeActorStep.sendStream 2 (StreamMsg.eof totBytes seq)
            (ConcatState.waitEofSend totBytes seq)
        else
          match u64AddChecked63 off got, u64AddChecked63 totBytes got with
          | some off', some totBytes' =>
            if !u64Fits63 totalSize then
              BridgeActorStep.sendStream 2 (StreamMsg.err errInval) (ConcatState.waitErrSend errInval)
            else
              let seq' := seq + 1
              let more := u64Lt off' totalSize
              BridgeActorStep.sendStream 2 (StreamMsg.chunk seq data)
                (ConcatState.waitChunkSendB pathB off' totBytes' seq' more)
          | _, _ =>
            BridgeActorStep.sendStream 2 (StreamMsg.err errInval) (ConcatState.waitErrSend errInval)
      | FsResp.err e =>
        BridgeActorStep.sendStream 2 (StreamMsg.err e) (ConcatState.waitErrSend e)
      | _ => BridgeActorStep.exit 82
    | _ => BridgeActorStep.exit 83
  | ConcatState.waitChunkSendB pathB off totBytes seq more =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      if more then
        BridgeActorStep.sendFs 0 (DirCap.readReq pathB off maxChunkBytes)
          (ConcatState.waitFsSendB pathB off totBytes seq)
      else
        BridgeActorStep.sendStream 2 (StreamMsg.eof totBytes seq)
          (ConcatState.waitEofSend totBytes seq)
    | _ => BridgeActorStep.exit errPipe
  | ConcatState.waitEofSend totBytes seq =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.log 715 totBytes seq (ConcatState.done 0)
    | _ => BridgeActorStep.exit errPipe
  | ConcatState.waitErrSend e =>
    BridgeActorStep.log 709 e 0 (ConcatState.done e)
  | ConcatState.done code =>
    BridgeActorStep.exit code

/-! ## 3. Single-Step Actor Soundness Theorems -/

/-- Fail-closed startup: `StreamConfig.file` is rejected with `errInval` (`22`). -/
theorem runFsConcatPair_init_non_pair_file (path : String) (info : UInt64) :
    runFsConcatPair ConcatState.init (BridgeActorEvent.okCfg (StreamConfig.file path) info) =
    BridgeActorStep.exit errInval := rfl

/-- Fail-closed startup: `StreamConfig.pattern` is rejected with `errInval` (`22`). -/
theorem runFsConcatPair_init_non_pair_pattern (needle : String) (info : UInt64) :
    runFsConcatPair ConcatState.init (BridgeActorEvent.okCfg (StreamConfig.pattern needle) info) =
    BridgeActorStep.exit errInval := rfl

/-- Fail-closed startup: any non-`okCfg` startup event is rejected with `errInval` (`22`). -/
theorem runFsConcatPair_init_non_okCfg (ev : BridgeActorEvent)
    (h : ∀ cfg info, ev ≠ BridgeActorEvent.okCfg cfg info) :
    runFsConcatPair ConcatState.init ev = BridgeActorStep.exit errInval := by
  cases ev with
  | okCfg cfg info => exact absurd rfl (h cfg info)
  | init | okWord _ | okObj _ _ | err _ | okReply _ _ => rfl

private theorem u64AddChecked63_eq_some_of_lt (a b : UInt64)
    (hsum : a.toNat + b.toNat < 2 ^ 63) :
    u64AddChecked63 a b = some (a + b) := by
  unfold u64AddChecked63
  have hfa : u64Fits63 a = true := (u64Fits63_iff a).mpr (by omega)
  have hfb : u64Fits63 b = true := (u64Fits63_iff b).mpr (by omega)
  have hmax : maxU63.toNat = 2 ^ 63 - 1 := by decide
  have hle : a ≤ maxU63 := UInt64.le_iff_toNat_le.mpr (by omega)
  have hsub : (maxU63 - a).toNat = maxU63.toNat - a.toNat := UInt64.toNat_sub_of_le maxU63 a hle
  have hlt : u64Lt (maxU63 - a) b = false := by
    rw [u64Lt_eq_decide (by omega) (by omega), hsub, hmax]
    exact decide_eq_false (by omega)
  simp [hfa, hfb, hlt]

/-- Fail-closed startup: empty `pathA` is rejected with `errInval` (`22`). -/
theorem runFsConcatPair_init_empty_first (pathA pathB : String) (info : UInt64)
    (h : isEmptyPath pathA = true) :
    runFsConcatPair ConcatState.init (BridgeActorEvent.okCfg (StreamConfig.pair pathA pathB) info) =
    BridgeActorStep.exit errInval := by
  have hnil := (isEmptyPath_eq_true_iff pathA).mp h
  simp [runFsConcatPair, validConcatPath, hnil, validRelPathBytes]

/-- Fail-closed startup: empty `pathB` is rejected with `errInval` (`22`). -/
theorem runFsConcatPair_init_empty_second (pathA pathB : String) (info : UInt64)
    (h : isEmptyPath pathB = true) :
    runFsConcatPair ConcatState.init (BridgeActorEvent.okCfg (StreamConfig.pair pathA pathB) info) =
    BridgeActorStep.exit errInval := by
  have hnil := (isEmptyPath_eq_true_iff pathB).mp h
  simp [runFsConcatPair, validConcatPath, hnil, validRelPathBytes]

/-- Fail-closed startup: any invalid path (traversal, leading/trailing `/`, `//`, `\`, control
bytes, non-ASCII `≥ 128`, or `> 249B`) is rejected with `errInval` (`22`) and zero FS RPCs. -/
theorem runFsConcatPair_init_invalid_path (pathA pathB : String) (info : UInt64)
    (h : validConcatPath pathA = false ∨ validConcatPath pathB = false) :
    runFsConcatPair ConcatState.init (BridgeActorEvent.okCfg (StreamConfig.pair pathA pathB) info) =
    BridgeActorStep.exit errInval := by
  rcases h with ha | hb
  · simp [runFsConcatPair, ha]
  · simp [runFsConcatPair, hb]

/-- Valid startup: valid `(pathA, pathB)` immediately issues `readReq pathA 0 maxChunkBytes`. -/
theorem runFsConcatPair_init_valid (pathA pathB : String) (info : UInt64)
    (hA : validConcatPath pathA = true) (hB : validConcatPath pathB = true) :
    runFsConcatPair ConcatState.init (BridgeActorEvent.okCfg (StreamConfig.pair pathA pathB) info) =
    BridgeActorStep.sendFs 0 (DirCap.readReq pathA 0 maxChunkBytes)
      (ConcatState.waitFsSendA pathA pathB 0 0 0) := by
  simp [runFsConcatPair, hA, hB]

/-- Phase 0 chunk emission: non-empty `FsResp.okBytes` within `< 2^63` emits
`StreamMsg.chunk seq data`, advances `off` and `totBytes` by `got = byteArrayLenU64 data`,
and advances `seq` by `1`. -/
theorem runFsConcatPair_chunk_phaseA
    (pathA pathB : String) (off totBytes seq totalSize mtime info : UInt64) (data : ByteArray)
    (hNonZero : u64Eq (byteArrayLenU64 data) 0 = false)
    (hOff : off.toNat + (byteArrayLenU64 data).toNat < 2 ^ 63)
    (hTot : totBytes.toNat + (byteArrayLenU64 data).toNat < 2 ^ 63)
    (hSz : totalSize.toNat < 2 ^ 63) :
    runFsConcatPair (ConcatState.waitFsRespA pathA pathB off totBytes seq)
      (BridgeActorEvent.okReply (FsResp.okBytes totalSize mtime data) info) =
    BridgeActorStep.sendStream 2 (StreamMsg.chunk seq data)
      (ConcatState.waitChunkSendA pathA pathB
        (off + byteArrayLenU64 data)
        (totBytes + byteArrayLenU64 data)
        (seq + 1)
        (u64Lt (off + byteArrayLenU64 data) totalSize)) := by
  have hfit : u64Fits63 totalSize = true := (u64Fits63_iff totalSize).mpr hSz
  simp [runFsConcatPair, hNonZero, u64AddChecked63_eq_some_of_lt off _ hOff,
    u64AddChecked63_eq_some_of_lt totBytes _ hTot, hfit]

/-- Phase 1 chunk emission: non-empty `FsResp.okBytes` within `< 2^63` emits
`StreamMsg.chunk seq data`, advances `off` and `totBytes` by `got = byteArrayLenU64 data`,
and advances `seq` by `1`. -/
theorem runFsConcatPair_chunk_phaseB
    (pathB : String) (off totBytes seq totalSize mtime info : UInt64) (data : ByteArray)
    (hNonZero : u64Eq (byteArrayLenU64 data) 0 = false)
    (hOff : off.toNat + (byteArrayLenU64 data).toNat < 2 ^ 63)
    (hTot : totBytes.toNat + (byteArrayLenU64 data).toNat < 2 ^ 63)
    (hSz : totalSize.toNat < 2 ^ 63) :
    runFsConcatPair (ConcatState.waitFsRespB pathB off totBytes seq)
      (BridgeActorEvent.okReply (FsResp.okBytes totalSize mtime data) info) =
    BridgeActorStep.sendStream 2 (StreamMsg.chunk seq data)
      (ConcatState.waitChunkSendB pathB
        (off + byteArrayLenU64 data)
        (totBytes + byteArrayLenU64 data)
        (seq + 1)
        (u64Lt (off + byteArrayLenU64 data) totalSize)) := by
  have hfit : u64Fits63 totalSize = true := (u64Fits63_iff totalSize).mpr hSz
  simp [runFsConcatPair, hNonZero, u64AddChecked63_eq_some_of_lt off _ hOff,
    u64AddChecked63_eq_some_of_lt totBytes _ hTot, hfit]

/-- **63-bit overflow fail-closed guarantee on both phases:** on a non-empty chunk, if
`off + got ≥ 2^63`, `totBytes + got ≥ 2^63`, or `totalSize ≥ 2^63`, `runFsConcatPair` fails
closed with `StreamMsg.err errInval` -> `log 709 errInval 0` -> `exit errInval` (`22`). -/
theorem runFsConcatPair_u63_overflow_fails_closed
    (pathA pathB : String) (off totBytes seq totalSize mtime info : UInt64) (data : ByteArray)
    (hNonZero : u64Eq (byteArrayLenU64 data) 0 = false)
    (hOver : 2 ^ 63 ≤ off.toNat + (byteArrayLenU64 data).toNat ∨
             2 ^ 63 ≤ totBytes.toNat + (byteArrayLenU64 data).toNat ∨
             2 ^ 63 ≤ totalSize.toNat) :
    runFsConcatPair (ConcatState.waitFsRespA pathA pathB off totBytes seq)
      (BridgeActorEvent.okReply (FsResp.okBytes totalSize mtime data) info) =
      BridgeActorStep.sendStream 2 (StreamMsg.err errInval) (ConcatState.waitErrSend errInval) ∧
    runFsConcatPair (ConcatState.waitFsRespB pathB off totBytes seq)
      (BridgeActorEvent.okReply (FsResp.okBytes totalSize mtime data) info) =
      BridgeActorStep.sendStream 2 (StreamMsg.err errInval) (ConcatState.waitErrSend errInval) := by
  have hfitF : 2 ^ 63 ≤ totalSize.toNat → u64Fits63 totalSize = false := by
    intro hge
    cases hf : u64Fits63 totalSize with
    | false => rfl
    | true => have := (u64Fits63_iff totalSize).mp hf; omega
  constructor
  · dsimp only [runFsConcatPair]
    simp only [hNonZero, Bool.false_eq_true, ↓reduceIte]
    rcases hOver with h1 | h2 | h3
    · rw [u64AddChecked63_eq_none_of_ge off _ h1]
    · rw [u64AddChecked63_eq_none_of_ge totBytes _ h2]
      cases u64AddChecked63 off _ <;> rfl
    · cases u64AddChecked63 off _ <;> cases u64AddChecked63 totBytes _ <;>
        simp [hfitF h3]
  · dsimp only [runFsConcatPair]
    simp only [hNonZero, Bool.false_eq_true, ↓reduceIte]
    rcases hOver with h1 | h2 | h3
    · rw [u64AddChecked63_eq_none_of_ge off _ h1]
    · rw [u64AddChecked63_eq_none_of_ge totBytes _ h2]
      cases u64AddChecked63 off _ <;> rfl
    · cases u64AddChecked63 off _ <;> cases u64AddChecked63 totBytes _ <;>
        simp [hfitF h3]

/-- Phase 0 → Phase 1 transition on `got == 0`: emits NO empty chunk and immediately issues
`readReq pathB 0 maxChunkBytes` preserving cumulative `(totBytes, seq)`. -/
theorem runFsConcatPair_phaseA_empty_to_phaseB
    (pathA pathB : String) (off totBytes seq totalSize mtime info : UInt64) (data : ByteArray)
    (hZero : u64Eq (byteArrayLenU64 data) 0 = true) :
    runFsConcatPair (ConcatState.waitFsRespA pathA pathB off totBytes seq)
      (BridgeActorEvent.okReply (FsResp.okBytes totalSize mtime data) info) =
    BridgeActorStep.sendFs 0 (DirCap.readReq pathB 0 maxChunkBytes)
      (ConcatState.waitFsSendB pathB 0 totBytes seq) := by
  simp [runFsConcatPair, hZero]

/-- Phase 0 → Phase 1 transition after the final chunk of `pathA` (`more = false`):
immediately issues `readReq pathB 0 maxChunkBytes` preserving cumulative `(totBytes, seq)`. -/
theorem runFsConcatPair_phaseA_done_to_phaseB
    (pathA pathB : String) (off totBytes seq w : UInt64) :
    runFsConcatPair (ConcatState.waitChunkSendA pathA pathB off totBytes seq false)
      (BridgeActorEvent.okWord w) =
    BridgeActorStep.sendFs 0 (DirCap.readReq pathB 0 maxChunkBytes)
      (ConcatState.waitFsSendB pathB 0 totBytes seq) := rfl

/-- Phase 1 completion on `got == 0`: emits `StreamMsg.eof totBytes seq`. -/
theorem runFsConcatPair_phaseB_empty_to_eof
    (pathB : String) (off totBytes seq totalSize mtime info : UInt64) (data : ByteArray)
    (hZero : u64Eq (byteArrayLenU64 data) 0 = true) :
    runFsConcatPair (ConcatState.waitFsRespB pathB off totBytes seq)
      (BridgeActorEvent.okReply (FsResp.okBytes totalSize mtime data) info) =
    BridgeActorStep.sendStream 2 (StreamMsg.eof totBytes seq)
      (ConcatState.waitEofSend totBytes seq) := by
  simp [runFsConcatPair, hZero]

/-- Phase 1 completion after the final chunk of `pathB` (`more = false`):
emits `StreamMsg.eof totBytes seq`. -/
theorem runFsConcatPair_phaseB_done_to_eof
    (pathB : String) (off totBytes seq w : UInt64) :
    runFsConcatPair (ConcatState.waitChunkSendB pathB off totBytes seq false)
      (BridgeActorEvent.okWord w) =
    BridgeActorStep.sendStream 2 (StreamMsg.eof totBytes seq)
      (ConcatState.waitEofSend totBytes seq) := rfl

/-- Completion epilogue: after `eof` ack, logs `tag=715 (totBytes, seq)` and exits `0`. -/
theorem runFsConcatPair_eof_log_exit
    (totBytes seq w : UInt64) (evAfterLog : BridgeActorEvent) :
    runFsConcatPair (ConcatState.waitEofSend totBytes seq) (BridgeActorEvent.okWord w) =
      BridgeActorStep.log 715 totBytes seq (ConcatState.done 0) ∧
    runFsConcatPair (ConcatState.done 0) evAfterLog =
      BridgeActorStep.exit 0 := ⟨rfl, rfl⟩

/-- Error propagation on Phase 0 (`pathA`): `FsResp.err e` emits `StreamMsg.err e`, logs
`tag=709 (e, 0)`, and exits `e`. -/
theorem runFsConcatPair_err_phaseA
    (pathA pathB : String) (off totBytes seq e info : UInt64)
    (evAfterSend evAfterLog : BridgeActorEvent) :
    runFsConcatPair (ConcatState.waitFsRespA pathA pathB off totBytes seq)
      (BridgeActorEvent.okReply (FsResp.err e) info) =
      BridgeActorStep.sendStream 2 (StreamMsg.err e) (ConcatState.waitErrSend e) ∧
    runFsConcatPair (ConcatState.waitErrSend e) evAfterSend =
      BridgeActorStep.log 709 e 0 (ConcatState.done e) ∧
    runFsConcatPair (ConcatState.done e) evAfterLog =
      BridgeActorStep.exit e := ⟨rfl, rfl, rfl⟩

/-- Error propagation on Phase 1 (`pathB`): `FsResp.err e` emits `StreamMsg.err e`, logs
`tag=709 (e, 0)`, and exits `e`. -/
theorem runFsConcatPair_err_phaseB
    (pathB : String) (off totBytes seq e info : UInt64)
    (evAfterSend evAfterLog : BridgeActorEvent) :
    runFsConcatPair (ConcatState.waitFsRespB pathB off totBytes seq)
      (BridgeActorEvent.okReply (FsResp.err e) info) =
      BridgeActorStep.sendStream 2 (StreamMsg.err e) (ConcatState.waitErrSend e) ∧
    runFsConcatPair (ConcatState.waitErrSend e) evAfterSend =
      BridgeActorStep.log 709 e 0 (ConcatState.done e) ∧
    runFsConcatPair (ConcatState.done e) evAfterLog =
      BridgeActorStep.exit e := ⟨rfl, rfl, rfl⟩

/-- Downstream `EPIPE` on Phase 0 chunk send: any non-`okWord` event exits `errPipe` (`32`). -/
theorem runFsConcatPair_epipe_phaseA
    (pathA pathB : String) (off totBytes seq : UInt64) (more : Bool) (ev : BridgeActorEvent)
    (h : ∀ w, ev ≠ BridgeActorEvent.okWord w) :
    runFsConcatPair (ConcatState.waitChunkSendA pathA pathB off totBytes seq more) ev =
    BridgeActorStep.exit errPipe := by
  cases ev with
  | okWord w => exact absurd rfl (h w)
  | init | okObj _ _ | err _ | okReply _ _ | okCfg _ _ => rfl

/-- Downstream `EPIPE` on Phase 1 chunk send: any non-`okWord` event exits `errPipe` (`32`). -/
theorem runFsConcatPair_epipe_phaseB
    (pathB : String) (off totBytes seq : UInt64) (more : Bool) (ev : BridgeActorEvent)
    (h : ∀ w, ev ≠ BridgeActorEvent.okWord w) :
    runFsConcatPair (ConcatState.waitChunkSendB pathB off totBytes seq more) ev =
    BridgeActorStep.exit errPipe := by
  cases ev with
  | okWord w => exact absurd rfl (h w)
  | init | okObj _ _ | err _ | okReply _ _ | okCfg _ _ => rfl

/-- Downstream `EPIPE` on `eof` send: any non-`okWord` event exits `errPipe` (`32`). -/
theorem runFsConcatPair_epipe_eof
    (totBytes seq : UInt64) (ev : BridgeActorEvent)
    (h : ∀ w, ev ≠ BridgeActorEvent.okWord w) :
    runFsConcatPair (ConcatState.waitEofSend totBytes seq) ev =
    BridgeActorStep.exit errPipe := by
  cases ev with
  | okWord w => exact absurd rfl (h w)
  | init | okObj _ _ | err _ | okReply _ _ | okCfg _ _ => rfl

/-- Slab-read bound: every `FsReq` sent by `runFsConcatPair` goes to `ch0` and requests at most
`maxChunkBytes` (`4,093`) bytes. -/
theorem runFsConcatPair_read_bounded
    (st : ConcatState) (ev : BridgeActorEvent) (ch : UInt64) (req : FsReq) (next : ConcatState)
    (h : runFsConcatPair st ev = BridgeActorStep.sendFs ch req next) :
    ch = 0 ∧ ∃ path off, req = DirCap.readReq path off maxChunkBytes := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | pair pathA pathB =>
        simp only [runFsConcatPair] at h
        split at h
        · cases h
        · cases h; exact ⟨rfl, pathA, 0, rfl⟩
      | file _ | pattern _ => cases h
    | init | okWord _ | okObj _ _ | err _ | okReply _ _ => cases h
  | waitFsSendA pathA pathB off totBytes seq =>
    cases ev <;> cases h
  | waitFsRespA pathA pathB off totBytes seq =>
    cases ev with
    | okReply r info =>
      cases r with
      | okBytes totalSize mtime data =>
        simp only [runFsConcatPair] at h
        split at h
        · cases h; exact ⟨rfl, pathB, 0, rfl⟩
        · cases h1 : u64AddChecked63 off (byteArrayLenU64 data) <;>
          cases h2 : u64AddChecked63 totBytes (byteArrayLenU64 data) <;>
          simp only [h1, h2] at h
          · cases h
          · cases h
          · cases h
          · split at h <;> cases h
      | okStat _ _ _ | okWrite _ | okUnit _ | okSubdir _ _ | err _ => cases h
    | init | okWord _ | okObj _ _ | err _ | okCfg _ _ => cases h
  | waitChunkSendA pathA pathB off totBytes seq more =>
    cases ev with
    | okWord w =>
      cases more
      · cases h; exact ⟨rfl, pathB, 0, rfl⟩
      · cases h; exact ⟨rfl, pathA, off, rfl⟩
    | init | okObj _ _ | err _ | okReply _ _ | okCfg _ _ => cases h
  | waitFsSendB pathB off totBytes seq =>
    cases ev <;> cases h
  | waitFsRespB pathB off totBytes seq =>
    cases ev with
    | okReply r info =>
      cases r with
      | okBytes totalSize mtime data =>
        simp only [runFsConcatPair] at h
        split at h
        · cases h
        · cases h1 : u64AddChecked63 off (byteArrayLenU64 data) <;>
          cases h2 : u64AddChecked63 totBytes (byteArrayLenU64 data) <;>
          simp only [h1, h2] at h
          · cases h
          · cases h
          · cases h
          · split at h <;> cases h
      | okStat _ _ _ | okWrite _ | okUnit _ | okSubdir _ _ | err _ => cases h
    | init | okWord _ | okObj _ _ | err _ | okCfg _ _ => cases h
  | waitChunkSendB pathB off totBytes seq more =>
    cases ev with
    | okWord w =>
      cases more
      · cases h
      · cases h; exact ⟨rfl, pathB, off, rfl⟩
    | init | okObj _ _ | err _ | okReply _ _ | okCfg _ _ => cases h
  | waitEofSend totBytes seq =>
    cases ev <;> cases h
  | waitErrSend e =>
    cases h
  | done code =>
    cases h

/-! ## 4. End-to-End Multi-Chunk Byte Conservation Against `concatList` -/

/-- Flatten a list of `ByteArray` chunks into a single byte list (specification only). -/
def flattenChunks : List ByteArray → List UInt8
  | [] => []
  | c :: rest => c.data.toList ++ flattenChunks rest

/-- Build consecutive `StreamMsg.chunk` messages starting at `seq` (specification only). -/
def mkChunkMsgs (seq : UInt64) : List ByteArray → List StreamMsg
  | [] => []
  | c :: rest => StreamMsg.chunk seq c :: mkChunkMsgs (seq + 1) rest

/-- Expected full stream output for concatenating `chunksA` followed by `chunksB`
(specification only). -/
def mkConcatMsgs (chunksA chunksB : List ByteArray) : List StreamMsg :=
  let totBytes := UInt64.ofNat (concatList (flattenChunks chunksA) (flattenChunks chunksB)).length
  let totChunks := UInt64.ofNat (chunksA.length + chunksB.length)
  mkChunkMsgs 0 (chunksA ++ chunksB) ++ [StreamMsg.eof totBytes totChunks]

/-- Extract the concatenated payload bytes carried by all `StreamMsg.chunk` messages
(specification only). -/
def streamMsgBytes : List StreamMsg → List UInt8
  | [] => []
  | StreamMsg.chunk _ data :: rest => data.data.toList ++ streamMsgBytes rest
  | StreamMsg.eof _ _ :: rest => streamMsgBytes rest
  | StreamMsg.err _ :: rest => streamMsgBytes rest

/-- Read-oracle invariant for a non-empty chunk chain of `path` starting at `off` within a file
of size `totalSize`: every chunk is non-empty and returned by `fs path off` at its exact
cumulative offset. -/
def ChunkChain (fs : String → UInt64 → FsResp) (path : String) (totalSize off : UInt64) :
    List ByteArray → Prop
  | [] => True
  | c :: rest =>
    c.data.toList ≠ [] ∧
    (∃ mtime, fs path off = FsResp.okBytes totalSize mtime c) ∧
    ChunkChain fs path totalSize (off + byteArrayLenU64 c) rest

/-- Read-oracle invariant for a file `path` backed by `chunks` (either empty file returning 0 bytes
at offset 0, or a non-empty `ChunkChain` starting at offset 0 with `totalSize = len(flattenChunks)`). -/
def ChunkOracle (fs : String → UInt64 → FsResp) (path : String) (chunks : List ByteArray) : Prop :=
  match chunks with
  | [] => ∃ mtime, fs path 0 = FsResp.okBytes 0 mtime ByteArray.empty
  | c :: rest =>
    ChunkChain fs path (UInt64.ofNat (flattenChunks (c :: rest)).length) 0 (c :: rest)

/-- Faithful small-step operational trace of the shipped `runFsConcatPair` actor against a virtual
FS read oracle `fs : String → UInt64 → FsResp`. Every constructor performs exactly one step of
`runFsConcatPair` matching `tender.c` `ixos_actor_entry`. -/
inductive ConcatTrace (fs : String → UInt64 → FsResp) :
    ConcatState → BridgeActorEvent → Option FsResp →
    List StreamMsg → List (UInt64 × UInt64 × UInt64) → UInt64 → Prop where
  | exit {st ev pend code} :
      runFsConcatPair st ev = BridgeActorStep.exit code →
      ConcatTrace fs st ev pend [] [] code
  | log {st ev pend tag v0 v1 next msgs logs code} :
      runFsConcatPair st ev = BridgeActorStep.log tag v0 v1 next →
      ConcatTrace fs next BridgeActorEvent.init pend msgs logs code →
      ConcatTrace fs st ev pend msgs ((tag, v0, v1) :: logs) code
  | sendFs {st ev pend path off len next msgs logs code} :
      runFsConcatPair st ev = BridgeActorStep.sendFs 0 (FsReq.read path off len) next →
      ConcatTrace fs next (BridgeActorEvent.okWord 0) (some (fs path off)) msgs logs code →
      ConcatTrace fs st ev pend msgs logs code
  | recvFs {st ev rep next msgs logs code} :
      runFsConcatPair st ev = BridgeActorStep.recv 1 next →
      ConcatTrace fs next (BridgeActorEvent.okReply rep 0) none msgs logs code →
      ConcatTrace fs st ev (some rep) msgs logs code
  | sendStream {st ev pend msg next msgs logs code} :
      runFsConcatPair st ev = BridgeActorStep.sendStream 2 msg next →
      ConcatTrace fs next (BridgeActorEvent.okWord 0) pend msgs logs code →
      ConcatTrace fs st ev pend (msg :: msgs) logs code

private theorem u64Eq_zero_iff (a : UInt64) : u64Eq a 0 = true ↔ a = 0 := by
  unfold u64Eq
  have hxor : a ^^^ (0 : UInt64) = a := by simp
  rw [hxor]
  cases h : a.toNat with
  | zero =>
    have ha : a = 0 := UInt64.toNat_inj.mp h
    simp [ha]
  | succ _ =>
    have ha : a ≠ 0 := fun hz => by subst hz; simp at h
    simp [ha]

private theorem u64Eq_zero_false_of_ne {a : UInt64} (h : a ≠ 0) : u64Eq a 0 = false := by
  cases heq : u64Eq a 0 with
  | false => rfl
  | true => exact absurd ((u64Eq_zero_iff a).mp heq) h

private theorem byteArrayLenU64_go_eq (acc : UInt64) (xs : List UInt8) :
    acc + UInt64.ofNat xs.length = byteArrayLenU64.go acc xs := by
  induction xs generalizing acc with
  | nil => simp [byteArrayLenU64.go]
  | cons _ rest ih =>
    simp only [byteArrayLenU64.go, List.length_cons]
    rw [← ih (acc + 1)]
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add]
    omega

private theorem byteArrayLenU64_ofNat (data : ByteArray) :
    UInt64.ofNat data.data.toList.length = byteArrayLenU64 data := by
  unfold byteArrayLenU64
  simpa using byteArrayLenU64_go_eq 0 data.data.toList

private theorem flattenChunks_append (cs1 cs2 : List ByteArray) :
    flattenChunks cs1 ++ flattenChunks cs2 = flattenChunks (cs1 ++ cs2) := by
  induction cs1 with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.cons_append, flattenChunks, List.append_assoc, ih]

private theorem streamMsgBytes_append (m1 m2 : List StreamMsg) :
    streamMsgBytes m1 ++ streamMsgBytes m2 = streamMsgBytes (m1 ++ m2) := by
  induction m1 with
  | nil => rfl
  | cons m rest ih =>
    cases m <;> simp [streamMsgBytes, List.append_assoc, ih]

private theorem streamMsgBytes_mkChunkMsgs (seq : UInt64) (cs : List ByteArray) :
    flattenChunks cs = streamMsgBytes (mkChunkMsgs seq cs) := by
  induction cs generalizing seq with
  | nil => rfl
  | cons c rest ih =>
    simp [flattenChunks, mkChunkMsgs, streamMsgBytes, ih (seq + 1)]

private theorem flattenChunks_pos_of_cons_nonempty {c : ByteArray} {rest : List ByteArray}
    (hc : c.data.toList ≠ []) :
    0 < (flattenChunks (c :: rest)).length := by
  simp only [flattenChunks, List.length_append]
  cases h : c.data.toList with
  | nil => exact absurd h hc
  | cons _ _ => simp; omega

private theorem phaseB_trace
    (fs : String → UInt64 → FsResp) (pathB : String)
    (totalSize off totBytes seq : UInt64) (chunksB : List ByteArray)
    (hNonEmpty : chunksB ≠ [])
    (hChain : ChunkChain fs pathB totalSize off chunksB)
    (hTotal : totalSize.toNat = off.toNat + (flattenChunks chunksB).length)
    (hLt63 : totalSize.toNat < 2 ^ 63)
    (hTotLt63 : totBytes.toNat + (flattenChunks chunksB).length < 2 ^ 63) :
    ConcatTrace fs
      (ConcatState.waitFsSendB pathB off totBytes seq)
      (BridgeActorEvent.okWord 0)
      (some (fs pathB off))
      (mkChunkMsgs seq chunksB ++
        [StreamMsg.eof (totBytes + UInt64.ofNat (flattenChunks chunksB).length)
                       (seq + UInt64.ofNat chunksB.length)])
      [(715, totBytes + UInt64.ofNat (flattenChunks chunksB).length,
             seq + UInt64.ofNat chunksB.length)]
      0 := by
  induction chunksB generalizing off totBytes seq with
  | nil => exact absurd rfl hNonEmpty
  | cons c rest ih =>
    rcases hChain with ⟨hcNe, ⟨mtime, hfs⟩, hRestChain⟩
    have hGotEq : byteArrayLenU64 c = UInt64.ofNat c.data.toList.length :=
      (byteArrayLenU64_ofNat c).symm
    have hcPos : 0 < c.data.toList.length := by
      cases h : c.data.toList with
      | nil => exact absurd h hcNe
      | cons _ _ => simp
    have hcLt63 : c.data.toList.length < 2 ^ 63 := by
      simp only [flattenChunks, List.length_append] at hTotal
      omega
    have hGotToNat : (byteArrayLenU64 c).toNat = c.data.toList.length := by
      have hsz : c.size = c.data.toList.length := by rw [ByteArray.size, Array.length_toList]
      rw [hGotEq]
      simp
      omega
    have hGotNe : byteArrayLenU64 c ≠ 0 := by
      intro hz
      have h0 : (byteArrayLenU64 c).toNat = 0 := by rw [hz]; rfl
      omega
    have hGotF : u64Eq (byteArrayLenU64 c) 0 = false := u64Eq_zero_false_of_ne hGotNe
    have hOffSumLt63 : off.toNat + (byteArrayLenU64 c).toNat < 2 ^ 63 := by
      rw [hGotToNat]; simp only [flattenChunks, List.length_append] at hTotal; omega
    have hTotSumLt63 : totBytes.toNat + (byteArrayLenU64 c).toNat < 2 ^ 63 := by
      rw [hGotToNat]; simp only [flattenChunks, List.length_append] at hTotLt63; omega
    have hOff'ToNat : (off + byteArrayLenU64 c).toNat = off.toNat + c.data.toList.length := by
      rw [UInt64.toNat_add, hGotToNat, Nat.mod_eq_of_lt]
      simp only [flattenChunks, List.length_append] at hTotal
      omega
    have hTot'ToNat : (totBytes + byteArrayLenU64 c).toNat = totBytes.toNat + c.data.toList.length := by
      rw [UInt64.toNat_add, hGotToNat, Nat.mod_eq_of_lt]
      simp only [flattenChunks, List.length_append] at hTotLt63
      omega
    have hOff'Lt63 : (off + byteArrayLenU64 c).toNat < 2 ^ 63 := by
      simp only [flattenChunks, List.length_append] at hTotal
      omega
    have hMoreEq : u64Lt (off + byteArrayLenU64 c) totalSize =
        decide ((off + byteArrayLenU64 c).toNat < totalSize.toNat) :=
      u64Lt_eq_decide hOff'Lt63 hLt63
    have hTotBytesStep :
        totBytes + byteArrayLenU64 c + UInt64.ofNat (flattenChunks rest).length =
        totBytes + UInt64.ofNat (flattenChunks (c :: rest)).length := by
      rw [hGotEq]
      simp only [flattenChunks, List.length_append]
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add]
      omega
    have hSeqStep :
        seq + 1 + UInt64.ofNat rest.length = seq + UInt64.ofNat (c :: rest).length := by
      simp only [List.length_cons]
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add]
      omega
    cases rest with
    | nil =>
      have hMoreF : u64Lt (off + byteArrayLenU64 c) totalSize = false := by
        rw [hMoreEq, hOff'ToNat]
        simp only [flattenChunks, List.append_nil] at hTotal
        simp [hTotal]
      have h0 : UInt64.ofNat 0 = 0 := rfl
      have hTot1 : totBytes + byteArrayLenU64 c =
          totBytes + UInt64.ofNat (flattenChunks [c]).length := by
        simpa [flattenChunks, h0] using hTotBytesStep
      have hSeq1 : seq + 1 = seq + UInt64.ofNat [c].length := by
        simp
      apply ConcatTrace.recvFs (by rfl)
      rw [hfs]
      rw [← hTot1, ← hSeq1]
      apply ConcatTrace.sendStream
      · rw [runFsConcatPair_chunk_phaseB pathB off totBytes seq totalSize mtime 0 c hGotF
              hOffSumLt63 hTotSumLt63 hLt63, hMoreF]
      · simp only [mkChunkMsgs]
        apply ConcatTrace.sendStream
        · exact runFsConcatPair_phaseB_done_to_eof pathB (off + byteArrayLenU64 c)
            (totBytes + byteArrayLenU64 c) (seq + 1) 0
        · apply ConcatTrace.log
          · exact (runFsConcatPair_eof_log_exit (totBytes + byteArrayLenU64 c) (seq + 1) 0
              BridgeActorEvent.init).1
          · exact ConcatTrace.exit rfl
    | cons c2 rest2 =>
      rcases hRestChain with ⟨hc2Ne, hfs2, hRest2⟩
      have hRestPos : 0 < (flattenChunks (c2 :: rest2)).length :=
        flattenChunks_pos_of_cons_nonempty hc2Ne
      have hMoreT : u64Lt (off + byteArrayLenU64 c) totalSize = true := by
        rw [hMoreEq, hOff'ToNat]
        simp only [flattenChunks, List.length_append] at hTotal hRestPos ⊢
        exact decide_eq_true (by omega)
      have hTotal' : totalSize.toNat =
          (off + byteArrayLenU64 c).toNat + (flattenChunks (c2 :: rest2)).length := by
        rw [hOff'ToNat]
        simp only [flattenChunks, List.length_append] at hTotal ⊢
        omega
      have hTotLt63' : (totBytes + byteArrayLenU64 c).toNat + (flattenChunks (c2 :: rest2)).length < 2 ^ 63 := by
        rw [hTot'ToNat]
        simp only [flattenChunks, List.length_append] at hTotLt63 ⊢
        omega
      apply ConcatTrace.recvFs (by rfl)
      rw [hfs]
      rw [← hTotBytesStep, ← hSeqStep]
      apply ConcatTrace.sendStream
      · rw [runFsConcatPair_chunk_phaseB pathB off totBytes seq totalSize mtime 0 c hGotF
              hOffSumLt63 hTotSumLt63 hLt63, hMoreT]
      · apply ConcatTrace.sendFs (path := pathB) (off := off + byteArrayLenU64 c)
            (len := maxChunkBytes)
        · rfl
        · exact ih (off + byteArrayLenU64 c) (totBytes + byteArrayLenU64 c) (seq + 1)
            (by simp) ⟨hc2Ne, hfs2, hRest2⟩ hTotal' hTotLt63'

private theorem phaseB_start_trace
    (fs : String → UInt64 → FsResp) (pathB : String)
    (totBytes seq : UInt64) (chunksB : List ByteArray)
    (hFsB : ChunkOracle fs pathB chunksB)
    (hTotLenB : totBytes.toNat + (flattenChunks chunksB).length < 2 ^ 63) :
    ConcatTrace fs
      (ConcatState.waitFsSendB pathB 0 totBytes seq)
      (BridgeActorEvent.okWord 0)
      (some (fs pathB 0))
      (mkChunkMsgs seq chunksB ++
        [StreamMsg.eof (totBytes + UInt64.ofNat (flattenChunks chunksB).length)
                       (seq + UInt64.ofNat chunksB.length)])
      [(715, totBytes + UInt64.ofNat (flattenChunks chunksB).length,
             seq + UInt64.ofNat chunksB.length)]
      0 := by
  cases chunksB with
  | nil =>
    rcases hFsB with ⟨mtime, hfs0⟩
    have hZero : u64Eq (byteArrayLenU64 ByteArray.empty) 0 = true := rfl
    have h0 : UInt64.ofNat 0 = 0 := rfl
    apply ConcatTrace.recvFs (by rfl)
    rw [hfs0]
    simp only [mkChunkMsgs, List.nil_append, flattenChunks, List.length_nil, h0, UInt64.add_zero]
    apply ConcatTrace.sendStream
    · exact runFsConcatPair_phaseB_empty_to_eof pathB 0 totBytes seq 0 mtime 0 ByteArray.empty hZero
    · apply ConcatTrace.log
      · exact (runFsConcatPair_eof_log_exit totBytes seq 0 BridgeActorEvent.init).1
      · exact ConcatTrace.exit rfl
  | cons c rest =>
    have hTotSize : (UInt64.ofNat (flattenChunks (c :: rest)).length).toNat =
        (flattenChunks (c :: rest)).length := by
      simp [Nat.mod_eq_of_lt (by omega : (flattenChunks (c :: rest)).length < 2 ^ 64)]
    exact phaseB_trace fs pathB
      (UInt64.ofNat (flattenChunks (c :: rest)).length) 0 totBytes seq (c :: rest)
      (by simp) hFsB (by simp [hTotSize]) (by omega) hTotLenB

private theorem phaseA_trace
    (fs : String → UInt64 → FsResp) (pathA pathB : String)
    (totalSize off totBytes seq : UInt64) (chunksA chunksB : List ByteArray)
    (hNonEmpty : chunksA ≠ [])
    (hChainA : ChunkChain fs pathA totalSize off chunksA)
    (hTotalA : totalSize.toNat = off.toNat + (flattenChunks chunksA).length)
    (hLt63A : totalSize.toNat < 2 ^ 63)
    (hFsB : ChunkOracle fs pathB chunksB)
    (hTotAB : totBytes.toNat + (flattenChunks chunksA).length + (flattenChunks chunksB).length < 2 ^ 63) :
    ConcatTrace fs
      (ConcatState.waitFsSendA pathA pathB off totBytes seq)
      (BridgeActorEvent.okWord 0)
      (some (fs pathA off))
      (mkChunkMsgs seq (chunksA ++ chunksB) ++
        [StreamMsg.eof (totBytes + UInt64.ofNat (flattenChunks (chunksA ++ chunksB)).length)
                       (seq + UInt64.ofNat (chunksA ++ chunksB).length)])
      [(715, totBytes + UInt64.ofNat (flattenChunks (chunksA ++ chunksB)).length,
             seq + UInt64.ofNat (chunksA ++ chunksB).length)]
      0 := by
  induction chunksA generalizing off totBytes seq with
  | nil => exact absurd rfl hNonEmpty
  | cons c rest ih =>
    rcases hChainA with ⟨hcNe, ⟨mtime, hfs⟩, hRestChain⟩
    have hGotEq : byteArrayLenU64 c = UInt64.ofNat c.data.toList.length :=
      (byteArrayLenU64_ofNat c).symm
    have hcPos : 0 < c.data.toList.length := by
      cases h : c.data.toList with
      | nil => exact absurd h hcNe
      | cons _ _ => simp
    have hcLt63 : c.data.toList.length < 2 ^ 63 := by
      simp only [flattenChunks, List.length_append] at hTotalA
      omega
    have hGotToNat : (byteArrayLenU64 c).toNat = c.data.toList.length := by
      have hsz : c.size = c.data.toList.length := by rw [ByteArray.size, Array.length_toList]
      rw [hGotEq]
      simp
      omega
    have hGotNe : byteArrayLenU64 c ≠ 0 := by
      intro hz
      have h0 : (byteArrayLenU64 c).toNat = 0 := by rw [hz]; rfl
      omega
    have hGotF : u64Eq (byteArrayLenU64 c) 0 = false := u64Eq_zero_false_of_ne hGotNe
    have hOffSumLt63 : off.toNat + (byteArrayLenU64 c).toNat < 2 ^ 63 := by
      rw [hGotToNat]; simp only [flattenChunks, List.length_append] at hTotalA; omega
    have hTotSumLt63 : totBytes.toNat + (byteArrayLenU64 c).toNat < 2 ^ 63 := by
      rw [hGotToNat]; simp only [flattenChunks, List.length_append] at hTotAB; omega
    have hOff'ToNat : (off + byteArrayLenU64 c).toNat = off.toNat + c.data.toList.length := by
      rw [UInt64.toNat_add, hGotToNat, Nat.mod_eq_of_lt]
      simp only [flattenChunks, List.length_append] at hTotalA
      omega
    have hTot'ToNat : (totBytes + byteArrayLenU64 c).toNat = totBytes.toNat + c.data.toList.length := by
      rw [UInt64.toNat_add, hGotToNat, Nat.mod_eq_of_lt]
      simp only [flattenChunks, List.length_append] at hTotAB
      omega
    have hOff'Lt63 : (off + byteArrayLenU64 c).toNat < 2 ^ 63 := by
      simp only [flattenChunks, List.length_append] at hTotalA
      omega
    have hMoreEq : u64Lt (off + byteArrayLenU64 c) totalSize =
        decide ((off + byteArrayLenU64 c).toNat < totalSize.toNat) :=
      u64Lt_eq_decide hOff'Lt63 hLt63A
    have hTotBytesStep :
        totBytes + byteArrayLenU64 c + UInt64.ofNat (flattenChunks (rest ++ chunksB)).length =
        totBytes + UInt64.ofNat (flattenChunks ((c :: rest) ++ chunksB)).length := by
      rw [hGotEq]
      simp only [List.cons_append, flattenChunks, List.length_append]
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add]
      omega
    have hSeqStep :
        seq + 1 + UInt64.ofNat (rest ++ chunksB).length =
        seq + UInt64.ofNat ((c :: rest) ++ chunksB).length := by
      simp only [List.cons_append, List.length_cons]
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add]
      omega
    cases rest with
    | nil =>
      have hMoreF : u64Lt (off + byteArrayLenU64 c) totalSize = false := by
        rw [hMoreEq, hOff'ToNat]
        simp only [flattenChunks, List.append_nil] at hTotalA
        simp [hTotalA]
      have hTotB : (totBytes + byteArrayLenU64 c).toNat + (flattenChunks chunksB).length < 2 ^ 63 := by
        rw [hTot'ToNat]
        simp only [flattenChunks, List.append_nil] at hTotAB
        omega
      apply ConcatTrace.recvFs (by rfl)
      rw [hfs]
      rw [← hTotBytesStep, ← hSeqStep]
      simp only [List.cons_append, List.nil_append]
      apply ConcatTrace.sendStream
      · rw [runFsConcatPair_chunk_phaseA pathA pathB off totBytes seq totalSize mtime 0 c hGotF
              hOffSumLt63 hTotSumLt63 hLt63A, hMoreF]
      · apply ConcatTrace.sendFs (path := pathB) (off := 0) (len := maxChunkBytes)
        · exact runFsConcatPair_phaseA_done_to_phaseB pathA pathB
            (off + byteArrayLenU64 c) (totBytes + byteArrayLenU64 c) (seq + 1) 0
        · exact phaseB_start_trace fs pathB
            (totBytes + byteArrayLenU64 c) (seq + 1) chunksB hFsB hTotB
    | cons c2 rest2 =>
      rcases hRestChain with ⟨hc2Ne, hfs2, hRest2⟩
      have hRestPos : 0 < (flattenChunks (c2 :: rest2)).length :=
        flattenChunks_pos_of_cons_nonempty hc2Ne
      have hMoreT : u64Lt (off + byteArrayLenU64 c) totalSize = true := by
        rw [hMoreEq, hOff'ToNat]
        simp only [flattenChunks, List.length_append] at hTotalA hRestPos ⊢
        exact decide_eq_true (by omega)
      have hTotal' : totalSize.toNat =
          (off + byteArrayLenU64 c).toNat + (flattenChunks (c2 :: rest2)).length := by
        rw [hOff'ToNat]
        simp only [flattenChunks, List.length_append] at hTotalA ⊢
        omega
      have hTotAB' : (totBytes + byteArrayLenU64 c).toNat +
          (flattenChunks (c2 :: rest2)).length + (flattenChunks chunksB).length < 2 ^ 63 := by
        rw [hTot'ToNat]
        simp only [flattenChunks, List.length_append] at hTotAB ⊢
        omega
      apply ConcatTrace.recvFs (by rfl)
      rw [hfs]
      rw [← hTotBytesStep, ← hSeqStep]
      apply ConcatTrace.sendStream
      · rw [runFsConcatPair_chunk_phaseA pathA pathB off totBytes seq totalSize mtime 0 c hGotF
              hOffSumLt63 hTotSumLt63 hLt63A, hMoreT]
      · apply ConcatTrace.sendFs (path := pathA) (off := off + byteArrayLenU64 c)
            (len := maxChunkBytes)
        · rfl
        · exact ih (off + byteArrayLenU64 c) (totBytes + byteArrayLenU64 c) (seq + 1)
            (by simp) ⟨hc2Ne, hfs2, hRest2⟩ hTotal' hTotAB'

/-- **End-to-end byte & sequence conservation theorem for `runFsConcatPair`:**
For any valid relative paths `(pathA, pathB)` (including `pathA = pathB`) and any chunked read
oracle `fs` representing files with byte lists `a = flattenChunks chunksA` and
`b = flattenChunks chunksB` (`a.length + b.length < 2^63`, empty or multi-chunk), executing the
shipped `runFsConcatPair` actor from `ConcatState.init`:
1. Emits `mkConcatMsgs chunksA chunksB` (exact consecutive sequence numbers `0 .. nA + nB - 1`
   across both files, followed by `StreamMsg.eof (a.length + b.length) (nA + nB)`),
2. Logs `tag=715 ((concatList a b).length, nA + nB)` and exits `0`, and
3. Conserves every byte in exact order: `streamMsgBytes (mkConcatMsgs chunksA chunksB) =
   concatList a b = a ++ b`. -/
theorem runFsConcatPair_byte_conservation
    (fs : String → UInt64 → FsResp)
    (pathA pathB : String) (info : UInt64)
    (chunksA chunksB : List ByteArray)
    (hA : validConcatPath pathA = true)
    (hB : validConcatPath pathB = true)
    (hFsA : ChunkOracle fs pathA chunksA)
    (hFsB : ChunkOracle fs pathB chunksB)
    (hLenAB : (flattenChunks chunksA).length + (flattenChunks chunksB).length < 2 ^ 63) :
    ConcatTrace fs ConcatState.init
      (BridgeActorEvent.okCfg (StreamConfig.pair pathA pathB) info) none
      (mkConcatMsgs chunksA chunksB)
      [(715, UInt64.ofNat (concatList (flattenChunks chunksA) (flattenChunks chunksB)).length,
             UInt64.ofNat (chunksA.length + chunksB.length))]
      0 ∧
    streamMsgBytes (mkConcatMsgs chunksA chunksB) =
      concatList (flattenChunks chunksA) (flattenChunks chunksB) := by
  have hBytesEq :
      streamMsgBytes (mkConcatMsgs chunksA chunksB) =
        concatList (flattenChunks chunksA) (flattenChunks chunksB) := by
    unfold mkConcatMsgs
    rw [← streamMsgBytes_append, ← streamMsgBytes_mkChunkMsgs, ← flattenChunks_append,
        concatList_eq_append]
    simp [streamMsgBytes]
  refine ⟨?_, hBytesEq⟩
  have hLenConcat :
      (concatList (flattenChunks chunksA) (flattenChunks chunksB)).length =
      (flattenChunks (chunksA ++ chunksB)).length := by
    rw [concatList_eq_append, flattenChunks_append]
  have hCountConcat : chunksA.length + chunksB.length = (chunksA ++ chunksB).length := by
    rw [List.length_append]
  unfold mkConcatMsgs
  rw [hLenConcat, hCountConcat]
  apply ConcatTrace.sendFs (path := pathA) (off := 0) (len := maxChunkBytes)
  · exact runFsConcatPair_init_valid pathA pathB info hA hB
  · cases chunksA with
    | nil =>
      rcases hFsA with ⟨mtimeA, hfsA0⟩
      have hZero : u64Eq (byteArrayLenU64 ByteArray.empty) 0 = true := rfl
      apply ConcatTrace.recvFs (by rfl)
      rw [hfsA0]
      apply ConcatTrace.sendFs (path := pathB) (off := 0) (len := maxChunkBytes)
      · exact runFsConcatPair_phaseA_empty_to_phaseB pathA pathB 0 0 0 0 mtimeA 0
          ByteArray.empty hZero
      · simpa only [List.nil_append, UInt64.zero_add] using
          phaseB_start_trace fs pathB 0 0 chunksB hFsB (by simp at hLenAB ⊢; omega)
    | cons cA restA =>
      have hTotSizeA : (UInt64.ofNat (flattenChunks (cA :: restA)).length).toNat =
          (flattenChunks (cA :: restA)).length := by
        simp [Nat.mod_eq_of_lt (by omega : (flattenChunks (cA :: restA)).length < 2 ^ 64)]
      simpa only [UInt64.zero_add] using
        phaseA_trace fs pathA pathB
          (UInt64.ofNat (flattenChunks (cA :: restA)).length) 0 0 0 (cA :: restA) chunksB
          (by simp) hFsA (by simp [hTotSizeA]) (by omega) hFsB (by simp; omega)

end IxOS.Util.Concat
