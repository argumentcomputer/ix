import IxOS.Util.Common

/-!
# `IxOS.Util.Append` — Pure-Ix Non-Truncating File Append Stream Sink (`ix-append`)

Capability-scoped `StreamIn → DirCap` append sink (`capStreamSinkDyn`, `BridgeActorStep` /
`BridgeActorEvent`) that appends incoming `PF_R` `StreamMsg` chunks to a target file without
ever truncating an existing file:

- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `DirCap.respChan` (`FsResp`),
  `ch2` = `DirCap.reqChan` (`FsReq`) — exact match with `IxOS.Stream.runFsSinkDyn`.
- Startup expects `BridgeActorEvent.okCfg (StreamConfig.file path) _` validated upfront via
  `IxOS.Util.validRelPathBytes maxAppendPathBytes` (`maxAppendPathBytes = maxSafeFsPathBytes = 249`),
  failing closed with `exit errInval` (`22`) and zero FS RPCs on any other event, config
  variant, empty/oversized path, `.`/`..` traversal, leading/trailing `/`, `//`, `\`, control
  bytes, or non-ASCII bytes (`≥ 128`).
- Queries `DirCap.statReq path` first:
  - `FsResp.okStat kind sz _`: if `kind == kindDir`, logs `tag=709 v0=errIsDir v1=0` and
    exits `errIsDir` (`21`); if `kind ≠ kindFile` (e.g. `kind = 0` FIFO/socket/device) or
    `!u64Fits63 sz`, logs `tag=709 v0=errInval v1=0` and exits `errInval` (`22`); otherwise
    appends starting at `off = sz` with `needCreate = false` (positional `pwrite`, `flags = 0`,
    never `openCreateTrunc`!).
  - `FsResp.err errNoEnt`: target does not exist yet; starts at `off = 0` with
    `needCreate = true` (`openCreateTrunc` on the first non-empty chunk, or atomic empty
    create on an empty stream, then `flags = 0` on all subsequent chunks).
  - Any other `FsResp.err e`: logs `tag=709 v0=e v1=0` and exits `e`.
- Empty chunks (`byteArrayLenU64 data == 0`) issue no wasted FS RPC and preserve `needCreate`.
- In `waitFsResp`, a zero-byte write (`FsResp.okWrite 0`) or 63-bit offset/byte-count overflow
  (`u64AddChecked63 off n = none` or `u64AddChecked63 writtenBytes n = none`) fails closed with
  `log 709 errInval 0` -> `exit 22`.
- Logs `actor-log tag=716 v0=writtenBytes v1=writtenChunks` on clean `eof` (`exit 0`), or
  `actor-log tag=709 v0=errno v1=0` (`exit errno`) on `FsResp.err` / `StreamMsg.err`, and
  `exit 32` (`EPIPE`) on channel errors.

## Machine-Checked Guarantees (Standard Lean Axioms Only)
- `runFsAppendDyn_rejects_bad_cfg` & `runFsAppendDyn_rejects_empty_path`
- `runFsAppendDyn_dir_fails_closed`
- `runFsAppendDyn_stat_existing_enters` & `runFsAppendDyn_stat_enoent_creates`
- `runFsAppendDyn_existing_never_truncates` (inductive invariant: once in an existing-file
  state, every `FsReq.write` emitted has `flags = 0`, never `openCreateTrunc`/`openTrunc`/
  `openAtomic`, and `needCreate` remains `false` across all transitions)
- `runFsAppendDyn_existing_chunk_flags_zero`, `runFsAppendDyn_empty_chunk_no_rpc`,
  `runFsAppendDyn_okWrite_clears_needCreate`, `runFsAppendDyn_existing_eof_no_write`,
  `runFsAppendDyn_new_file_eof_creates_empty`
- `runFsAppendDyn_fs_err_fails_closed`, `runFsAppendDyn_stream_err_fails_closed`,
  `runFsAppendDyn_ipc_epipe_fails_closed`
-/

set_option autoImplicit false

namespace IxOS.Util.Append

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Append Actor State Machine & Driver (`runFsAppendDyn`) -/

/-- Maximum permitted target path byte length (`maxSafeFsPathBytes = 249`). -/
def maxAppendPathBytes : UInt64 := maxSafeFsPathBytes

/-- State machine for `runFsAppendDyn` (`init` MUST remain nullary constructor 0 / tag 0). -/
inductive AppendState where
  | init
  | waitStatSend  (path : String)
  | waitStatResp  (path : String)
  | waitStream    (path : String) (off writtenBytes writtenChunks : UInt64) (needCreate : Bool)
  | waitFsSend    (path : String) (off writtenBytes writtenChunks : UInt64)
  | waitFsResp    (path : String) (off writtenBytes writtenChunks : UInt64)
  | waitEmptySend
  | waitEmptyResp
  | done          (code : UInt64)

/-- Pure-Ix **Non-Truncating Append `StreamIn` → FS `DirCap` Sink** actor driver (`ix-append`,
`capStreamSinkDyn`):
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `DirCap.respChan` (`FsResp`),
  `ch2` = `DirCap.reqChan` (`FsReq`).
- Starts on `okCfg (StreamConfig.file path) _` with non-empty `path` (otherwise fails closed
  with `exit errInval`).
- Stats `path` before reading the stream so directories fail closed (`errIsDir = 21`),
  existing files append non-truncatingly at `off = sz` (`flags = 0`), and missing files
  (`errNoEnt = 2`) are created on first non-empty chunk (or empty `eof`).
- Logs `tag=716 (writtenBytes, writtenChunks)` on success, `tag=709 (errno, 0)` on FS/stream
  errors, and exits `32` on IPC `EPIPE`. -/
def runFsAppendDyn (st : AppendState) (ev : BridgeActorEvent) :
    BridgeActorStep AppendState :=
  match st with
  | AppendState.init =>
    match ev with
    | BridgeActorEvent.okCfg (StreamConfig.file path) _ =>
      if !validRelPathBytes maxAppendPathBytes path.toByteArray.data.toList then
        BridgeActorStep.exit errInval
      else
        BridgeActorStep.sendFs 2 (DirCap.statReq path) (AppendState.waitStatSend path)
    | _ => BridgeActorStep.exit errInval
  | AppendState.waitStatSend path =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (AppendState.waitStatResp path)
    | BridgeActorEvent.err _ => BridgeActorStep.exit 32
    | _ => BridgeActorStep.exit 86
  | AppendState.waitStatResp path =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okStat kind sz _ =>
        if u64Eq kind kindDir then
          BridgeActorStep.log 709 errIsDir 0 (AppendState.done errIsDir)
        else if !u64Eq kind kindFile then
          BridgeActorStep.log 709 errInval 0 (AppendState.done errInval)
        else if !u64Fits63 sz then
          BridgeActorStep.log 709 errInval 0 (AppendState.done errInval)
        else
          BridgeActorStep.recv 0 (AppendState.waitStream path sz 0 0 false)
      | FsResp.err e =>
        if u64Eq e errNoEnt then
          BridgeActorStep.recv 0 (AppendState.waitStream path 0 0 0 true)
        else
          BridgeActorStep.log 709 e 0 (AppendState.done e)
      | _ => BridgeActorStep.exit 87
    | BridgeActorEvent.err _ => BridgeActorStep.exit 32
    | _ => BridgeActorStep.exit 88
  | AppendState.waitStream path off writtenBytes writtenChunks needCreate =>
    match ev with
    | BridgeActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        if u64Eq (byteArrayLenU64 data) 0 then
          BridgeActorStep.recv 0
            (AppendState.waitStream path off writtenBytes writtenChunks needCreate)
        else
          BridgeActorStep.sendFs 2 (DirCap.writeChunkReq path off data needCreate)
            (AppendState.waitFsSend path off writtenBytes writtenChunks)
      | StreamMsg.eof _ _ =>
        if needCreate then
          BridgeActorStep.sendFs 2 (DirCap.writeAtomicReq path ByteArray.empty)
            AppendState.waitEmptySend
        else
          BridgeActorStep.log 716 writtenBytes writtenChunks (AppendState.done 0)
      | StreamMsg.err e =>
        BridgeActorStep.log 709 e 0 (AppendState.done e)
    | BridgeActorEvent.err _ => BridgeActorStep.exit 32
    | _ => BridgeActorStep.exit 85
  | AppendState.waitFsSend path off writtenBytes writtenChunks =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (AppendState.waitFsResp path off writtenBytes writtenChunks)
    | BridgeActorEvent.err _ => BridgeActorStep.exit 32
    | _ => BridgeActorStep.exit 86
  | AppendState.waitFsResp path off writtenBytes writtenChunks =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okWrite n =>
        if u64Eq n 0 then
          BridgeActorStep.log 709 errInval 0 (AppendState.done errInval)
        else
          match u64AddChecked63 off n, u64AddChecked63 writtenBytes n with
          | some off', some wb' =>
            BridgeActorStep.recv 0
              (AppendState.waitStream path off' wb' (writtenChunks + 1) false)
          | _, _ =>
            BridgeActorStep.log 709 errInval 0 (AppendState.done errInval)
      | FsResp.err e =>
        BridgeActorStep.log 709 e 0 (AppendState.done e)
      | _ => BridgeActorStep.exit 87
    | BridgeActorEvent.err _ => BridgeActorStep.exit 32
    | _ => BridgeActorStep.exit 88
  | AppendState.waitEmptySend =>
    match ev with
    | BridgeActorEvent.okWord _ => BridgeActorStep.recv 1 AppendState.waitEmptyResp
    | BridgeActorEvent.err _ => BridgeActorStep.exit 32
    | _ => BridgeActorStep.exit 86
  | AppendState.waitEmptyResp =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okWrite _ => BridgeActorStep.log 716 0 0 (AppendState.done 0)
      | FsResp.err e => BridgeActorStep.log 709 e 0 (AppendState.done e)
      | _ => BridgeActorStep.exit 87
    | BridgeActorEvent.err _ => BridgeActorStep.exit 32
    | _ => BridgeActorStep.exit 88
  | AppendState.done code =>
    BridgeActorStep.exit code

/-! ## 2. Formal Soundness, Non-Truncation & Fail-Closed Proofs -/

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hz]
      rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ _ => simp [h]

/-- States where the target file is known to exist (`needCreate = false` in `waitStream`,
in-flight write RPCs, or terminal `done`). Once entered (either via `okStat` on a regular file
or after emitting chunk 0 for a brand-new file), `runFsAppendDyn` never leaves this set and
never emits a truncating write. -/
def isExistingFileState : AppendState → Prop
  | AppendState.waitStream _ _ _ _ false => True
  | AppendState.waitFsSend _ _ _ _       => True
  | AppendState.waitFsResp _ _ _ _       => True
  | AppendState.done _                   => True
  | _                                    => False

/-- One-step safety predicate for `isExistingFileState`:
every successor state remains in `isExistingFileState`, and every emitted `FsReq.write` carries
`flags = 0` (strictly distinct from `openCreateTrunc`, `openTrunc`, and `openAtomic`). -/
def stepPreservesExisting : BridgeActorStep AppendState → Prop
  | BridgeActorStep.exit _ => True
  | BridgeActorStep.yield next => isExistingFileState next
  | BridgeActorStep.log _ _ _ next => isExistingFileState next
  | BridgeActorStep.sendFs _ req next =>
    isExistingFileState next ∧
    (∀ p off flags data, req = FsReq.write p off flags data →
      flags = 0 ∧ flags ≠ openCreateTrunc ∧ flags ≠ openTrunc ∧ flags ≠ openAtomic)
  | BridgeActorStep.sendOwned _ req next =>
    isExistingFileState next ∧
    (∀ p off flags data, req = FsReq.write p off flags data →
      flags = 0 ∧ flags ≠ openCreateTrunc ∧ flags ≠ openTrunc ∧ flags ≠ openAtomic)
  | BridgeActorStep.recv _ next => isExistingFileState next
  | BridgeActorStep.callWord _ _ _ next => isExistingFileState next
  | BridgeActorStep.callFrozen _ _ _ next => isExistingFileState next
  | BridgeActorStep.callOwned _ _ _ next => isExistingFileState next
  | BridgeActorStep.sendStream _ _ next => isExistingFileState next

/-- **Fail-closed startup:** any non-`okCfg` event, non-`StreamConfig.file` variant, or
`StreamConfig.file` path rejected by `validRelPathBytes maxAppendPathBytes` immediately exits
with `errInval` (`22`) and zero FS RPCs. -/
theorem runFsAppendDyn_rejects_bad_cfg (ev : BridgeActorEvent)
    (h : ∀ path info, ev = BridgeActorEvent.okCfg (StreamConfig.file path) info →
      validRelPathBytes maxAppendPathBytes path.toByteArray.data.toList = false) :
    runFsAppendDyn AppendState.init ev = BridgeActorStep.exit errInval := by
  cases ev with
  | init => rfl
  | okWord _ => rfl
  | okObj _ _ => rfl
  | err _ => rfl
  | okReply _ _ => rfl
  | okCfg cfg info =>
    cases cfg with
    | file path =>
      have hbad := h path info rfl
      simp [runFsAppendDyn, hbad]
    | pattern _ => rfl
    | pair _ _ => rfl

/-- Explicit corollary: an empty `StreamConfig.file ""` path exits with `errInval` (`22`). -/
theorem runFsAppendDyn_rejects_empty_path (info : UInt64) :
    runFsAppendDyn AppendState.init (BridgeActorEvent.okCfg (StreamConfig.file "") info) =
    BridgeActorStep.exit errInval := rfl

/-- **Directory target fails closed:** `okStat kindDir` logs `tag=709 v0=errIsDir v1=0`
and transitions to `AppendState.done errIsDir`, which exits `errIsDir` (`21`). -/
theorem runFsAppendDyn_dir_fails_closed (path : String) (sz mtime info : UInt64)
    (evNext : BridgeActorEvent) :
    runFsAppendDyn (AppendState.waitStatResp path)
      (BridgeActorEvent.okReply (FsResp.okStat kindDir sz mtime) info) =
      BridgeActorStep.log 709 errIsDir 0 (AppendState.done errIsDir) ∧
    runFsAppendDyn (AppendState.done errIsDir) evNext =
      BridgeActorStep.exit errIsDir := by
  constructor
  · simp [runFsAppendDyn, u64Eq_eq_decide]
  · rfl

/-- **Non-regular target fails closed:** `okStat` with `kind ≠ kindDir ∧ kind ≠ kindFile`
(e.g. `kind = 0` for FIFO/socket/device) logs `tag=709 v0=errInval v1=0` and transitions to
`AppendState.done errInval`, which exits `errInval` (`22`) without reading the stream. -/
theorem runFsAppendDyn_non_regular_fails_closed (path : String) (kind sz mtime info : UInt64)
    (evNext : BridgeActorEvent) (hnd : kind ≠ kindDir) (hnf : kind ≠ kindFile) :
    runFsAppendDyn (AppendState.waitStatResp path)
      (BridgeActorEvent.okReply (FsResp.okStat kind sz mtime) info) =
      BridgeActorStep.log 709 errInval 0 (AppendState.done errInval) ∧
    runFsAppendDyn (AppendState.done errInval) evNext =
      BridgeActorStep.exit errInval := by
  exact ⟨by simp [runFsAppendDyn, u64Eq_eq_decide, hnd, hnf], rfl⟩

/-- **Existing regular file entry:** `okStat kindFile sz` with `sz < 2^63` transitions directly
to `recv 0 (waitStream path sz 0 0 false)`, entering `isExistingFileState` at `off = sz`. -/
theorem runFsAppendDyn_stat_existing_enters (path : String) (sz mtime info : UInt64)
    (hsz : sz.toNat < 2 ^ 63) :
    runFsAppendDyn (AppendState.waitStatResp path)
      (BridgeActorEvent.okReply (FsResp.okStat kindFile sz mtime) info) =
      BridgeActorStep.recv 0 (AppendState.waitStream path sz 0 0 false) ∧
    isExistingFileState (AppendState.waitStream path sz 0 0 false) := by
  have hfit : u64Fits63 sz = true := (u64Fits63_iff sz).mpr hsz
  refine ⟨?_, trivial⟩
  simp [runFsAppendDyn, u64Eq_eq_decide, show kindFile ≠ kindDir by decide, hfit]

/-- **Missing file entry:** `FsResp.err errNoEnt` transitions to
`recv 0 (waitStream path 0 0 0 true)` (`off = 0`, `needCreate = true`). -/
theorem runFsAppendDyn_stat_enoent_creates (path : String) (info : UInt64) :
    runFsAppendDyn (AppendState.waitStatResp path)
      (BridgeActorEvent.okReply (FsResp.err errNoEnt) info) =
    BridgeActorStep.recv 0 (AppendState.waitStream path 0 0 0 true) := by
  simp [runFsAppendDyn, u64Eq_eq_decide]

/-- **Inductive non-truncation safety theorem:** from any existing-file state (`needCreate = false`
or in-flight write/done), EVERY step of `runFsAppendDyn`:
1. emits only `FsReq.write` with `flags = 0` (never `openCreateTrunc`, `openTrunc`, or
   `openAtomic`), and
2. preserves `isExistingFileState` (`needCreate` stays `false` across all chunks and writes). -/
theorem runFsAppendDyn_existing_never_truncates (st : AppendState) (ev : BridgeActorEvent)
    (hst : isExistingFileState st) :
    stepPreservesExisting (runFsAppendDyn st ev) := by
  cases st with
  | init => cases hst
  | waitStatSend _ => cases hst
  | waitStatResp _ => cases hst
  | waitEmptySend => cases hst
  | waitEmptyResp => cases hst
  | done code =>
    simp [runFsAppendDyn, stepPreservesExisting]
  | waitFsSend path off wb wc =>
    cases ev <;> simp [runFsAppendDyn, stepPreservesExisting, isExistingFileState]
  | waitFsResp path off wb wc =>
    cases ev with
    | okReply r _ =>
      cases r with
      | okWrite n =>
        dsimp only [runFsAppendDyn]
        split
        · trivial
        · cases u64AddChecked63 off n <;> cases u64AddChecked63 wb n <;>
            simp [stepPreservesExisting, isExistingFileState]
      | _ => simp [runFsAppendDyn, stepPreservesExisting, isExistingFileState]
    | _ =>
      simp [runFsAppendDyn, stepPreservesExisting]
  | waitStream path off wb wc needCreate =>
    cases needCreate with
    | true => cases hst
    | false =>
      cases ev with
      | okObj msg _ =>
        cases msg with
        | chunk seq data =>
          unfold runFsAppendDyn
          by_cases hz : u64Eq (byteArrayLenU64 data) 0 = true
          · simp [hz, stepPreservesExisting, isExistingFileState]
          · simp only [hz, Bool.false_eq_true, ↓reduceIte, stepPreservesExisting,
              isExistingFileState, DirCap.writeChunkReq, true_and]
            intro p o flags d hreq
            injection hreq with _ _ hflags _
            subst hflags
            refine ⟨rfl, by decide, by decide, by decide⟩
        | eof _ _ =>
          simp [runFsAppendDyn, stepPreservesExisting, isExistingFileState]
        | err _ =>
          simp [runFsAppendDyn, stepPreservesExisting, isExistingFileState]
      | _ =>
        simp [runFsAppendDyn, stepPreservesExisting]

/-- Direct single-step write-flags theorem: when `needCreate = false` and a non-empty chunk
arrives, `runFsAppendDyn` emits `FsReq.write path off 0 data` (exact `flags = 0`, non-truncating
positional `pwrite`). -/
theorem runFsAppendDyn_existing_chunk_flags_zero
    (path : String) (off wb wc seq info : UInt64) (data : ByteArray)
    (hne : u64Eq (byteArrayLenU64 data) 0 = false) :
    runFsAppendDyn (AppendState.waitStream path off wb wc false)
      (BridgeActorEvent.okObj (StreamMsg.chunk seq data) info) =
    BridgeActorStep.sendFs 2 (FsReq.write path off 0 data)
      (AppendState.waitFsSend path off wb wc) := by
  simp [runFsAppendDyn, DirCap.writeChunkReq, hne]

/-- Empty chunks (`ByteArray.empty`) never issue an FS RPC and preserve `needCreate` and all
counters verbatim. -/
theorem runFsAppendDyn_empty_chunk_no_rpc
    (path : String) (off wb wc seq info : UInt64) (needCreate : Bool) :
    runFsAppendDyn (AppendState.waitStream path off wb wc needCreate)
      (BridgeActorEvent.okObj (StreamMsg.chunk seq ByteArray.empty) info) =
    BridgeActorStep.recv 0 (AppendState.waitStream path off wb wc needCreate) := rfl

/-- **Zero-byte chunk write fails closed:** because `waitFsResp` is only reached after sending
a non-empty chunk, receiving `FsResp.okWrite 0` logs `tag=709 v0=errInval v1=0` and exits
`errInval` (`22`). -/
theorem runFsAppendDyn_zero_write_fails_closed
    (path : String) (off wb wc info : UInt64) (evNext : BridgeActorEvent) :
    runFsAppendDyn (AppendState.waitFsResp path off wb wc)
      (BridgeActorEvent.okReply (FsResp.okWrite 0) info) =
      BridgeActorStep.log 709 errInval 0 (AppendState.done errInval) ∧
    runFsAppendDyn (AppendState.done errInval) evNext =
      BridgeActorStep.exit errInval := by
  exact ⟨by simp [runFsAppendDyn, u64Eq_eq_decide], rfl⟩

/-- **63-bit write-offset overflow fails closed:** if `off + n ≥ 2^63` or `wb + n ≥ 2^63`,
`waitFsResp` fails closed with `log 709 errInval 0 (AppendState.done errInval)` -> `exit 22`
without overflowing IxCC's 63-bit tagged arithmetic. -/
theorem runFsAppendDyn_u63_overflow_fails_closed
    (path : String) (off wb wc n info : UInt64) (evNext : BridgeActorEvent)
    (hovf : 2 ^ 63 ≤ off.toNat + n.toNat ∨ 2 ^ 63 ≤ wb.toNat + n.toNat) :
    runFsAppendDyn (AppendState.waitFsResp path off wb wc)
      (BridgeActorEvent.okReply (FsResp.okWrite n) info) =
      BridgeActorStep.log 709 errInval 0 (AppendState.done errInval) ∧
    runFsAppendDyn (AppendState.done errInval) evNext =
      BridgeActorStep.exit errInval := by
  refine ⟨?_, rfl⟩
  dsimp only [runFsAppendDyn]
  cases hn0 : u64Eq n 0 with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hovf with h1 | h2
    · rw [u64AddChecked63_eq_none_of_ge off n h1]
    · rw [u64AddChecked63_eq_none_of_ge wb n h2]
      cases u64AddChecked63 off n <;> rfl

/-- Completing any positive, non-overflowing write (`FsResp.okWrite n`) advances
`(off, writtenBytes, writtenChunks)` and sets `needCreate := false`. -/
theorem runFsAppendDyn_okWrite_clears_needCreate
    (path : String) (off wb wc n info : UInt64)
    (hn : n ≠ 0) (hoff : off.toNat + n.toNat < 2 ^ 63) (hwb : wb.toNat + n.toNat < 2 ^ 63) :
    runFsAppendDyn (AppendState.waitFsResp path off wb wc)
      (BridgeActorEvent.okReply (FsResp.okWrite n) info) =
    BridgeActorStep.recv 0
      (AppendState.waitStream path (off + n) (wb + n) (wc + 1) false) := by
  have hadd : ∀ a b : UInt64, a.toNat + b.toNat < 2 ^ 63 → u64AddChecked63 a b = some (a + b) := by
    intro a b hsum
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
  have hne0 : u64Eq n 0 = false := by rw [u64Eq_eq_decide]; simp [hn]
  simp [runFsAppendDyn, hne0, hadd off n hoff, hadd wb n hwb]

/-- Receiving `eof` when `needCreate = false` emits no FS write, logs `tag=716 (wb, wc)`,
and transitions to `done 0`. -/
theorem runFsAppendDyn_existing_eof_no_write
    (path : String) (off wb wc tb tc info : UInt64) :
    runFsAppendDyn (AppendState.waitStream path off wb wc false)
      (BridgeActorEvent.okObj (StreamMsg.eof tb tc) info) =
    BridgeActorStep.log 716 wb wc (AppendState.done 0) := rfl

/-- Receiving `eof` when `needCreate = true` (new file, 0 non-empty chunks) creates a 0-byte
file via `DirCap.writeAtomicReq path ByteArray.empty`. -/
theorem runFsAppendDyn_new_file_eof_creates_empty
    (path : String) (off wb wc tb tc info : UInt64) :
    runFsAppendDyn (AppendState.waitStream path off wb wc true)
      (BridgeActorEvent.okObj (StreamMsg.eof tb tc) info) =
    BridgeActorStep.sendFs 2 (DirCap.writeAtomicReq path ByteArray.empty)
      AppendState.waitEmptySend := rfl

/-- **FS error fail-closed:** every `FsResp.err e` (except `errNoEnt` during initial `stat`)
logs `tag=709 v0=e v1=0` and transitions to `AppendState.done e`, which exits `e`. -/
theorem runFsAppendDyn_fs_err_fails_closed
    (path : String) (off wb wc e info : UInt64) (evNext : BridgeActorEvent) :
    (e ≠ errNoEnt →
      runFsAppendDyn (AppendState.waitStatResp path)
        (BridgeActorEvent.okReply (FsResp.err e) info) =
      BridgeActorStep.log 709 e 0 (AppendState.done e)) ∧
    runFsAppendDyn (AppendState.waitFsResp path off wb wc)
      (BridgeActorEvent.okReply (FsResp.err e) info) =
      BridgeActorStep.log 709 e 0 (AppendState.done e) ∧
    runFsAppendDyn AppendState.waitEmptyResp
      (BridgeActorEvent.okReply (FsResp.err e) info) =
      BridgeActorStep.log 709 e 0 (AppendState.done e) ∧
    runFsAppendDyn (AppendState.done e) evNext =
      BridgeActorStep.exit e := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro hne
  simp [runFsAppendDyn, u64Eq_eq_decide, hne]

/-- **Upstream stream error fail-closed:** `StreamMsg.err e` in `waitStream` logs
`tag=709 v0=e v1=0` and transitions to `AppendState.done e`, which exits `e`. -/
theorem runFsAppendDyn_stream_err_fails_closed
    (path : String) (off wb wc e info : UInt64) (needCreate : Bool)
    (evNext : BridgeActorEvent) :
    runFsAppendDyn (AppendState.waitStream path off wb wc needCreate)
      (BridgeActorEvent.okObj (StreamMsg.err e) info) =
      BridgeActorStep.log 709 e 0 (AppendState.done e) ∧
    runFsAppendDyn (AppendState.done e) evNext =
      BridgeActorStep.exit e := ⟨rfl, rfl⟩

/-- **IPC `EPIPE` fail-closed:** `BridgeActorEvent.err e` on every post-init wait state
immediately exits with `32` (`EPIPE`). -/
theorem runFsAppendDyn_ipc_epipe_fails_closed
    (path : String) (off wb wc e : UInt64) (needCreate : Bool) :
    runFsAppendDyn (AppendState.waitStatSend path) (BridgeActorEvent.err e) =
      BridgeActorStep.exit 32 ∧
    runFsAppendDyn (AppendState.waitStatResp path) (BridgeActorEvent.err e) =
      BridgeActorStep.exit 32 ∧
    runFsAppendDyn (AppendState.waitStream path off wb wc needCreate) (BridgeActorEvent.err e) =
      BridgeActorStep.exit 32 ∧
    runFsAppendDyn (AppendState.waitFsSend path off wb wc) (BridgeActorEvent.err e) =
      BridgeActorStep.exit 32 ∧
    runFsAppendDyn (AppendState.waitFsResp path off wb wc) (BridgeActorEvent.err e) =
      BridgeActorStep.exit 32 ∧
    runFsAppendDyn AppendState.waitEmptySend (BridgeActorEvent.err e) =
      BridgeActorStep.exit 32 ∧
    runFsAppendDyn AppendState.waitEmptyResp (BridgeActorEvent.err e) =
      BridgeActorStep.exit 32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end IxOS.Util.Append
