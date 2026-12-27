import IxOS.Util.Common

/-!
# `IxOS.Util.Touch` — Pure-Ix Capability-Scoped Non-Destructive File Creation (`ix-touch`)

Capability-scoped file-touch utility (`capFsActorDyn`, `ch0 = DirCap.reqChan` (`FsReq`),
`ch1 = DirCap.respChan` (`FsResp`)) that checks whether a target relative path exists under
an attenuated `DirCap` and creates an empty file if (and only if) it is missing (`ENOENT`),
without ever clobbering or truncating an existing file or directory.

## Protocol & Machine-Checked Guarantees
- **Fail-closed startup config validation (`runFsTouchDyn_rejects_bad_cfg`):**
  Expects `ConsoleFsEvent.okCfg (StreamConfig.pattern path) _`. Validates `path` upfront with
  `IxOS.Util.validRelPathBytes maxTouchPathBytes` (`maxTouchPathBytes = maxSafeFsPathBytes = 249`),
  rejecting empty paths, paths `> 249` bytes (checked via bounded tail-recursive
  `pathBytesExceed` with zero `UInt64` wraparound), `"."` / `".."` components, leading/trailing
  `'/'`, `"//"`, NUL/`\r`/`\n`/control bytes (`< 32` or `127`), `'\\'`, non-ASCII bytes
  (`≥ 128`), non-`.pattern` `StreamConfig` variants (`.file`, `.pair`), and any non-`okCfg`
  event with immediate `ConsoleFsStep.exit errInval` (`22`) and zero FS RPCs.
- **Non-destructive `stat`-first semantics (`runFsTouchDyn_existing_no_write`,
  `runFsTouchDyn_afterWrite_no_send`):**
  Issues `DirCap.statReq path` on `ch0` and awaits `FsResp` on `ch1`:
  - `FsResp.okStat kind _ _`: emits `"exists: <path>\n"` via bounded `consoleWrite`
    (`splitBytesSlice maxChunkBytes` + `strOfBytes`), logs `tag=718 v0=0 v1=kind`, and exits
    `0` — **never** issuing an `FsReq.write` RPC.
  - `FsResp.err errNoEnt`: issues `DirCap.writeAtomicReq path ByteArray.empty` on `ch0` and
    awaits `FsResp` on `ch1`:
    - `FsResp.okWrite _`: emits `"created: <path>\n"` via bounded `consoleWrite`, logs
      `tag=718 v0=1 v1=0`, and exits `0`.
    - `FsResp.err ew` (e.g. `errAcces = 13` on a read-only `DirCap`): logs
      `tag=709 v0=ew v1=0` and exits `ew` (`runFsTouchDyn_write_err_fails_closed`).
  - Any other `FsResp.err e` on `stat`: logs `tag=709 v0=e v1=0` and exits `e`.
  - Any IPC channel error exits `32` (`EPIPE`); any unexpected `FsResp` variant, unexpected
    event, or `consoleWrite` failure exits `91`.
- **Unconditional `consoleWrite` slab safety (`runFsTouchDyn_consoleWrite_bounded`):**
  Every `ConsoleFsStep.consoleWrite text _` emitted by `runFsTouchDyn` across all states and
  events satisfies `text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093 bytes).
- **Zero-`NatLib`, `Init`-only pure Lean 4:** Uses `IxOS.Fs.{u64Eq, maxChunkBytes, errNoEnt,
  errInval}` and `IxOS.Util.{listApp, splitBytesSlice, strOfBytes}`, with zero `sorry`,
  `axiom`, `native_decide`, `bv_decide`, `partial`, or `unsafe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Touch

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Constants & Actor State Machine -/

/-- Maximum permitted target path length in bytes (`maxSafeFsPathBytes = 249`, strictly below
`linux_fs_sip.c`'s 250-byte limit and fitting comfortably inside a class-57 slab). -/
def maxTouchPathBytes : UInt64 := maxSafeFsPathBytes

/-- State machine for `runFsTouchDyn` (`init` MUST remain nullary constructor 0 / tag 0
so `ctor0Word 0 = 1` matches `tender.c` `ixos_actor_entry`). -/
inductive TouchState where
  | init
  | waitStatSend  (path : String) (pathBytes : List UInt8)
  | waitStatResp  (path : String) (pathBytes : List UInt8)
  | waitWriteSend (pathBytes : List UInt8)
  | waitWriteResp (pathBytes : List UInt8)
  | afterWrite    (pending : List UInt8) (created : UInt64) (kind : UInt64)
  | done          (code : UInt64)

/-! ## 2. Pure `IxCC`-Safe Bounded Length Check & Output Formatters -/

/-- Tail-recursive, structurally recursive O(`cap`) check returning `true` iff
`bs.length > cap.toNat` (zero `NatLib`, zero `UInt64` wraparound). -/
def pathBytesExceed (cap : UInt64) : List UInt8 → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq cap 0 then true
    else pathBytesExceed (cap - 1) rest

/-- Format the stdout line `"exists: <path>\n"` as raw bytes (zero `NatLib`). -/
def formatExistsLine (pathBytes : List UInt8) : List UInt8 :=
  listApp [101, 120, 105, 115, 116, 115, 58, 32] (listApp pathBytes [10])

/-- Format the stdout line `"created: <path>\n"` as raw bytes (zero `NatLib`). -/
def formatCreatedLine (pathBytes : List UInt8) : List UInt8 :=
  listApp [99, 114, 101, 97, 116, 101, 100, 58, 32] (listApp pathBytes [10])

private def emitOutput (bytes : List UInt8) (created kind : UInt64) :
    ConsoleFsStep TouchState :=
  let (head, tail) := splitBytesSlice maxChunkBytes bytes
  ConsoleFsStep.consoleWrite (strOfBytes head) (TouchState.afterWrite tail created kind)

/-! ## 3. Native `IxCC` Actor Driver (`runFsTouchDyn`) -/

/-- Pure-Ix **`ix-touch` Capability-Scoped Non-Destructive File Creation** actor driver
(`capFsActorDyn`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Starts on `ConsoleFsEvent.okCfg (StreamConfig.pattern path) _`, rejecting empty paths,
  paths `> maxTouchPathBytes` (`255` bytes), non-`.pattern` configs, and non-`okCfg` events
  with `ConsoleFsStep.exit errInval` (`22`).
- Queries `DirCap.statReq path`:
  - `FsResp.okStat kind _ _` -> emits `"exists: <path>\n"` via bounded `consoleWrite`,
    logs `tag=718 v0=0 v1=kind`, exits `0` (never writes or truncates).
  - `FsResp.err errNoEnt` -> issues `DirCap.writeAtomicReq path ByteArray.empty`:
    - `FsResp.okWrite _` -> emits `"created: <path>\n"` via bounded `consoleWrite`,
      logs `tag=718 v0=1 v1=0`, exits `0`.
    - `FsResp.err ew` -> logs `tag=709 v0=ew v1=0`, exits `ew`.
  - Any other `FsResp.err e` -> logs `tag=709 v0=e v1=0`, exits `e`.
- Fails closed on IPC errors (`exit 32`) and unexpected `FsResp`/events/`consoleWrite` errors
  (`exit 91`). -/
def runFsTouchDyn (st : TouchState) (ev : ConsoleFsEvent) : ConsoleFsStep TouchState :=
  match st with
  | TouchState.init =>
    match ev with
    | ConsoleFsEvent.okCfg (StreamConfig.pattern path) _ =>
      let pathBytes := path.toByteArray.data.toList
      if pathBytesExceed maxTouchPathBytes pathBytes ||
         !validRelPathBytes maxTouchPathBytes pathBytes then
        ConsoleFsStep.exit errInval
      else
        ConsoleFsStep.sendFrozen 0 (DirCap.statReq path)
          (TouchState.waitStatSend path pathBytes)
    | _ => ConsoleFsStep.exit errInval
  | TouchState.waitStatSend path pathBytes =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (TouchState.waitStatResp path pathBytes)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | TouchState.waitStatResp path pathBytes =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okStat kind _ _ =>
        emitOutput (formatExistsLine pathBytes) 0 kind
      | FsResp.err e =>
        if u64Eq e errNoEnt then
          ConsoleFsStep.sendFrozen 0 (DirCap.writeAtomicReq path ByteArray.empty)
            (TouchState.waitWriteSend pathBytes)
        else
          ConsoleFsStep.log 709 e 0 (TouchState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | TouchState.waitWriteSend pathBytes =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (TouchState.waitWriteResp pathBytes)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | TouchState.waitWriteResp pathBytes =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okWrite _ =>
        emitOutput (formatCreatedLine pathBytes) 1 0
      | FsResp.err ew =>
        ConsoleFsStep.log 709 ew 0 (TouchState.done ew)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | TouchState.afterWrite pending created kind =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | [] => ConsoleFsStep.log 718 created kind (TouchState.done 0)
      | _ :: _ => emitOutput pending created kind
    | _ => ConsoleFsStep.exit 91
  | TouchState.done code =>
    ConsoleFsStep.exit code

/-! ## 4. Machine-Checked Soundness, Slab-Safety & Fail-Closed Proofs -/

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    have hz : (a ^^^ a).toNat = 0 := by
      rw [UInt64.toNat_xor]
      apply Nat.eq_of_testBit_eq
      intro i
      simp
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

private theorem strOfBytes_size (bs : List UInt8) :
    (strOfBytes bs).toByteArray.size = bs.length := by
  have h := congrArg List.length (strOfBytes_toByteArray bs)
  rw [Array.length_toList, sanitizeAscii_length] at h
  exact h

/-- Exact specification of `pathBytesExceed`: returns `true` iff `cap.toNat < bs.length`
(holds for all byte-list lengths with zero `UInt64` wraparound). -/
theorem pathBytesExceed_iff (cap : UInt64) (bs : List UInt8) :
    pathBytesExceed cap bs = true ↔ cap.toNat < bs.length := by
  induction bs generalizing cap with
  | nil =>
    simp [pathBytesExceed]
  | cons _ rest ih =>
    unfold pathBytesExceed
    rw [u64Eq_eq_decide]
    by_cases hz : cap = 0
    · subst hz
      simp
    · have hpos : 0 < cap.toNat := by
        cases h : cap.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hz
        | succ _ => omega
      have hsub : (cap - 1).toNat = cap.toNat - 1 := by
        have hle : (1 : UInt64) ≤ cap := UInt64.le_iff_toNat_le.mpr hpos
        rw [UInt64.toNat_sub_of_le cap 1 hle]
        rfl
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, ih (cap - 1),
        hsub, List.length_cons]
      omega

/-- Exact byte-list specification of `formatExistsLine`. -/
theorem formatExistsLine_eq (pathBytes : List UInt8) :
    formatExistsLine pathBytes =
      [101, 120, 105, 115, 116, 115, 58, 32] ++ pathBytes ++ [10] := by
  simp [formatExistsLine, listApp_eq]

/-- Exact byte-list specification of `formatCreatedLine`. -/
theorem formatCreatedLine_eq (pathBytes : List UInt8) :
    formatCreatedLine pathBytes =
      [99, 114, 101, 97, 116, 101, 100, 58, 32] ++ pathBytes ++ [10] := by
  simp [formatCreatedLine, listApp_eq]

private theorem emitOutput_consoleWrite_bounded (bytes : List UInt8) (created kind : UInt64)
    (text : String) (next : TouchState)
    (h : emitOutput bytes created kind = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitOutput at h
  injection h with htext _
  subst htext
  rw [strOfBytes_size]
  exact splitBytesSlice_fst_length_le maxChunkBytes bytes

/-- **Bounded `consoleWrite` invariant on the executed `runFsTouchDyn`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsTouchDyn` (across all states and
events) satisfies `text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093 bytes), unconditionally
preventing `IxCC` class-58 slab OOM and `tender.c` buffer truncation. -/
theorem runFsTouchDyn_consoleWrite_bounded (st : TouchState) (ev : ConsoleFsEvent)
    (text : String) (next : TouchState)
    (h : runFsTouchDyn st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | pattern path =>
        dsimp only [runFsTouchDyn] at h
        split at h <;> cases h
      | _ => simp [runFsTouchDyn] at h
    | _ => simp [runFsTouchDyn] at h
  | waitStatSend path pathBytes =>
    cases ev <;> simp [runFsTouchDyn] at h
  | waitStatResp path pathBytes =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okStat kind sz mtime =>
        dsimp only [runFsTouchDyn] at h
        exact emitOutput_consoleWrite_bounded (formatExistsLine pathBytes) 0 kind text next h
      | err e =>
        dsimp only [runFsTouchDyn] at h
        cases he : u64Eq e errNoEnt <;> simp [he] at h
      | _ => simp [runFsTouchDyn] at h
    | _ => simp [runFsTouchDyn] at h
  | waitWriteSend pathBytes =>
    cases ev <;> simp [runFsTouchDyn] at h
  | waitWriteResp pathBytes =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okWrite written =>
        dsimp only [runFsTouchDyn] at h
        exact emitOutput_consoleWrite_bounded (formatCreatedLine pathBytes) 1 0 text next h
      | _ => simp [runFsTouchDyn] at h
    | _ => simp [runFsTouchDyn] at h
  | afterWrite pending created kind =>
    cases ev with
    | okWord w =>
      dsimp only [runFsTouchDyn] at h
      cases pending with
      | nil => cases h
      | cons b rest =>
        exact emitOutput_consoleWrite_bounded (b :: rest) created kind text next h
    | _ => simp [runFsTouchDyn] at h
  | done code =>
    simp [runFsTouchDyn] at h

/-- **No-clobber guarantee for existing paths:** when `stat` returns `FsResp.okStat`,
`runFsTouchDyn` transitions directly to `ConsoleFsStep.consoleWrite` (emitting the bounded
`"exists: <path>\n"` slice into `TouchState.afterWrite _ 0 kind`), and NEVER issues an
`FsReq.write` (or any `sendFrozen` RPC). -/
theorem runFsTouchDyn_existing_no_write (path : String) (pathBytes : List UInt8)
    (kind sz mtime info : UInt64) :
    let (head, tail) := splitBytesSlice maxChunkBytes (formatExistsLine pathBytes)
    runFsTouchDyn (TouchState.waitStatResp path pathBytes)
      (ConsoleFsEvent.okReply (FsResp.okStat kind sz mtime) info) =
      ConsoleFsStep.consoleWrite (strOfBytes head) (TouchState.afterWrite tail 0 kind) ∧
    (∀ ch req next,
      runFsTouchDyn (TouchState.waitStatResp path pathBytes)
        (ConsoleFsEvent.okReply (FsResp.okStat kind sz mtime) info) ≠
        ConsoleFsStep.sendFrozen ch req next) := by
  refine ⟨rfl, ?_⟩
  intro ch req next h
  cases h

/-- **Post-`okStat` zero-write preservation:** once `runFsTouchDyn` enters
`TouchState.afterWrite` (as after `FsResp.okStat`), no subsequent step ever emits
`ConsoleFsStep.sendFrozen` (and `TouchState.done` only emits `ConsoleFsStep.exit`). -/
theorem runFsTouchDyn_afterWrite_no_send (pending : List UInt8) (created kind : UInt64)
    (ev : ConsoleFsEvent) (ch : UInt64) (req : FsReq) (next : TouchState) :
    runFsTouchDyn (TouchState.afterWrite pending created kind) ev ≠
      ConsoleFsStep.sendFrozen ch req next := by
  intro h
  cases ev with
  | okWord _ =>
    cases pending with
    | nil => cases h
    | cons _ _ =>
      dsimp only [runFsTouchDyn, emitOutput] at h
      cases h
  | _ => cases h

/-- **Fail-closed startup config validation:** `runFsTouchDyn` exits immediately with
`errInval` (`22`) on empty path `""`, any oversized path with
`maxTouchPathBytes.toNat < path.toByteArray.size` (`> 249` bytes), any path rejected by
`validRelPathBytes maxTouchPathBytes` (e.g. `"."`, `".."`, leading/trailing `/`, `//`, `\`,
control bytes, non-ASCII `≥ 128`), any non-`.pattern` `StreamConfig` (`.file`, `.pair`), and
any non-`okCfg` startup event. -/
theorem runFsTouchDyn_rejects_bad_cfg (info : UInt64) :
    runFsTouchDyn TouchState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern "") info) =
      ConsoleFsStep.exit errInval ∧
    (∀ path : String, maxTouchPathBytes.toNat < path.toByteArray.size →
      runFsTouchDyn TouchState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern path) info) =
        ConsoleFsStep.exit errInval) ∧
    (∀ path : String, validRelPathBytes maxTouchPathBytes path.toByteArray.data.toList = false →
      runFsTouchDyn TouchState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern path) info) =
        ConsoleFsStep.exit errInval) ∧
    (∀ p : String,
      runFsTouchDyn TouchState.init (ConsoleFsEvent.okCfg (StreamConfig.file p) info) =
        ConsoleFsStep.exit errInval) ∧
    (∀ a b : String,
      runFsTouchDyn TouchState.init (ConsoleFsEvent.okCfg (StreamConfig.pair a b) info) =
        ConsoleFsStep.exit errInval) ∧
    (∀ ev : ConsoleFsEvent, (∀ cfg i, ev ≠ ConsoleFsEvent.okCfg cfg i) →
      runFsTouchDyn TouchState.init ev = ConsoleFsStep.exit errInval) := by
  refine ⟨rfl, ?_, ?_, fun _ => rfl, fun _ _ => rfl, ?_⟩
  · intro path hgt
    have hlen : path.toByteArray.data.toList.length = path.toByteArray.size :=
      Array.length_toList
    have hex : pathBytesExceed maxTouchPathBytes path.toByteArray.data.toList = true :=
      (pathBytesExceed_iff maxTouchPathBytes path.toByteArray.data.toList).mpr
        (by rw [hlen]; exact hgt)
    simp [runFsTouchDyn, hex]
  · intro path hinv
    simp [runFsTouchDyn, hinv]
  · intro ev hne
    cases ev with
    | okCfg cfg i => exact absurd rfl (hne cfg i)
    | init => rfl
    | okWord _ => rfl
    | okObj _ _ => rfl
    | err _ => rfl
    | okReply _ _ => rfl

/-- **Valid startup config issues `DirCap.statReq`:** any safe relative path accepted by
`validRelPathBytes maxTouchPathBytes` with `path.toByteArray.size ≤ maxTouchPathBytes.toNat`
(`1..249` bytes) issues `stat` on `ch0`. -/
theorem runFsTouchDyn_valid_cfg_stats (path : String) (info : UInt64)
    (hLe : path.toByteArray.size ≤ maxTouchPathBytes.toNat)
    (hValid : validRelPathBytes maxTouchPathBytes path.toByteArray.data.toList = true) :
    runFsTouchDyn TouchState.init (ConsoleFsEvent.okCfg (StreamConfig.pattern path) info) =
      ConsoleFsStep.sendFrozen 0 (DirCap.statReq path)
        (TouchState.waitStatSend path path.toByteArray.data.toList) := by
  have hlen : path.toByteArray.data.toList.length = path.toByteArray.size :=
    Array.length_toList
  have hnot : pathBytesExceed maxTouchPathBytes path.toByteArray.data.toList = false := by
    cases hex : pathBytesExceed maxTouchPathBytes path.toByteArray.data.toList with
    | false => rfl
    | true =>
      have hgt := (pathBytesExceed_iff maxTouchPathBytes path.toByteArray.data.toList).mp hex
      omega
  simp [runFsTouchDyn, hnot, hValid]

/-- **Missing-file creation:** when `stat` returns `FsResp.err errNoEnt`, `runFsTouchDyn`
issues `DirCap.writeAtomicReq path ByteArray.empty` on `ch0` (creating an empty 0-byte file). -/
theorem runFsTouchDyn_stat_noent_writes_empty (path : String) (pathBytes : List UInt8)
    (info : UInt64) :
    runFsTouchDyn (TouchState.waitStatResp path pathBytes)
      (ConsoleFsEvent.okReply (FsResp.err errNoEnt) info) =
      ConsoleFsStep.sendFrozen 0 (DirCap.writeAtomicReq path ByteArray.empty)
        (TouchState.waitWriteSend pathBytes) := by
  have heq : u64Eq errNoEnt errNoEnt = true := by
    rw [u64Eq_eq_decide]
    rfl
  simp [runFsTouchDyn, heq]

/-- **Non-`ENOENT` stat error propagation:** when `stat` fails with any `e ≠ errNoEnt`
(for example `EACCES`, `ENOTDIR`), `runFsTouchDyn` logs `tag=709 v0=e v1=0` into
`TouchState.done e` and exits with `e` on the next step without issuing a write. -/
theorem runFsTouchDyn_stat_other_err_fails_closed (path : String) (pathBytes : List UInt8)
    (e info : UInt64) (hne : e ≠ errNoEnt) (evNext : ConsoleFsEvent) :
    runFsTouchDyn (TouchState.waitStatResp path pathBytes)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (TouchState.done e) ∧
    runFsTouchDyn (TouchState.done e) evNext =
      ConsoleFsStep.exit e := by
  have hfalse : u64Eq e errNoEnt = false := by
    rw [u64Eq_eq_decide]
    simp [hne]
  refine ⟨?_, rfl⟩
  simp [runFsTouchDyn, hfalse]

/-- **Fail-closed create error propagation:** if `DirCap.writeAtomicReq` fails with
`FsResp.err e` (for example `errAcces = 13` on a read-only `DirCap`), `runFsTouchDyn` logs
`tag=709 v0=e v1=0` into `TouchState.done e`, and the next step exits with `e`. -/
theorem runFsTouchDyn_write_err_fails_closed (pathBytes : List UInt8)
    (e info : UInt64) (evNext : ConsoleFsEvent) :
    runFsTouchDyn (TouchState.waitWriteResp pathBytes)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (TouchState.done e) ∧
    runFsTouchDyn (TouchState.done e) evNext =
      ConsoleFsStep.exit e :=
  ⟨rfl, rfl⟩

end IxOS.Util.Touch
