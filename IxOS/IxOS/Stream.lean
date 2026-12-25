import IxOS.Fs

/-!
# `IxOS.Stream` — Typed Zero-Copy Streams & Concurrent Pipelines

Provides the canonical Monitor-typed IxOS stream protocol (`StreamMsg`), explicit typed
stream endpoints (`StreamIn`, `StreamOut`), tail-recursive O(1)-stack byte transforms with
machine-checked chunk-invariance and idempotence proofs, and reusable pure-Ix pipeline
actor drivers:

- `runStreamMap`       — `StreamIn` → pure `ByteArray → ByteArray` transform → `StreamOut`
- `runStreamPass`      — `StreamIn` → **zero-copy `PF_R` forwarding** → `StreamOut` (0 bytes copied!)
- `runStreamStatsSink` — `StreamIn` → streaming `TextStats` verifier (`eof` byte & chunk check)
- `runFsSource`        — attenuated `DirCap` → multi-chunk `StreamOut` producer
- `runFsSink`          — `StreamIn` → attenuated `DirCap` multi-chunk writer (`EACCES` on RO!)

## Why Typed Zero-Copy Streams Instead of Untyped Unix Pipes?
- **Hardware-enforced `PF_R` zero-copy sharing:** Every `StreamMsg.chunk` lives in a single
  frozen immutable arena (`rc = INT32_MIN`, `PROT_READ`). A forwarding or filter stage
  (`runStreamPass`) passes the exact `PF_R` `ArenaId` downstream with **zero byte copies**
  and **zero slab allocations**.
- **256-bit Ixon v5 type enforcement:** Channels carrying `StreamMsg` are pinned by the real
  α-invariant Ixon v5 hash `streamMsgTypeHash` (`eab94a63..3c70`); the Monitor refuses any
  mismatched message or channel binding.
- **Cooperative bounded-channel backpressure & O(1) slabs:** Bounded stream channels (e.g.
  `cap = 4`) yield cooperatively on `-EAGAIN` when full, abort cleanly on `-EPIPE` when a
  downstream stage fails closed (e.g. `EACCES`), and drop consumed `PF_R` arenas automatically
  at every `recv` boundary so arbitrarily long streams run in constant slabs.
-/

namespace IxOS.Stream

open IxOS.Fs

/-! ## 1. Canonical Stream Protocol (`StreamMsg`) & Pinned Ixon v5 Type Hash -/

/-- Canonical Monitor-typed stream message ADT (tags `0..2`; zero nullary constructors so
every message is a uniform `PF_R` `IxCC` heap cell at slab offset `640`).
Real α-invariant 256-bit Ixon v5 hash:
`eab94a63694bc85d240ece19ee722e0605ab8620a55a0536eaa18a70c5ae3c70`. -/
inductive StreamMsg where
  | chunk (seq : UInt64) (data : ByteArray)
  | eof   (totalBytes totalChunks : UInt64)
  | err   (errno : UInt64)

/-- Pinned α-invariant 256-bit Ixon v5 hash of `StreamMsg` (matches `IXOS_STREAM_MSG_TYPE`). -/
def streamMsgTypeHash : Digest :=
  { w0 := 0xeab94a63694bc85d
    w1 := 0x240ece19ee722e06
    w2 := 0x05ab8620a55a0536
    w3 := 0xeaa18a70c5ae3c70 }

/-- Explicit receive endpoint capability for a `Chan StreamMsg`. -/
structure StreamIn where
  chan : UInt64

/-- Explicit send endpoint capability for a `Chan StreamMsg`. -/
structure StreamOut where
  chan : UInt64

/-! ## 2. Tail-Recursive `IxCC`-Friendly Byte Transforms & Soundness Proofs -/

/-- Convert lowercase ASCII `'a'..'z'` (`97..122`) to uppercase `'A'..'Z'` (`65..90`),
leaving all other bytes unchanged. Uses `IxOS.Fs.u64Lt` so `IxCC` emits zero `NatLib` calls. -/
def asciiUpperByte (b : UInt8) : UInt8 :=
  let n := b.toUInt64
  if u64Lt 96 n && u64Lt n 123 then b - 32 else b

private def reverseAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => reverseAcc (x :: acc) xs

private def asciiUpperListRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: rest => asciiUpperListRev (asciiUpperByte b :: acc) rest

/-- Tail-recursive O(1)-stack ASCII uppercase over a byte list (safe on 4,093-byte chunks!). -/
def asciiUpperList (bs : List UInt8) : List UInt8 :=
  reverseAcc [] (asciiUpperListRev [] bs)

/-- Tail-recursive O(1)-stack ASCII uppercase over a `ByteArray` chunk. -/
def asciiUpperBytes (bs : ByteArray) : ByteArray :=
  ByteArray.mk (asciiUpperList bs.data.toList).toArray

private theorem reverseAcc_eq {α : Type} (acc xs : List α) :
    reverseAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [reverseAcc]
  | cons x rest ih =>
    simp [reverseAcc, ih, List.reverse_cons, List.append_assoc]

private theorem asciiUpperListRev_eq (acc xs : List UInt8) :
    asciiUpperListRev acc xs = (xs.map asciiUpperByte).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [asciiUpperListRev]
  | cons b rest ih =>
    simp [asciiUpperListRev, ih, List.map_cons, List.reverse_cons, List.append_assoc]

/-- Specification theorem: tail-recursive `asciiUpperList` equals `List.map asciiUpperByte`. -/
theorem asciiUpperList_eq_map (bs : List UInt8) :
    asciiUpperList bs = bs.map asciiUpperByte := by
  simp [asciiUpperList, reverseAcc_eq, asciiUpperListRev_eq]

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
    | succ k => simp [h]

/-- Exact specification of branchless `IxOS.Fs.u64Lt` on `< 2^63` words. -/
theorem u64Lt_eq_decide {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = decide (a.toNat < b.toNat) := by
  unfold u64Lt
  rw [u64Eq_eq_decide, u64Eq_eq_decide]
  have hshift : ∀ x : UInt64, (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
    intro x
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  by_cases heq : a = b
  · subst heq; simp
  · have hneNat : a.toNat ≠ b.toNat := fun h => heq (UInt64.toNat_inj.mp h)
    by_cases hlt : a.toNat < b.toNat
    · have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
      have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le b a hle
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat = 0 := by
        rw [hshift, hsub]; exact Nat.div_eq_of_lt (by omega)
      have hzero : (b - a) >>> (63 : UInt64) = 0 := UInt64.toNat_inj.mp hdiv
      simp [heq, hlt, hzero]
    · have hgt : b.toNat < a.toNat := by omega
      have hsub : (b - a).toNat = 2 ^ 64 - a.toNat + b.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat ≠ 0 := by
        rw [hshift, hsub]
        have hpos : 1 ≤ (2 ^ 64 - a.toNat + b.toNat) / 2 ^ 63 :=
          Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63) |>.mpr (by omega)
        omega
      have hnz : (b - a) >>> (63 : UInt64) ≠ 0 := fun hz => hdiv (by rw [hz]; rfl)
      simp [heq, hlt, hnz]

private theorem asciiUpperByte_spec (b : UInt8) :
    asciiUpperByte b = if 96 < b.toNat ∧ b.toNat < 123 then b - 32 else b := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have h1 : u64Lt 96 b.toUInt64 = decide (96 < b.toNat) := by
    rw [u64Lt_eq_decide (by decide) (by omega), hb64]; rfl
  have h2 : u64Lt b.toUInt64 123 = decide (b.toNat < 123) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  unfold asciiUpperByte
  simp [h1, h2]

/-- **Idempotence theorem:** uppercasing a byte twice equals uppercasing it once. -/
theorem asciiUpperByte_idem (b : UInt8) :
    asciiUpperByte (asciiUpperByte b) = asciiUpperByte b := by
  rw [asciiUpperByte_spec b]
  split
  · rename_i hrange
    rw [asciiUpperByte_spec (b - 32)]
    have hle : (32 : UInt8) ≤ b := UInt8.le_iff_toNat_le.mpr (by show 32 ≤ b.toNat; omega)
    have hsub : (b - 32).toNat = b.toNat - 32 := UInt8.toNat_sub_of_le b 32 hle
    have hnot : ¬ (96 < (b - 32).toNat ∧ (b - 32).toNat < 123) := by omega
    simp [hnot]
  · rename_i hnot
    rw [asciiUpperByte_spec b]
    simp [hnot]

/-- **Length preservation:** `asciiUpperList` never alters chunk length. -/
theorem asciiUpperList_length (bs : List UInt8) :
    (asciiUpperList bs).length = bs.length := by
  rw [asciiUpperList_eq_map, List.length_map]

/-- **Chunk-boundary invariance theorem:** streaming `asciiUpperList` across any chunk split
`bs₁ ++ bs₂` yields the exact same output bytes as transforming the whole file at once. -/
theorem asciiUpperList_append (bs₁ bs₂ : List UInt8) :
    asciiUpperList (bs₁ ++ bs₂) = asciiUpperList bs₁ ++ asciiUpperList bs₂ := by
  rw [asciiUpperList_eq_map, asciiUpperList_eq_map, asciiUpperList_eq_map, List.map_append]

/-- **List idempotence:** applying `asciiUpperList` twice is identical to applying it once. -/
theorem asciiUpperList_idem (bs : List UInt8) :
    asciiUpperList (asciiUpperList bs) = asciiUpperList bs := by
  rw [asciiUpperList_eq_map, asciiUpperList_eq_map, List.map_map]
  exact List.map_congr_left fun b _ => asciiUpperByte_idem b

/-! ## 3. Actor ABI Types for Pure-Stream & FS-Bridge Pipeline Stages -/

/-- Low-level actor event for pure `StreamMsg` pipeline stages (`ixos_actor_entry` tags `0..4`). -/
inductive StreamActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (msg : StreamMsg) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : StreamMsg) (info : UInt64)

/-- Low-level actor step for pure `StreamMsg` pipeline stages (`ixos_actor_entry` tags `0..8`). -/
inductive StreamActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : StreamMsg) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : StreamMsg) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : StreamMsg) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : StreamMsg) (retOwned : UInt64) (next : S)

/-- Dual-type actor event for FS ↔ Stream bridge stages (`runFsSource`, `runFsSink`):
- `recv 0` delivers `okObj (msg : StreamMsg)` (`tag 2`)
- `recv 1` delivers `okReply (rep : FsResp)` (`tag 4`) -/
inductive BridgeActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (msg : StreamMsg) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : FsResp) (info : UInt64)

/-- Dual-type actor step for FS ↔ Stream bridge stages (`ixos_actor_entry` tags `0..9`):
- `sendFs` (`tag 3`): sends `FsReq` over a `DirCap` request channel
- `sendStream` (`tag 9`): sends `StreamMsg` over a `StreamOut` channel -/
inductive BridgeActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFs     (chanIdx : UInt64) (val : FsReq) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : FsReq) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)
  | sendStream (chanIdx : UInt64) (val : StreamMsg) (next : S)

/-! ## 4. Reusable Pure-Ix Pipeline Stage Drivers -/

/-- State machine for `runStreamMap` (`init` is nullary tag 0). -/
inductive MapState where
  | init
  | waitIn    (outBytes outChunks : UInt64)
  | afterSend (outBytes outChunks : UInt64)
  | afterEof  (outBytes outChunks : UInt64)
  | afterErr  (errno : UInt64)
  | done      (code : UInt64)

/-- Reusable pure-Ix **Stream → Stream Transform** actor driver:
- `ch0` (`StreamIn`): receives `PF_R` `StreamMsg` chunks
- `ch1` (`StreamOut`): emits transformed `PF_R` `StreamMsg` chunks with cooperative backpressure
- Logs `actor-log tag=620 v0=<outBytes> v1=<outChunks>` on clean `eof`, or `tag=629` on error. -/
def runStreamMap (f : ByteArray → ByteArray) (st : MapState) (ev : StreamActorEvent) :
    StreamActorStep MapState :=
  match st with
  | MapState.init =>
    StreamActorStep.recv 0 (MapState.waitIn 0 0)
  | MapState.waitIn outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk seq data =>
        let data' := f data
        let n := byteArrayLenU64 data'
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk seq data')
          (MapState.afterSend (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (MapState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (MapState.afterErr e)
    | _ => StreamActorStep.exit 32
  | MapState.afterSend outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.recv 0 (MapState.waitIn outBytes outChunks)
    | _ => StreamActorStep.exit 32 -- EPIPE: downstream closed early
  | MapState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 620 outBytes outChunks (MapState.done 0)
    | _ => StreamActorStep.exit 32
  | MapState.afterErr e =>
    StreamActorStep.log 629 e 0 (MapState.done e)
  | MapState.done code =>
    StreamActorStep.exit code

/-- State machine for `runStreamPass` (`init` is nullary tag 0). -/
inductive PassState where
  | init
  | waitIn    (chunks : UInt64)
  | afterSend (chunks : UInt64)
  | afterEof  (totalBytes totalChunks : UInt64)
  | afterErr  (errno : UInt64)
  | done      (code : UInt64)

/-- Reusable pure-Ix **Zero-Copy `PF_R` Passthrough** actor driver:
Forwards every received `StreamMsg` `PF_R` arena directly from `ch0` to `ch1` without
copying or reallocating the payload (`ixos_actor_entry` detects `held_arenas[ai]` with
matching `IXOS_STREAM_MSG_TYPE` and forwards the exact `ArenaId` zero-copy!).
Logs `actor-log tag=621 v0=<totalBytes> v1=<totalChunks>` on clean `eof`. -/
def runStreamPass (st : PassState) (ev : StreamActorEvent) : StreamActorStep PassState :=
  match st with
  | PassState.init =>
    StreamActorStep.recv 0 (PassState.waitIn 0)
  | PassState.waitIn chunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ _ =>
        StreamActorStep.sendFrozen 1 msg (PassState.afterSend (chunks + 1))
      | StreamMsg.eof totalBytes totalChunks =>
        StreamActorStep.sendFrozen 1 msg (PassState.afterEof totalBytes totalChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 msg (PassState.afterErr e)
    | _ => StreamActorStep.exit 32
  | PassState.afterSend chunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.recv 0 (PassState.waitIn chunks)
    | _ => StreamActorStep.exit 32
  | PassState.afterEof totalBytes totalChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 621 totalBytes totalChunks (PassState.done 0)
    | _ => StreamActorStep.exit 32
  | PassState.afterErr e =>
    StreamActorStep.log 629 e 0 (PassState.done e)
  | PassState.done code =>
    StreamActorStep.exit code

/-- State machine for `runStreamStatsSink` (`init` is nullary tag 0). -/
inductive StatsSinkState where
  | init
  | waitIn (stats : TextStats) (chunks : UInt64)
  | log2   (words lines chunks okFlag : UInt64)
  | log3   (chunks okFlag : UInt64)
  | done   (code : UInt64)

/-- Reusable pure-Ix **Streaming `TextStats` Sink** actor driver:
- `ch0` (`StreamIn`): consumes `PF_R` `StreamMsg` chunks in O(1) slabs (each `PF_R` arena
  is automatically released before the next `recv`).
- Verifies `eof.totalBytes == stats.bytes` and `eof.totalChunks == chunks`.
- Logs `tag=631 (bytes, sum)`, `tag=632 (words, lines)`, `tag=633 (chunks, okFlag)`. -/
def runStreamStatsSink (st : StatsSinkState) (ev : StreamActorEvent) :
    StreamActorStep StatsSinkState :=
  match st with
  | StatsSinkState.init =>
    StreamActorStep.recv 0 (StatsSinkState.waitIn TextStats.empty 0)
  | StatsSinkState.waitIn stats chunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        StreamActorStep.recv 0 (StatsSinkState.waitIn (TextStats.updateBytes stats data) (chunks + 1))
      | StreamMsg.eof totalBytes totalChunks =>
        let okFlag : UInt64 :=
          if u64Eq stats.bytes totalBytes && u64Eq chunks totalChunks then 1 else 0
        StreamActorStep.log 631 stats.bytes stats.bsum
          (StatsSinkState.log2 stats.words stats.lines chunks okFlag)
      | StreamMsg.err e =>
        StreamActorStep.log 639 e 0 (StatsSinkState.done e)
    | _ => StreamActorStep.exit 91
  | StatsSinkState.log2 words lines chunks okFlag =>
    StreamActorStep.log 632 words lines (StatsSinkState.log3 chunks okFlag)
  | StatsSinkState.log3 chunks okFlag =>
    StreamActorStep.log 633 chunks okFlag (StatsSinkState.done (if u64Eq okFlag 1 then 0 else 5))
  | StatsSinkState.done code =>
    StreamActorStep.exit code

/-- State machine for `runFsSource` (`init` is nullary tag 0). -/
inductive FsSrcState where
  | init
  | waitFsSend    (off seq : UInt64)
  | waitFsResp    (off seq : UInt64)
  | waitChunkSend (off seq : UInt64) (more : Bool)
  | waitEofSend   (totalBytes totalChunks : UInt64)
  | waitErrSend   (errno : UInt64)
  | done          (code : UInt64)

/-- Reusable pure-Ix **FS `DirCap` → `StreamOut` Source** bridge actor driver:
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`), `ch2` = `StreamOut` (`StreamMsg`)
- Reads `path` in `maxChunkBytes` (4,093-byte) chunks and streams `StreamMsg.chunk` + `StreamMsg.eof`
  (or propagates `StreamMsg.err` on FS errors). Logs `tag=610 (totalBytes, totalChunks)`. -/
def runFsSource (path : String) (st : FsSrcState) (ev : BridgeActorEvent) :
    BridgeActorStep FsSrcState :=
  match st with
  | FsSrcState.init =>
    BridgeActorStep.sendFs 0 (DirCap.readReq path 0 maxChunkBytes) (FsSrcState.waitFsSend 0 0)
  | FsSrcState.waitFsSend off seq =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (FsSrcState.waitFsResp off seq)
    | _ => BridgeActorStep.exit 81
  | FsSrcState.waitFsResp off seq =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okBytes totalSize _ data =>
        let got := byteArrayLenU64 data
        if u64Eq got 0 then
          BridgeActorStep.sendStream 2 (StreamMsg.eof off seq) (FsSrcState.waitEofSend off seq)
        else
          let off' := off + got
          let seq' := seq + 1
          let more := u64Lt off' totalSize
          BridgeActorStep.sendStream 2 (StreamMsg.chunk seq data)
            (FsSrcState.waitChunkSend off' seq' more)
      | FsResp.err e =>
        BridgeActorStep.sendStream 2 (StreamMsg.err e) (FsSrcState.waitErrSend e)
      | _ => BridgeActorStep.exit 82
    | _ => BridgeActorStep.exit 83
  | FsSrcState.waitChunkSend off seq more =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      if more then
        BridgeActorStep.sendFs 0 (DirCap.readReq path off maxChunkBytes)
          (FsSrcState.waitFsSend off seq)
      else
        BridgeActorStep.sendStream 2 (StreamMsg.eof off seq) (FsSrcState.waitEofSend off seq)
    | _ => BridgeActorStep.exit 32 -- EPIPE: downstream closed early
  | FsSrcState.waitEofSend totalBytes totalChunks =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.log 610 totalBytes totalChunks (FsSrcState.done 0)
    | _ => BridgeActorStep.exit 32
  | FsSrcState.waitErrSend e =>
    BridgeActorStep.log 619 e 0 (FsSrcState.done e)
  | FsSrcState.done code =>
    BridgeActorStep.exit code

/-- State machine for `runFsSink` (`init` is nullary tag 0). -/
inductive FsSinkState where
  | init
  | waitStream    (off chunks : UInt64)
  | waitFsSend    (off chunks : UInt64)
  | waitFsResp    (off chunks : UInt64)
  | waitEmptySend
  | waitEmptyResp
  | done          (code : UInt64)

/-- Reusable pure-Ix **`StreamIn` → FS `DirCap` Writer Sink** bridge actor driver:
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `DirCap.respChan` (`FsResp`), `ch2` = `DirCap.reqChan` (`FsReq`)
- Writes chunk 0 with `openCreateTrunc` and chunks `1..k` with positional `pwrite` (`flags = 0`).
- Logs `tag=640 (writtenBytes, chunks)` on success, or `tag=643 (errno, 0)` and exits `errno`
  (e.g. `13 EACCES` when confined to a read-only `DirCap`!). -/
def runFsSink (path : String) (st : FsSinkState) (ev : BridgeActorEvent) :
    BridgeActorStep FsSinkState :=
  match st with
  | FsSinkState.init =>
    BridgeActorStep.recv 0 (FsSinkState.waitStream 0 0)
  | FsSinkState.waitStream off chunks =>
    match ev with
    | BridgeActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        BridgeActorStep.sendFs 2 (DirCap.writeChunkReq path off data (u64Eq chunks 0))
          (FsSinkState.waitFsSend off chunks)
      | StreamMsg.eof _ _ =>
        if u64Eq chunks 0 then
          BridgeActorStep.sendFs 2 (DirCap.writeAtomicReq path ByteArray.empty)
            FsSinkState.waitEmptySend
        else
          BridgeActorStep.log 640 off chunks (FsSinkState.done 0)
      | StreamMsg.err e =>
        BridgeActorStep.log 649 e 0 (FsSinkState.done e)
    | _ => BridgeActorStep.exit 85
  | FsSinkState.waitFsSend off chunks =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (FsSinkState.waitFsResp off chunks)
    | _ => BridgeActorStep.exit 86
  | FsSinkState.waitFsResp off chunks =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okWrite n =>
        BridgeActorStep.recv 0 (FsSinkState.waitStream (off + n) (chunks + 1))
      | FsResp.err e =>
        BridgeActorStep.log 643 e 0 (FsSinkState.done e)
      | _ => BridgeActorStep.exit 87
    | _ => BridgeActorStep.exit 88
  | FsSinkState.waitEmptySend =>
    match ev with
    | BridgeActorEvent.okWord _ => BridgeActorStep.recv 1 FsSinkState.waitEmptyResp
    | _ => BridgeActorStep.exit 86
  | FsSinkState.waitEmptyResp =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okWrite _ => BridgeActorStep.log 640 0 0 (FsSinkState.done 0)
      | FsResp.err e => BridgeActorStep.log 643 e 0 (FsSinkState.done e)
      | _ => BridgeActorStep.exit 87
    | _ => BridgeActorStep.exit 88
  | FsSinkState.done code =>
    BridgeActorStep.exit code

end IxOS.Stream
