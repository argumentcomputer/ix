import IxOS.Util.Common

/-!
# `IxOS.Util.Echo` — Pure-Ix Literal Escape-Decoding Stream Producer (`ix-echo`)

Pure-Ix stream source actor (`capStreamSrcLit`, zero filesystem capabilities, zero `NatLib`)
that receives a literal string via `StreamActorEvent.okCfg (StreamConfig.pattern text) _`,
decodes backslash escapes (`\n`, `\r`, `\t`, `\s`, `\0`, `\\`) via `IxOS.Util.unescapeBytes`,
and lazily emits the decoded bytes on `ch0` (`StreamOut StreamMsg`) in slices of at most
`maxChunkBytes` (`4,093` bytes) using `IxOS.Util.splitBytesSlice`, with no upper bound on
chunk count.

## Wire Protocol & Capability Profile (`capStreamSrcLit`)
- **Zero FS channels, zero input channels:** `ch0 = StreamOut (StreamMsg)` (every `sendFrozen`
  targets channel `0`, never channel `1`; `recv` is never issued).
- **Startup (`EchoState.init`, nullary constructor tag 0):** expects
  `StreamActorEvent.okCfg (StreamConfig.pattern text) _`. Any non-`.pattern` `StreamConfig` or
  non-`okCfg` event fails closed immediately with `StreamActorStep.exit errInval` (`22`).
- **Invalid escape sequences:** on unknown escape or trailing `\`, emits
  `StreamMsg.err errInval` on `ch0`, logs `tag=709 v0=22 v1=0`, and exits `errInval` (`22`).
- **Valid payloads:** emits `0..k` non-empty `StreamMsg.chunk seq data` messages (`data.size ≤
  4,093`, no 64-chunk truncation cap) followed by `StreamMsg.eof totalBytes totalChunks`, logs
  `tag=717 v0=totalBytes v1=totalChunks`, and exits `0`.
- **Downstream close (`EPIPE`):** any non-`okWord` event during `sending` or `afterEof` exits
  immediately with `32` (`EPIPE`).

## Machine-Checked Guarantees (Standard Lean Axioms Only)
- `echoSlices_nil`, `echoSlices_flatten`, `echoSlices_chunk_length_le`,
  `echoSlices_chunk_ne_nil`, `echoSlices_flatten_length`, `echoSlices_unescape_no_backslash`
- `runStreamEchoLit_chunk_bounded`: every emitted `StreamMsg.chunk` satisfies
  `data.size ≤ maxChunkBytes.toNat` (`4,093B`).
- `runStreamEchoLit_chan_zero` & `runStreamEchoLit_never_recv`: every `sendFrozen` targets
  channel `0`, and `recv` is never issued.
- `runStreamEchoLit_rejects_bad_cfg`, `runStreamEchoLit_invalid_escape_emits_err`,
  `runStreamEchoLit_empty_emits_eof`, `runStreamEchoLit_afterErr_logs`,
  `runStreamEchoLit_afterEof_logs`, `runStreamEchoLit_done_exits`,
  `runStreamEchoLit_epipe_sending`, `runStreamEchoLit_epipe_afterEof`
- `echoTraceSending_spec` & `runStreamEchoLit_reassembles`: running the executed
  `runStreamEchoLit` from `EchoState.init` emits the exact slices of `echoSlices decoded`,
  reassembling verbatim to `decoded` with `eof` chunk count `UInt64.ofNat (echoSlices decoded).length`.
-/

set_option autoImplicit false

namespace IxOS.Util.Echo

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Actor State Machine & Executed Driver (`runStreamEchoLit`) -/

/-- State machine for `runStreamEchoLit` (`init` MUST remain nullary constructor tag 0).
`sending` carries only immediate scalar `List UInt8` bytes and unboxed `UInt64` counters
(zero pointers into the startup `PF_R` `StreamConfig` arena). -/
inductive EchoState where
  | init
  | sending  (rem : List UInt8) (totBytes seq : UInt64)
  | afterEof (totBytes seq : UInt64)
  | afterErr (errno : UInt64)
  | done     (code : UInt64)

/-- Lazily emit either `StreamMsg.eof` (when `rem = []`) or the next `≤ maxChunkBytes`
(`4,093B`) slice of `rem` via `IxOS.Util.splitBytesSlice maxChunkBytes` on `ch0`.
Zero `NatLib`, O(1) stack, no fixed chunk-count limit. -/
private def emitNext (rem : List UInt8) (totBytes seq : UInt64) :
    StreamActorStep EchoState :=
  match rem with
  | [] =>
    StreamActorStep.sendFrozen 0 (StreamMsg.eof totBytes seq)
      (EchoState.afterEof totBytes seq)
  | _ :: _ =>
    let (hd, tl) := splitBytesSlice maxChunkBytes rem
    let n := listLenU64 hd
    StreamActorStep.sendFrozen 0
      (StreamMsg.chunk seq (ByteArray.mk hd.toArray))
      (EchoState.sending tl (totBytes + n) (seq + 1))

/-- Pure-Ix **`ix-echo` Literal Escape-Decoding Stream Source** actor driver (`capStreamSrcLit`):
- `ch0` = `StreamOut` (`StreamMsg`); zero input or FS channels.
- Expects startup `StreamActorEvent.okCfg (StreamConfig.pattern text) _`; fails closed with
  `errInval` (`22`) on any other event or `StreamConfig` variant.
- Decodes `text` with `IxOS.Util.unescapeBytes`:
  - `none`: sends `StreamMsg.err errInval` on `ch0`, logs `tag=709 v0=22 v1=0`, exits `22`.
  - `some decoded`: lazily slices `decoded` in `≤ maxChunkBytes` (`4,093B`) chunks on `ch0`,
    emits `StreamMsg.eof totBytes seq`, logs `tag=717 v0=totBytes v1=seq`, exits `0`.
- On downstream close (`EPIPE`, non-`okWord` during `sending` or `afterEof`): exits `32`. -/
def runStreamEchoLit (st : EchoState) (ev : StreamActorEvent) :
    StreamActorStep EchoState :=
  match st with
  | EchoState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pattern text) _ =>
      match unescapeBytes text.toByteArray.data.toList with
      | none =>
        StreamActorStep.sendFrozen 0 (StreamMsg.err errInval)
          (EchoState.afterErr errInval)
      | some decoded =>
        emitNext decoded 0 0
    | _ =>
      StreamActorStep.exit errInval
  | EchoState.sending rem totBytes seq =>
    match ev with
    | StreamActorEvent.okWord _ =>
      emitNext rem totBytes seq
    | _ =>
      StreamActorStep.exit 32
  | EchoState.afterEof totBytes seq =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 717 totBytes seq (EchoState.done 0)
    | _ =>
      StreamActorStep.exit 32
  | EchoState.afterErr e =>
    StreamActorStep.log 709 e 0 (EchoState.done e)
  | EchoState.done code =>
    StreamActorStep.exit code

/-! ## 2. Pure Recursive Slicing Specification (`echoSlices`) & Executed Trace -/

/-- Recursively slice `bs` into `≤ maxChunkBytes` (`4,093B`) byte lists using
`IxOS.Util.splitBytesSlice maxChunkBytes`, matching the exact chunk sequence emitted lazily
by `runStreamEchoLit` (with no fixed chunk-count truncation cap). -/
def echoSlices (bs : List UInt8) : List (List UInt8) :=
  match bs with
  | [] => []
  | b :: rest =>
    let p := splitBytesSlice maxChunkBytes (b :: rest)
    p.1 :: echoSlices p.2
termination_by bs.length
decreasing_by
  exact splitBytesSlice_snd_length_lt maxChunkBytes (by decide) (b :: rest) (by simp)

/-- Execute `runStreamEchoLit` repeatedly from `EchoState.sending rem totBytes seq` under
normal `StreamActorEvent.okWord 0` acknowledgements until `StreamMsg.eof`, returning
`(emittedChunks, eofTotalBytes, eofTotalChunks)`. -/
def echoTraceSending (rem : List UInt8) (totBytes seq : UInt64) :
    List ByteArray × UInt64 × UInt64 :=
  match rem with
  | [] =>
    match runStreamEchoLit (EchoState.sending [] totBytes seq) (StreamActorEvent.okWord 0) with
    | StreamActorStep.sendFrozen _ (StreamMsg.eof tb tc) _ => ([], tb, tc)
    | _ => ([], 0, 0)
  | b :: rest =>
    match _hstep : runStreamEchoLit (EchoState.sending (b :: rest) totBytes seq)
        (StreamActorEvent.okWord 0) with
    | StreamActorStep.sendFrozen _ (StreamMsg.chunk _ data) (EchoState.sending tl tb' seq') =>
      let (more, eofB, eofC) := echoTraceSending tl tb' seq'
      (data :: more, eofB, eofC)
    | _ => ([], 0, 0)
termination_by rem.length
decreasing_by
  dsimp only [runStreamEchoLit, emitNext] at _hstep
  injection _hstep with _ _ hst
  injection hst with htl _ _
  rw [← htl]
  exact splitBytesSlice_snd_length_lt maxChunkBytes (by decide) (b :: rest) (by simp)

/-- Execute `runStreamEchoLit` from `EchoState.init` on `okCfg (StreamConfig.pattern text) info`
under normal `okWord` acknowledgements, returning `some (emittedChunks, eofTotalBytes, eofTotalChunks)`
on valid escapes or `none` on `StreamMsg.err`. -/
def echoTraceInit (text : String) (info : UInt64) :
    Option (List ByteArray × UInt64 × UInt64) :=
  match runStreamEchoLit EchoState.init
      (StreamActorEvent.okCfg (StreamConfig.pattern text) info) with
  | StreamActorStep.sendFrozen _ (StreamMsg.eof tb tc) (EchoState.afterEof _ _) =>
    some ([], tb, tc)
  | StreamActorStep.sendFrozen _ (StreamMsg.chunk _ data) (EchoState.sending tl tb' seq') =>
    let (more, eofB, eofC) := echoTraceSending tl tb' seq'
    some (data :: more, eofB, eofC)
  | _ => none

/-! ## 3. Machine-Checked Soundness, Slab-Safety & Reassembly Proofs -/

/-- Slicing the empty byte list yields `[]`. -/
theorem echoSlices_nil : echoSlices [] = [] := by
  unfold echoSlices
  rfl

/-- **Pure reassembly theorem:** flattening `echoSlices bs` reconstructs `bs` verbatim for
any byte list of any length (zero 64-chunk truncation). -/
theorem echoSlices_flatten (bs : List UInt8) :
    (echoSlices bs).flatten = bs := by
  fun_induction echoSlices bs with
  | case1 => rfl
  | case2 b rest p ih =>
    simp only [List.flatten_cons]
    rw [ih]
    exact splitBytesSlice_append maxChunkBytes (b :: rest)

/-- Every slice produced by `echoSlices` fits within `maxChunkBytes.toNat` (`4,093`) bytes. -/
theorem echoSlices_chunk_length_le (bs : List UInt8) :
    ∀ c ∈ echoSlices bs, c.length ≤ maxChunkBytes.toNat := by
  fun_induction echoSlices bs with
  | case1 =>
    intro c hc
    nomatch hc
  | case2 b rest p ih =>
    intro c hc
    cases hc with
    | head =>
      exact splitBytesSlice_fst_length_le maxChunkBytes (b :: rest)
    | tail _ hmem =>
      exact ih c hmem

/-- Every slice produced by `echoSlices` is non-empty (no spurious 0-byte chunks). -/
theorem echoSlices_chunk_ne_nil (bs : List UInt8) :
    ∀ c ∈ echoSlices bs, c ≠ [] := by
  fun_induction echoSlices bs with
  | case1 =>
    intro c hc
    nomatch hc
  | case2 b rest p ih =>
    intro c hc
    cases hc with
    | head =>
      exact splitBytesSlice_fst_ne_nil maxChunkBytes (by decide) (b :: rest) (by simp)
    | tail _ hmem =>
      exact ih c hmem

/-- Total flattened byte length across `echoSlices bs` equals `bs.length`. -/
theorem echoSlices_flatten_length (bs : List UInt8) :
    (echoSlices bs).flatten.length = bs.length := by
  rw [echoSlices_flatten]

/-- Plain inputs containing no backslash (`92`) decode verbatim and reassemble verbatim. -/
theorem echoSlices_unescape_no_backslash (bs : List UInt8) (h : ∀ b ∈ bs, b ≠ 92) :
    ∃ decoded, unescapeBytes bs = some decoded ∧ (echoSlices decoded).flatten = bs :=
  ⟨bs, unescapeBytes_no_backslash bs h, echoSlices_flatten bs⟩

private theorem emitNext_chunk_bounded (rem : List UInt8) (totBytes seq : UInt64)
    (chan cseq : UInt64) (data : ByteArray) (next : EchoState)
    (h : emitNext rem totBytes seq =
      StreamActorStep.sendFrozen chan (StreamMsg.chunk cseq data) next) :
    data.size ≤ maxChunkBytes.toNat := by
  cases rem with
  | nil =>
    simp [emitNext] at h
  | cons b rest =>
    dsimp only [emitNext] at h
    injection h with _ hmsg _
    injection hmsg with _ hdata
    subst hdata
    show (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: rest)).1.toArray).size ≤
      maxChunkBytes.toNat
    have hsize : (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: rest)).1.toArray).size =
        (splitBytesSlice maxChunkBytes (b :: rest)).1.length := by
      unfold ByteArray.size
      exact List.size_toArray
    rw [hsize]
    exact splitBytesSlice_fst_length_le maxChunkBytes (b :: rest)

private theorem emitNext_chan_zero (rem : List UInt8) (totBytes seq : UInt64)
    (chan : UInt64) (msg : StreamMsg) (next : EchoState)
    (h : emitNext rem totBytes seq = StreamActorStep.sendFrozen chan msg next) :
    chan = 0 := by
  cases rem with
  | nil =>
    dsimp only [emitNext] at h
    injection h with hch _ _
    exact hch.symm
  | cons b rest =>
    dsimp only [emitNext] at h
    injection h with hch _ _
    exact hch.symm

private theorem emitNext_never_recv (rem : List UInt8) (totBytes seq : UInt64)
    (chan : UInt64) (next : EchoState) :
    emitNext rem totBytes seq ≠ StreamActorStep.recv chan next := by
  cases rem <;> simp [emitNext]

/-- **Slab-cap safety on the executed `runStreamEchoLit`:** EVERY `StreamMsg.chunk` emitted by
`runStreamEchoLit` (across all states and events) satisfies `data.size ≤ maxChunkBytes.toNat`
(`4,093B`), guaranteeing every frozen chunk fits inside an `IxCC` class-57 slab. -/
theorem runStreamEchoLit_chunk_bounded (st : EchoState) (ev : StreamActorEvent)
    (chan seq : UInt64) (data : ByteArray) (next : EchoState)
    (h : runStreamEchoLit st ev =
      StreamActorStep.sendFrozen chan (StreamMsg.chunk seq data) next) :
    data.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | file _ => simp [runStreamEchoLit] at h
      | pair _ _ => simp [runStreamEchoLit] at h
      | pattern text =>
        dsimp only [runStreamEchoLit] at h
        cases hdec : unescapeBytes text.toByteArray.data.toList with
        | none => simp [hdec] at h
        | some decoded =>
          simp only [hdec] at h
          exact emitNext_chunk_bounded decoded 0 0 chan seq data next h
    | _ => simp [runStreamEchoLit] at h
  | sending rem totBytes s =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamEchoLit] at h
      exact emitNext_chunk_bounded rem totBytes s chan seq data next h
    | _ => simp [runStreamEchoLit] at h
  | afterEof _ _ =>
    cases ev <;> simp [runStreamEchoLit] at h
  | afterErr _ => simp [runStreamEchoLit] at h
  | done _ => simp [runStreamEchoLit] at h

/-- **Channel-index safety on the executed `runStreamEchoLit`:** EVERY `sendFrozen` emitted by
`runStreamEchoLit` targets `ch0` (`StreamOut`), never a non-existent channel such as `ch1`. -/
theorem runStreamEchoLit_chan_zero (st : EchoState) (ev : StreamActorEvent)
    (chan : UInt64) (msg : StreamMsg) (next : EchoState)
    (h : runStreamEchoLit st ev = StreamActorStep.sendFrozen chan msg next) :
    chan = 0 := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | file _ => simp [runStreamEchoLit] at h
      | pair _ _ => simp [runStreamEchoLit] at h
      | pattern text =>
        dsimp only [runStreamEchoLit] at h
        cases hdec : unescapeBytes text.toByteArray.data.toList with
        | none =>
          simp only [hdec] at h
          injection h with hch _ _
          exact hch.symm
        | some decoded =>
          simp only [hdec] at h
          exact emitNext_chan_zero decoded 0 0 chan msg next h
    | _ => simp [runStreamEchoLit] at h
  | sending rem totBytes s =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamEchoLit] at h
      exact emitNext_chan_zero rem totBytes s chan msg next h
    | _ => simp [runStreamEchoLit] at h
  | afterEof _ _ =>
    cases ev <;> simp [runStreamEchoLit] at h
  | afterErr _ => simp [runStreamEchoLit] at h
  | done _ => simp [runStreamEchoLit] at h

/-- **Source-only capability discipline:** `runStreamEchoLit` never issues `recv` on any
channel (consistent with `capStreamSrcLit`, which binds only `ch0 = StreamOut`). -/
theorem runStreamEchoLit_never_recv (st : EchoState) (ev : StreamActorEvent)
    (chan : UInt64) (next : EchoState) :
    runStreamEchoLit st ev ≠ StreamActorStep.recv chan next := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | file _ => simp [runStreamEchoLit]
      | pair _ _ => simp [runStreamEchoLit]
      | pattern text =>
        dsimp only [runStreamEchoLit]
        cases unescapeBytes text.toByteArray.data.toList with
        | none => simp
        | some decoded => exact emitNext_never_recv decoded 0 0 chan next
    | _ => simp [runStreamEchoLit]
  | sending rem totBytes s =>
    cases ev with
    | okWord _ => exact emitNext_never_recv rem totBytes s chan next
    | _ => simp [runStreamEchoLit]
  | afterEof _ _ =>
    cases ev <;> simp [runStreamEchoLit]
  | afterErr _ => simp [runStreamEchoLit]
  | done _ => simp [runStreamEchoLit]

/-- **Fail-closed startup:** any event other than `okCfg (StreamConfig.pattern text) _`
(including `init`, `okCfg (file _) _`, `okCfg (pair _ _) _`, `err`, etc.) exits immediately
with `errInval` (`22`). -/
theorem runStreamEchoLit_rejects_bad_cfg (ev : StreamActorEvent)
    (h : ∀ s info, ev ≠ StreamActorEvent.okCfg (StreamConfig.pattern s) info) :
    runStreamEchoLit EchoState.init ev = StreamActorStep.exit errInval := by
  cases ev with
  | init => rfl
  | okWord _ => rfl
  | okObj _ _ => rfl
  | err _ => rfl
  | okReply _ _ => rfl
  | okCfg cfg info =>
    cases cfg with
    | file _ => rfl
    | pattern s => exact absurd rfl (h s info)
    | pair _ _ => rfl

/-- **Fail-closed escape decoding:** whenever `unescapeBytes` rejects `text` (unknown escape
or trailing `\`), `runStreamEchoLit` emits `StreamMsg.err errInval` on `ch0` and transitions
to `EchoState.afterErr errInval`. -/
theorem runStreamEchoLit_invalid_escape_emits_err (text : String) (info : UInt64)
    (h : unescapeBytes text.toByteArray.data.toList = none) :
    runStreamEchoLit EchoState.init
      (StreamActorEvent.okCfg (StreamConfig.pattern text) info) =
    StreamActorStep.sendFrozen 0 (StreamMsg.err errInval)
      (EchoState.afterErr errInval) := by
  simp [runStreamEchoLit, h]

/-- Empty literal `""` emits `StreamMsg.eof 0 0` immediately on `ch0` with zero chunks. -/
theorem runStreamEchoLit_empty_emits_eof (info : UInt64) :
    runStreamEchoLit EchoState.init
      (StreamActorEvent.okCfg (StreamConfig.pattern "") info) =
    StreamActorStep.sendFrozen 0 (StreamMsg.eof 0 0) (EchoState.afterEof 0 0) := rfl

/-- Error logging transition: `afterErr e` logs `tag=709 v0=e v1=0` on any event and
transitions to `done e`. -/
theorem runStreamEchoLit_afterErr_logs (e : UInt64) (ev : StreamActorEvent) :
    runStreamEchoLit (EchoState.afterErr e) ev =
    StreamActorStep.log 709 e 0 (EchoState.done e) := rfl

/-- Clean `eof` completion: `afterEof totBytes seq` on `okWord` logs `tag=717 v0=totBytes
v1=seq` and transitions to `done 0`. -/
theorem runStreamEchoLit_afterEof_logs (totBytes seq w : UInt64) :
    runStreamEchoLit (EchoState.afterEof totBytes seq) (StreamActorEvent.okWord w) =
    StreamActorStep.log 717 totBytes seq (EchoState.done 0) := rfl

/-- Terminal exit transition: `done code` exits with `code` on any event. -/
theorem runStreamEchoLit_done_exits (code : UInt64) (ev : StreamActorEvent) :
    runStreamEchoLit (EchoState.done code) ev =
    StreamActorStep.exit code := rfl

/-- Downstream `EPIPE` during `sending`: any non-`okWord` event exits immediately with `32`. -/
theorem runStreamEchoLit_epipe_sending (rem : List UInt8) (totBytes seq : UInt64)
    (ev : StreamActorEvent) (h : ∀ w, ev ≠ StreamActorEvent.okWord w) :
    runStreamEchoLit (EchoState.sending rem totBytes seq) ev =
    StreamActorStep.exit 32 := by
  cases ev with
  | okWord w => exact absurd rfl (h w)
  | _ => rfl

/-- Downstream `EPIPE` during `afterEof`: any non-`okWord` event exits immediately with `32`. -/
theorem runStreamEchoLit_epipe_afterEof (totBytes seq : UInt64)
    (ev : StreamActorEvent) (h : ∀ w, ev ≠ StreamActorEvent.okWord w) :
    runStreamEchoLit (EchoState.afterEof totBytes seq) ev =
    StreamActorStep.exit 32 := by
  cases ev with
  | okWord w => exact absurd rfl (h w)
  | _ => rfl

private theorem u64_add_one_add_ofNat (seq : UInt64) (n : Nat) :
    seq + 1 + UInt64.ofNat n = seq + UInt64.ofNat (n + 1) := by
  apply UInt64.toNat_inj.mp
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hof : ∀ m : Nat, (UInt64.ofNat m).toNat = m % 2 ^ 64 := fun m => by
    simp [UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, h1, hof n, hof (n + 1)]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_comm 1 n]

private theorem echoTraceSending_spec_len (n : Nat) :
    ∀ (rem : List UInt8) (_hlen : rem.length ≤ n) (totBytes seq : UInt64),
      let (chunks, _, eofC) := echoTraceSending rem totBytes seq
      chunks.map (fun ba => ba.data.toList) = echoSlices rem ∧
      (chunks.map (fun ba => ba.data.toList)).flatten = rem ∧
      (∀ c ∈ chunks, c.size ≤ maxChunkBytes.toNat) ∧
      eofC = seq + UInt64.ofNat (echoSlices rem).length := by
  induction n with
  | zero =>
    intro rem hlen totBytes seq
    cases rem with
    | nil =>
      have htr : echoTraceSending [] totBytes seq = ([], totBytes, seq) := by
        unfold echoTraceSending
        rfl
      rw [htr]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [echoSlices_nil]
      · rfl
      · intro c hc; nomatch hc
      · simp [echoSlices_nil]
    | cons _ _ =>
      simp at hlen
  | succ k ih =>
    intro rem hlen totBytes seq
    cases rem with
    | nil =>
      have htr : echoTraceSending [] totBytes seq = ([], totBytes, seq) := by
        unfold echoTraceSending
        rfl
      rw [htr]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [echoSlices_nil]
      · rfl
      · intro c hc; nomatch hc
      · simp [echoSlices_nil]
    | cons b rest =>
      let p := splitBytesSlice maxChunkBytes (b :: rest)
      have hlt : p.2.length < (b :: rest).length :=
        splitBytesSlice_snd_length_lt maxChunkBytes (by decide) (b :: rest) (by simp)
      have hle_k : p.2.length ≤ k := by omega
      have htr_eq : echoTraceSending (b :: rest) totBytes seq =
          let (more, eofB, eofC) := echoTraceSending p.2 (totBytes + listLenU64 p.1) (seq + 1)
          (ByteArray.mk p.1.toArray :: more, eofB, eofC) := by
        conv => lhs; unfold echoTraceSending
        rfl
      have hslice_eq : echoSlices (b :: rest) = p.1 :: echoSlices p.2 := by
        conv => lhs; unfold echoSlices
      have hrec := ih p.2 hle_k (totBytes + listLenU64 p.1) (seq + 1)
      rcases hrec with ⟨ihMap, ihFlat, ihBound, ihCount⟩
      have hba_list : (ByteArray.mk p.1.toArray).data.toList = p.1 := by simp
      have hba_size : (ByteArray.mk p.1.toArray).size = p.1.length := by
        unfold ByteArray.size
        exact List.size_toArray
      rw [htr_eq]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, hba_list, ihMap, hslice_eq]
      · rw [List.map_cons, List.flatten_cons, hba_list, ihFlat]
        exact splitBytesSlice_append maxChunkBytes (b :: rest)
      · intro c hc
        cases hc with
        | head =>
          rw [hba_size]
          exact splitBytesSlice_fst_length_le maxChunkBytes (b :: rest)
        | tail _ hmem =>
          exact ihBound c hmem
      · rw [hslice_eq, List.length_cons, ihCount]
        exact u64_add_one_add_ofNat seq (echoSlices p.2).length

/-- **Multi-step executed trace specification (`sending`):** driving `runStreamEchoLit` from
`EchoState.sending rem totBytes seq` emits the exact chunks of `echoSlices rem`, reassembling
verbatim to `rem`, with every chunk `≤ maxChunkBytes.toNat` and exact `eof` chunk count. -/
theorem echoTraceSending_spec (rem : List UInt8) (totBytes seq : UInt64) :
    let (chunks, _, eofC) := echoTraceSending rem totBytes seq
    chunks.map (fun ba => ba.data.toList) = echoSlices rem ∧
    (chunks.map (fun ba => ba.data.toList)).flatten = rem ∧
    (∀ c ∈ chunks, c.size ≤ maxChunkBytes.toNat) ∧
    eofC = seq + UInt64.ofNat (echoSlices rem).length :=
  echoTraceSending_spec_len rem.length rem (Nat.le_refl _) totBytes seq

/-- **End-to-end executed reassembly theorem on `runStreamEchoLit`:** starting from
`EchoState.init` with `okCfg (StreamConfig.pattern text) info`, whenever `unescapeBytes`
succeeds with `some decoded`, driving `runStreamEchoLit` emits the exact chunk sequence
`echoSlices decoded`, flattening verbatim back to `decoded`, with every chunk bounded by
`maxChunkBytes.toNat` (`4,093B`) and `eof` chunk total `UInt64.ofNat (echoSlices decoded).length`. -/
theorem runStreamEchoLit_reassembles (text : String) (info : UInt64) (decoded : List UInt8)
    (h : unescapeBytes text.toByteArray.data.toList = some decoded) :
    ∃ chunks eofB eofC,
      echoTraceInit text info = some (chunks, eofB, eofC) ∧
      chunks.map (fun ba => ba.data.toList) = echoSlices decoded ∧
      (chunks.map (fun ba => ba.data.toList)).flatten = decoded ∧
      (∀ c ∈ chunks, c.size ≤ maxChunkBytes.toNat) ∧
      eofC = UInt64.ofNat (echoSlices decoded).length := by
  cases decoded with
  | nil =>
    refine ⟨[], 0, 0, ?_, ?_, ?_, ?_, ?_⟩
    · unfold echoTraceInit
      simp [runStreamEchoLit, h, emitNext]
    · simp [echoSlices_nil]
    · rfl
    · intro c hc; nomatch hc
    · simp [echoSlices_nil]
  | cons b rest =>
    let p := splitBytesSlice maxChunkBytes (b :: rest)
    let res := echoTraceSending p.2 (0 + listLenU64 p.1) (0 + 1)
    have htr := echoTraceSending_spec p.2 (0 + listLenU64 p.1) (0 + 1)
    rcases htr with ⟨hMap, hFlat, hBound, hCount⟩
    have hba_list : (ByteArray.mk p.1.toArray).data.toList = p.1 := by simp
    have hba_size : (ByteArray.mk p.1.toArray).size = p.1.length := by
      unfold ByteArray.size
      exact List.size_toArray
    have hslice_eq : echoSlices (b :: rest) = p.1 :: echoSlices p.2 := by
      conv => lhs; unfold echoSlices
    refine ⟨ByteArray.mk p.1.toArray :: res.1, res.2.1, res.2.2, ?_, ?_, ?_, ?_, ?_⟩
    · unfold echoTraceInit
      simp [runStreamEchoLit, h, emitNext, p, res]
    · rw [List.map_cons, hba_list, hMap, hslice_eq]
    · rw [List.map_cons, List.flatten_cons, hba_list, hFlat]
      exact splitBytesSlice_append maxChunkBytes (b :: rest)
    · intro c hc
      cases hc with
      | head =>
        rw [hba_size]
        exact splitBytesSlice_fst_length_le maxChunkBytes (b :: rest)
      | tail _ hmem =>
        exact hBound c hmem
    · rw [hslice_eq, List.length_cons, hCount]
      have h01 : (0 : UInt64) + 1 = 1 := rfl
      rw [h01]
      have hadd := u64_add_one_add_ofNat 0 (echoSlices p.2).length
      simpa using hadd

end IxOS.Util.Echo
