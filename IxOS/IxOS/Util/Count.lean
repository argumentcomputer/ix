import IxOS.Util.Common

/-!
# `IxOS.Util.Count` — Pure-Ix Streaming Line/Word/Byte Counter (`ix-count`)

Read-only `StreamIn → stdout` console sink (`capStreamWc`, zero filesystem privileges; works
even under Shell `lock`) that streams arbitrary 4,093-byte `PF_R` `StreamMsg` chunks through
`IxOS.Fs.TextStats.updateBytes` in **strictly O(1) persistent state** (scalar `TextStats` plus
`recvChunks : UInt64`, zero retained `PF_R` arenas), validates `StreamMsg.eof` byte and chunk
totals, and prints a bounded single-line summary via `ConsoleStreamStep.consoleWrite` (`tag 11`).

## Output Format
- Verified `eof` (`stats.bytes == totalBytes && recvChunks == totalChunks`):
  `"<lines>L  <words>W  <bytes>B\n"` (`≤ 68 ≤ 90` bytes), followed by
  `actor-log tag=723 v0=bytes v1=1` and `exit 0`.
- Mismatched `eof` totals:
  `"<lines>L  <words>W  <bytes>B  [eof-mismatch]\n"` (`≤ 84 ≤ 90` bytes), followed by
  `actor-log tag=723 v0=bytes v1=0` and `exit 5` (`EIO`).
- Upstream `StreamMsg.err e`:
  zero stdout, `actor-log tag=709 v0=e v1=0`, and `exit e`.

## Machine-Checked Formal Guarantees (Standard Lean Axioms Only)
- Decimal & line-formatting bounds directly on `IxOS.Util.u64ToDecBytes` and `formatCountLine`:
  `u64ToDecBytes_length_le`, `formatCountLine_ascii`, `strOfBytes_formatCountLine_bytes`,
  `formatCountLine_length_le` (`≤ 90`), `formatCountLine_length_le_maxChunk` (`≤ 4,093`),
  `formatCountLine_str_size_le`.
- Chunk-boundary invariance: `countChunks_eq_direct` (streaming `TextStats.updateBytes` over
  any list of `ByteArray` chunks equals `TextStats.updateList TextStats.empty` over the
  concatenated bytes).
- Direct actor-driver proofs on `runStreamCount`:
  - `runStreamCount_init_ok`, `runStreamCount_rejects_bad_init` (fail-closed `exit errInval = 22`)
  - `runStreamCount_chunk`
  - `runStreamCount_eof_ok_exits_0`
  - `runStreamCount_eof_mismatch_exits_5`
  - `runStreamCount_stream_err_fails_closed`
  - `runStreamCount_waitIn_err_fails_closed`, `runStreamCount_afterWrite_err_fails_closed`
  - `runStreamCount_consoleWrite_bounded` (`text.toByteArray.size ≤ maxChunkBytes.toNat`).
-/

set_option autoImplicit false

namespace IxOS.Util.Count

open IxOS.Fs
open IxOS.Stream
open IxOS.Util

/-! ## 1. Pure Zero-`NatLib` Summary Formatting -/

/-- `"L  "` separator bytes between line count and word count. -/
private def countSepL : List UInt8 :=
  [76, 32, 32]

/-- `"W  "` separator bytes between word count and byte count. -/
private def countSepW : List UInt8 :=
  [87, 32, 32]

/-- `"B\n"` suffix bytes for verified `eof` counts. -/
private def countSuffixOk : List UInt8 :=
  [66, 10]

/-- `"B  [eof-mismatch]\n"` suffix bytes when `eof` byte/chunk counts disagree. -/
private def countSuffixMismatch : List UInt8 :=
  [66, 32, 32, 91, 101, 111, 102, 45, 109, 105, 115, 109, 97, 116, 99, 104, 93, 10]

/-- Format the `ix-count` console summary line as ASCII bytes using `IxOS.Util.u64ToDecBytes`:
- `eofOk = true`:  `"<lines>L  <words>W  <bytes>B\n"` (`≤ 68` bytes)
- `eofOk = false`: `"<lines>L  <words>W  <bytes>B  [eof-mismatch]\n"` (`≤ 84` bytes). -/
def formatCountLine (lines words bytes : UInt64) (eofOk : Bool) : List UInt8 :=
  let tail := if eofOk then countSuffixOk else countSuffixMismatch
  listApp (u64ToDecBytes lines)
    (listApp countSepL
      (listApp (u64ToDecBytes words)
        (listApp countSepW
          (listApp (u64ToDecBytes bytes) tail))))

/-! ## 2. Streaming Chunk Folding Helper -/

/-- Tail-recursive streaming accumulation of `TextStats.updateBytes` over a list of `ByteArray`
chunks starting from `st`. -/
def countChunksFrom (st : TextStats) : List ByteArray → TextStats
  | [] => st
  | c :: rest => countChunksFrom (TextStats.updateBytes st c) rest

/-- Stream `TextStats.updateBytes` over a list of `ByteArray` chunks from `TextStats.empty`. -/
def countChunks (chunks : List ByteArray) : TextStats :=
  countChunksFrom TextStats.empty chunks

/-! ## 3. Streaming Console Sink State Machine & Actor Driver (`ix-count`) -/

/-- State machine for `runStreamCount` (`init` MUST remain nullary constructor 0 / tag 0).
`waitIn` holds only scalar `TextStats` fields plus `recvChunks : UInt64` (strict O(1) persistent
state, zero pointers into incoming `PF_R` chunk arenas). -/
inductive CountState where
  | init
  | waitIn     (stats : TextStats) (recvChunks : UInt64)
  | afterWrite (bytes : UInt64) (eofOk : Bool)
  | done       (code : UInt64)

/-- Pure-Ix **`ix-count` Streaming Line/Word/Byte Counter Sink** actor driver:
- `ch0` = `StreamIn` (`StreamMsg`), receives `okObj msg _` (`evTag 2`), zero FS channels.
- On `init` + `StreamActorEvent.init`: issues `recv 0` in `waitIn TextStats.empty 0`
  (fails closed `exit errInval = 22` on any non-`init` startup event).
- On `StreamMsg.chunk _ data`: advances `TextStats.updateBytes stats data`, increments
  `recvChunks`, and issues `recv 0` (O(1) state, zero retained slabs).
- On `StreamMsg.eof totalBytes totalChunks`: checks
  `eofOk := u64Eq stats.bytes totalBytes && u64Eq recvChunks totalChunks`, formats
  `formatCountLine stats.lines stats.words stats.bytes eofOk`, and emits
  `ConsoleStreamStep.consoleWrite (strOfBytes line) (afterWrite stats.bytes eofOk)`.
- On `StreamMsg.err e`: emits zero stdout, logs `tag=709 v0=e v1=0`, and transitions to `done e`.
- On `afterWrite` + `okWord _`: logs `tag=723 v0=bytes v1=(if eofOk then 1 else 0)` and
  transitions to `done (if eofOk then 0 else 5)`.
- On any unexpected event or `StreamActorEvent.err` in `waitIn`/`afterWrite`: exits `91`. -/
def runStreamCount (st : CountState) (ev : StreamActorEvent) :
    ConsoleStreamStep CountState :=
  match st with
  | CountState.init =>
    match ev with
    | StreamActorEvent.init =>
      ConsoleStreamStep.recv 0 (CountState.waitIn TextStats.empty 0)
    | _ =>
      ConsoleStreamStep.exit errInval
  | CountState.waitIn stats recvChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        ConsoleStreamStep.recv 0
          (CountState.waitIn (TextStats.updateBytes stats data) (recvChunks + 1))
      | StreamMsg.eof totalBytes totalChunks =>
        let eofOk : Bool := u64Eq stats.bytes totalBytes && u64Eq recvChunks totalChunks
        let line := formatCountLine stats.lines stats.words stats.bytes eofOk
        ConsoleStreamStep.consoleWrite (strOfBytes line)
          (CountState.afterWrite stats.bytes eofOk)
      | StreamMsg.err e =>
        ConsoleStreamStep.log 709 e 0 (CountState.done e)
    | _ =>
      ConsoleStreamStep.exit 91
  | CountState.afterWrite bytes eofOk =>
    match ev with
    | StreamActorEvent.okWord _ =>
      ConsoleStreamStep.log 723 bytes (if eofOk then 1 else 0)
        (CountState.done (if eofOk then 0 else 5))
    | _ =>
      ConsoleStreamStep.exit 91
  | CountState.done code =>
    ConsoleStreamStep.exit code

/-! ## 4. Machine-Checked Formal Soundness, Bounds & Chunk-Boundary Invariance Proofs -/

private theorem decide_eq_u64Eq (a b : UInt64) : decide (a = b) = u64Eq a b := by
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

private theorem bool_rec_reflects_length_le {p : Prop} {b : Bool} {r : b.Reflects p}
    {f : false.Reflects p → List UInt8} {g : true.Reflects p → List UInt8} {m : Nat}
    (hf : ∀ h, (f h).length ≤ m) (hg : ∀ h, (g h).length ≤ m) :
    (@Bool.rec (fun x => x.Reflects p → List UInt8) f g b r).length ≤ m := by
  cases b with
  | false => exact hf r
  | true => exact hg r

/-- `IxOS.Util.u64ToDecBytes n` produces at most 20 ASCII decimal digits for every `UInt64`. -/
theorem u64ToDecBytes_length_le (n : UInt64) : (u64ToDecBytes n).length ≤ 20 := by
  unfold u64ToDecBytes
  with_unfolding_all
    conv => lhs; arg 1; whnf
  apply bool_rec_reflects_length_le
  · intro hn
    dsimp only
    clear hn
    have hacc : ([48 + (n - n / 10 * 10).toUInt8] : List UInt8).length = 1 := rfl
    generalize ([48 + (n - n / 10 * 10).toUInt8] : List UInt8) = acc at hacc ⊢
    generalize (n / 10) = q
    repeat (
      conv => lhs; arg 1; whnf
      first
      | omega
      | (refine bool_rec_reflects_length_le (fun h => ?_) (fun _ => by simp only [List.length_cons]; omega)
         dsimp only
         clear h
         have hacc' : (((48 : UInt8) + (q - q / 10 * 10).toUInt8) :: acc).length = acc.length + 1 := rfl
         rw [hacc] at hacc'
         generalize (((48 : UInt8) + (q - q / 10 * 10).toUInt8) :: acc) = acc' at hacc' ⊢
         generalize (q / 10) = q'
         clear hacc
         revert acc' hacc' q'
         intro acc hacc q))
  · intro _
    simp

/-- Every byte produced by `formatCountLine` is strict 7-bit ASCII (`< 128`). -/
theorem formatCountLine_ascii (lines words bytes : UInt64) (eofOk : Bool) :
    ∀ b ∈ formatCountLine lines words bytes eofOk, b.toNat < 128 := by
  intro b hb
  unfold formatCountLine countSepL countSepW countSuffixOk countSuffixMismatch at hb
  simp only [listApp_eq, List.mem_append] at hb
  have hdig : ∀ x : UInt64, b ∈ u64ToDecBytes x → b.toNat < 128 := fun x hx => by
    have ⟨_, hhi⟩ := u64ToDecBytes_digits x b hx
    omega
  rcases hb with hL | hSepL | hW | hSepW | hB | hTail
  · exact hdig lines hL
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hSepL
    rcases hSepL with rfl | rfl | rfl <;> decide
  · exact hdig words hW
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hSepW
    rcases hSepW with rfl | rfl | rfl <;> decide
  · exact hdig bytes hB
  · cases eofOk with
    | true =>
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hTail
      rcases hTail with rfl | rfl <;> decide
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hTail
      rcases hTail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `strOfBytes` preserves every byte of `formatCountLine` verbatim (zero `?` replacements). -/
theorem strOfBytes_formatCountLine_bytes (lines words bytes : UInt64) (eofOk : Bool) :
    (strOfBytes (formatCountLine lines words bytes eofOk)).toByteArray.data.toList =
      formatCountLine lines words bytes eofOk := by
  rw [strOfBytes_toByteArray, sanitizeAscii_eq]
  have hId := List.map_congr_left (l := formatCountLine lines words bytes eofOk)
    (f := sanitizeAsciiByte) (g := id)
    (fun b hb => sanitizeAsciiByte_ascii (formatCountLine_ascii lines words bytes eofOk b hb))
  simpa using hId

/-- **Tight length bound on `formatCountLine`:** for all `lines words bytes : UInt64` and
`eofOk : Bool`, `(formatCountLine lines words bytes eofOk).length ≤ 90` (tight worst case is
`68` bytes when `eofOk = true` and `84` bytes when `eofOk = false`). -/
theorem formatCountLine_length_le (lines words bytes : UInt64) (eofOk : Bool) :
    (formatCountLine lines words bytes eofOk).length ≤ 90 := by
  unfold formatCountLine countSepL countSepW countSuffixOk countSuffixMismatch
  simp only [listApp_eq, List.length_append]
  have hL : (u64ToDecBytes lines).length ≤ 20 := u64ToDecBytes_length_le lines
  have hW : (u64ToDecBytes words).length ≤ 20 := u64ToDecBytes_length_le words
  have hB : (u64ToDecBytes bytes).length ≤ 20 := u64ToDecBytes_length_le bytes
  cases eofOk <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil] <;> omega

/-- **Slab-safe byte-list length bound:** `formatCountLine` always fits well within
`maxChunkBytes` (`≤ 90 ≤ 4,093` bytes). -/
theorem formatCountLine_length_le_maxChunk (lines words bytes : UInt64) (eofOk : Bool) :
    (formatCountLine lines words bytes eofOk).length ≤ maxChunkBytes.toNat := by
  have h90 := formatCountLine_length_le lines words bytes eofOk
  have hCap : maxChunkBytes.toNat = 4093 := rfl
  omega

/-- **Slab-safe `String` payload bound:** `strOfBytes (formatCountLine ...)` always has UTF-8
byte size `≤ maxChunkBytes.toNat` (`≤ 90 ≤ 4,093` bytes). -/
theorem formatCountLine_str_size_le (lines words bytes : UInt64) (eofOk : Bool) :
    (strOfBytes (formatCountLine lines words bytes eofOk)).toByteArray.size ≤ maxChunkBytes.toNat := by
  have hLen := congrArg List.length
    (strOfBytes_toByteArray (formatCountLine lines words bytes eofOk))
  rw [Array.length_toList, sanitizeAscii_length] at hLen
  change (strOfBytes (formatCountLine lines words bytes eofOk)).toByteArray.data.size ≤ maxChunkBytes.toNat
  rw [hLen]
  exact formatCountLine_length_le_maxChunk lines words bytes eofOk

private theorem countChunksFrom_eq (st : TextStats) (chunks : List ByteArray) :
    TextStats.updateList st (chunks.flatMap fun c => c.data.toList) = countChunksFrom st chunks := by
  induction chunks generalizing st with
  | nil => rfl
  | cons c rest ih =>
    simp only [countChunksFrom, List.flatMap_cons, TextStats.updateBytes]
    rw [← TextStats.updateList_append]
    exact ih (TextStats.updateList st c.data.toList)

/-- **Chunk-boundary invariance theorem:** streaming `TextStats.updateBytes` over any list of
`ByteArray` chunks produces the exact same `(bytes, words, lines, bsum, inW)` as running
`TextStats.updateList TextStats.empty` directly over the concatenated bytes. -/
theorem countChunks_eq_direct (chunks : List ByteArray) :
    countChunks chunks = TextStats.updateList TextStats.empty (chunks.flatMap fun c => c.data.toList) :=
  (countChunksFrom_eq TextStats.empty chunks).symm

/-- Normal startup transitions from `CountState.init` to `waitIn TextStats.empty 0` and issues
`recv 0`. -/
theorem runStreamCount_init_ok :
    runStreamCount CountState.init StreamActorEvent.init =
      ConsoleStreamStep.recv 0 (CountState.waitIn TextStats.empty 0) := rfl

/-- **Fail-closed startup:** any event other than `StreamActorEvent.init` exits `errInval` (`22`). -/
theorem runStreamCount_rejects_bad_init (ev : StreamActorEvent)
    (h : ev ≠ StreamActorEvent.init) :
    runStreamCount CountState.init ev = ConsoleStreamStep.exit errInval := by
  cases ev with
  | init => exact absurd rfl h
  | okWord _ | okObj _ _ | err _ | okReply _ _ | okCfg _ _ => rfl

/-- Receiving a `StreamMsg.chunk` advances `TextStats.updateBytes`, increments `recvChunks`,
and issues `recv 0`. -/
theorem runStreamCount_chunk (stats : TextStats) (recvChunks seq info : UInt64) (data : ByteArray) :
    runStreamCount (CountState.waitIn stats recvChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
      ConsoleStreamStep.recv 0
        (CountState.waitIn (TextStats.updateBytes stats data) (recvChunks + 1)) := rfl

/-- Verified `eof` (matching both `totalBytes` and `totalChunks`) writes the verified summary
line, logs `(723, stats.bytes, 1)`, and exits `0`. -/
theorem runStreamCount_eof_ok_exits_0
    (stats : TextStats) (recvChunks totalBytes totalChunks info w : UInt64)
    (evDone : StreamActorEvent)
    (hBytes : stats.bytes = totalBytes) (hChunks : recvChunks = totalChunks) :
    runStreamCount (CountState.waitIn stats recvChunks)
      (StreamActorEvent.okObj (StreamMsg.eof totalBytes totalChunks) info) =
      ConsoleStreamStep.consoleWrite
        (strOfBytes (formatCountLine stats.lines stats.words stats.bytes true))
        (CountState.afterWrite stats.bytes true) ∧
    runStreamCount (CountState.afterWrite stats.bytes true) (StreamActorEvent.okWord w) =
      ConsoleStreamStep.log 723 stats.bytes 1 (CountState.done 0) ∧
    runStreamCount (CountState.done 0) evDone = ConsoleStreamStep.exit 0 := by
  have hok : (u64Eq stats.bytes totalBytes && u64Eq recvChunks totalChunks) = true := by
    rw [← decide_eq_u64Eq, ← decide_eq_u64Eq, hBytes, hChunks]
    simp
  refine ⟨?_, rfl, rfl⟩
  simp [runStreamCount, hok]

/-- **Fail-closed EOF mismatch:** mismatched `totalBytes` or `totalChunks` writes the
`[eof-mismatch]` summary line, logs `(723, stats.bytes, 0)`, transitions to `done 5`, and
exits `5` (`EIO`). -/
theorem runStreamCount_eof_mismatch_exits_5
    (stats : TextStats) (recvChunks totalBytes totalChunks info w : UInt64)
    (evDone : StreamActorEvent)
    (h : stats.bytes ≠ totalBytes ∨ recvChunks ≠ totalChunks) :
    runStreamCount (CountState.waitIn stats recvChunks)
      (StreamActorEvent.okObj (StreamMsg.eof totalBytes totalChunks) info) =
      ConsoleStreamStep.consoleWrite
        (strOfBytes (formatCountLine stats.lines stats.words stats.bytes false))
        (CountState.afterWrite stats.bytes false) ∧
    runStreamCount (CountState.afterWrite stats.bytes false) (StreamActorEvent.okWord w) =
      ConsoleStreamStep.log 723 stats.bytes 0 (CountState.done 5) ∧
    runStreamCount (CountState.done 5) evDone = ConsoleStreamStep.exit 5 := by
  have hok : (u64Eq stats.bytes totalBytes && u64Eq recvChunks totalChunks) = false := by
    rw [← decide_eq_u64Eq, ← decide_eq_u64Eq]
    rcases h with hb | hc
    · simp [hb]
    · simp [hc]
  refine ⟨?_, rfl, rfl⟩
  simp [runStreamCount, hok]

/-- **Fail-closed upstream error:** `StreamMsg.err e` emits zero stdout, logs `(709, e, 0)`,
transitions to `CountState.done e`, and exits `e`. -/
theorem runStreamCount_stream_err_fails_closed
    (stats : TextStats) (recvChunks e info : UInt64) (evDone : StreamActorEvent) :
    runStreamCount (CountState.waitIn stats recvChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      ConsoleStreamStep.log 709 e 0 (CountState.done e) ∧
    runStreamCount (CountState.done e) evDone = ConsoleStreamStep.exit e :=
  ⟨rfl, rfl⟩

/-- Any non-`okObj` event in `CountState.waitIn` (e.g. `StreamActorEvent.err`) fails closed with
`exit 91`. -/
theorem runStreamCount_waitIn_err_fails_closed
    (stats : TextStats) (recvChunks : UInt64) (ev : StreamActorEvent)
    (h : ∀ msg info, ev ≠ StreamActorEvent.okObj msg info) :
    runStreamCount (CountState.waitIn stats recvChunks) ev = ConsoleStreamStep.exit 91 := by
  cases ev with
  | okObj msg info => exact absurd rfl (h msg info)
  | init | okWord _ | err _ | okReply _ _ | okCfg _ _ => rfl

/-- Any non-`okWord` event in `CountState.afterWrite` (e.g. `consoleWrite` failure) fails closed
with `exit 91`. -/
theorem runStreamCount_afterWrite_err_fails_closed
    (bytes : UInt64) (eofOk : Bool) (ev : StreamActorEvent)
    (h : ∀ w, ev ≠ StreamActorEvent.okWord w) :
    runStreamCount (CountState.afterWrite bytes eofOk) ev = ConsoleStreamStep.exit 91 := by
  cases ev with
  | okWord w => exact absurd rfl (h w)
  | init | okObj _ _ | err _ | okReply _ _ | okCfg _ _ => rfl

/-- **Bounded `consoleWrite` invariant on the executed `runStreamCount`:** every
`ConsoleStreamStep.consoleWrite text next` emitted by `runStreamCount` across all states and
events satisfies `text.toByteArray.size ≤ maxChunkBytes.toNat` (`≤ 90 ≤ 4,093` bytes),
guaranteeing zero class-58 slab OOM and zero `tender.c` truncation. -/
theorem runStreamCount_consoleWrite_bounded (st : CountState) (ev : StreamActorEvent)
    (text : String) (next : CountState)
    (h : runStreamCount st ev = ConsoleStreamStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev <;> simp [runStreamCount] at h
  | waitIn stats recvChunks =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk _ _ => simp [runStreamCount] at h
      | eof totalBytes totalChunks =>
        dsimp only [runStreamCount] at h
        injection h with htext _
        subst htext
        exact formatCountLine_str_size_le stats.lines stats.words stats.bytes
          (u64Eq stats.bytes totalBytes && u64Eq recvChunks totalChunks)
      | err _ => simp [runStreamCount] at h
    | init | okWord _ | err _ | okReply _ _ | okCfg _ _ =>
      simp [runStreamCount] at h
  | afterWrite bytes eofOk =>
    cases ev <;> simp [runStreamCount] at h
  | done code =>
    simp [runStreamCount] at h

end IxOS.Util.Count
