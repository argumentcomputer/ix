import IxOS.Util.Common

/-!
# `IxOS.Util.Print` — Pure-Ix Streaming Console Output Sink (`ix-print`)

Read-only `StreamIn → stdout` sink (`capStreamWc`, zero filesystem write privileges; works
even under Shell `lock`) that streams `PF_R` `StreamMsg` chunks directly to console via
`ConsoleStreamStep.consoleWrite` (`tag 11`), slicing any oversized incoming payload into
`≤ maxChunkBytes` (4,093-byte) writes, ensuring clean trailing newline termination when the
stream is non-empty and did not end with `\n` (byte `10`), and verifying `eof` byte and chunk
totals.

## Properties & Machine-Checked Guarantees
- **`IxCC`-native pure `Init` subset (zero `NatLib`):** All helpers (`lastByteOf`,
  `needsTrailingNewline`, `formatChunkForConsole`) are structurally recursive, tail-recursive
  O(1)-stack functions using branchless `IxOS.Fs.{u8Eq, u64Eq}`, `IxOS.Util.splitBytesSlice`,
  and ASCII-safe `IxOS.Util.strOfBytes` (with no fixed chunk-count truncation cap).
- **Bounded `consoleWrite` payloads (`≤ 4,093B`):** `runStreamPrint` slices every non-empty
  chunk through `IxOS.Util.splitBytesSlice maxChunkBytes` and drains any remaining bytes via
  `PrintState.afterWrite ... pending`, ensuring every emitted `0x7F01` `String` fits inside
  `IxCC` class-57 slabs (preventing OOM `exit 65`) and well below `tender.c`'s 8,192B buffer
  (preventing silent truncation).
- **Fail-closed startup:** `PrintState.init` accepts ONLY `StreamActorEvent.init`, rejecting
  unexpected `okCfg`/`okWord`/`okObj`/`err`/`okReply` with `ConsoleStreamStep.exit errInval`.
- **O(1) `PF_R` arenas:** `PrintState.afterWrite` holds only three immediate scalars plus
  immediate `pending : List UInt8` bytes (zero pointers into the received `PF_R` arena;
  `pending = []` on every normal `≤ 4,093B` chunk), so `ixos_actor_entry` drops each consumed
  `PF_R` arena at every `recv 0` boundary.
- **Chunk-boundary invariance & exact console semantics:** Proves `lastByteOf_append`,
  `formatChunkForConsole_bytes`, `formatChunkForConsole_append_bytes`,
  `needsTrailingNewline_empty`, `needsTrailingNewline_ends_nl`, `needsTrailingNewline_iff`,
  `runStreamPrint_init_fail_closed`, `runStreamPrint_eof_empty`, and
  `runStreamPrint_consoleWrite_bounded` using only standard Lean axioms.
-/

set_option autoImplicit false

namespace IxOS.Util.Print

open IxOS.Fs
open IxOS.Stream
open IxOS.Util

/-! ## 1. Pure `IxCC`-Safe Helpers -/

/-- Tail-recursive O(1)-stack extraction of the final byte of `bs`, returning `dflt` if `bs = []`. -/
def lastByteOf (bs : List UInt8) (dflt : UInt8) : UInt8 :=
  match bs with
  | [] => dflt
  | b :: rest => lastByteOf rest b

/-- Returns `true` iff a non-empty stream (`totalBytes ≠ 0`) did not end with ASCII `\n`
(byte `10`). Uses branchless `IxOS.Fs.{u64Eq, u8Eq}` (zero `NatLib`). -/
def needsTrailingNewline (totalBytes : UInt64) (lastByte : UInt8) : Bool :=
  !u64Eq totalBytes 0 && !u8Eq lastByte 10

/-- Format a chunk byte list into an ASCII-safe UTF-8 `String` for `consoleWrite`
(ASCII bytes preserved verbatim, bytes `≥ 128` mapped to `'?'` via `IxOS.Util.strOfBytes`). -/
def formatChunkForConsole (bs : List UInt8) : String :=
  strOfBytes bs

/-! ## 2. Streaming Console Sink State Machine & Actor Driver (`ix-print`) -/

/-- State machine for `runStreamPrint` (`init` MUST remain nullary constructor 0 / tag 0).
`afterWrite` carries any unsent `pending` slice bytes when an incoming chunk exceeds
`maxChunkBytes` (4,093B), draining them in `≤ maxChunkBytes` `consoleWrite` steps before
issuing the next `recv 0`. -/
inductive PrintState where
  | init
  | waitIn       (totalBytes totalChunks : UInt64) (lastByte : UInt8)
  | afterWrite   (totalBytes totalChunks : UInt64) (lastByte : UInt8) (pending : List UInt8)
  | afterNewline (totalBytes okFlag : UInt64)
  | done         (code : UInt64)

/-- Pure-Ix **`ix-print` Streaming Console Output Sink** actor driver:
- Startup accepts ONLY `StreamActorEvent.init`; any unexpected startup event (`okCfg`,
  `okWord`, `okObj`, `err`, `okReply`) fails closed with `ConsoleStreamStep.exit errInval` (`22`).
- `ch0` = `StreamIn` (`StreamMsg`), receives `okObj msg _` (`evTag 2`).
- On `StreamMsg.chunk _ data`: updates `(totalBytes, totalChunks, lastByte)` once per
  incoming message and emits `ConsoleStreamStep.consoleWrite` in slices of at most
  `maxChunkBytes` (4,093B) via `IxOS.Util.splitBytesSlice` + `formatChunkForConsole` (skipping
  `consoleWrite` on empty chunks and going straight to `recv 0`).
- On `StreamMsg.eof eofBytes eofChunks`: if `needsTrailingNewline totalBytes lastByte`,
  emits `ConsoleStreamStep.consoleWrite "\n"` first; then logs
  `actor-log tag=701 v0=totalBytes v1=okFlag` (`okFlag = 1` iff both byte and chunk totals
  match) and exits `0` (or `5` on count mismatch).
- On `StreamMsg.err e`: logs `actor-log tag=709 v0=e v1=0` and exits `e`.
- On unexpected event or `StreamActorEvent.err`: exits `91`. -/
def runStreamPrint (st : PrintState) (ev : StreamActorEvent) :
    ConsoleStreamStep PrintState :=
  match st with
  | PrintState.init =>
    match ev with
    | StreamActorEvent.init =>
      ConsoleStreamStep.recv 0 (PrintState.waitIn 0 0 0)
    | _ => ConsoleStreamStep.exit errInval
  | PrintState.waitIn totalBytes totalChunks lastByte =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let bytes := data.data.toList
        match bytes with
        | [] =>
          ConsoleStreamStep.recv 0 (PrintState.waitIn totalBytes (totalChunks + 1) lastByte)
        | _ :: _ =>
          let n := listLenU64 bytes
          let totalBytes' := totalBytes + n
          let totalChunks' := totalChunks + 1
          let lastByte' := lastByteOf bytes lastByte
          let (head, tail) := splitBytesSlice maxChunkBytes bytes
          ConsoleStreamStep.consoleWrite (formatChunkForConsole head)
            (PrintState.afterWrite totalBytes' totalChunks' lastByte' tail)
      | StreamMsg.eof eofBytes eofChunks =>
        let okFlag : UInt64 :=
          if u64Eq totalBytes eofBytes && u64Eq totalChunks eofChunks then 1 else 0
        if needsTrailingNewline totalBytes lastByte then
          ConsoleStreamStep.consoleWrite "\n" (PrintState.afterNewline totalBytes okFlag)
        else
          ConsoleStreamStep.log 701 totalBytes okFlag
            (PrintState.done (if u64Eq okFlag 1 then 0 else 5))
      | StreamMsg.err e =>
        ConsoleStreamStep.log 709 e 0 (PrintState.done e)
    | _ => ConsoleStreamStep.exit 91
  | PrintState.afterWrite totalBytes totalChunks lastByte pending =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        ConsoleStreamStep.recv 0 (PrintState.waitIn totalBytes totalChunks lastByte)
      | _ :: _ =>
        let (head, tail) := splitBytesSlice maxChunkBytes pending
        ConsoleStreamStep.consoleWrite (formatChunkForConsole head)
          (PrintState.afterWrite totalBytes totalChunks lastByte tail)
    | _ => ConsoleStreamStep.exit 91
  | PrintState.afterNewline totalBytes okFlag =>
    match ev with
    | StreamActorEvent.okWord _ =>
      ConsoleStreamStep.log 701 totalBytes okFlag
        (PrintState.done (if u64Eq okFlag 1 then 0 else 5))
    | _ => ConsoleStreamStep.exit 91
  | PrintState.done code =>
    ConsoleStreamStep.exit code

/-! ## 3. Formal Soundness, Chunk-Boundary Invariance & Bounded-Write Proofs -/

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

/-- **Chunk-boundary invariance of `lastByteOf`:** scanning `bs₁` then `bs₂` produces the
exact same final byte as scanning `bs₁ ++ bs₂` in one pass. -/
theorem lastByteOf_append (bs₁ bs₂ : List UInt8) (dflt : UInt8) :
    lastByteOf (bs₁ ++ bs₂) dflt = lastByteOf bs₂ (lastByteOf bs₁ dflt) := by
  induction bs₁ generalizing dflt with
  | nil => rfl
  | cons b rest ih => exact ih b

/-- Any byte list ending in `b` has `lastByteOf = b` regardless of `dflt`. -/
theorem lastByteOf_snoc (bs : List UInt8) (b dflt : UInt8) :
    lastByteOf (bs ++ [b]) dflt = b := by
  rw [lastByteOf_append]
  rfl

/-- **Exact byte specification of `formatChunkForConsole`:** the UTF-8 byte sequence emitted
by `formatChunkForConsole bs` is identically `IxOS.Util.sanitizeAscii bs`. -/
theorem formatChunkForConsole_bytes (bs : List UInt8) :
    (formatChunkForConsole bs).toByteArray.data.toList = sanitizeAscii bs :=
  strOfBytes_toByteArray bs

/-- `formatChunkForConsole` preserves exact byte length (every output byte is 1-byte ASCII). -/
theorem formatChunkForConsole_length (bs : List UInt8) :
    (formatChunkForConsole bs).toByteArray.size = bs.length := by
  have h := congrArg List.length (formatChunkForConsole_bytes bs)
  rw [Array.length_toList, sanitizeAscii_length] at h
  exact h

/-- **Chunk-boundary invariance of `formatChunkForConsole`:** formatting `bs₁ ++ bs₂`
produces the exact byte concatenation of formatting `bs₁` and `bs₂` separately. -/
theorem formatChunkForConsole_append_bytes (bs₁ bs₂ : List UInt8) :
    (formatChunkForConsole (bs₁ ++ bs₂)).toByteArray.data.toList =
      (formatChunkForConsole bs₁).toByteArray.data.toList ++
      (formatChunkForConsole bs₂).toByteArray.data.toList := by
  simp [formatChunkForConsole_bytes, sanitizeAscii_eq, List.map_append]

/-- Exact characterization of `needsTrailingNewline`. -/
theorem needsTrailingNewline_iff (totalBytes : UInt64) (lastByte : UInt8) :
    needsTrailingNewline totalBytes lastByte = true ↔ totalBytes ≠ 0 ∧ lastByte ≠ 10 := by
  simp [needsTrailingNewline, u64Eq_eq_decide, u8Eq_eq_decide]

/-- An empty stream (`totalBytes = 0`) never emits a trailing newline. -/
theorem needsTrailingNewline_empty (totalBytes : UInt64) (lastByte : UInt8)
    (h : totalBytes = 0) :
    needsTrailingNewline totalBytes lastByte = false := by
  subst h
  simp [needsTrailingNewline, u64Eq_eq_decide]

/-- A stream whose final byte is `\n` (`10`) never emits a duplicate trailing newline. -/
theorem needsTrailingNewline_ends_nl (totalBytes : UInt64) (lastByte : UInt8)
    (h : lastByte = 10) :
    needsTrailingNewline totalBytes lastByte = false := by
  subst h
  simp [needsTrailingNewline, u8Eq_eq_decide]

/-- Any byte stream ending with `\n` (`10`) satisfies `needsTrailingNewline = false`. -/
theorem needsTrailingNewline_stream_ends_nl (totalBytes : UInt64)
    (pre : List UInt8) (dflt : UInt8) :
    needsTrailingNewline totalBytes (lastByteOf (pre ++ [10]) dflt) = false := by
  rw [lastByteOf_snoc]
  exact needsTrailingNewline_ends_nl totalBytes 10 rfl

/-- **Empty-stream `eof` specification:** receiving `StreamMsg.eof 0 0` after zero chunks
logs `tag=701 v0=0 v1=1` and transitions directly to `PrintState.done 0` without writing a
spurious newline. -/
theorem runStreamPrint_eof_empty (info : UInt64) :
    runStreamPrint (PrintState.waitIn 0 0 0) (StreamActorEvent.okObj (StreamMsg.eof 0 0) info) =
      ConsoleStreamStep.log 701 0 1 (PrintState.done 0) := by
  simp [runStreamPrint, needsTrailingNewline, u64Eq_eq_decide]

/-- **Newline-terminated `eof` specification:** if the stream ended with `\n` (byte `10`),
`runStreamPrint` logs `tag=701` directly without emitting a duplicate trailing newline. -/
theorem runStreamPrint_eof_ends_nl (totalBytes totalChunks eofBytes eofChunks info : UInt64) :
    let okFlag : UInt64 :=
      if u64Eq totalBytes eofBytes && u64Eq totalChunks eofChunks then 1 else 0
    runStreamPrint (PrintState.waitIn totalBytes totalChunks 10)
      (StreamActorEvent.okObj (StreamMsg.eof eofBytes eofChunks) info) =
      ConsoleStreamStep.log 701 totalBytes okFlag
        (PrintState.done (if u64Eq okFlag 1 then 0 else 5)) := by
  simp [runStreamPrint, needsTrailingNewline_ends_nl totalBytes 10 rfl]

/-- **Unterminated non-empty `eof` specification:** if `totalBytes ≠ 0` and `lastByte ≠ 10`,
`runStreamPrint` emits `consoleWrite "\n"` before logging `tag=701`. -/
theorem runStreamPrint_eof_needs_nl (totalBytes totalChunks eofBytes eofChunks info : UInt64)
    (lastByte : UInt8) (hNonEmpty : totalBytes ≠ 0) (hNoNl : lastByte ≠ 10) :
    let okFlag : UInt64 :=
      if u64Eq totalBytes eofBytes && u64Eq totalChunks eofChunks then 1 else 0
    runStreamPrint (PrintState.waitIn totalBytes totalChunks lastByte)
      (StreamActorEvent.okObj (StreamMsg.eof eofBytes eofChunks) info) =
      ConsoleStreamStep.consoleWrite "\n" (PrintState.afterNewline totalBytes okFlag) := by
  have hNeed : needsTrailingNewline totalBytes lastByte = true :=
    (needsTrailingNewline_iff totalBytes lastByte).mpr ⟨hNonEmpty, hNoNl⟩
  simp [runStreamPrint, hNeed]

/-- Empty `StreamMsg.chunk` skips `consoleWrite`, increments `totalChunks`, preserves
`(totalBytes, lastByte)`, and immediately issues `recv 0`. -/
theorem runStreamPrint_empty_chunk (totalBytes totalChunks seq info : UInt64) (lastByte : UInt8) :
    runStreamPrint (PrintState.waitIn totalBytes totalChunks lastByte)
      (StreamActorEvent.okObj (StreamMsg.chunk seq ByteArray.empty) info) =
      ConsoleStreamStep.recv 0 (PrintState.waitIn totalBytes (totalChunks + 1) lastByte) := by
  rfl

/-- `StreamMsg.err e` logs `tag=709 v0=e v1=0` and transitions to `PrintState.done e`. -/
theorem runStreamPrint_err (totalBytes totalChunks e info : UInt64) (lastByte : UInt8) :
    runStreamPrint (PrintState.waitIn totalBytes totalChunks lastByte)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      ConsoleStreamStep.log 709 e 0 (PrintState.done e) := by
  rfl

/-- **Fail-closed startup:** any non-`init` startup event (`okCfg`, `okWord`, `okObj`, `err`,
`okReply`) causes `runStreamPrint` to exit immediately with `errInval` (`22`). -/
theorem runStreamPrint_init_fail_closed (ev : StreamActorEvent)
    (hne : ev ≠ StreamActorEvent.init) :
    runStreamPrint PrintState.init ev = ConsoleStreamStep.exit errInval := by
  cases ev with
  | init => exact absurd rfl hne
  | _ => rfl

/-- **Bounded `consoleWrite` invariant on the executed `runStreamPrint`:** every
`ConsoleStreamStep.consoleWrite text next` emitted by `runStreamPrint` (across all states
and events, including oversized incoming chunks and trailing `"\n"`) has
`text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093 bytes), guaranteeing every emitted
`0x7F01` `String` fits inside an `IxCC` class-57 slab and below `tender.c`'s 8,192B buffer. -/
theorem runStreamPrint_consoleWrite_bounded (st : PrintState) (ev : StreamActorEvent)
    (text : String) (next : PrintState)
    (h : runStreamPrint st ev = ConsoleStreamStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init => cases ev <;> simp [runStreamPrint] at h
  | waitIn totalBytes totalChunks lastByte =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk seq data =>
        dsimp only [runStreamPrint] at h
        cases hbs : data.data.toList with
        | nil => simp [hbs] at h
        | cons b rest =>
          simp only [hbs] at h
          injection h with htext _
          subst htext
          rw [formatChunkForConsole_length]
          exact splitBytesSlice_fst_length_le maxChunkBytes (b :: rest)
      | eof eofBytes eofChunks =>
        dsimp only [runStreamPrint] at h
        by_cases hneed : needsTrailingNewline totalBytes lastByte = true
        · simp only [hneed, ↓reduceIte] at h
          injection h with htext _
          subst htext
          decide
        · simp only [hneed] at h
          cases h
      | err e => simp [runStreamPrint] at h
    | _ => simp [runStreamPrint] at h
  | afterWrite totalBytes totalChunks lastByte pending =>
    cases ev with
    | okWord w =>
      dsimp only [runStreamPrint] at h
      cases pending with
      | nil => cases h
      | cons b rest =>
        injection h with htext _
        subst htext
        rw [formatChunkForConsole_length]
        exact splitBytesSlice_fst_length_le maxChunkBytes (b :: rest)
    | _ => simp [runStreamPrint] at h
  | afterNewline totalBytes okFlag =>
    cases ev with
    | okWord w => simp [runStreamPrint] at h
    | _ => simp [runStreamPrint] at h
  | done code => simp [runStreamPrint] at h

end IxOS.Util.Print
