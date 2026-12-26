import IxOS.Util.Common

/-!
# `IxOS.Util.Replace` — Pure-Ix Chunk-Invariant Streaming Find-and-Replace (`ix-replace`)

Provides the tail-recursive, O(1)-stack, zero-`NatLib`, `Init`-only streaming literal substring
find-and-replace utility (`ix-replace`, `capStreamXformPair`), together with machine-checked
soundness proofs and its native `IxCC` actor driver:

- `stripPrefix` / `replaceLine` / `replaceStepChunk` / `replaceFlushCarry` / `replaceAll`:
  performs per-line non-overlapping leftmost-first literal replacement on each `\n`-delimited
  line body (re-attaching `\n` verbatim so line boundaries are never consumed by matches) and
  flushes any non-empty trailing partial line at `eof`. When `old = []`, `replaceLine` acts as
  a total pure identity fallback, while `runStreamReplacePair` fails closed (`errInval = 22`)
  on empty `oldStr`.
- **Truncation-free lazy output chunking (`takeChunkSlice`):** Replacement can expand a line by
  an arbitrary factor (e.g., replacing 1-byte `"a"` with a 100-byte string). Rather than using
  `IxOS.Fs.splitChunks` (which truncates past `64 × 4,093B = 261,952B`), `runStreamReplacePair`
  stores `pending : List UInt8` in `sendPending` / `sendFlush` and slices at most
  `maxChunkBytes` (`4,093`) bytes per `sendFrozen` step via structurally recursive
  `takeChunkSlice`, guaranteeing `1 ≤ data.size ≤ 4,093`, zero silent truncation regardless of
  expansion ratio, and at most one `ByteArray` allocated per `sendFrozen` step.
- **Machine-checked formal theorems (standard Lean axioms only):**
  - `stripPrefix_some_iff` (`stripPrefix pat xs = some rest ↔ pat ++ rest = xs`)
  - `replaceLine_nil_old`, `replaceLine_nil_line`, `replaceLine_cons_match`,
    `replaceLine_cons_nomatch`, `replaceLine_no_match`, `replaceLine_self`
  - `replaceFlushCarry_nil`, `replaceFlushCarry_eq`
  - `replaceStepChunk_append`, `replaceAll_append` (exact chunk-boundary invariance across any
    arbitrary `c1 ++ c2` split)
  - `replaceStepChunk_line`, `replaceAll_line`, `replaceAll_nil`, `replaceAll_nil_old`,
    `replaceAll_self`
  - `takeChunkSlice_append`, `takeChunkSlice_fst_le`, `takeChunkSlice_fst_ne_nil`,
    `takeChunkSlice_snd_lt`, `takeChunkSlice_of_le` (exact slicing, progress, class-57 safety)
  - `runStreamReplacePair_empty_old`, `runStreamReplacePair_invalid_file`,
    `runStreamReplacePair_invalid_pattern`, `runStreamReplacePair_invalid_init`,
    `runStreamReplacePair_chunk_bounded` (fail-closed startup & bounded emitted chunks directly
    on the executed actor driver).
- **`ReplaceState` / `runStreamReplacePair`:** `StreamIn + StreamConfig.pair oldStr newStr →
  StreamOut` actor driver (`ReplaceState.init` at nullary constructor tag 0), logging
  `tag=710 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on upstream
  `StreamMsg.err`, and exiting `32` (`EPIPE`) on downstream close.
-/

set_option autoImplicit false

namespace IxOS.Util.Replace

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Tail-Recursive, Structurally Recursive Streaming Replace & Lazy Chunk Slicer -/

/-- Tail-recursive, structurally recursive byte-list prefix stripper using branchless
`IxOS.Fs.u8Eq` (zero `NatLib`). Returns `some rest` iff `pat ++ rest = xs`. -/
def stripPrefix : List UInt8 → List UInt8 → Option (List UInt8)
  | [], xs => some xs
  | _ :: _, [] => none
  | p :: ps, x :: xs =>
    if u8Eq p x then stripPrefix ps xs else none

private def replaceLineLoop (p : UInt8) (ps repl : List UInt8)
    (outRev skip : List UInt8) : List UInt8 → List UInt8
  | [] => revAcc [] outRev
  | b :: rest =>
    match skip with
    | _ :: skipRest => replaceLineLoop p ps repl outRev skipRest rest
    | [] =>
      if u8Eq p b then
        match stripPrefix ps rest with
        | some _ =>
          replaceLineLoop p ps repl (revAcc outRev repl) ps rest
        | none =>
          replaceLineLoop p ps repl (b :: outRev) [] rest
      else
        replaceLineLoop p ps repl (b :: outRev) [] rest

/-- Tail-recursive, structurally recursive O(1)-stack leftmost-first non-overlapping literal
substring replacement on a single line (zero `NatLib`, zero `WellFounded.fix`).
When `old = []`, returns `line` unchanged as a total pure fallback. -/
def replaceLine (old repl line : List UInt8) : List UInt8 :=
  match old with
  | [] => line
  | p :: ps => replaceLineLoop p ps repl [] [] line

private def replaceStepRev (old repl outRev lineRev : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (revAcc [] outRev, revAcc [] lineRev)
  | b :: rest =>
    if isNewlineByte b then
      let line := revAcc [] lineRev
      let replaced := replaceLine old repl line
      let outRev' := b :: revAcc outRev replaced
      replaceStepRev old repl outRev' [] rest
    else
      replaceStepRev old repl outRev (b :: lineRev) rest

/-- Tail-recursive O(1)-stack per-line streaming find-and-replace step (`ix-replace`):
buffers non-newline bytes into `carry`, and on every `\n` (`10`) runs `replaceLine old repl`
on the line content excluding `\n`, emits `replaced ++ [10]`, and clears `carry`.
Returns `(emittedBytes, newCarry)` with exact invariance across arbitrary chunk boundaries. -/
def replaceStepChunk (old repl carry chunk : List UInt8) : List UInt8 × List UInt8 :=
  replaceStepRev old repl [] (revAcc [] carry) chunk

/-- Flush any trailing partial line (without `\n`) remaining in `carry` at `eof`:
emits `[]` when `carry = []`, otherwise `replaceLine old repl carry`. -/
def replaceFlushCarry (old repl carry : List UInt8) : List UInt8 :=
  match carry with
  | [] => []
  | _ :: _ => replaceLine old repl carry

/-- Single-pass full-stream find-and-replace: processes `bs` from empty carry via
`replaceStepChunk` and flushes any trailing partial line via `replaceFlushCarry`. -/
def replaceAll (old repl bs : List UInt8) : List UInt8 :=
  let (out, carry) := replaceStepChunk old repl [] bs
  listApp out (replaceFlushCarry old repl carry)

private def takeChunkSliceRev (rem : UInt64) (acc : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (acc, [])
  | b :: bs =>
    match rem.toNat with
    | 0 => (acc, b :: bs)
    | _ + 1 => takeChunkSliceRev (rem - 1) (b :: acc) bs

/-- Tail-recursive, structurally recursive O(1)-stack byte-list slicer (zero `NatLib`, zero
fixed chunk-count limit): splits `bs` into `(hd, tl)` with `hd ++ tl = bs`,
`hd.length ≤ cap.toNat`, and `tl = []` whenever `bs.length ≤ cap.toNat`. -/
def takeChunkSlice (cap : UInt64) (bs : List UInt8) : List UInt8 × List UInt8 :=
  let (hdRev, tl) := takeChunkSliceRev cap [] bs
  (revAcc [] hdRev, tl)

/-! ## 2. Pure-Ix Actor State Machine & Driver (`runStreamReplacePair`) -/

/-- State machine for `runStreamReplacePair` (`init` MUST remain nullary constructor tag 0).
`sendPending` and `sendFlush` carry lazy `pending : List UInt8` slices drained via
`takeChunkSlice maxChunkBytes`, allocating at most one `ByteArray` per `sendFrozen` step
with zero 64-chunk truncation cap regardless of replacement expansion ratio. -/
inductive ReplaceState where
  | init
  | waitIn      (old repl carry : List UInt8) (outBytes outChunks : UInt64)
  | sendPending (old repl carry pending : List UInt8) (outBytes outChunks : UInt64)
  | sendFlush   (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **Parameterized Streaming Literal Find-and-Replace** actor driver
(`ix-replace`, `capStreamXformPair`):
- Starts on `okCfg (StreamConfig.pair oldStr newStr) _`, converts `oldStr` and `newStr` once
  to `List UInt8`, and fails closed with `errInval` (`22`) on empty `oldStr`, non-`.pair`
  configs, or unexpected startup events.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Streams chunks via `replaceStepChunk` + `replaceFlushCarry`, slicing outgoing bytes lazily
  through `takeChunkSlice maxChunkBytes` (every emitted `StreamMsg.chunk` has `1..4093` bytes,
  zero silent truncation on arbitrary expansion).
- Logs `tag=710 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on upstream
  `StreamMsg.err`, and exits `32` (`EPIPE`) on downstream close. -/
def runStreamReplacePair (st : ReplaceState) (ev : StreamActorEvent) :
    StreamActorStep ReplaceState :=
  match st with
  | ReplaceState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pair oldStr newStr) _ =>
      let old := oldStr.toByteArray.data.toList
      match old with
      | [] => StreamActorStep.exit errInval
      | _ :: _ =>
        let repl := newStr.toByteArray.data.toList
        StreamActorStep.recv 0 (ReplaceState.waitIn old repl [] 0 0)
    | _ => StreamActorStep.exit errInval
  | ReplaceState.waitIn old repl carry outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let (outList, carry') := replaceStepChunk old repl carry data.data.toList
        match outList with
        | [] =>
          StreamActorStep.recv 0
            (ReplaceState.waitIn old repl carry' outBytes outChunks)
        | _ :: _ =>
          let (head, tail) := takeChunkSlice maxChunkBytes outList
          let n := listLenU64 head
          StreamActorStep.sendFrozen 1
            (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
            (ReplaceState.sendPending old repl carry' tail (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        let flushed := replaceFlushCarry old repl carry
        match flushed with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
            (ReplaceState.afterEof outBytes outChunks)
        | _ :: _ =>
          let (head, tail) := takeChunkSlice maxChunkBytes flushed
          let n := listLenU64 head
          StreamActorStep.sendFrozen 1
            (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
            (ReplaceState.sendFlush tail (outBytes + n) (outChunks + 1))
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (ReplaceState.afterErr e)
    | _ => StreamActorStep.exit 32
  | ReplaceState.sendPending old repl carry pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0
          (ReplaceState.waitIn old repl carry outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := takeChunkSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1
          (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (ReplaceState.sendPending old repl carry tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | ReplaceState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (ReplaceState.afterEof outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := takeChunkSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1
          (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (ReplaceState.sendFlush tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | ReplaceState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 710 outBytes outChunks (ReplaceState.done 0)
    | _ => StreamActorStep.exit 32
  | ReplaceState.afterErr e =>
    StreamActorStep.log 709 e 0 (ReplaceState.done e)
  | ReplaceState.done code =>
    StreamActorStep.exit code

/-! ## 3. Machine-Checked Formal Soundness, Chunk-Invariance & Bounds Proofs -/

/-- Exact specification of `stripPrefix`: returns `some rest` iff `pat ++ rest = xs`. -/
theorem stripPrefix_some_iff (pat xs rest : List UInt8) :
    stripPrefix pat xs = some rest ↔ pat ++ rest = xs := by
  induction pat generalizing xs with
  | nil =>
    simp [stripPrefix, eq_comm]
  | cons p ps ih =>
    cases xs with
    | nil => simp [stripPrefix]
    | cons x xs' =>
      simp only [stripPrefix, u8Eq_eq_decide, List.cons_append, List.cons.injEq]
      by_cases hpx : p = x
      · subst hpx
        simp [ih]
      · simp [hpx]

/-- Total pure fallback: replacing the empty pattern `[]` returns `line` unchanged. -/
theorem replaceLine_nil_old (repl line : List UInt8) :
    replaceLine [] repl line = line := rfl

/-- Replacing inside an empty line always returns `[]`. -/
theorem replaceLine_nil_line (old repl : List UInt8) :
    replaceLine old repl [] = [] := by
  cases old <;> rfl

private theorem replaceLineLoop_outRev (p : UInt8) (ps repl outRev skip line : List UInt8) :
    outRev.reverse ++ replaceLineLoop p ps repl [] skip line =
      replaceLineLoop p ps repl outRev skip line := by
  induction line generalizing outRev skip with
  | nil =>
    simp [replaceLineLoop, revAcc_eq]
  | cons b rest ih =>
    unfold replaceLineLoop
    cases skip with
    | cons s skipRest =>
      exact ih outRev skipRest
    | nil =>
      by_cases hpb : u8Eq p b = true
      · simp only [hpb, ↓reduceIte]
        cases hsp : stripPrefix ps rest with
        | some after =>
          rw [← ih (revAcc outRev repl) ps, ← ih (revAcc [] repl) ps]
          simp [revAcc_eq, List.append_assoc]
        | none =>
          rw [← ih (b :: outRev) [], ← ih [b] []]
          simp [List.reverse_cons, List.append_assoc]
      · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
        rw [← ih (b :: outRev) [], ← ih [b] []]
        simp [List.reverse_cons, List.append_assoc]

private theorem replaceLineLoop_skip (p : UInt8) (ps repl outRev skip line after : List UInt8)
    (h : stripPrefix skip line = some after) :
    replaceLineLoop p ps repl outRev skip line =
      replaceLineLoop p ps repl outRev [] after := by
  induction skip generalizing line with
  | nil =>
    simp only [stripPrefix, Option.some.injEq] at h
    subst h
    rfl
  | cons s ss ih =>
    cases line with
    | nil => simp [stripPrefix] at h
    | cons b rest =>
      simp only [stripPrefix, u8Eq_eq_decide] at h
      by_cases hsb : s = b
      · subst hsb
        simp only [decide_true, ↓reduceIte] at h
        exact ih rest h
      · simp [hsb] at h

/-- **Exact match-step specification of `replaceLine`:** when `p :: ps` matches at the head of
`b :: rest` leaving suffix `after`, `replaceLine` emits `repl` and continues non-overlappingly
at `after`. -/
theorem replaceLine_cons_match (p : UInt8) (ps repl : List UInt8)
    (b : UInt8) (rest after : List UInt8)
    (hMatch : stripPrefix (p :: ps) (b :: rest) = some after) :
    replaceLine (p :: ps) repl (b :: rest) = repl ++ replaceLine (p :: ps) repl after := by
  simp only [stripPrefix] at hMatch
  cases hpb : u8Eq p b with
  | false => simp [hpb] at hMatch
  | true =>
    simp only [hpb, ↓reduceIte] at hMatch
    dsimp only [replaceLine]
    rw [replaceLineLoop]
    simp only [hpb, ↓reduceIte, hMatch]
    rw [replaceLineLoop_skip p ps repl (revAcc [] repl) ps rest after hMatch,
      ← replaceLineLoop_outRev]
    simp [revAcc_eq]

/-- **Exact non-match step specification of `replaceLine`:** when `p :: ps` does not match at
the head of `b :: rest`, `replaceLine` preserves `b` and advances to `rest`. -/
theorem replaceLine_cons_nomatch (p : UInt8) (ps repl : List UInt8)
    (b : UInt8) (rest : List UInt8)
    (hNoMatch : stripPrefix (p :: ps) (b :: rest) = none) :
    replaceLine (p :: ps) repl (b :: rest) = b :: replaceLine (p :: ps) repl rest := by
  simp only [stripPrefix] at hNoMatch
  dsimp only [replaceLine]
  rw [replaceLineLoop]
  cases hpb : u8Eq p b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← replaceLineLoop_outRev]
    simp
  | true =>
    simp only [hpb, ↓reduceIte] at hNoMatch
    simp only [↓reduceIte, hNoMatch]
    rw [← replaceLineLoop_outRev]
    simp

/-- **No-occurrence identity:** if `old` does not occur contiguously anywhere in `line`,
`replaceLine old repl line = line`. -/
theorem replaceLine_no_match (old repl line : List UInt8)
    (hNo : ¬ ∃ pre suf, line = pre ++ old ++ suf) :
    replaceLine old repl line = line := by
  cases old with
  | nil => rfl
  | cons p ps =>
    induction line with
    | nil => rfl
    | cons b rest ih =>
      have hHeadNone : stripPrefix (p :: ps) (b :: rest) = none := by
        cases hsp : stripPrefix (p :: ps) (b :: rest) with
        | none => rfl
        | some after =>
          have happ := (stripPrefix_some_iff (p :: ps) (b :: rest) after).mp hsp
          exact absurd ⟨[], after, by simpa using happ.symm⟩ hNo
      have hRestNo : ¬ ∃ pre suf, rest = pre ++ (p :: ps) ++ suf := by
        rintro ⟨pre, suf, hrest⟩
        exact hNo ⟨b :: pre, suf, by simp [hrest]⟩
      rw [replaceLine_cons_nomatch p ps repl b rest hHeadNone, ih hRestNo]

/-- **Self-replacement identity:** replacing any pattern `old` with itself is the identity on
every line `line` (both empty and non-empty `old`). -/
theorem replaceLine_self (old line : List UInt8) :
    replaceLine old old line = line := by
  cases old with
  | nil => rfl
  | cons p ps =>
    suffices h : ∀ n (l : List UInt8), l.length ≤ n → replaceLine (p :: ps) (p :: ps) l = l from
      h line.length line (Nat.le_refl _)
    intro n
    induction n with
    | zero =>
      intro l hle
      cases l with
      | nil => rfl
      | cons _ _ => simp at hle
    | succ k ih =>
      intro l hle
      cases l with
      | nil => rfl
      | cons b rest =>
        cases hsp : stripPrefix (p :: ps) (b :: rest) with
        | none =>
          rw [replaceLine_cons_nomatch p ps (p :: ps) b rest hsp]
          have hrest : rest.length ≤ k := by
            simp only [List.length_cons] at hle
            omega
          rw [ih rest hrest]
        | some after =>
          rw [replaceLine_cons_match p ps (p :: ps) b rest after hsp]
          have happ := (stripPrefix_some_iff (p :: ps) (b :: rest) after).mp hsp
          have hlen := congrArg List.length happ
          simp only [List.length_append, List.length_cons] at hlen hle
          have hafter : after.length ≤ k := by omega
          rw [ih after hafter]
          exact happ

/-- Flushing an empty trailing carry always emits `[]`. -/
theorem replaceFlushCarry_nil (old repl : List UInt8) :
    replaceFlushCarry old repl [] = [] := rfl

/-- `replaceFlushCarry` agrees with `replaceLine` on every carry (empty or non-empty). -/
theorem replaceFlushCarry_eq (old repl carry : List UInt8) :
    replaceFlushCarry old repl carry = replaceLine old repl carry := by
  cases carry with
  | nil => exact (replaceLine_nil_line old repl).symm
  | cons _ _ => rfl

private theorem replaceStepRev_outRev (old repl outRev lineRev chunk : List UInt8) :
    (let r := replaceStepRev old repl [] lineRev chunk
     (outRev.reverse ++ r.1, r.2)) =
      replaceStepRev old repl outRev lineRev chunk := by
  induction chunk generalizing outRev lineRev with
  | nil =>
    simp [replaceStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold replaceStepRev
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      rw [← ih (b :: revAcc outRev (replaceLine old repl (revAcc [] lineRev))) []]
      rw [← ih (b :: revAcc [] (replaceLine old repl (revAcc [] lineRev))) []]
      simp [revAcc_eq, List.reverse_cons, List.append_assoc]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih outRev (b :: lineRev)

private theorem replaceStepRev_append (old repl outRev lineRev c1 c2 : List UInt8) :
    let r1 := replaceStepRev old repl outRev lineRev c1
    let r2 := replaceStepChunk old repl r1.2 c2
    (r1.1 ++ r2.1, r2.2) = replaceStepRev old repl outRev lineRev (c1 ++ c2) := by
  induction c1 generalizing outRev lineRev with
  | nil =>
    simp only [List.nil_append, replaceStepRev, replaceStepChunk, revAcc_eq,
      List.append_nil, List.reverse_reverse]
    exact replaceStepRev_outRev old repl outRev lineRev c2
  | cons b rest ih =>
    simp only [List.cons_append, replaceStepRev]
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      exact ih (b :: revAcc outRev (replaceLine old repl (revAcc [] lineRev))) []
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih outRev (b :: lineRev)

/-- **Chunk-boundary invariance of streaming `ix-replace`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs) produces the exact
same `(emittedBytes, carry)` as stepping over `c1 ++ c2` at once. -/
theorem replaceStepChunk_append (old repl carry c1 c2 : List UInt8) :
    let (out1, carry1) := replaceStepChunk old repl carry c1
    let (out2, carry2) := replaceStepChunk old repl carry1 c2
    (out1 ++ out2, carry2) = replaceStepChunk old repl carry (c1 ++ c2) := by
  simpa [replaceStepChunk] using
    replaceStepRev_append old repl [] (revAcc [] carry) c1 c2

/-- **End-to-end 2-chunk streaming `ix-replace` equivalence:** streaming `c1` then `c2` and
flushing the final carry yields the exact same output bytes as `replaceAll old repl (c1 ++ c2)`. -/
theorem replaceAll_append (old repl c1 c2 : List UInt8) :
    let (out1, carry1) := replaceStepChunk old repl [] c1
    let (out2, carry2) := replaceStepChunk old repl carry1 c2
    out1 ++ out2 ++ replaceFlushCarry old repl carry2 = replaceAll old repl (c1 ++ c2) := by
  have h := replaceStepChunk_append old repl [] c1 c2
  dsimp only [replaceAll] at h ⊢
  rw [listApp_eq, ← h]

/-- Running `replaceAll` on an empty byte stream always emits `[]`. -/
theorem replaceAll_nil (old repl : List UInt8) :
    replaceAll old repl [] = [] := by
  simp [replaceAll, replaceStepChunk, replaceStepRev, revAcc_eq, replaceFlushCarry_nil, listApp_eq]

private theorem replaceStepRev_id (old repl : List UInt8)
    (hid : ∀ line, replaceLine old repl line = line)
    (outRev lineRev chunk : List UInt8) :
    let r := replaceStepRev old repl outRev lineRev chunk
    r.1 ++ r.2 = outRev.reverse ++ lineRev.reverse ++ chunk := by
  induction chunk generalizing outRev lineRev with
  | nil =>
    simp [replaceStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold replaceStepRev
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte, hid]
      rw [ih (b :: revAcc outRev (revAcc [] lineRev)) []]
      simp [revAcc_eq, List.reverse_cons, List.append_assoc]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih outRev (b :: lineRev)]
      simp [List.reverse_cons, List.append_assoc]

/-- **Full-stream empty-pattern fallback identity:** `replaceAll [] repl bs = bs` for all
`repl` and `bs`. -/
theorem replaceAll_nil_old (repl bs : List UInt8) :
    replaceAll [] repl bs = bs := by
  unfold replaceAll replaceStepChunk
  dsimp only
  rw [listApp_eq, replaceFlushCarry_eq, replaceLine_nil_old]
  simpa [revAcc_eq] using replaceStepRev_id [] repl (replaceLine_nil_old repl) [] [] bs

/-- **Full-stream self-replacement identity:** replacing any pattern `old` with itself leaves
every byte stream `bs` completely unchanged (`replaceAll old old bs = bs`). -/
theorem replaceAll_self (old bs : List UInt8) :
    replaceAll old old bs = bs := by
  unfold replaceAll replaceStepChunk
  dsimp only
  rw [listApp_eq, replaceFlushCarry_eq, replaceLine_self]
  simpa [revAcc_eq] using replaceStepRev_id old old (replaceLine_self old) [] [] bs

private theorem replaceStepRev_no_newline_append (old repl outRev lineRev body rest : List UInt8)
    (hNoNl : ∀ b ∈ body, isNewlineByte b = false) :
    replaceStepRev old repl outRev lineRev (body ++ rest) =
      replaceStepRev old repl outRev (body.reverse ++ lineRev) rest := by
  induction body generalizing lineRev with
  | nil => rfl
  | cons b bs ih =>
    have hb : isNewlineByte b = false := hNoNl b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, isNewlineByte x = false :=
      fun x hx => hNoNl x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, replaceStepRev, hb, Bool.false_eq_true, ↓reduceIte,
      List.reverse_cons, List.append_assoc]
    exact ih (b :: lineRev) hbs

/-- **Single `\n`-terminated line specification:** stepping `replaceStepChunk` across a
newline-free `body ++ [10]` runs `replaceLine old repl` on `carry ++ body` (excluding `\n`)
and emits `replaced ++ [10]` with empty carry. -/
theorem replaceStepChunk_line (old repl carry body : List UInt8)
    (hNoNl : ∀ b ∈ body, isNewlineByte b = false) :
    replaceStepChunk old repl carry (body ++ [10]) =
      (replaceLine old repl (carry ++ body) ++ [10], []) := by
  unfold replaceStepChunk
  rw [replaceStepRev_no_newline_append old repl [] (revAcc [] carry) body [10] hNoNl]
  have hnl10 : isNewlineByte 10 = true := rfl
  unfold replaceStepRev
  simp only [hnl10, ↓reduceIte]
  simp [replaceStepRev, revAcc_eq, List.reverse_cons]

/-- **Single-line specification for `replaceAll`:** a newline-terminated line `body ++ [10]`
(with `body` newline-free) transforms to `replaceLine old repl body ++ [10]`. -/
theorem replaceAll_line (old repl body : List UInt8)
    (hNoNl : ∀ b ∈ body, isNewlineByte b = false) :
    replaceAll old repl (body ++ [10]) = replaceLine old repl body ++ [10] := by
  unfold replaceAll
  rw [replaceStepChunk_line old repl [] body hNoNl]
  simp [replaceFlushCarry_nil, listApp_eq]

private theorem u64_pred_toNat {x : UInt64} {k : Nat} (h : x.toNat = k + 1) :
    (x - 1).toNat = k := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr (by show 1 ≤ x.toNat; omega)
  rw [UInt64.toNat_sub_of_le x 1 hle]
  simp
  omega

private theorem takeChunkSliceRev_append (rem : UInt64) (acc bs : List UInt8) :
    (takeChunkSliceRev rem acc bs).1.reverse ++ (takeChunkSliceRev rem acc bs).2 =
      acc.reverse ++ bs := by
  induction bs generalizing rem acc with
  | nil => simp [takeChunkSliceRev]
  | cons b rest ih =>
    unfold takeChunkSliceRev
    split
    · rfl
    · rw [ih (rem - 1) (b :: acc)]
      simp [List.reverse_cons, List.append_assoc]

/-- **Zero-truncation exactness of `takeChunkSlice`:** concatenating the head slice and
remaining tail reconstructs `bs` verbatim for any `cap` and arbitrarily large `bs`. -/
theorem takeChunkSlice_append (cap : UInt64) (bs : List UInt8) :
    (takeChunkSlice cap bs).1 ++ (takeChunkSlice cap bs).2 = bs := by
  unfold takeChunkSlice
  simp only [revAcc_eq, List.append_nil]
  simpa using takeChunkSliceRev_append cap [] bs

private theorem takeChunkSliceRev_fst_length_le (rem : UInt64) (acc bs : List UInt8) :
    (takeChunkSliceRev rem acc bs).1.length ≤ acc.length + rem.toNat := by
  induction bs generalizing rem acc with
  | nil => simp [takeChunkSliceRev]
  | cons b rest ih =>
    unfold takeChunkSliceRev
    split
    · simp
    · rename_i k hk
      have hsub : (rem - 1).toNat = k := u64_pred_toNat hk
      have h := ih (rem - 1) (b :: acc)
      simp only [List.length_cons, hsub] at h
      omega

/-- **Class-57 slab safety bound of `takeChunkSlice`:** the emitted head slice never exceeds
`cap.toNat` bytes (`≤ 4,093` when `cap = maxChunkBytes`). -/
theorem takeChunkSlice_fst_le (cap : UInt64) (bs : List UInt8) :
    (takeChunkSlice cap bs).1.length ≤ cap.toNat := by
  unfold takeChunkSlice
  simp only [revAcc_eq, List.append_nil, List.length_reverse]
  simpa using takeChunkSliceRev_fst_length_le cap [] bs

private theorem takeChunkSliceRev_fst_length_ge (rem : UInt64) (acc bs : List UInt8) :
    acc.length ≤ (takeChunkSliceRev rem acc bs).1.length := by
  induction bs generalizing rem acc with
  | nil => simp [takeChunkSliceRev]
  | cons b rest ih =>
    unfold takeChunkSliceRev
    split
    · exact Nat.le_refl _
    · have h := ih (rem - 1) (b :: acc)
      simp only [List.length_cons] at h
      omega

/-- **Progress guarantee of `takeChunkSlice`:** whenever `bs ≠ []` and `0 < cap.toNat`, the
emitted head slice is strictly non-empty (`1 ≤ hd.length`). -/
theorem takeChunkSlice_fst_ne_nil (cap : UInt64) (bs : List UInt8)
    (hbs : bs ≠ []) (hcap : 0 < cap.toNat) :
    (takeChunkSlice cap bs).1 ≠ [] := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b rest =>
    intro hnil
    have hlen0 : (takeChunkSlice cap (b :: rest)).1.length = 0 := by simp [hnil]
    unfold takeChunkSlice at hlen0
    simp only [revAcc_eq, List.append_nil, List.length_reverse] at hlen0
    unfold takeChunkSliceRev at hlen0
    cases hcapNat : cap.toNat with
    | zero => omega
    | succ k =>
      simp only [hcapNat] at hlen0
      have hge := takeChunkSliceRev_fst_length_ge (cap - 1) [b] rest
      simp only [List.length_cons, List.length_nil] at hge
      omega

/-- **Strict tail decrease:** slicing a non-empty list with positive `cap` strictly shrinks
the remaining tail (guaranteeing finite termination of `sendPending`/`sendFlush` drains). -/
theorem takeChunkSlice_snd_lt (cap : UInt64) (bs : List UInt8)
    (hbs : bs ≠ []) (hcap : 0 < cap.toNat) :
    (takeChunkSlice cap bs).2.length < bs.length := by
  have happ := congrArg List.length (takeChunkSlice_append cap bs)
  rw [List.length_append] at happ
  have hne := takeChunkSlice_fst_ne_nil cap bs hbs hcap
  cases hhd : (takeChunkSlice cap bs).1 with
  | nil => exact absurd hhd hne
  | cons _ _ =>
    rw [hhd, List.length_cons] at happ
    omega

private theorem takeChunkSliceRev_of_le (rem : UInt64) (acc bs : List UInt8)
    (hle : bs.length ≤ rem.toNat) :
    takeChunkSliceRev rem acc bs = (bs.reverse ++ acc, []) := by
  induction bs generalizing rem acc with
  | nil => simp [takeChunkSliceRev]
  | cons b rest ih =>
    unfold takeChunkSliceRev
    split
    · rename_i hz
      simp only [List.length_cons] at hle
      omega
    · rename_i k hk
      have hsub : (rem - 1).toNat = k := u64_pred_toNat hk
      have hrest : rest.length ≤ (rem - 1).toNat := by
        simp only [List.length_cons] at hle
        omega
      rw [ih (rem - 1) (b :: acc) hrest]
      simp [List.reverse_cons, List.append_assoc]

/-- **Fast-path preservation:** whenever `bs.length ≤ cap.toNat`, `takeChunkSlice` emits the
entire list in one slice with empty tail `(bs, [])`. -/
theorem takeChunkSlice_of_le (cap : UInt64) (bs : List UInt8) (hle : bs.length ≤ cap.toNat) :
    takeChunkSlice cap bs = (bs, []) := by
  unfold takeChunkSlice
  rw [takeChunkSliceRev_of_le cap [] bs hle]
  simp [revAcc_eq]

/-- Fail-closed startup: empty `oldStr` (`""`) causes `runStreamReplacePair` to exit
immediately with `errInval` (`22`). -/
theorem runStreamReplacePair_empty_old (newStr : String) (info : UInt64) :
    runStreamReplacePair ReplaceState.init
      (StreamActorEvent.okCfg (StreamConfig.pair "" newStr) info) =
    StreamActorStep.exit errInval := by
  simp [runStreamReplacePair]

/-- Fail-closed startup: `StreamConfig.file` causes `runStreamReplacePair` to exit immediately
with `errInval` (`22`). -/
theorem runStreamReplacePair_invalid_file (path : String) (info : UInt64) :
    runStreamReplacePair ReplaceState.init
      (StreamActorEvent.okCfg (StreamConfig.file path) info) =
    StreamActorStep.exit errInval := rfl

/-- Fail-closed startup: `StreamConfig.pattern` causes `runStreamReplacePair` to exit
immediately with `errInval` (`22`). -/
theorem runStreamReplacePair_invalid_pattern (needle : String) (info : UInt64) :
    runStreamReplacePair ReplaceState.init
      (StreamActorEvent.okCfg (StreamConfig.pattern needle) info) =
    StreamActorStep.exit errInval := rfl

/-- Fail-closed startup: bare `StreamActorEvent.init` (without `StreamConfig.pair`) causes
`runStreamReplacePair` to exit immediately with `errInval` (`22`). -/
theorem runStreamReplacePair_invalid_init :
    runStreamReplacePair ReplaceState.init StreamActorEvent.init =
    StreamActorStep.exit errInval := rfl

/-- **Bounded non-empty chunk invariant on the executed `runStreamReplacePair`:** every
`StreamMsg.chunk seq data` emitted by `runStreamReplacePair` (across all states and events,
including arbitrarily expanding replacements) satisfies `1 ≤ data.size ∧ data.size ≤
maxChunkBytes.toNat` (`1..4093` bytes), guaranteeing class-57 slab safety and zero empty
chunks. -/
theorem runStreamReplacePair_chunk_bounded (st : ReplaceState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : ReplaceState)
    (h : runStreamReplacePair st ev =
      StreamActorStep.sendFrozen ch (StreamMsg.chunk seq data) next) :
    1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat := by
  have hCapPos : 0 < maxChunkBytes.toNat := by decide
  have hSliceBounds : ∀ (b : UInt8) (bs : List UInt8),
      1 ≤ (ByteArray.mk (takeChunkSlice maxChunkBytes (b :: bs)).1.toArray).size ∧
      (ByteArray.mk (takeChunkSlice maxChunkBytes (b :: bs)).1.toArray).size ≤
        maxChunkBytes.toNat := by
    intro b bs
    have hsz : (ByteArray.mk (takeChunkSlice maxChunkBytes (b :: bs)).1.toArray).size =
        (takeChunkSlice maxChunkBytes (b :: bs)).1.length := by
      simp [ByteArray.size]
    rw [hsz]
    refine ⟨?_, takeChunkSlice_fst_le maxChunkBytes (b :: bs)⟩
    have hne := takeChunkSlice_fst_ne_nil maxChunkBytes (b :: bs) (by simp) hCapPos
    cases hhd : (takeChunkSlice maxChunkBytes (b :: bs)).1 with
    | nil => exact absurd hhd hne
    | cons _ _ => simp
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | pair oldStr newStr =>
        dsimp only [runStreamReplacePair] at h
        cases hold : oldStr.toByteArray.data.toList <;> simp [hold] at h
      | _ => simp [runStreamReplacePair] at h
    | _ => simp [runStreamReplacePair] at h
  | waitIn old repl carry outBytes outChunks =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk inSeq inData =>
        dsimp only [runStreamReplacePair] at h
        cases hout : (replaceStepChunk old repl carry inData.data.toList).1 with
        | nil => simp [hout] at h
        | cons b bs =>
          simp only [hout] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hSliceBounds b bs
      | eof _ _ =>
        dsimp only [runStreamReplacePair] at h
        cases hfl : replaceFlushCarry old repl carry with
        | nil => simp [hfl] at h
        | cons b bs =>
          simp only [hfl] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hSliceBounds b bs
      | err _ => simp [runStreamReplacePair] at h
    | _ => simp [runStreamReplacePair] at h
  | sendPending old repl carry pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamReplacePair] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamReplacePair] at h
  | sendFlush pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamReplacePair] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamReplacePair] at h
  | afterEof _ _ =>
    cases ev <;> simp [runStreamReplacePair] at h
  | afterErr _ => simp [runStreamReplacePair] at h
  | done _ => simp [runStreamReplacePair] at h

end IxOS.Util.Replace
