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
- **Bounded single-line carry (`maxLineBytes = 65536`, 64 KiB) & truncation-free lazy slicing
  (`IxOS.Util.splitBytesSlice maxChunkBytes`):** `runStreamReplacePair` enforces a hard
  64 KiB single-line carry cap via `replaceStepChunkBounded` (failing closed with
  `StreamMsg.err errNoMem` / `tag=709 (12, 0)` / `exit 12`) and drains arbitrarily expanded
  outputs lazily via `IxOS.Util.splitBytesSlice maxChunkBytes` (zero `rem.toNat`, zero
  64-chunk truncation cap).
- **Machine-checked formal theorems (standard Lean axioms only):**
  - `stripPrefix_some_iff` (`stripPrefix pat xs = some rest ↔ pat ++ rest = xs`)
  - `replaceLine_nil_old`, `replaceLine_nil_line`, `replaceLine_cons_match`,
    `replaceLine_cons_nomatch`, `replaceLine_no_match`, `replaceLine_self`
  - `replaceFlushCarry_nil`, `replaceFlushCarry_eq`
  - `replaceStepChunk_append`, `replaceAll_append` (exact chunk-boundary invariance across any
    arbitrary `c1 ++ c2` split)
  - `replaceStepChunk_line`, `replaceAll_line`, `replaceAll_nil`, `replaceAll_nil_old`,
    `replaceAll_self`
  - `replaceStepChunkBounded_eq_some`, `replaceStepChunkBounded_append`,
    `replaceStepChunkBounded_none_of_long_line`
  - `runStreamReplacePair_empty_old`, `runStreamReplacePair_invalid_file`,
    `runStreamReplacePair_invalid_pattern`, `runStreamReplacePair_invalid_init`,
    `runStreamReplacePair_errNoMem`, `runStreamReplacePair_chunk_bounded`,
    `runStreamReplacePair_stream_err`, `runStreamReplacePair_epipe`.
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

/-! ## 1. Tail-Recursive, Structurally Recursive Streaming Replace & Bounded Carry Cap -/

/-- Maximum single-line carry length (without `\n`) accepted by `runStreamReplacePair` before
failing closed with `errNoMem` (`12`, 64 KiB). -/
def maxLineBytes : UInt64 := 65536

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

private def replaceStepRevBounded (maxBytes : UInt64) (old repl outRev lineRev : List UInt8)
    (carryLen : UInt64) : List UInt8 → Option (List UInt8 × List UInt8 × UInt64)
  | [] => some (revAcc [] outRev, revAcc [] lineRev, carryLen)
  | b :: rest =>
    if isNewlineByte b then
      let line := revAcc [] lineRev
      let replaced := replaceLine old repl line
      let outRev' := b :: revAcc outRev replaced
      replaceStepRevBounded maxBytes old repl outRev' [] 0 rest
    else
      if u64Lt carryLen maxBytes then
        replaceStepRevBounded maxBytes old repl outRev (b :: lineRev) (carryLen + 1) rest
      else
        none

/-- Bounded single-line-carry streaming step executed by `runStreamReplacePair`: matches
`replaceStepChunk` identically whenever every unfinished line stays `≤ maxBytes` non-newline
bytes, and fails closed with `none` (`errNoMem = 12`) as soon as a single line without `\n`
exceeds `maxBytes`. -/
def replaceStepChunkBounded (maxBytes : UInt64) (old repl carry : List UInt8) (carryLen : UInt64)
    (chunk : List UInt8) : Option (List UInt8 × List UInt8 × UInt64) :=
  replaceStepRevBounded maxBytes old repl [] (revAcc [] carry) carryLen chunk

/-! ## 2. Pure-Ix Actor State Machine & Driver (`runStreamReplacePair`) -/

/-- State machine for `runStreamReplacePair` (`init` MUST remain nullary constructor tag 0).
`sendPending` and `sendFlush` carry lazy `pending : List UInt8` slices drained via
`IxOS.Util.splitBytesSlice maxChunkBytes`, allocating at most one `ByteArray` per `sendFrozen`
step with zero 64-chunk truncation cap regardless of replacement expansion ratio. -/
inductive ReplaceState where
  | init
  | waitIn      (old repl carry : List UInt8) (carryLen outBytes outChunks : UInt64)
  | sendPending (old repl carry : List UInt8) (carryLen : UInt64) (pending : List UInt8)
                (outBytes outChunks : UInt64)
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
- Streams chunks via `replaceStepChunkBounded maxLineBytes` (failing closed with
  `StreamMsg.err errNoMem` -> `log 709 (12, 0)` -> `exit 12` if any single line without `\n`
  exceeds `maxLineBytes` = 64 KiB) + `replaceFlushCarry`, slicing outgoing bytes lazily through
  `IxOS.Util.splitBytesSlice maxChunkBytes` (every emitted `StreamMsg.chunk` has `1..4093`
  bytes, zero silent truncation on arbitrary expansion).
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
        StreamActorStep.recv 0 (ReplaceState.waitIn old repl [] 0 0 0)
    | _ => StreamActorStep.exit errInval
  | ReplaceState.waitIn old repl carry carryLen outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        match replaceStepChunkBounded maxLineBytes old repl carry carryLen data.data.toList with
        | none =>
          StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (ReplaceState.afterErr errNoMem)
        | some (outList, carry', carryLen') =>
          match outList with
          | [] =>
            StreamActorStep.recv 0
              (ReplaceState.waitIn old repl carry' carryLen' outBytes outChunks)
          | _ :: _ =>
            let (head, tail) := splitBytesSlice maxChunkBytes outList
            let n := listLenU64 head
            StreamActorStep.sendFrozen 1
              (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
              (ReplaceState.sendPending old repl carry' carryLen' tail
                (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        let flushed := replaceFlushCarry old repl carry
        match flushed with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
            (ReplaceState.afterEof outBytes outChunks)
        | _ :: _ =>
          let (head, tail) := splitBytesSlice maxChunkBytes flushed
          let n := listLenU64 head
          StreamActorStep.sendFrozen 1
            (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
            (ReplaceState.sendFlush tail (outBytes + n) (outChunks + 1))
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (ReplaceState.afterErr e)
    | _ => StreamActorStep.exit 32
  | ReplaceState.sendPending old repl carry carryLen pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0
          (ReplaceState.waitIn old repl carry carryLen outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitBytesSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1
          (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (ReplaceState.sendPending old repl carry carryLen tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | ReplaceState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (ReplaceState.afterEof outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitBytesSlice maxChunkBytes pending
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

private theorem replaceStepRevBounded_eq_some (maxBytes : UInt64) (hMax : maxBytes.toNat < 2 ^ 63)
    (old repl outRev lineRev : List UInt8) (carryLen : UInt64) (chunk : List UInt8)
    (hLen : lineRev.length = carryLen.toNat) (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (out carry' : List UInt8) (carryLen' : UInt64)
    (hRes : replaceStepRevBounded maxBytes old repl outRev lineRev carryLen chunk =
      some (out, carry', carryLen')) :
    (out, carry') = replaceStepRev old repl outRev lineRev chunk ∧
    carry'.length = carryLen'.toNat ∧ carryLen'.toNat ≤ maxBytes.toNat := by
  induction chunk generalizing outRev lineRev carryLen with
  | nil =>
    simp only [replaceStepRevBounded, Option.some.injEq, Prod.mk.injEq] at hRes
    rcases hRes with ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, hLe⟩
    simp [revAcc_eq, hLen]
  | cons b rest ih =>
    unfold replaceStepRevBounded at hRes
    unfold replaceStepRev
    cases hnl : isNewlineByte b with
    | true =>
      simp only [hnl, ↓reduceIte] at hRes ⊢
      exact ih _ [] 0 (by simp)
        (by show (0 : UInt64).toNat ≤ maxBytes.toNat; exact Nat.zero_le _) hRes
    | false =>
      simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rw [u64Lt_eq_decide (by omega) hMax] at hRes
      by_cases hlt : carryLen.toNat < maxBytes.toNat
      · simp only [hlt, decide_true, ↓reduceIte] at hRes
        have h1n : (1 : UInt64).toNat = 1 := rfl
        have hInc : (carryLen + 1).toNat = carryLen.toNat + 1 := by
          rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
        exact ih outRev (b :: lineRev) (carryLen + 1) (by simp [hLen, hInc]) (by omega) hRes
      · simp [hlt] at hRes

/-- **Exact refinement of executed `replaceStepChunkBounded`:** whenever accepted (`some`),
its `(out, carry')` equals `replaceStepChunk` identically and maintains
`carry'.length = carryLen'.toNat ≤ maxBytes.toNat`. -/
theorem replaceStepChunkBounded_eq_some (maxBytes : UInt64) (hMax : maxBytes.toNat < 2 ^ 63)
    (old repl carry : List UInt8) (carryLen : UInt64) (chunk : List UInt8)
    (hLen : carry.length = carryLen.toNat) (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (out carry' : List UInt8) (carryLen' : UInt64)
    (hRes : replaceStepChunkBounded maxBytes old repl carry carryLen chunk =
      some (out, carry', carryLen')) :
    (out, carry') = replaceStepChunk old repl carry chunk ∧
    carry'.length = carryLen'.toNat ∧ carryLen'.toNat ≤ maxBytes.toNat := by
  have hRevLen : (revAcc [] carry).length = carryLen.toNat := by
    simp [revAcc_eq, hLen]
  exact replaceStepRevBounded_eq_some maxBytes hMax old repl [] (revAcc [] carry) carryLen chunk
    hRevLen hLe out carry' carryLen' hRes

private theorem replaceStepRevBounded_outRev (maxBytes : UInt64)
    (old repl outRev lineRev : List UInt8) (carryLen : UInt64) (chunk : List UInt8) :
    (match replaceStepRevBounded maxBytes old repl [] lineRev carryLen chunk with
     | none => none
     | some (o, c, cl) => some (outRev.reverse ++ o, c, cl)) =
    replaceStepRevBounded maxBytes old repl outRev lineRev carryLen chunk := by
  induction chunk generalizing outRev lineRev carryLen with
  | nil => simp [replaceStepRevBounded, revAcc_eq]
  | cons b rest ih =>
    unfold replaceStepRevBounded
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      rw [← ih (b :: revAcc outRev (replaceLine old repl (revAcc [] lineRev))) [] 0]
      rw [← ih (b :: revAcc [] (replaceLine old repl (revAcc [] lineRev))) [] 0]
      cases replaceStepRevBounded maxBytes old repl [] [] 0 rest with
      | none => rfl
      | some p => simp [revAcc_eq, List.reverse_cons, List.append_assoc]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : u64Lt carryLen maxBytes = true
      · simp only [hlt, ↓reduceIte]
        exact ih outRev (b :: lineRev) (carryLen + 1)
      · simp [hlt]

private theorem replaceStepRevBounded_append (maxBytes : UInt64)
    (old repl outRev lineRev : List UInt8) (carryLen : UInt64) (c1 c2 : List UInt8) :
    (match replaceStepRevBounded maxBytes old repl outRev lineRev carryLen c1 with
     | none => none
     | some (o1, k1, cl1) =>
       match replaceStepChunkBounded maxBytes old repl k1 cl1 c2 with
       | none => none
       | some (o2, k2, cl2) => some (o1 ++ o2, k2, cl2)) =
    replaceStepRevBounded maxBytes old repl outRev lineRev carryLen (c1 ++ c2) := by
  induction c1 generalizing outRev lineRev carryLen with
  | nil =>
    simp only [List.nil_append, replaceStepRevBounded, replaceStepChunkBounded, revAcc_eq,
      List.append_nil, List.reverse_reverse]
    exact replaceStepRevBounded_outRev maxBytes old repl outRev lineRev carryLen c2
  | cons b rest ih =>
    simp only [List.cons_append, replaceStepRevBounded]
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      exact ih (b :: revAcc outRev (replaceLine old repl (revAcc [] lineRev))) [] 0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : u64Lt carryLen maxBytes = true
      · simp only [hlt, ↓reduceIte]
        exact ih outRev (b :: lineRev) (carryLen + 1)
      · simp [hlt]

/-- **Chunk-boundary invariance of executed `replaceStepChunkBounded`:** splitting any stream
across arbitrary chunks `c1 ++ c2` yields the exact same result (both `some` and `none`). -/
theorem replaceStepChunkBounded_append (maxBytes : UInt64) (old repl carry : List UInt8)
    (carryLen : UInt64) (c1 c2 : List UInt8) :
    (match replaceStepChunkBounded maxBytes old repl carry carryLen c1 with
     | none => none
     | some (o1, k1, cl1) =>
       match replaceStepChunkBounded maxBytes old repl k1 cl1 c2 with
       | none => none
       | some (o2, k2, cl2) => some (o1 ++ o2, k2, cl2)) =
    replaceStepChunkBounded maxBytes old repl carry carryLen (c1 ++ c2) := by
  simpa [replaceStepChunkBounded] using
    replaceStepRevBounded_append maxBytes old repl [] (revAcc [] carry) carryLen c1 c2

private theorem replaceStepRevBounded_none_of_long_line (maxBytes : UInt64)
    (hMax : maxBytes.toNat < 2 ^ 63) (old repl outRev lineRev : List UInt8)
    (carryLen : UInt64) (chunk : List UInt8)
    (hNoNl : ∀ b ∈ chunk, isNewlineByte b = false)
    (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (hOver : maxBytes.toNat < carryLen.toNat + chunk.length) :
    replaceStepRevBounded maxBytes old repl outRev lineRev carryLen chunk = none := by
  induction chunk generalizing lineRev carryLen with
  | nil => simp at hOver; omega
  | cons b rest ih =>
    have hb : isNewlineByte b = false := hNoNl b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => hNoNl x (List.mem_cons_of_mem b hx)
    unfold replaceStepRevBounded
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [u64Lt_eq_decide (by omega) hMax]
    by_cases hlt : carryLen.toNat < maxBytes.toNat
    · simp only [hlt, decide_true, ↓reduceIte]
      have h1n : (1 : UInt64).toNat = 1 := rfl
      have hInc : (carryLen + 1).toNat = carryLen.toNat + 1 := by
        rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
      simp only [List.length_cons] at hOver
      exact ih (b :: lineRev) (carryLen + 1) hrest (by omega) (by omega)
    · simp [hlt]

/-- **Fail-closed single-line carry cap:** any newline-free `chunk` that pushes
`carryLen + chunk.length > maxBytes` returns `none` immediately. -/
theorem replaceStepChunkBounded_none_of_long_line (maxBytes : UInt64)
    (hMax : maxBytes.toNat < 2 ^ 63) (old repl carry : List UInt8) (carryLen : UInt64)
    (chunk : List UInt8)
    (hNoNl : ∀ b ∈ chunk, isNewlineByte b = false)
    (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (hOver : maxBytes.toNat < carryLen.toNat + chunk.length) :
    replaceStepChunkBounded maxBytes old repl carry carryLen chunk = none :=
  replaceStepRevBounded_none_of_long_line maxBytes hMax old repl [] (revAcc [] carry)
    carryLen chunk hNoNl hLe hOver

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

/-- **Fail-closed line-length cap (`errNoMem = 12`):** when `replaceStepChunkBounded` returns
`none` (single line without `\n` exceeds `maxLineBytes`), `runStreamReplacePair` forwards
`StreamMsg.err errNoMem`, logs `tag=709 (12, 0)`, and exits `12`. -/
theorem runStreamReplacePair_errNoMem (old repl carry : List UInt8)
    (carryLen outBytes outChunks seq info : UInt64) (data : ByteArray)
    (evAfter evDone : StreamActorEvent)
    (hNone : replaceStepChunkBounded maxLineBytes old repl carry carryLen data.data.toList = none) :
    runStreamReplacePair (ReplaceState.waitIn old repl carry carryLen outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (ReplaceState.afterErr errNoMem) ∧
    runStreamReplacePair (ReplaceState.afterErr errNoMem) evAfter =
      StreamActorStep.log 709 errNoMem 0 (ReplaceState.done errNoMem) ∧
    runStreamReplacePair (ReplaceState.done errNoMem) evDone =
      StreamActorStep.exit errNoMem := by
  refine ⟨?_, rfl, rfl⟩
  simp [runStreamReplacePair, hNone]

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
      1 ≤ (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: bs)).1.toArray).size ∧
      (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: bs)).1.toArray).size ≤
        maxChunkBytes.toNat := by
    intro b bs
    have hsz : (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: bs)).1.toArray).size =
        (splitBytesSlice maxChunkBytes (b :: bs)).1.length := by
      simp [ByteArray.size]
    rw [hsz]
    refine ⟨?_, splitBytesSlice_fst_length_le maxChunkBytes (b :: bs)⟩
    have hne := splitBytesSlice_fst_ne_nil maxChunkBytes hCapPos (b :: bs) (by simp)
    cases hhd : (splitBytesSlice maxChunkBytes (b :: bs)).1 with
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
  | waitIn old repl carry carryLen outBytes outChunks =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk inSeq inData =>
        dsimp only [runStreamReplacePair] at h
        cases hstep : replaceStepChunkBounded maxLineBytes old repl carry carryLen inData.data.toList with
        | none => simp [hstep] at h
        | some p =>
          rcases p with ⟨outList, carry', carryLen'⟩
          simp only [hstep] at h
          cases outList with
          | nil => simp at h
          | cons b bs =>
            dsimp only at h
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
  | sendPending old repl carry carryLen pending outBytes outChunks =>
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

/-- **Upstream error propagation:** `StreamMsg.err e` forwards `StreamMsg.err e` on `ch1`,
logs `tag=709 (e, 0)`, and exits `e`. -/
theorem runStreamReplacePair_stream_err (old repl carry : List UInt8)
    (carryLen outBytes outChunks e info : UInt64) (evAfter evDone : StreamActorEvent) :
    runStreamReplacePair (ReplaceState.waitIn old repl carry carryLen outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err e) (ReplaceState.afterErr e) ∧
    runStreamReplacePair (ReplaceState.afterErr e) evAfter =
      StreamActorStep.log 709 e 0 (ReplaceState.done e) ∧
    runStreamReplacePair (ReplaceState.done e) evDone =
      StreamActorStep.exit e :=
  ⟨rfl, rfl, rfl⟩

/-- **Downstream `EPIPE` handling:** `StreamActorEvent.err 32` in any active state exits `32`. -/
theorem runStreamReplacePair_epipe (old repl carry pending : List UInt8)
    (carryLen outBytes outChunks : UInt64) :
    runStreamReplacePair (ReplaceState.waitIn old repl carry carryLen outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamReplacePair (ReplaceState.sendPending old repl carry carryLen pending outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamReplacePair (ReplaceState.sendFlush pending outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamReplacePair (ReplaceState.afterEof outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 :=
  ⟨rfl, rfl, rfl, rfl⟩

end IxOS.Util.Replace
