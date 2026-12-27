import IxOS.Util.Common

/-!
# `IxOS.Util.Uniq` — Pure-Ix Chunk-Invariant Streaming Consecutive Duplicate-Line Deduplication (`ix-uniq`)

0-arg `StreamIn → StreamOut` transform (`capStreamXform`) implementing POSIX `uniq` semantics
across arbitrary 4,093-byte `PF_R` chunk boundaries:

- **Line-content comparison excluding trailing `\n`:** Tracks `prev : Option (List UInt8)`
  (content bytes without `\n` of the last emitted line, `none` before any line is emitted) and
  `carry : List UInt8` (content bytes accumulated so far for the current unfinished line).
  - `"foo\nfoo\n"` deduplicates to `"foo\n"`.
  - `"foo\nfoo"` (trailing duplicate without `\n`) deduplicates to `"foo\n"`.
  - `"\n\n"` (consecutive empty lines) deduplicates to `"\n"`.
  - Non-adjacent duplicates (e.g. `"foo\nbar\nfoo\n"`) are preserved verbatim.
- **Bounded single-line memory (`maxLineBytes = 65536`, 64 KiB) & truncation-free chunking:**
  - `prevMatches`, `uniqStepChunk`, `uniqFlushCarry`, `uniqAll` use `IxOS.Util.{revAcc, listApp,
    bytesEq}` and `IxOS.Fs.isNewlineByte` with zero `NatLib` calls.
  - `uniqStepChunkBounded maxLineBytes` caps BOTH `carry` AND `prev` at `maxLineBytes` (64 KiB),
    failing closed with `StreamMsg.err errNoMem` -> `tag=709 (12, 0)` -> `exit 12` when any
    single line without `\n` exceeds `maxLineBytes`.
  - `IxOS.Util.splitBytesSlice maxChunkBytes` slices emitted byte lists into `1..4,093B`
    `StreamMsg.chunk` frames via `UniqState.{sendPending, sendFlush}` with zero `rem.toNat` and
    no 64-chunk truncation cap.
- **Machine-checked formal theorems (standard Lean axioms only):**
  - `prevMatches_iff`, `uniqStepChunk_nil`, `uniqFlushCarry_nil`, `uniqAll_nil`
  - `uniqStepChunk_no_newline`, `uniqStepChunk_dup_line`, `uniqStepChunk_new_line`
  - `uniqFlushCarry_dup`, `uniqFlushCarry_new`, `uniqFlushCarry_idem`
  - `uniqStepChunk_append` & `uniqAll_append` — chunk-boundary invariance across arbitrary splits
  - `uniqAll_idem` — full idempotence (`uniqAll (uniqAll bs) = uniqAll bs`) for all byte streams
  - `uniqAll_length_le` — deduplication never expands input (`(uniqAll bs).length ≤ bs.length`)
  - `uniqAll_single_no_newline`, `uniqAll_dup_pair`, `uniqAll_dup_trailing_no_nl`
  - `uniqStepChunkBounded_eq_some` (exact refinement + BOTH `carry` and `prev` `≤ maxBytes`),
    `uniqStepChunkBounded_append`, `uniqStepChunkBounded_none_of_long_line`
  - `runStreamUniq_init_fail_closed`, `runStreamUniq_errNoMem`, `runStreamUniq_chunk_bounded`,
    `runStreamUniq_stream_err`, `runStreamUniq_epipe`.
- **Actor driver (`runStreamUniq`):** `UniqState.init` at constructor tag 0; fails closed
  (`errInval = 22`) on unexpected startup events; logs `tag=712 (outBytes, outChunks)` on clean
  `eof`, `tag=709 (errno, 0)` on `StreamMsg.err`, and exits `32` (`EPIPE`) on downstream close.
-/

set_option autoImplicit false

namespace IxOS.Util.Uniq

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Pure Tail-Recursive O(1)-Stack Streaming `uniq` Core & Bounded Carry/Prev Cap -/

/-- Maximum single-line carry & `prev` length (without `\n`) accepted by `runStreamUniq`
before failing closed with `errNoMem` (`12`, 64 KiB). -/
def maxLineBytes : UInt64 := 65536

/-- Compare an optional previous emitted line content against `line` using branchless
`IxOS.Util.bytesEq` (zero `NatLib`). -/
def prevMatches (prev : Option (List UInt8)) (line : List UInt8) : Bool :=
  match prev with
  | none => false
  | some p => bytesEq p line

private def uniqStepRev (outRev : List UInt8) (prev : Option (List UInt8))
    (lineRev : List UInt8) :
    List UInt8 → List UInt8 × Option (List UInt8) × List UInt8
  | [] => (revAcc [] outRev, prev, revAcc [] lineRev)
  | b :: rest =>
    if isNewlineByte b then
      let content := revAcc [] lineRev
      if prevMatches prev content then
        uniqStepRev outRev prev [] rest
      else
        let outRev' := (10 : UInt8) :: revAcc outRev content
        uniqStepRev outRev' (some content) [] rest
    else
      uniqStepRev outRev prev (b :: lineRev) rest

/-- Tail-recursive O(1)-stack streaming consecutive duplicate-line deduplication step (`ix-uniq`):
processes `chunk` continuing from last emitted line content `prev` (without trailing `\n`) and
partial unfinished line `carry` (without `\n`), returning `(emittedBytes, nextPrev, nextCarry)`. -/
def uniqStepChunk (prev : Option (List UInt8)) (carry chunk : List UInt8) :
    List UInt8 × Option (List UInt8) × List UInt8 :=
  uniqStepRev [] prev (revAcc [] carry) chunk

/-- Flush any trailing partial line remaining in `carry` at `eof`:
emits `[]` when `carry = []` or when `carry` matches `prev`; otherwise emits `carry`. -/
def uniqFlushCarry (prev : Option (List UInt8)) (carry : List UInt8) : List UInt8 :=
  match carry with
  | [] => []
  | _ :: _ => if prevMatches prev carry then [] else carry

/-- Single-pass full-stream consecutive duplicate-line deduplication. -/
def uniqAll (bs : List UInt8) : List UInt8 :=
  let (out, prev, carry) := uniqStepChunk none [] bs
  listApp out (uniqFlushCarry prev carry)

private def uniqStepRevBounded (maxBytes : UInt64) (outRev : List UInt8)
    (prev : Option (List UInt8)) (lineRev : List UInt8) (carryLen : UInt64) :
    List UInt8 → Option (List UInt8 × Option (List UInt8) × List UInt8 × UInt64)
  | [] => some (revAcc [] outRev, prev, revAcc [] lineRev, carryLen)
  | b :: rest =>
    if isNewlineByte b then
      let content := revAcc [] lineRev
      if prevMatches prev content then
        uniqStepRevBounded maxBytes outRev prev [] 0 rest
      else
        let outRev' := (10 : UInt8) :: revAcc outRev content
        uniqStepRevBounded maxBytes outRev' (some content) [] 0 rest
    else
      if u64Lt carryLen maxBytes then
        uniqStepRevBounded maxBytes outRev prev (b :: lineRev) (carryLen + 1) rest
      else
        none

/-- Bounded single-line-carry streaming step executed by `runStreamUniq`: caps BOTH `carry`
and `prev` at `maxBytes` non-newline bytes (every completed `content` stored into `prev` has
`content.length ≤ maxBytes`), matching `uniqStepChunk` identically when accepted and failing
closed with `none` (`errNoMem = 12`) as soon as a single line without `\n` exceeds `maxBytes`. -/
def uniqStepChunkBounded (maxBytes : UInt64) (prev : Option (List UInt8)) (carry : List UInt8)
    (carryLen : UInt64) (chunk : List UInt8) :
    Option (List UInt8 × Option (List UInt8) × List UInt8 × UInt64) :=
  uniqStepRevBounded maxBytes [] prev (revAcc [] carry) carryLen chunk

/-! ## 2. Machine-Checked Formal Soundness, Chunk-Invariance & Idempotence Proofs -/

/-- Exact specification of `prevMatches`. -/
theorem prevMatches_iff (prev : Option (List UInt8)) (line : List UInt8) :
    prevMatches prev line = true ↔ prev = some line := by
  cases prev with
  | none => simp [prevMatches]
  | some p => simp [prevMatches, bytesEq_iff]

/-- Processing an empty chunk emits `[]` and preserves `(prev, carry)` verbatim. -/
theorem uniqStepChunk_nil (prev : Option (List UInt8)) (carry : List UInt8) :
    uniqStepChunk prev carry [] = ([], prev, carry) := by
  simp [uniqStepChunk, uniqStepRev, revAcc_eq]

/-- Flushing an empty trailing carry always emits `[]`. -/
theorem uniqFlushCarry_nil (prev : Option (List UInt8)) :
    uniqFlushCarry prev [] = [] := rfl

/-- Empty input produces empty output. -/
theorem uniqAll_nil : uniqAll [] = [] := by
  simp [uniqAll, uniqStepChunk_nil, uniqFlushCarry_nil, listApp_eq]

/-- Flushing a trailing carry that matches `prev` drops the duplicate and emits `[]`. -/
theorem uniqFlushCarry_dup (carry : List UInt8) :
    uniqFlushCarry (some carry) carry = [] := by
  cases carry with
  | nil => rfl
  | cons b rest =>
    have h : prevMatches (some (b :: rest)) (b :: rest) = true :=
      (prevMatches_iff _ _).mpr rfl
    simp [uniqFlushCarry, h]

/-- Flushing a non-empty trailing carry that differs from `prev` emits `carry` verbatim. -/
theorem uniqFlushCarry_new (prev : Option (List UInt8)) (carry : List UInt8)
    (hneCarry : carry ≠ []) (hnePrev : prev ≠ some carry) :
    uniqFlushCarry prev carry = carry := by
  cases carry with
  | nil => exact absurd rfl hneCarry
  | cons b rest =>
    have hf : prevMatches prev (b :: rest) = false := by
      cases h : prevMatches prev (b :: rest) with
      | false => rfl
      | true => exact absurd ((prevMatches_iff _ _).mp h) hnePrev
    simp [uniqFlushCarry, hf]

/-- Flushing twice is identical to flushing once. -/
theorem uniqFlushCarry_idem (prev : Option (List UInt8)) (carry : List UInt8) :
    uniqFlushCarry prev (uniqFlushCarry prev carry) = uniqFlushCarry prev carry := by
  cases carry with
  | nil => rfl
  | cons b rest =>
    unfold uniqFlushCarry
    by_cases h : prevMatches prev (b :: rest) = true
    · simp [h]
    · simp [h]

private theorem uniqStepRev_outRev (outRev : List UInt8) (prev : Option (List UInt8))
    (lineRev chunk : List UInt8) :
    (let r := uniqStepRev [] prev lineRev chunk
     (outRev.reverse ++ r.1, r.2.1, r.2.2)) =
      uniqStepRev outRev prev lineRev chunk := by
  induction chunk generalizing outRev prev lineRev with
  | nil =>
    simp [uniqStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold uniqStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hdup : prevMatches prev (revAcc [] lineRev) = true
      · simp only [hdup, ↓reduceIte]
        exact ih outRev prev []
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
        rw [← ih ((10 : UInt8) :: revAcc outRev (revAcc [] lineRev)) (some (revAcc [] lineRev)) []]
        rw [← ih ((10 : UInt8) :: revAcc [] (revAcc [] lineRev)) (some (revAcc [] lineRev)) []]
        simp [revAcc_eq, List.reverse_cons, List.append_assoc]
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih outRev prev (b :: lineRev)

private theorem uniqStepRev_append (outRev : List UInt8) (prev : Option (List UInt8))
    (lineRev c1 c2 : List UInt8) :
    let r1 := uniqStepRev outRev prev lineRev c1
    let r2 := uniqStepRev [] r1.2.1 (revAcc [] r1.2.2) c2
    (r1.1 ++ r2.1, r2.2.1, r2.2.2) = uniqStepRev outRev prev lineRev (c1 ++ c2) := by
  induction c1 generalizing outRev prev lineRev with
  | nil =>
    simp only [List.nil_append, uniqStepRev, revAcc_eq, List.append_nil, List.reverse_reverse]
    exact uniqStepRev_outRev outRev prev lineRev c2
  | cons b rest ih =>
    simp only [List.cons_append, uniqStepRev]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hdup : prevMatches prev (revAcc [] lineRev) = true
      · simp only [hdup, ↓reduceIte]
        exact ih outRev prev []
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
        exact ih ((10 : UInt8) :: revAcc outRev (revAcc [] lineRev))
          (some (revAcc [] lineRev)) []
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih outRev prev (b :: lineRev)

/-- **Chunk-boundary invariance of streaming `ix-uniq`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs) produces the exact
same emitted bytes, last-line state, and trailing carry as deduplicating `c1 ++ c2` at once. -/
theorem uniqStepChunk_append (prev : Option (List UInt8)) (carry c1 c2 : List UInt8) :
    let (out1, prev1, carry1) := uniqStepChunk prev carry c1
    let (out2, prev2, carry2) := uniqStepChunk prev1 carry1 c2
    (out1 ++ out2, prev2, carry2) = uniqStepChunk prev carry (c1 ++ c2) := by
  simpa [uniqStepChunk] using uniqStepRev_append [] prev (revAcc [] carry) c1 c2

/-- **End-to-end 2-chunk streaming `ix-uniq` equivalence:** streaming `c1` then `c2` and
flushing the final carry yields the exact same output bytes as `uniqAll (c1 ++ c2)`. -/
theorem uniqAll_append (c1 c2 : List UInt8) :
    let (out1, prev1, carry1) := uniqStepChunk none [] c1
    let (out2, prev2, carry2) := uniqStepChunk prev1 carry1 c2
    out1 ++ out2 ++ uniqFlushCarry prev2 carry2 = uniqAll (c1 ++ c2) := by
  have h := uniqStepChunk_append none [] c1 c2
  dsimp only [uniqAll] at h ⊢
  rw [listApp_eq, ← h]

private theorem uniqStepRev_no_newline (outRev : List UInt8) (prev : Option (List UInt8))
    (lineRev chunk : List UInt8) (h : ∀ b ∈ chunk, isNewlineByte b = false) :
    uniqStepRev outRev prev lineRev chunk =
      (outRev.reverse, prev, lineRev.reverse ++ chunk) := by
  induction chunk generalizing outRev lineRev with
  | nil =>
    simp [uniqStepRev, revAcc_eq]
  | cons b rest ih =>
    have hb : isNewlineByte b = false := h b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => h x (List.mem_cons_of_mem b hx)
    simp only [uniqStepRev, hb, Bool.false_eq_true, ↓reduceIte]
    rw [ih outRev (b :: lineRev) hrest]
    simp [List.reverse_cons, List.append_assoc]

/-- A newline-free chunk emits nothing, leaves `prev` unchanged, and appends `chunk` onto
`carry`. -/
theorem uniqStepChunk_no_newline (prev : Option (List UInt8)) (carry chunk : List UInt8)
    (h : ∀ b ∈ chunk, isNewlineByte b = false) :
    uniqStepChunk prev carry chunk = ([], prev, carry ++ chunk) := by
  simpa [uniqStepChunk, revAcc_eq] using
    uniqStepRev_no_newline [] prev (revAcc [] carry) chunk h

private theorem uniqStepChunk_newline (prev : Option (List UInt8)) (carry : List UInt8) :
    uniqStepChunk prev carry [10] =
      if prevMatches prev carry then ([], prev, [])
      else (carry ++ [10], some carry, []) := by
  have hnl : isNewlineByte 10 = true := rfl
  unfold uniqStepChunk uniqStepRev
  simp only [hnl, ↓reduceIte, revAcc_eq, List.append_nil, List.reverse_reverse]
  split
  · simp [uniqStepRev, revAcc_eq]
  · simp [uniqStepRev, revAcc_eq, List.reverse_cons]

/-- **Exact duplicate-line drop specification:** a newline-free `line` terminated by `\n`
that equals `prev` is dropped, leaving `prev` unchanged and carry empty. -/
theorem uniqStepChunk_dup_line (line : List UInt8)
    (h : ∀ b ∈ line, isNewlineByte b = false) :
    uniqStepChunk (some line) [] (line ++ [10]) = ([], some line, []) := by
  have hApp := uniqStepChunk_append (some line) [] line [10]
  rw [uniqStepChunk_no_newline (some line) [] line h] at hApp
  dsimp only [List.nil_append] at hApp
  rw [uniqStepChunk_newline (some line) line] at hApp
  have hmatch : prevMatches (some line) line = true := (prevMatches_iff _ _).mpr rfl
  simp only [hmatch, ↓reduceIte] at hApp
  exact hApp.symm

/-- **Exact new-line emit specification:** a newline-free `line` terminated by `\n` that
differs from `prev` is emitted as `line ++ [10]`, updating `prev` to `some line` with empty
carry. -/
theorem uniqStepChunk_new_line (prev : Option (List UInt8)) (line : List UInt8)
    (h : ∀ b ∈ line, isNewlineByte b = false) (hne : prev ≠ some line) :
    uniqStepChunk prev [] (line ++ [10]) = (line ++ [10], some line, []) := by
  have hApp := uniqStepChunk_append prev [] line [10]
  rw [uniqStepChunk_no_newline prev [] line h] at hApp
  dsimp only [List.nil_append] at hApp
  rw [uniqStepChunk_newline prev line] at hApp
  have hnomatch : prevMatches prev line = false := by
    cases hm : prevMatches prev line with
    | false => rfl
    | true => exact absurd ((prevMatches_iff _ _).mp hm) hne
  simp only [hnomatch, Bool.false_eq_true, ↓reduceIte] at hApp
  exact hApp.symm

private theorem uniqStepChunk_replay (prev : Option (List UInt8)) (carry chunk : List UInt8)
    (hcarry : ∀ b ∈ carry, isNewlineByte b = false) :
    let r := uniqStepChunk prev carry chunk
    (∀ b ∈ r.2.2, isNewlineByte b = false) ∧
    uniqStepChunk prev [] r.1 = (r.1, r.2.1, []) := by
  induction chunk generalizing prev carry with
  | nil =>
    rw [uniqStepChunk_nil]
    exact ⟨hcarry, uniqStepChunk_nil prev []⟩
  | cons b rest ih =>
    have hsplit : b :: rest = [b] ++ rest := rfl
    rw [hsplit]
    have hApp := uniqStepChunk_append prev carry [b] rest
    dsimp only at hApp
    rw [← hApp]
    by_cases hnl : isNewlineByte b = true
    · have hb10 : b = 10 := by
        unfold isNewlineByte at hnl
        rw [u8Eq_eq_decide] at hnl
        exact of_decide_eq_true hnl
      subst hb10
      rw [uniqStepChunk_newline prev carry]
      by_cases hdup : prevMatches prev carry = true
      · simp only [hdup, ↓reduceIte, List.nil_append]
        exact ih prev [] (fun _ hx => nomatch hx)
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
        have hne : prev ≠ some carry := fun heq => hdup ((prevMatches_iff _ _).mpr heq)
        obtain ⟨hcarry2, hrep2⟩ := ih (some carry) [] (fun _ hx => nomatch hx)
        refine ⟨hcarry2, ?_⟩
        have hAppOut := uniqStepChunk_append prev [] (carry ++ [10])
          (uniqStepChunk (some carry) [] rest).1
        rw [uniqStepChunk_new_line prev carry hcarry hne] at hAppOut
        dsimp only at hAppOut
        rw [hrep2] at hAppOut
        exact hAppOut.symm
    · have hbnl : isNewlineByte b = false := by
        cases hb : isNewlineByte b <;> simp_all
      have hsingle : uniqStepChunk prev carry [b] = ([], prev, carry ++ [b]) :=
        uniqStepChunk_no_newline prev carry [b] (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; exact hbnl)
      rw [hsingle]
      simp only [List.nil_append]
      have hcarry' : ∀ x ∈ carry ++ [b], isNewlineByte x = false := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hc | hs
        · exact hcarry x hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          subst hs; exact hbnl
      exact ih prev (carry ++ [b]) hcarry'

/-- **Full idempotence of `ix-uniq`:** deduplicating any byte stream `bs` twice yields the
exact same bytes as deduplicating it once (across all inputs, including trailing lines without
`\n`, empty lines, and arbitrary binary bytes). -/
theorem uniqAll_idem (bs : List UInt8) :
    uniqAll (uniqAll bs) = uniqAll bs := by
  unfold uniqAll
  simp only [listApp_eq]
  obtain ⟨hcarry, hrep⟩ := uniqStepChunk_replay none [] bs (fun _ h => nomatch h)
  cases hstep : uniqStepChunk none [] bs with
  | mk out rest =>
    cases rest with
    | mk prev' carry' =>
      rw [hstep] at hcarry hrep
      dsimp only at hcarry hrep ⊢
      have hflushNoNl : ∀ b ∈ uniqFlushCarry prev' carry', isNewlineByte b = false := by
        cases carry' with
        | nil => intro _ h; cases h
        | cons c cs =>
          dsimp only [uniqFlushCarry]
          by_cases hm : prevMatches prev' (c :: cs) = true
          · simp only [hm, ↓reduceIte]; intro _ h; cases h
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact hcarry
      have hApp := uniqStepChunk_append none [] out (uniqFlushCarry prev' carry')
      rw [hrep] at hApp
      dsimp only at hApp
      rw [uniqStepChunk_no_newline prev' [] (uniqFlushCarry prev' carry') hflushNoNl] at hApp
      simp only [List.append_nil, List.nil_append] at hApp
      rw [← hApp]
      simp only [uniqFlushCarry_idem]

private theorem uniqStepRev_length_le (outRev : List UInt8) (prev : Option (List UInt8))
    (lineRev chunk : List UInt8) :
    (uniqStepRev outRev prev lineRev chunk).1.length +
      (uniqStepRev outRev prev lineRev chunk).2.2.length ≤
      outRev.length + lineRev.length + chunk.length := by
  induction chunk generalizing outRev prev lineRev with
  | nil =>
    simp [uniqStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold uniqStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hdup : prevMatches prev (revAcc [] lineRev) = true
      · simp only [hdup, ↓reduceIte]
        have h := ih outRev prev []
        simp only [List.length_nil, List.length_cons] at h ⊢
        omega
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
        have h := ih ((10 : UInt8) :: revAcc outRev (revAcc [] lineRev))
          (some (revAcc [] lineRev)) []
        simp only [List.length_cons, List.length_nil, revAcc_eq, List.length_append,
          List.length_reverse] at h ⊢
        omega
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      have h := ih outRev prev (b :: lineRev)
      simp only [List.length_cons] at h ⊢
      omega

private theorem uniqFlushCarry_length_le (prev : Option (List UInt8)) (carry : List UInt8) :
    (uniqFlushCarry prev carry).length ≤ carry.length := by
  cases carry with
  | nil => simp [uniqFlushCarry]
  | cons b rest =>
    dsimp only [uniqFlushCarry]
    by_cases hm : prevMatches prev (b :: rest) = true
    · simp [hm]
    · simp [hm]

/-- **Non-expansion bound:** consecutive duplicate-line deduplication never increases the
byte length of any input stream (`(uniqAll bs).length ≤ bs.length`). -/
theorem uniqAll_length_le (bs : List UInt8) :
    (uniqAll bs).length ≤ bs.length := by
  simp only [uniqAll, listApp_eq, List.length_append]
  have hstep := uniqStepRev_length_le [] none [] bs
  simp only [List.length_nil, Nat.zero_add] at hstep
  change (uniqStepRev [] none [] bs).1.length +
      (uniqFlushCarry (uniqStepRev [] none [] bs).2.1
        (uniqStepRev [] none [] bs).2.2).length ≤ bs.length
  have hfl := uniqFlushCarry_length_le
    (uniqStepRev [] none [] bs).2.1 (uniqStepRev [] none [] bs).2.2
  omega

/-- A single newline-free stream is preserved verbatim by `uniqAll`. -/
theorem uniqAll_single_no_newline (bs : List UInt8)
    (h : ∀ b ∈ bs, isNewlineByte b = false) :
    uniqAll bs = bs := by
  simp only [uniqAll, listApp_eq]
  rw [uniqStepChunk_no_newline none [] bs h]
  cases bs with
  | nil => rfl
  | cons b rest =>
    simp [uniqFlushCarry, prevMatches]

/-- Two consecutive identical `\n`-terminated lines collapse to one line. -/
theorem uniqAll_dup_pair (line : List UInt8)
    (h : ∀ b ∈ line, isNewlineByte b = false) :
    uniqAll (line ++ [10] ++ (line ++ [10])) = line ++ [10] := by
  have hApp := uniqAll_append (line ++ [10]) (line ++ [10])
  rw [uniqStepChunk_new_line none line h (by simp)] at hApp
  dsimp only at hApp
  rw [uniqStepChunk_dup_line line h] at hApp
  simpa [uniqFlushCarry_nil] using hApp.symm

/-- A `\n`-terminated line followed by an identical trailing line without `\n` collapses
to the first `\n`-terminated line (POSIX `"foo\nfoo"` → `"foo\n"`). -/
theorem uniqAll_dup_trailing_no_nl (line : List UInt8)
    (h : ∀ b ∈ line, isNewlineByte b = false) :
    uniqAll (line ++ [10] ++ line) = line ++ [10] := by
  have hApp := uniqAll_append (line ++ [10]) line
  rw [uniqStepChunk_new_line none line h (by simp)] at hApp
  dsimp only at hApp
  rw [uniqStepChunk_no_newline (some line) [] line h] at hApp
  simpa [uniqFlushCarry_dup] using hApp.symm

private theorem uniqStepRevBounded_eq_some (maxBytes : UInt64) (hMax : maxBytes.toNat < 2 ^ 63)
    (outRev : List UInt8) (prev : Option (List UInt8)) (lineRev : List UInt8)
    (carryLen : UInt64) (chunk : List UInt8)
    (hLen : lineRev.length = carryLen.toNat) (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (hPrev : ∀ p, prev = some p → p.length ≤ maxBytes.toNat)
    (out : List UInt8) (prev' : Option (List UInt8)) (carry' : List UInt8) (carryLen' : UInt64)
    (hRes : uniqStepRevBounded maxBytes outRev prev lineRev carryLen chunk =
      some (out, prev', carry', carryLen')) :
    (out, prev', carry') = uniqStepRev outRev prev lineRev chunk ∧
    carry'.length = carryLen'.toNat ∧ carryLen'.toNat ≤ maxBytes.toNat ∧
    (∀ p', prev' = some p' → p'.length ≤ maxBytes.toNat) := by
  induction chunk generalizing outRev prev lineRev carryLen with
  | nil =>
    simp only [uniqStepRevBounded, Option.some.injEq, Prod.mk.injEq] at hRes
    rcases hRes with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, hLe, hPrev⟩
    simp [revAcc_eq, hLen]
  | cons b rest ih =>
    unfold uniqStepRevBounded at hRes
    unfold uniqStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte] at hRes ⊢
      by_cases hdup : prevMatches prev (revAcc [] lineRev) = true
      · simp only [hdup, ↓reduceIte] at hRes ⊢
        exact ih outRev prev [] 0 (by simp)
          (by show (0 : UInt64).toNat ≤ maxBytes.toNat; exact Nat.zero_le _) hPrev hRes
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
        have hPrev' : ∀ p, some (revAcc [] lineRev) = some p → p.length ≤ maxBytes.toNat := by
          intro p hp
          injection hp with hpeq
          subst hpeq
          simp only [revAcc_eq, List.append_nil, List.length_reverse, hLen]
          exact hLe
        exact ih ((10 : UInt8) :: revAcc outRev (revAcc [] lineRev)) (some (revAcc [] lineRev))
          [] 0 (by simp)
          (by show (0 : UInt64).toNat ≤ maxBytes.toNat; exact Nat.zero_le _) hPrev' hRes
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rw [u64Lt_eq_decide (by omega) hMax] at hRes
      by_cases hlt : carryLen.toNat < maxBytes.toNat
      · simp only [hlt, decide_true, ↓reduceIte] at hRes
        have h1n : (1 : UInt64).toNat = 1 := rfl
        have hInc : (carryLen + 1).toNat = carryLen.toNat + 1 := by
          rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
        exact ih outRev prev (b :: lineRev) (carryLen + 1) (by simp [hLen, hInc])
          (by omega) hPrev hRes
      · simp [hlt] at hRes

/-- **Exact refinement & dual `carry`/`prev` memory bound of executed `uniqStepChunkBounded`:**
whenever accepted (`some`), its `(out, prev', carry')` equals `uniqStepChunk` identically AND
both `carry'` and `prev'` remain bounded by `maxBytes` (`≤ 65,536B`). -/
theorem uniqStepChunkBounded_eq_some (maxBytes : UInt64) (hMax : maxBytes.toNat < 2 ^ 63)
    (prev : Option (List UInt8)) (carry : List UInt8) (carryLen : UInt64) (chunk : List UInt8)
    (hLen : carry.length = carryLen.toNat) (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (hPrev : ∀ p, prev = some p → p.length ≤ maxBytes.toNat)
    (out : List UInt8) (prev' : Option (List UInt8)) (carry' : List UInt8) (carryLen' : UInt64)
    (hRes : uniqStepChunkBounded maxBytes prev carry carryLen chunk =
      some (out, prev', carry', carryLen')) :
    (out, prev', carry') = uniqStepChunk prev carry chunk ∧
    carry'.length = carryLen'.toNat ∧ carryLen'.toNat ≤ maxBytes.toNat ∧
    (∀ p', prev' = some p' → p'.length ≤ maxBytes.toNat) := by
  have hRevLen : (revAcc [] carry).length = carryLen.toNat := by
    simp [revAcc_eq, hLen]
  exact uniqStepRevBounded_eq_some maxBytes hMax [] prev (revAcc [] carry) carryLen chunk
    hRevLen hLe hPrev out prev' carry' carryLen' hRes

private theorem uniqStepRevBounded_outRev (maxBytes : UInt64) (outRev : List UInt8)
    (prev : Option (List UInt8)) (lineRev : List UInt8) (carryLen : UInt64) (chunk : List UInt8) :
    (match uniqStepRevBounded maxBytes [] prev lineRev carryLen chunk with
     | none => none
     | some (o, p, c, cl) => some (outRev.reverse ++ o, p, c, cl)) =
    uniqStepRevBounded maxBytes outRev prev lineRev carryLen chunk := by
  induction chunk generalizing outRev prev lineRev carryLen with
  | nil => simp [uniqStepRevBounded, revAcc_eq]
  | cons b rest ih =>
    unfold uniqStepRevBounded
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hdup : prevMatches prev (revAcc [] lineRev) = true
      · simp only [hdup, ↓reduceIte]
        exact ih outRev prev [] 0
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
        rw [← ih ((10 : UInt8) :: revAcc outRev (revAcc [] lineRev)) (some (revAcc [] lineRev)) [] 0]
        rw [← ih ((10 : UInt8) :: revAcc [] (revAcc [] lineRev)) (some (revAcc [] lineRev)) [] 0]
        cases uniqStepRevBounded maxBytes [] (some (revAcc [] lineRev)) [] 0 rest with
        | none => rfl
        | some r => simp [revAcc_eq, List.reverse_cons, List.append_assoc]
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : u64Lt carryLen maxBytes = true
      · simp only [hlt, ↓reduceIte]
        exact ih outRev prev (b :: lineRev) (carryLen + 1)
      · simp [hlt]

private theorem uniqStepRevBounded_append (maxBytes : UInt64) (outRev : List UInt8)
    (prev : Option (List UInt8)) (lineRev : List UInt8) (carryLen : UInt64) (c1 c2 : List UInt8) :
    (match uniqStepRevBounded maxBytes outRev prev lineRev carryLen c1 with
     | none => none
     | some (o1, p1, k1, cl1) =>
       match uniqStepChunkBounded maxBytes p1 k1 cl1 c2 with
       | none => none
       | some (o2, p2, k2, cl2) => some (o1 ++ o2, p2, k2, cl2)) =
    uniqStepRevBounded maxBytes outRev prev lineRev carryLen (c1 ++ c2) := by
  induction c1 generalizing outRev prev lineRev carryLen with
  | nil =>
    simp only [List.nil_append, uniqStepRevBounded, uniqStepChunkBounded, revAcc_eq,
      List.append_nil, List.reverse_reverse]
    exact uniqStepRevBounded_outRev maxBytes outRev prev lineRev carryLen c2
  | cons b rest ih =>
    simp only [List.cons_append, uniqStepRevBounded]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hdup : prevMatches prev (revAcc [] lineRev) = true
      · simp only [hdup, ↓reduceIte]
        exact ih outRev prev [] 0
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
        exact ih ((10 : UInt8) :: revAcc outRev (revAcc [] lineRev)) (some (revAcc [] lineRev)) [] 0
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : u64Lt carryLen maxBytes = true
      · simp only [hlt, ↓reduceIte]
        exact ih outRev prev (b :: lineRev) (carryLen + 1)
      · simp [hlt]

/-- **Chunk-boundary invariance of executed `uniqStepChunkBounded`:** splitting any stream
across arbitrary chunks `c1 ++ c2` yields the exact same result (both `some` and `none`). -/
theorem uniqStepChunkBounded_append (maxBytes : UInt64) (prev : Option (List UInt8))
    (carry : List UInt8) (carryLen : UInt64) (c1 c2 : List UInt8) :
    (match uniqStepChunkBounded maxBytes prev carry carryLen c1 with
     | none => none
     | some (o1, p1, k1, cl1) =>
       match uniqStepChunkBounded maxBytes p1 k1 cl1 c2 with
       | none => none
       | some (o2, p2, k2, cl2) => some (o1 ++ o2, p2, k2, cl2)) =
    uniqStepChunkBounded maxBytes prev carry carryLen (c1 ++ c2) := by
  simpa [uniqStepChunkBounded] using
    uniqStepRevBounded_append maxBytes [] prev (revAcc [] carry) carryLen c1 c2

private theorem uniqStepRevBounded_none_of_long_line (maxBytes : UInt64)
    (hMax : maxBytes.toNat < 2 ^ 63) (outRev : List UInt8) (prev : Option (List UInt8))
    (lineRev : List UInt8) (carryLen : UInt64) (chunk : List UInt8)
    (hNoNl : ∀ b ∈ chunk, isNewlineByte b = false)
    (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (hOver : maxBytes.toNat < carryLen.toNat + chunk.length) :
    uniqStepRevBounded maxBytes outRev prev lineRev carryLen chunk = none := by
  induction chunk generalizing lineRev carryLen with
  | nil => simp at hOver; omega
  | cons b rest ih =>
    have hb : isNewlineByte b = false := hNoNl b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => hNoNl x (List.mem_cons_of_mem b hx)
    unfold uniqStepRevBounded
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
theorem uniqStepChunkBounded_none_of_long_line (maxBytes : UInt64)
    (hMax : maxBytes.toNat < 2 ^ 63) (prev : Option (List UInt8)) (carry : List UInt8)
    (carryLen : UInt64) (chunk : List UInt8)
    (hNoNl : ∀ b ∈ chunk, isNewlineByte b = false)
    (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (hOver : maxBytes.toNat < carryLen.toNat + chunk.length) :
    uniqStepChunkBounded maxBytes prev carry carryLen chunk = none :=
  uniqStepRevBounded_none_of_long_line maxBytes hMax [] prev (revAcc [] carry)
    carryLen chunk hNoNl hLe hOver

/-! ## 3. Pure-Ix Streaming Actor State Machine & Driver (`runStreamUniq`) -/

/-- State machine for `runStreamUniq` (`init` MUST remain nullary constructor 0 / tag 0).
`sendPending` and `sendFlush` drain emitted byte lists in `≤ maxChunkBytes` (4,093B) slices
via `IxOS.Util.splitBytesSlice`, preventing both slab overflow and 64-chunk truncation. -/
inductive UniqState where
  | init
  | waitIn      (prev : Option (List UInt8)) (carry : List UInt8)
                (carryLen outBytes outChunks : UInt64)
  | sendPending (prev : Option (List UInt8)) (carry : List UInt8) (carryLen : UInt64)
                (pending : List UInt8) (outBytes outChunks : UInt64)
  | sendFlush   (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **0-Arg Chunk-Invariant Consecutive Duplicate-Line Deduplication**
actor driver (`ix-uniq`, `capStreamXform`):
- Startup requires `StreamActorEvent.init`; fails closed (`errInval = 22`) on unexpected
  `okCfg` or any other non-`init` startup event.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Runs `uniqStepChunkBounded maxLineBytes` across incoming `PF_R` chunks (capping both `carry`
  and `prev` at `maxLineBytes` = 64 KiB and failing closed with `StreamMsg.err errNoMem` ->
  `log 709 (12, 0)` -> `exit 12` if exceeded) and `uniqFlushCarry` on `StreamMsg.eof`, emitting
  all non-empty output in `1..maxChunkBytes` (4,093B) `StreamMsg.chunk` frames via
  `IxOS.Util.splitBytesSlice` with sequential `seq` and exact `(outBytes, outChunks)` accounting.
- Logs `tag=712 (outBytes, outChunks)` on clean `eof`, propagates `StreamMsg.err` and logs
  `tag=709 (errno, 0)` on upstream error, and exits `32` (`EPIPE`) on downstream close. -/
def runStreamUniq (st : UniqState) (ev : StreamActorEvent) : StreamActorStep UniqState :=
  match st with
  | UniqState.init =>
    match ev with
    | StreamActorEvent.init =>
      StreamActorStep.recv 0 (UniqState.waitIn none [] 0 0 0)
    | _ => StreamActorStep.exit errInval
  | UniqState.waitIn prev carry carryLen outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        match uniqStepChunkBounded maxLineBytes prev carry carryLen data.data.toList with
        | none =>
          StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (UniqState.afterErr errNoMem)
        | some (outList, prev', carry', carryLen') =>
          match outList with
          | [] =>
            StreamActorStep.recv 0 (UniqState.waitIn prev' carry' carryLen' outBytes outChunks)
          | _ :: _ =>
            let (head, tail) := splitBytesSlice maxChunkBytes outList
            let n := listLenU64 head
            StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
              (UniqState.sendPending prev' carry' carryLen' tail (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        let flushed := uniqFlushCarry prev carry
        match flushed with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
            (UniqState.afterEof outBytes outChunks)
        | _ :: _ =>
          let (head, tail) := splitBytesSlice maxChunkBytes flushed
          let n := listLenU64 head
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
            (UniqState.sendFlush tail (outBytes + n) (outChunks + 1))
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (UniqState.afterErr e)
    | _ => StreamActorStep.exit 32
  | UniqState.sendPending prev carry carryLen pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0 (UniqState.waitIn prev carry carryLen outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitBytesSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (UniqState.sendPending prev carry carryLen tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32 -- EPIPE: downstream closed early
  | UniqState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (UniqState.afterEof outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitBytesSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (UniqState.sendFlush tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | UniqState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 712 outBytes outChunks (UniqState.done 0)
    | _ => StreamActorStep.exit 32
  | UniqState.afterErr e =>
    StreamActorStep.log 709 e 0 (UniqState.done e)
  | UniqState.done code =>
    StreamActorStep.exit code

/-- **Fail-closed startup:** any non-`init` startup event (including `okCfg`) causes
`runStreamUniq` to exit immediately with `errInval` (`22`). -/
theorem runStreamUniq_init_fail_closed (ev : StreamActorEvent)
    (hne : ev ≠ StreamActorEvent.init) :
    runStreamUniq UniqState.init ev = StreamActorStep.exit errInval := by
  cases ev with
  | init => exact absurd rfl hne
  | _ => rfl

/-- **Fail-closed line-length cap (`errNoMem = 12`):** when `uniqStepChunkBounded` returns
`none` (single line without `\n` exceeds `maxLineBytes`), `runStreamUniq` forwards
`StreamMsg.err errNoMem`, logs `tag=709 (12, 0)`, and exits `12`. -/
theorem runStreamUniq_errNoMem (prev : Option (List UInt8)) (carry : List UInt8)
    (carryLen outBytes outChunks seq info : UInt64) (data : ByteArray)
    (evAfter evDone : StreamActorEvent)
    (hNone : uniqStepChunkBounded maxLineBytes prev carry carryLen data.data.toList = none) :
    runStreamUniq (UniqState.waitIn prev carry carryLen outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (UniqState.afterErr errNoMem) ∧
    runStreamUniq (UniqState.afterErr errNoMem) evAfter =
      StreamActorStep.log 709 errNoMem 0 (UniqState.done errNoMem) ∧
    runStreamUniq (UniqState.done errNoMem) evDone =
      StreamActorStep.exit errNoMem := by
  refine ⟨?_, rfl, rfl⟩
  simp [runStreamUniq, hNone]

/-- **Bounded non-empty chunk invariant on the executed `runStreamUniq`:** every
`StreamMsg.chunk seq data` emitted by `runStreamUniq` across all states and events has
`0 < data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4,093` bytes), guaranteeing every
emitted `PF_R` slab fits within `IxCC` class-57 slabs with zero empty chunks. -/
theorem runStreamUniq_chunk_bounded (st : UniqState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : UniqState)
    (h : runStreamUniq st ev =
      StreamActorStep.sendFrozen ch (StreamMsg.chunk seq data) next) :
    0 < data.size ∧ data.size ≤ maxChunkBytes.toNat := by
  have hcapPos : 0 < maxChunkBytes.toNat := by decide
  have hslice : ∀ (b : UInt8) (rest : List UInt8),
      0 < (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: rest)).1.toArray).size ∧
      (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: rest)).1.toArray).size ≤
        maxChunkBytes.toNat := by
    intro b rest
    have hne := splitBytesSlice_fst_ne_nil maxChunkBytes hcapPos (b :: rest) (List.cons_ne_nil _ _)
    have hle := splitBytesSlice_fst_length_le maxChunkBytes (b :: rest)
    have hsz : (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: rest)).1.toArray).size =
        (splitBytesSlice maxChunkBytes (b :: rest)).1.length := by
      simp [ByteArray.size]
    rw [hsz]
    refine ⟨?_, hle⟩
    cases hhd : (splitBytesSlice maxChunkBytes (b :: rest)).1 with
    | nil => exact absurd hhd hne
    | cons _ _ => simp
  cases st with
  | init =>
    cases ev <;> simp [runStreamUniq] at h
  | waitIn prev carry carryLen outBytes outChunks =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk s d =>
        dsimp only [runStreamUniq] at h
        cases hstep : uniqStepChunkBounded maxLineBytes prev carry carryLen d.data.toList with
        | none => simp [hstep] at h
        | some p =>
          rcases p with ⟨outList, prev', carry', carryLen'⟩
          simp only [hstep] at h
          cases outList with
          | nil => simp at h
          | cons b rest =>
            dsimp only at h
            injection h with _ hmsg _
            injection hmsg with _ hdata
            subst hdata
            exact hslice b rest
      | eof tb tc =>
        dsimp only [runStreamUniq] at h
        cases hf : uniqFlushCarry prev carry with
        | nil => simp [hf] at h
        | cons b rest =>
          simp only [hf] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hslice b rest
      | err e => simp [runStreamUniq] at h
    | _ => simp [runStreamUniq] at h
  | sendPending prev carry carryLen pending outBytes outChunks =>
    cases ev with
    | okWord w =>
      dsimp only [runStreamUniq] at h
      cases pending with
      | nil => cases h
      | cons b rest =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hslice b rest
    | _ => simp [runStreamUniq] at h
  | sendFlush pending outBytes outChunks =>
    cases ev with
    | okWord w =>
      dsimp only [runStreamUniq] at h
      cases pending with
      | nil => cases h
      | cons b rest =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hslice b rest
    | _ => simp [runStreamUniq] at h
  | afterEof outBytes outChunks =>
    cases ev <;> simp [runStreamUniq] at h
  | afterErr e => simp [runStreamUniq] at h
  | done code => simp [runStreamUniq] at h

/-- **Upstream error propagation:** `StreamMsg.err e` forwards `StreamMsg.err e` on `ch1`,
logs `tag=709 (e, 0)`, and exits `e`. -/
theorem runStreamUniq_stream_err (prev : Option (List UInt8)) (carry : List UInt8)
    (carryLen outBytes outChunks e info : UInt64) (evAfter evDone : StreamActorEvent) :
    runStreamUniq (UniqState.waitIn prev carry carryLen outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err e) (UniqState.afterErr e) ∧
    runStreamUniq (UniqState.afterErr e) evAfter =
      StreamActorStep.log 709 e 0 (UniqState.done e) ∧
    runStreamUniq (UniqState.done e) evDone =
      StreamActorStep.exit e :=
  ⟨rfl, rfl, rfl⟩

/-- **Downstream `EPIPE` handling:** `StreamActorEvent.err 32` in any active state exits `32`. -/
theorem runStreamUniq_epipe (prev : Option (List UInt8)) (carry pending : List UInt8)
    (carryLen outBytes outChunks : UInt64) :
    runStreamUniq (UniqState.waitIn prev carry carryLen outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamUniq (UniqState.sendPending prev carry carryLen pending outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamUniq (UniqState.sendFlush pending outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamUniq (UniqState.afterEof outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 :=
  ⟨rfl, rfl, rfl, rfl⟩

end IxOS.Util.Uniq
