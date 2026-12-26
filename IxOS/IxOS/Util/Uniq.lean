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
- **Zero-`NatLib`, tail-recursive O(1)-stack core & truncation-free chunking:**
  - `prevMatches`, `uniqStepChunk`, `uniqFlushCarry`, `uniqAll` use `IxOS.Util.{revAcc, listApp,
    bytesEq}` and `IxOS.Fs.isNewlineByte` with zero `NatLib` calls.
  - `splitSlice` slices arbitrary emitted byte lists into `≤ maxChunkBytes` (4,093-byte)
    `StreamMsg.chunk` frames via `UniqState.{sendPending, sendFlush}` with no 64-chunk
    truncation cap (even > 261 KiB single lines emit losslessly).
- **Machine-checked formal theorems (standard Lean axioms only):**
  - `prevMatches_iff`, `uniqStepChunk_nil`, `uniqFlushCarry_nil`, `uniqAll_nil`
  - `uniqStepChunk_no_newline`, `uniqStepChunk_dup_line`, `uniqStepChunk_new_line`
  - `uniqFlushCarry_dup`, `uniqFlushCarry_new`, `uniqFlushCarry_idem`
  - `uniqStepChunk_append` & `uniqAll_append` — chunk-boundary invariance across arbitrary splits
  - `uniqAll_idem` — full idempotence (`uniqAll (uniqAll bs) = uniqAll bs`) for all byte streams
  - `uniqAll_length_le` — deduplication never expands input (`(uniqAll bs).length ≤ bs.length`)
  - `uniqAll_single_no_newline`, `uniqAll_dup_pair`, `uniqAll_dup_trailing_no_nl`
  - `splitSlice_append`, `splitSlice_fst_le`, `splitSlice_fst_ne_nil`, `splitSlice_snd_lt`,
    `splitSlice_of_le`
  - `runStreamUniq_init_fail_closed` & `runStreamUniq_chunk_bounded` — actor fail-closed
    startup and `1 ≤ size ≤ maxChunkBytes` chunk-size bounds on the executed driver.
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

/-! ## 1. Pure Tail-Recursive O(1)-Stack Streaming `uniq` Core -/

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

private def takeSliceRev (rem : UInt64) (acc : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (acc, [])
  | b :: bs =>
    match rem.toNat with
    | 0 => (acc, b :: bs)
    | _ + 1 => takeSliceRev (rem - 1) (b :: acc) bs

/-- Tail-recursive, structurally recursive O(1)-stack byte-list slicer (zero `NatLib`, no
fixed chunk-count limit): splits `bs` into `(hd, tl)` with `hd ++ tl = bs`,
`hd.length ≤ cap.toNat`, and `tl = []` whenever `bs.length ≤ cap.toNat`. -/
def splitSlice (cap : UInt64) (bs : List UInt8) : List UInt8 × List UInt8 :=
  let (hdRev, tl) := takeSliceRev cap [] bs
  (revAcc [] hdRev, tl)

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
    uniqStepRev outRev prev lineRev chunk =
      let r := uniqStepRev [] prev lineRev chunk
      (outRev.reverse ++ r.1, r.2.1, r.2.2) := by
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
        rw [ih ((10 : UInt8) :: revAcc outRev (revAcc [] lineRev)) (some (revAcc [] lineRev)) []]
        rw [ih ((10 : UInt8) :: revAcc [] (revAcc [] lineRev)) (some (revAcc [] lineRev)) []]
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
    exact (uniqStepRev_outRev outRev prev lineRev c2).symm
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

private theorem u64_pred_toNat {x : UInt64} {k : Nat} (h : x.toNat = k + 1) :
    (x - 1).toNat = k := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr (by show 1 ≤ x.toNat; omega)
  rw [UInt64.toNat_sub_of_le x 1 hle]
  simp
  omega

private theorem takeSliceRev_append (rem : UInt64) (acc bs : List UInt8) :
    (takeSliceRev rem acc bs).1.reverse ++ (takeSliceRev rem acc bs).2 =
      acc.reverse ++ bs := by
  induction bs generalizing rem acc with
  | nil => simp [takeSliceRev]
  | cons b rest ih =>
    unfold takeSliceRev
    split
    · rfl
    · rw [ih (rem - 1) (b :: acc)]
      simp [List.reverse_cons, List.append_assoc]

/-- **Exactness of `splitSlice`:** concatenating head slice and tail reconstructs `bs`. -/
theorem splitSlice_append (cap : UInt64) (bs : List UInt8) :
    (splitSlice cap bs).1 ++ (splitSlice cap bs).2 = bs := by
  unfold splitSlice
  simp only [revAcc_eq, List.append_nil]
  simpa using takeSliceRev_append cap [] bs

private theorem takeSliceRev_fst_length_le (rem : UInt64) (acc bs : List UInt8) :
    (takeSliceRev rem acc bs).1.length ≤ acc.length + rem.toNat := by
  induction bs generalizing rem acc with
  | nil => simp [takeSliceRev]
  | cons b rest ih =>
    unfold takeSliceRev
    split
    · simp
    · rename_i k hk
      have hsub : (rem - 1).toNat = k := u64_pred_toNat hk
      have h := ih (rem - 1) (b :: acc)
      simp only [List.length_cons, hsub] at h
      omega

/-- **Length bound of `splitSlice`:** the head slice never exceeds `cap.toNat` bytes. -/
theorem splitSlice_fst_le (cap : UInt64) (bs : List UInt8) :
    (splitSlice cap bs).1.length ≤ cap.toNat := by
  unfold splitSlice
  simp only [revAcc_eq, List.append_nil, List.length_reverse]
  simpa using takeSliceRev_fst_length_le cap [] bs

private theorem takeSliceRev_fst_length_ge (rem : UInt64) (acc bs : List UInt8) :
    acc.length ≤ (takeSliceRev rem acc bs).1.length := by
  induction bs generalizing rem acc with
  | nil => simp [takeSliceRev]
  | cons b rest ih =>
    unfold takeSliceRev
    split
    · exact Nat.le_refl _
    · have h := ih (rem - 1) (b :: acc)
      simp only [List.length_cons] at h
      omega

/-- **Progress guarantee of `splitSlice`:** whenever `bs ≠ []` and `0 < cap.toNat`, the head
slice is non-empty. -/
theorem splitSlice_fst_ne_nil (cap : UInt64) (bs : List UInt8)
    (hbs : bs ≠ []) (hcap : 0 < cap.toNat) :
    (splitSlice cap bs).1 ≠ [] := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b rest =>
    intro hnil
    have hlen0 : (splitSlice cap (b :: rest)).1.length = 0 := by simp [hnil]
    unfold splitSlice at hlen0
    simp only [revAcc_eq, List.append_nil, List.length_reverse] at hlen0
    unfold takeSliceRev at hlen0
    cases hcapNat : cap.toNat with
    | zero => omega
    | succ k =>
      simp only [hcapNat] at hlen0
      have hge := takeSliceRev_fst_length_ge (cap - 1) [b] rest
      simp only [List.length_cons, List.length_nil] at hge
      omega

/-- **Strict tail decrease of `splitSlice`:** guarantees finite truncation-free drain of
`pending` across arbitrarily large lines (> 261 KiB). -/
theorem splitSlice_snd_lt (cap : UInt64) (bs : List UInt8)
    (hbs : bs ≠ []) (hcap : 0 < cap.toNat) :
    (splitSlice cap bs).2.length < bs.length := by
  have happ := congrArg List.length (splitSlice_append cap bs)
  rw [List.length_append] at happ
  have hne := splitSlice_fst_ne_nil cap bs hbs hcap
  cases hhd : (splitSlice cap bs).1 with
  | nil => exact absurd hhd hne
  | cons _ _ =>
    rw [hhd, List.length_cons] at happ
    omega

private theorem takeSliceRev_of_le (rem : UInt64) (acc bs : List UInt8)
    (hle : bs.length ≤ rem.toNat) :
    takeSliceRev rem acc bs = (bs.reverse ++ acc, []) := by
  induction bs generalizing rem acc with
  | nil => simp [takeSliceRev]
  | cons b rest ih =>
    unfold takeSliceRev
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

/-- Whenever `bs.length ≤ cap.toNat`, `splitSlice` returns `(bs, [])` in one pass. -/
theorem splitSlice_of_le (cap : UInt64) (bs : List UInt8) (hle : bs.length ≤ cap.toNat) :
    splitSlice cap bs = (bs, []) := by
  unfold splitSlice
  rw [takeSliceRev_of_le cap [] bs hle]
  simp [revAcc_eq]

/-! ## 3. Pure-Ix Streaming Actor State Machine & Driver (`ix-uniq`) -/

/-- State machine for `runStreamUniq` (`init` MUST remain nullary constructor 0 / tag 0).
`sendPending` and `sendFlush` drain emitted byte lists in `≤ maxChunkBytes` (4,093B) slices
via `splitSlice`, preventing both slab overflow and 64-chunk truncation on huge lines. -/
inductive UniqState where
  | init
  | waitIn      (prev : Option (List UInt8)) (carry : List UInt8) (outBytes outChunks : UInt64)
  | sendPending (prev : Option (List UInt8)) (carry pending : List UInt8)
                (outBytes outChunks : UInt64)
  | sendFlush   (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **0-Arg Chunk-Invariant Consecutive Duplicate-Line Deduplication**
actor driver (`ix-uniq`, `capStreamXform`):
- Startup requires `StreamActorEvent.init`; fails closed (`errInval = 22`) on unexpected
  `okCfg` or any other non-`init` startup event.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Runs `uniqStepChunk` across incoming `PF_R` chunks and `uniqFlushCarry` on `StreamMsg.eof`,
  emitting all non-empty output in `1..maxChunkBytes` (4,093B) `StreamMsg.chunk` frames via
  `splitSlice` with sequential `seq` and exact `(outBytes, outChunks)` accounting.
- Logs `tag=712 (outBytes, outChunks)` on clean `eof`, propagates `StreamMsg.err` and logs
  `tag=709 (errno, 0)` on upstream error, and exits `32` (`EPIPE`) on downstream close. -/
def runStreamUniq (st : UniqState) (ev : StreamActorEvent) : StreamActorStep UniqState :=
  match st with
  | UniqState.init =>
    match ev with
    | StreamActorEvent.init =>
      StreamActorStep.recv 0 (UniqState.waitIn none [] 0 0)
    | _ => StreamActorStep.exit errInval
  | UniqState.waitIn prev carry outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let (outList, prev', carry') := uniqStepChunk prev carry data.data.toList
        match outList with
        | [] =>
          StreamActorStep.recv 0 (UniqState.waitIn prev' carry' outBytes outChunks)
        | _ :: _ =>
          let (head, tail) := splitSlice maxChunkBytes outList
          let n := listLenU64 head
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
            (UniqState.sendPending prev' carry' tail (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        let flushed := uniqFlushCarry prev carry
        match flushed with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
            (UniqState.afterEof outBytes outChunks)
        | _ :: _ =>
          let (head, tail) := splitSlice maxChunkBytes flushed
          let n := listLenU64 head
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
            (UniqState.sendFlush tail (outBytes + n) (outChunks + 1))
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (UniqState.afterErr e)
    | _ => StreamActorStep.exit 32
  | UniqState.sendPending prev carry pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0 (UniqState.waitIn prev carry outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (UniqState.sendPending prev carry tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32 -- EPIPE: downstream closed early
  | UniqState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (UniqState.afterEof outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitSlice maxChunkBytes pending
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
      0 < (ByteArray.mk (splitSlice maxChunkBytes (b :: rest)).1.toArray).size ∧
      (ByteArray.mk (splitSlice maxChunkBytes (b :: rest)).1.toArray).size ≤
        maxChunkBytes.toNat := by
    intro b rest
    have hne := splitSlice_fst_ne_nil maxChunkBytes (b :: rest) (List.cons_ne_nil _ _) hcapPos
    have hle := splitSlice_fst_le maxChunkBytes (b :: rest)
    have hsz : (ByteArray.mk (splitSlice maxChunkBytes (b :: rest)).1.toArray).size =
        (splitSlice maxChunkBytes (b :: rest)).1.length := by
      simp [ByteArray.size]
    rw [hsz]
    refine ⟨?_, hle⟩
    cases hhd : (splitSlice maxChunkBytes (b :: rest)).1 with
    | nil => exact absurd hhd hne
    | cons _ _ => simp
  cases st with
  | init =>
    cases ev <;> simp [runStreamUniq] at h
  | waitIn prev carry outBytes outChunks =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk s d =>
        dsimp only [runStreamUniq] at h
        cases ho : (uniqStepChunk prev carry d.data.toList).1 with
        | nil => simp [ho] at h
        | cons b rest =>
          simp only [ho] at h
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
  | sendPending prev carry pending outBytes outChunks =>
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

end IxOS.Util.Uniq
