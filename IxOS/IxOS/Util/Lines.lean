import IxOS.Util.Common

/-!
# `IxOS.Util.Lines` — Pure-Ix Carry-Free O(1)-State Streaming Line-Range Extractor (`ix-lines`)

Provides the 2-arg `StreamIn + StreamConfig.pair <start> <end> → StreamOut` transform
(`capStreamXformPair`) that extracts the inclusive 1-indexed line range `[startLine, endLine]`
across arbitrary 4,093-byte `PF_R` chunk boundaries in **strict O(1) persistent state** and
**strict O(N) time**:

- **Carry-free streaming core (`linesStepChunk`, `linesAll`):**
  - At every byte `b`, `lineNo` immediately determines whether `startLine ≤ lineNo ≤ endLine`.
    In-range bytes are emitted immediately into `outRev` without waiting for `\n` or buffering
    cross-chunk `carry` / `lineRev`, so `eof` emits `StreamMsg.eof outBytes outChunks` directly
    and every normal `≤ 4,093B` `PF_R` chunk produces `≤ 4,093B` (`linesStepChunk_length_le`).
  - Lines before `startLine` (`u64Lt lineNo startLine`) are skipped in O(1) memory.
  - Once `lineNo > endLine` (`u64Lt endLine lineNo`) or `startLine > endLine`
    (`u64Lt endLine startLine`), scanning stops immediately and remaining upstream chunks are
    drained with zero allocation until `StreamMsg.eof` or `StreamMsg.err`.
- **Unbounded lazy chunk slicing (`nextChunkSlice`):**
  - For defensive oversized incoming chunks (`> maxChunkBytes`), slices off `≤ 4,093B`
    `ByteArray` slabs lazily via tail-recursive `takeSliceRev` over `pending : List UInt8`
    with zero chunk-count cap (`nextChunkSlice_append`, `nextChunkSlice_size_le`,
    `nextChunkSlice_progress`).
- **Overflow-checked 1-indexed decimal parser (`parseLineBoundBytes`, `parseLineBoundStr`):**
  - Pure `< 2^63` `UInt64` arithmetic (zero `NatLib`), rejecting empty input, non-digits, `0`,
    and decimal overflow `≥ 2^63` (including `≥ 2^64` values that wrap under unchecked `UInt64`),
    with machine-checked `parseLineBoundStr_bounds : parseLineBoundStr s = some n → 1 ≤ n.toNat ∧ n.toNat < 2 ^ 63`.
- **Machine-checked soundness theorems (standard Lean axioms only):**
  - `parseLineBoundBytes_bounds`, `parseLineBoundStr_bounds`, `parseLineBoundBytes_nil`
  - `nextChunkSlice_append`, `nextChunkSlice_size_le`, `nextChunkSlice_progress`
  - `linesStepChunk_past_end`, `linesStepChunk_length_le`, `linesAll_nil`,
    `linesAll_gt_empty`, `linesAll_gt_empty_of_lt`
  - `linesStepChunk_append` & `linesAll_append` (chunk-boundary invariance across any `c1 ++ c2`)
  - `allLines_flatten`, `linesAll_eq_sliceLines`, `linesAll_eq_sliceLines_of_parsed`,
    `linesAll_isSlice`, `linesAll_length_le`, `linesAll_full_range`
  - Fail-closed startup (`runStreamLinesPair_invalid_start`, `runStreamLinesPair_invalid_end`,
    `runStreamLinesPair_non_pair_cfg`) and zero-allocation drain
    (`runStreamLinesPair_drain_past_end`, `runStreamLinesPair_drain_gt`).
- **Pure-Ix actor state machine (`LinesState` with nullary `init` at constructor tag 0) &
  `runStreamLinesPair`:**
  - Logs `tag=705 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on `StreamMsg.err`,
    exits `errInval` (`22`) on invalid startup config, and exits `32` (`EPIPE`) on downstream close.
-/

set_option autoImplicit false

namespace IxOS.Util.Lines

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Overflow-Checked 1-Indexed Line-Bound Parser (`1 ≤ n < 2^63`, Zero `NatLib`) -/

/-- `(2^63 - 1) / 10 = 922337203685477580` (`< 2^60 < 2^63`, immediate-safe in `IxCC`). -/
private def maxLineBoundDiv10 : UInt64 := 922337203685477580

/-- `(2^63 - 1) % 10 = 7`. -/
private def maxLineBoundMod10 : UInt64 := 7

private def parseLineBoundGo (acc : UInt64) : List UInt8 → Option UInt64
  | [] =>
    if u64Eq acc 0 then none else some acc
  | b :: rest =>
    let v := b.toUInt64
    if u64Lt 47 v && u64Lt v 58 then
      let d := v - 48
      if u64Lt maxLineBoundDiv10 acc ||
         (u64Eq acc maxLineBoundDiv10 && u64Lt maxLineBoundMod10 d) then
        none
      else
        parseLineBoundGo (acc * 10 + d) rest
    else
      none

/-- Parse a non-empty ASCII decimal byte list into a 1-indexed line bound `1 ≤ n < 2^63`,
failing closed (`none`) on empty input, non-digits, `0`, or decimal overflow `≥ 2^63`. -/
def parseLineBoundBytes : List UInt8 → Option UInt64
  | [] => none
  | bs => parseLineBoundGo 0 bs

/-- Parse a decimal `String` into a 1-indexed line bound `1 ≤ n < 2^63` with strict overflow
detection (no modulo-`2^64` wraparound, zero `NatLib`). -/
def parseLineBoundStr (s : String) : Option UInt64 :=
  parseLineBoundBytes s.toByteArray.data.toList

/-! ## 2. Lazy Tail-Recursive O(1)-Stack `≤ maxChunkBytes` Slab Slicer -/

/-- Split off the next `≤ maxChunkBytes` (4,093B) `ByteArray` slab plus remaining bytes
in O(min(maxChunkBytes, xs.length)) time and O(1) stack with zero chunk-count cap, using
`IxOS.Util.splitBytesSlice`. -/
def nextChunkSlice (xs : List UInt8) : ByteArray × List UInt8 :=
  let (chunkList, rest) := splitBytesSlice maxChunkBytes xs
  (ByteArray.mk chunkList.toArray, rest)

/-! ## 3. Carry-Free O(1)-State Streaming `lines` Core -/

private def linesStepRev (startLine endLine lineNo : UInt64) (outRev : List UInt8) :
    List UInt8 → List UInt8 × UInt64
  | [] => (revAcc [] outRev, lineNo)
  | b :: rest =>
    if u64Eq lineNo 0 || u64Lt endLine lineNo then
      (revAcc [] outRev, lineNo)
    else if u64Lt lineNo startLine then
      if isNewlineByte b then
        if u64Eq lineNo endLine then
          (revAcc [] outRev, 0)
        else
          let lineNo' := lineNo + 1
          if u64Lt endLine lineNo' then
            (revAcc [] outRev, 0)
          else
            linesStepRev startLine endLine lineNo' outRev rest
      else
        linesStepRev startLine endLine lineNo outRev rest
    else
      let outRev' := b :: outRev
      if isNewlineByte b then
        if u64Eq lineNo endLine then
          (revAcc [] outRev', 0)
        else
          let lineNo' := lineNo + 1
          if u64Lt endLine lineNo' then
            (revAcc [] outRev', 0)
          else
            linesStepRev startLine endLine lineNo' outRev' rest
      else
        linesStepRev startLine endLine lineNo outRev' rest

/-- Tail-recursive O(1)-stack, carry-free streaming 1-indexed inclusive line-range step
(`ix-lines`): consumes `chunk` starting at 1-indexed `lineNo` (with `0` as the absorbing
past-end sentinel), returning `(emittedBytes, newLineNo)`.
- When `lineNo = 0`, `endLine < startLine`, or `endLine < lineNo`, returns `([], lineNo)`
  immediately.
- When `lineNo < startLine`, skips bytes in O(1) memory, incrementing `lineNo` on each `\n`.
- When `startLine ≤ lineNo ≤ endLine`, emits every byte immediately into output without
  cross-chunk buffering. On `\n` with `u64Eq lineNo endLine`, transitions directly to
  absorbing sentinel `0` without computing `lineNo + 1` (preventing 63-bit overflow at
  `endLine = 2^63 - 1`). -/
def linesStepChunk (startLine endLine lineNo : UInt64) (chunk : List UInt8) :
    List UInt8 × UInt64 :=
  if u64Eq lineNo 0 || u64Lt endLine startLine || u64Lt endLine lineNo then
    ([], lineNo)
  else
    linesStepRev startLine endLine lineNo [] chunk

/-- Single-pass full-stream 1-indexed inclusive line-range extractor (`ix-lines`). -/
def linesAll (startLine endLine : UInt64) (bs : List UInt8) : List UInt8 :=
  (linesStepChunk startLine endLine 1 bs).1

/-! ## 4. Machine-Checked Soundness Proofs -/

private theorem u64Eq_refl (a : UInt64) : u64Eq a a = true := by
  unfold u64Eq
  have h : (a ^^^ a).toNat = 0 := by
    rw [UInt64.toNat_xor]
    apply Nat.eq_of_testBit_eq
    intro i; simp
  rw [h]

private theorem u64Eq_zero_of_toNat_zero {a : UInt64} (h : a.toNat = 0) :
    u64Eq a 0 = true := by
  have ha : a = 0 := UInt64.toNat_inj.mp h
  rw [ha]
  rfl

/-- Empty byte list fails closed (`none`) under `parseLineBoundBytes`. -/
theorem parseLineBoundBytes_nil : parseLineBoundBytes [] = none := rfl

private theorem parseLineBoundGo_bounds (acc : UInt64) (bs : List UInt8) (n : UInt64)
    (hacc : acc.toNat < 2 ^ 63)
    (h : parseLineBoundGo acc bs = some n) :
    1 ≤ n.toNat ∧ n.toNat < 2 ^ 63 := by
  induction bs generalizing acc with
  | nil =>
    unfold parseLineBoundGo at h
    by_cases hz : u64Eq acc 0 = true
    · simp [hz] at h
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨?_, hacc⟩
      by_cases h0 : acc.toNat = 0
      · exact absurd (u64Eq_zero_of_toNat_zero h0) hz
      · omega
  | cons b rest ih =>
    unfold parseLineBoundGo at h
    have hb256 : b.toNat < 256 := b.toBitVec.isLt
    have hvNat : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
    have hvLt : b.toUInt64.toNat < 2 ^ 63 := by omega
    have h47 : u64Lt 47 b.toUInt64 = decide (47 < b.toNat) := by
      rw [u64Lt_eq_decide (by decide) hvLt, hvNat]; rfl
    have h58 : u64Lt b.toUInt64 58 = decide (b.toNat < 58) := by
      rw [u64Lt_eq_decide hvLt (by decide), hvNat]; rfl
    dsimp only at h
    rw [h47, h58] at h
    by_cases hdig : 47 < b.toNat ∧ b.toNat < 58
    · have hdigB : (decide (47 < b.toNat) && decide (b.toNat < 58)) = true := by
        simp [hdig.1, hdig.2]
      simp only [hdigB, ↓reduceIte] at h
      have h48le : (48 : UInt64) ≤ b.toUInt64 := UInt64.le_iff_toNat_le.mpr (by
        have h48n : (48 : UInt64).toNat = 48 := rfl
        omega)
      have hdNat : (b.toUInt64 - 48).toNat = b.toNat - 48 := by
        rw [UInt64.toNat_sub_of_le b.toUInt64 48 h48le, hvNat]
        rfl
      have hdLt : (b.toUInt64 - 48).toNat < 2 ^ 63 := by omega
      have hDivNat : maxLineBoundDiv10.toNat = 922337203685477580 := rfl
      have hModNat : maxLineBoundMod10.toNat = 7 := rfl
      have hDivLt : maxLineBoundDiv10.toNat < 2 ^ 63 := by decide
      have hModLt : maxLineBoundMod10.toNat < 2 ^ 63 := by decide
      have hCmpAcc : u64Lt maxLineBoundDiv10 acc = decide (922337203685477580 < acc.toNat) := by
        rw [u64Lt_eq_decide hDivLt hacc, hDivNat]
      have hCmpD : u64Lt maxLineBoundMod10 (b.toUInt64 - 48) =
          decide (7 < (b.toUInt64 - 48).toNat) := by
        rw [u64Lt_eq_decide hModLt hdLt, hModNat]
      by_cases hovf :
          (u64Lt maxLineBoundDiv10 acc ||
            (u64Eq acc maxLineBoundDiv10 && u64Lt maxLineBoundMod10 (b.toUInt64 - 48))) = true
      · simp [hovf] at h
      · simp only [hovf, Bool.false_eq_true, ↓reduceIte] at h
        have hAccLe : acc.toNat ≤ 922337203685477580 := by
          by_cases hgt : 922337203685477580 < acc.toNat
          · exfalso
            apply hovf
            rw [hCmpAcc, decide_eq_true hgt, Bool.true_or]
          · omega
        have hNextLt : acc.toNat * 10 + (b.toUInt64 - 48).toNat < 2 ^ 63 := by
          by_cases heq : acc.toNat = 922337203685477580
          · have hAccEq : acc = maxLineBoundDiv10 := UInt64.toNat_inj.mp heq
            have hEqT : u64Eq acc maxLineBoundDiv10 = true := by
              rw [hAccEq]; exact u64Eq_refl maxLineBoundDiv10
            have hdLe : (b.toUInt64 - 48).toNat ≤ 7 := by
              by_cases hdGt : 7 < (b.toUInt64 - 48).toNat
              · exfalso
                apply hovf
                rw [hEqT, hCmpD, decide_eq_true hdGt, Bool.and_true, Bool.or_true]
              · omega
            omega
          · omega
        have hMulNat : (acc * 10).toNat = acc.toNat * 10 := by
          rw [UInt64.toNat_mul]
          have h10 : (10 : UInt64).toNat = 10 := rfl
          rw [h10, Nat.mod_eq_of_lt (by omega)]
        have hAddNat : (acc * 10 + (b.toUInt64 - 48)).toNat =
            acc.toNat * 10 + (b.toUInt64 - 48).toNat := by
          rw [UInt64.toNat_add, hMulNat, Nat.mod_eq_of_lt (by omega)]
        have hacc' : (acc * 10 + (b.toUInt64 - 48)).toNat < 2 ^ 63 := by omega
        exact ih (acc * 10 + (b.toUInt64 - 48)) hacc' h
    · have hdigF : (decide (47 < b.toNat) && decide (b.toNat < 58)) = false := by
        by_cases h1 : 47 < b.toNat
        · have h2 : ¬ (b.toNat < 58) := fun hlt => hdig ⟨h1, hlt⟩
          simp [h1, h2]
        · simp [h1]
      simp [hdigF] at h

/-- **Strict overflow & 1-indexed bound soundness (`parseLineBoundBytes`):** every accepted
byte list produces a value strictly inside `[1, 2^63 - 1]` with zero modulo-`2^64` wraparound. -/
theorem parseLineBoundBytes_bounds {bs : List UInt8} {n : UInt64}
    (h : parseLineBoundBytes bs = some n) :
    1 ≤ n.toNat ∧ n.toNat < 2 ^ 63 := by
  cases bs with
  | nil => simp [parseLineBoundBytes] at h
  | cons b rest => exact parseLineBoundGo_bounds 0 (b :: rest) n (by decide) h

/-- **Strict overflow & 1-indexed bound soundness (`parseLineBoundStr`):** directly discharges
the bounds hypotheses of `linesAll_eq_sliceLines` from the executed startup parser. -/
theorem parseLineBoundStr_bounds {s : String} {n : UInt64}
    (h : parseLineBoundStr s = some n) :
    1 ≤ n.toNat ∧ n.toNat < 2 ^ 63 :=
  parseLineBoundBytes_bounds h

/-! ### Lazy Slab Slicer Soundness (`nextChunkSlice`) -/

/-- Lossless slicing: reassembling `nextChunkSlice xs` reproduces `xs` verbatim. -/
theorem nextChunkSlice_append (xs : List UInt8) :
    let (chunk, rest) := nextChunkSlice xs
    chunk.data.toList ++ rest = xs := by
  simpa [nextChunkSlice] using splitBytesSlice_append maxChunkBytes xs

/-- Slab-size bound: every emitted slab has `size ≤ maxChunkBytes` (4,093 bytes). -/
theorem nextChunkSlice_size_le (xs : List UInt8) :
    (nextChunkSlice xs).1.size ≤ maxChunkBytes.toNat := by
  simpa [nextChunkSlice, ByteArray.size] using splitBytesSlice_fst_length_le maxChunkBytes xs

/-- Strict progress: slicing a non-empty list strictly shrinks the remaining tail (ensuring
termination of `sendPending` for arbitrarily large chunks without any truncation cap). -/
theorem nextChunkSlice_progress {xs : List UInt8} (hne : xs ≠ []) :
    (nextChunkSlice xs).2.length < xs.length := by
  simpa [nextChunkSlice] using splitBytesSlice_snd_length_lt maxChunkBytes (by decide) xs hne

/-! ### Streaming `linesStepChunk` & `linesAll` Core Theorems -/

/-- Stepping when `lineNo = 0` (absorbing past-end sentinel) emits `[]` and preserves `0`. -/
theorem linesStepChunk_done (startLine endLine : UInt64) (chunk : List UInt8) :
    linesStepChunk startLine endLine 0 chunk = ([], 0) := by
  have h0 : u64Eq 0 0 = true := rfl
  simp [linesStepChunk, h0]

/-- Stepping when `lineNo` is already past `endLine` emits `[]` and preserves `lineNo`. -/
theorem linesStepChunk_past_end (startLine endLine lineNo : UInt64) (chunk : List UInt8)
    (h : u64Lt endLine lineNo = true) :
    linesStepChunk startLine endLine lineNo chunk = ([], lineNo) := by
  simp [linesStepChunk, h]

private theorem linesStepRev_length_le (startLine endLine lineNo : UInt64)
    (outRev chunk : List UInt8) :
    (linesStepRev startLine endLine lineNo outRev chunk).1.length ≤
      outRev.length + chunk.length := by
  induction chunk generalizing lineNo outRev with
  | nil =>
    simp [linesStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold linesStepRev
    by_cases h1 : (u64Eq lineNo 0 || u64Lt endLine lineNo) = true
    · simp [h1, revAcc_eq]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : u64Lt lineNo startLine = true
      · simp only [h2, ↓reduceIte]
        by_cases hnl : isNewlineByte b = true
        · simp only [hnl, ↓reduceIte]
          by_cases heq : u64Eq lineNo endLine = true
          · simp [heq, revAcc_eq]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : u64Lt endLine (lineNo + 1) = true
            · simp [h3, revAcc_eq]
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              have := ih (lineNo + 1) outRev
              simp only [List.length_cons]
              omega
        · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
          have := ih lineNo outRev
          simp only [List.length_cons]
          omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases hnl : isNewlineByte b = true
        · simp only [hnl, ↓reduceIte]
          by_cases heq : u64Eq lineNo endLine = true
          · simp [heq, revAcc_eq]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : u64Lt endLine (lineNo + 1) = true
            · simp [h3, revAcc_eq]
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              have := ih (lineNo + 1) (b :: outRev)
              simp only [List.length_cons] at this ⊢
              omega
        · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
          have := ih lineNo (b :: outRev)
          simp only [List.length_cons] at this ⊢
          omega

/-- **Per-chunk output length bound:** `linesStepChunk` never emits more bytes than the
incoming `chunk` (so every normal `≤ 4,093B` `PF_R` slab fits in a single output slab). -/
theorem linesStepChunk_length_le (startLine endLine lineNo : UInt64) (chunk : List UInt8) :
    (linesStepChunk startLine endLine lineNo chunk).1.length ≤ chunk.length := by
  unfold linesStepChunk
  by_cases h : (u64Eq lineNo 0 || u64Lt endLine startLine || u64Lt endLine lineNo) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simpa using linesStepRev_length_le startLine endLine lineNo [] chunk

/-- Empty input always emits `[]` for any `(startLine, endLine)`. -/
theorem linesAll_nil (startLine endLine : UInt64) :
    linesAll startLine endLine [] = [] := by
  unfold linesAll linesStepChunk
  by_cases h : (u64Eq 1 0 || u64Lt endLine startLine || u64Lt endLine 1) = true
  · simp [h]
  · simp [h, linesStepRev, revAcc_eq]

/-- Whenever `endLine < startLine` (`u64Lt endLine startLine = true`), `linesAll` emits `[]`. -/
theorem linesAll_gt_empty (startLine endLine : UInt64) (bs : List UInt8)
    (h : u64Lt endLine startLine = true) :
    linesAll startLine endLine bs = [] := by
  simp [linesAll, linesStepChunk, h]

/-- Nat-order form of `linesAll_gt_empty` for `< 2^63` line bounds. -/
theorem linesAll_gt_empty_of_lt (startLine endLine : UInt64) (bs : List UInt8)
    (hStart : startLine.toNat < 2 ^ 63) (hEnd : endLine.toNat < 2 ^ 63)
    (hgt : endLine.toNat < startLine.toNat) :
    linesAll startLine endLine bs = [] := by
  apply linesAll_gt_empty
  rw [u64Lt_eq_decide hEnd hStart]
  exact decide_eq_true hgt

private theorem linesStepRev_outRev (startLine endLine lineNo : UInt64)
    (outRev chunk : List UInt8) :
    (let r := linesStepRev startLine endLine lineNo [] chunk
     (outRev.reverse ++ r.1, r.2)) =
      linesStepRev startLine endLine lineNo outRev chunk := by
  induction chunk generalizing lineNo outRev with
  | nil =>
    simp [linesStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold linesStepRev
    by_cases h1 : (u64Eq lineNo 0 || u64Lt endLine lineNo) = true
    · simp [h1, revAcc_eq]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : u64Lt lineNo startLine = true
      · simp only [h2, ↓reduceIte]
        by_cases hnl : isNewlineByte b = true
        · simp only [hnl, ↓reduceIte]
          by_cases heq : u64Eq lineNo endLine = true
          · simp [heq, revAcc_eq]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : u64Lt endLine (lineNo + 1) = true
            · simp [h3, revAcc_eq]
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              exact ih (lineNo + 1) outRev
        · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
          exact ih lineNo outRev
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases hnl : isNewlineByte b = true
        · simp only [hnl, ↓reduceIte]
          by_cases heq : u64Eq lineNo endLine = true
          · simp [heq, revAcc_eq]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : u64Lt endLine (lineNo + 1) = true
            · simp [h3, revAcc_eq]
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              rw [← ih (lineNo + 1) (b :: outRev), ← ih (lineNo + 1) [b]]
              simp [List.reverse_cons, List.append_assoc]
        · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
          rw [← ih lineNo (b :: outRev), ← ih lineNo [b]]
          simp [List.reverse_cons, List.append_assoc]

private theorem linesStepRev_stopped (startLine endLine lineNo : UInt64)
    (outRev chunk : List UInt8) (h : (u64Eq lineNo 0 || u64Lt endLine lineNo) = true) :
    linesStepRev startLine endLine lineNo outRev chunk = (outRev.reverse, lineNo) := by
  cases chunk <;> simp [linesStepRev, h, revAcc_eq]

private theorem linesStepRev_append (startLine endLine lineNo : UInt64)
    (hge : u64Lt endLine startLine = false)
    (outRev c1 c2 : List UInt8) :
    let r1 := linesStepRev startLine endLine lineNo outRev c1
    let r2 := linesStepChunk startLine endLine r1.2 c2
    (r1.1 ++ r2.1, r2.2) = linesStepRev startLine endLine lineNo outRev (c1 ++ c2) := by
  induction c1 generalizing lineNo outRev with
  | nil =>
    simp only [List.nil_append, linesStepRev, revAcc_eq, List.append_nil]
    by_cases h0 : u64Eq lineNo 0 = true
    · have hst : (u64Eq lineNo 0 || u64Lt endLine lineNo) = true := by simp [h0]
      simp [linesStepChunk, h0, linesStepRev_stopped _ _ _ _ _ hst]
    · have h0F : u64Eq lineNo 0 = false := Bool.eq_false_iff.mpr h0
      by_cases h1 : u64Lt endLine lineNo = true
      · have hst : (u64Eq lineNo 0 || u64Lt endLine lineNo) = true := by simp [h1]
        simp [linesStepChunk_past_end, h1, linesStepRev_stopped _ _ _ _ _ hst]
      · have h1F : u64Lt endLine lineNo = false := Bool.eq_false_iff.mpr h1
        simp only [linesStepChunk, h0F, hge, h1F, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact linesStepRev_outRev startLine endLine lineNo outRev c2
  | cons b rest ih =>
    simp only [List.cons_append, linesStepRev]
    by_cases h1 : (u64Eq lineNo 0 || u64Lt endLine lineNo) = true
    · have hchk : (u64Eq lineNo 0 || u64Lt endLine startLine || u64Lt endLine lineNo) = true := by
        cases h0 : u64Eq lineNo 0 <;> simp_all
      simp [h1, linesStepChunk, hchk, revAcc_eq]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : u64Lt lineNo startLine = true
      · simp only [h2, ↓reduceIte]
        by_cases hnl : isNewlineByte b = true
        · simp only [hnl, ↓reduceIte]
          by_cases heq : u64Eq lineNo endLine = true
          · simp [heq, linesStepChunk_done, revAcc_eq]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : u64Lt endLine (lineNo + 1) = true
            · simp [h3, linesStepChunk_done, revAcc_eq]
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              exact ih (lineNo + 1) outRev
        · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
          exact ih lineNo outRev
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases hnl : isNewlineByte b = true
        · simp only [hnl, ↓reduceIte]
          by_cases heq : u64Eq lineNo endLine = true
          · simp [heq, linesStepChunk_done, revAcc_eq]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : u64Lt endLine (lineNo + 1) = true
            · simp [h3, linesStepChunk_done, revAcc_eq]
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              exact ih (lineNo + 1) (b :: outRev)
        · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
          exact ih lineNo (b :: outRev)

/-- **Chunk-boundary invariance of streaming `ix-lines`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs) produces the exact
same `(emittedBytes, lineNo)` as stepping over `c1 ++ c2` at once. -/
theorem linesStepChunk_append (startLine endLine lineNo : UInt64) (c1 c2 : List UInt8) :
    let (out1, lineNo1) := linesStepChunk startLine endLine lineNo c1
    let (out2, lineNo2) := linesStepChunk startLine endLine lineNo1 c2
    (out1 ++ out2, lineNo2) = linesStepChunk startLine endLine lineNo (c1 ++ c2) := by
  by_cases h0 : u64Eq lineNo 0 = true
  · simp [linesStepChunk, h0]
  · have h0F : u64Eq lineNo 0 = false := Bool.eq_false_iff.mpr h0
    by_cases hge : u64Lt endLine startLine = true
    · simp [linesStepChunk, h0F, hge]
    · have hgeF : u64Lt endLine startLine = false := Bool.eq_false_iff.mpr hge
      by_cases h1 : u64Lt endLine lineNo = true
      · simp [linesStepChunk, h0F, hgeF, h1]
      · have h1F : u64Lt endLine lineNo = false := Bool.eq_false_iff.mpr h1
        unfold linesStepChunk
        simp only [h0F, hgeF, h1F, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        simpa [linesStepChunk, hgeF] using
          linesStepRev_append startLine endLine lineNo hgeF [] c1 c2

/-- **End-to-end 2-chunk streaming `ix-lines` equivalence:** streaming `c1` then `c2`
produces the exact same bytes as `linesAll startLine endLine (c1 ++ c2)`. -/
theorem linesAll_append (startLine endLine : UInt64) (c1 c2 : List UInt8) :
    let (out1, lineNo1) := linesStepChunk startLine endLine 1 c1
    let (out2, _) := linesStepChunk startLine endLine lineNo1 c2
    out1 ++ out2 = linesAll startLine endLine (c1 ++ c2) := by
  have h := congrArg Prod.fst (linesStepChunk_append startLine endLine 1 c1 c2)
  exact h

/-! ### Reference Model (`allLines`, `sliceLines`) & Exact Functional Specification -/

private def splitLinesAux (lineRev : List UInt8) : List UInt8 → List (List UInt8)
  | [] =>
    match lineRev with
    | [] => []
    | _ :: _ => [revAcc [] lineRev]
  | b :: rest =>
    let lineRev' := b :: lineRev
    if isNewlineByte b then
      revAcc [] lineRev' :: splitLinesAux [] rest
    else
      splitLinesAux lineRev' rest

/-- Chronological list of all logical lines in `bs` (each `\n`-terminated line plus any
non-empty trailing partial line without `\n`). -/
def allLines (bs : List UInt8) : List (List UInt8) :=
  splitLinesAux [] bs

/-- 1-indexed inclusive slice `[startLine, endLine]` of a chronological list of lines
(`startLine ≥ 1`): empty whenever `endLine < startLine`, otherwise drops the first
`startLine - 1` lines and takes `endLine + 1 - startLine` lines. -/
def sliceLines {α : Type} (startLine endLine : Nat) (lines : List α) : List α :=
  if endLine < startLine then []
  else (lines.drop (startLine - 1)).take (endLine + 1 - startLine)

private theorem splitLinesAux_flatten (lineRev bs : List UInt8) :
    (splitLinesAux lineRev bs).flatten = lineRev.reverse ++ bs := by
  induction bs generalizing lineRev with
  | nil =>
    cases lineRev <;> simp [splitLinesAux, revAcc_eq]
  | cons b rest ih =>
    unfold splitLinesAux
    split
    · rw [List.flatten_cons, ih [], revAcc_eq]
      simp [List.reverse_cons, List.append_assoc]
    · rw [ih (b :: lineRev)]
      simp [List.reverse_cons, List.append_assoc]

/-- `allLines` is a lossless partition of the input byte stream. -/
theorem allLines_flatten (bs : List UInt8) :
    (allLines bs).flatten = bs := by
  simpa [allLines] using splitLinesAux_flatten [] bs

private def filterRangeNat {α : Type} (s e : Nat) : Nat → List α → List α
  | _, [] => []
  | k, x :: xs =>
    if e < k then []
    else if k < s then filterRangeNat s e (k + 1) xs
    else x :: filterRangeNat s e (k + 1) xs

private theorem filterRangeNat_past_end {α : Type} (s e k : Nat) (xs : List α)
    (h : e < k) : filterRangeNat s e k xs = [] := by
  cases xs <;> simp [filterRangeNat, h]

private theorem filterRangeNat_eq {α : Type} (s e k : Nat) (xs : List α) :
    filterRangeNat s e k xs =
      if e < max s k then []
      else (xs.drop (s - k)).take (e + 1 - max s k) := by
  induction xs generalizing k with
  | nil =>
    simp [filterRangeNat]
  | cons x rest ih =>
    unfold filterRangeNat
    by_cases hek : e < k
    · have hmax : e < max s k := Nat.lt_of_lt_of_le hek (Nat.le_max_right s k)
      simp [hek, hmax]
    · simp only [hek, ↓reduceIte]
      by_cases hks : k < s
      · simp only [hks, ↓reduceIte]
        rw [ih (k + 1)]
        have hmax1 : max s k = s := Nat.max_eq_left (Nat.le_of_lt hks)
        have hmax2 : max s (k + 1) = s := Nat.max_eq_left hks
        have hsub : s - k = (s - (k + 1)) + 1 := by omega
        rw [hmax1, hmax2, hsub, List.drop_succ_cons]
      · simp only [hks, ↓reduceIte]
        have hmax1 : max s k = k := Nat.max_eq_right (Nat.le_of_not_lt hks)
        have hsub0 : s - k = 0 := by omega
        rw [hmax1, hsub0, List.drop_zero, ih (k + 1)]
        simp only [hek, ↓reduceIte]
        by_cases hek1 : e < k + 1
        · have hmax2 : e < max s (k + 1) := Nat.lt_of_lt_of_le hek1 (Nat.le_max_right s (k + 1))
          have htake1 : e + 1 - k = 1 := by omega
          simp only [hmax2, ↓reduceIte, htake1]
          rfl
        · have hmax2 : max s (k + 1) = k + 1 := Nat.max_eq_right (by omega)
          have hsub1 : s - (k + 1) = 0 := by omega
          have htakeS : e + 1 - k = (e + 1 - (k + 1)) + 1 := by omega
          rw [hmax2, hsub1, List.drop_zero, htakeS, List.take_succ_cons]
          simp only [hek1, ↓reduceIte]

private theorem filterRangeNat_splitLinesAux_lt_start (s e k : Nat) (hk : k < s)
    (l1 l2 chunk : List UInt8) :
    filterRangeNat s e k (splitLinesAux l1 chunk) =
      filterRangeNat s e k (splitLinesAux l2 chunk) := by
  induction chunk generalizing l1 l2 with
  | nil =>
    cases l1 <;> cases l2 <;> simp [splitLinesAux, filterRangeNat, hk]
  | cons b rest ih =>
    unfold splitLinesAux
    split
    · simp only [filterRangeNat, hk, ↓reduceIte]
    · exact ih (b :: l1) (b :: l2)

private theorem filterRangeNat_splitLinesAux_in_range (s e k : Nat)
    (hks : s ≤ k) (hke : k ≤ e) (lineRev chunk : List UInt8) :
    (filterRangeNat s e k (splitLinesAux lineRev chunk)).flatten =
      lineRev.reverse ++ (filterRangeNat s e k (splitLinesAux [] chunk)).flatten := by
  have hnotLt : ¬ (k < s) := Nat.not_lt.mpr hks
  have hnotGt : ¬ (e < k) := Nat.not_lt.mpr hke
  induction chunk generalizing lineRev with
  | nil =>
    cases lineRev with
    | nil => simp [splitLinesAux, filterRangeNat]
    | cons x xs =>
      simp [splitLinesAux, revAcc_eq, filterRangeNat, hnotLt, hnotGt]
  | cons b rest ih =>
    unfold splitLinesAux
    split
    · simp [filterRangeNat, hnotLt, hnotGt, revAcc_eq, List.reverse_cons, List.append_assoc]
    · rw [ih (b :: lineRev), ih [b]]
      simp [List.reverse_cons, List.append_assoc]

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    have hz : (a ^^^ a).toNat = 0 := by
      rw [UInt64.toNat_xor]
      apply Nat.eq_of_testBit_eq
      intro i; simp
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

private theorem linesStepRev_eq_filterRangeNat
    (startLine endLine lineNo : UInt64)
    (hs : startLine.toNat < 2 ^ 63)
    (he : endLine.toNat < 2 ^ 63)
    (hse : startLine.toNat ≤ endLine.toNat)
    (hkPos : 1 ≤ lineNo.toNat)
    (hk : lineNo.toNat ≤ endLine.toNat)
    (outRev chunk : List UInt8) :
    (linesStepRev startLine endLine lineNo outRev chunk).1 =
      outRev.reverse ++
        (filterRangeNat startLine.toNat endLine.toNat lineNo.toNat
          (splitLinesAux [] chunk)).flatten := by
  induction chunk generalizing lineNo outRev with
  | nil =>
    simp [linesStepRev, revAcc_eq, splitLinesAux, filterRangeNat]
  | cons b rest ih =>
    have hkLt : lineNo.toNat < 2 ^ 63 := by omega
    have h0F : u64Eq lineNo 0 = false := by
      rw [u64Eq_eq_decide]
      have hne : lineNo ≠ 0 := fun hz => by subst hz; simp at hkPos
      simp [hne]
    have h1F : u64Lt endLine lineNo = false := by
      rw [u64Lt_eq_decide he hkLt]
      exact decide_eq_false (by omega)
    have hnotGt : ¬ (endLine.toNat < lineNo.toNat) := by omega
    have h2 : u64Lt lineNo startLine = decide (lineNo.toNat < startLine.toNat) :=
      u64Lt_eq_decide hkLt hs
    by_cases hks : lineNo.toNat < startLine.toNat
    · have h2T : u64Lt lineNo startLine = true := by rw [h2]; exact decide_eq_true hks
      simp only [linesStepRev, h0F, h1F, h2T, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        splitLinesAux]
      by_cases hnl : isNewlineByte b = true
      · have hneE : lineNo ≠ endLine := fun hz => by
          have := congrArg UInt64.toNat hz; omega
        have heqF : u64Eq lineNo endLine = false := by
          rw [u64Eq_eq_decide]; exact decide_eq_false hneE
        have hIncNat : (lineNo + 1).toNat = lineNo.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hk'Pos : 1 ≤ (lineNo + 1).toNat := by omega
        have hk' : (lineNo + 1).toNat ≤ endLine.toNat := by omega
        have h1'F : u64Lt endLine (lineNo + 1) = false := by
          rw [u64Lt_eq_decide he (by omega)]; exact decide_eq_false (by omega)
        simp only [hnl, ↓reduceIte, heqF, h1'F, Bool.false_eq_true, filterRangeNat, hnotGt, hks]
        have hih := ih (lineNo + 1) hk'Pos hk' outRev
        rw [hIncNat] at hih
        exact hih
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        rw [filterRangeNat_splitLinesAux_lt_start startLine.toNat endLine.toNat lineNo.toNat
          hks [b] [] rest]
        exact ih lineNo hkPos hk outRev
    · have h2F : u64Lt lineNo startLine = false := by rw [h2]; exact decide_eq_false hks
      simp only [linesStepRev, h0F, h1F, h2F, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        splitLinesAux]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte, filterRangeNat, hnotGt, hks, List.flatten_cons, revAcc_eq,
          List.append_nil]
        by_cases heq : lineNo = endLine
        · have heqT : u64Eq lineNo endLine = true := by rw [heq]; exact u64Eq_refl endLine
          have hpast : endLine.toNat < lineNo.toNat + 1 := by rw [heq]; omega
          simp [heqT, filterRangeNat_past_end _ _ _ _ hpast]
        · have heqF : u64Eq lineNo endLine = false := by
            rw [u64Eq_eq_decide]; exact decide_eq_false heq
          have hltE : lineNo.toNat < endLine.toNat := by
            have hneNat : lineNo.toNat ≠ endLine.toNat := fun h => heq (UInt64.toNat_inj.mp h)
            omega
          have hIncNat : (lineNo + 1).toNat = lineNo.toNat + 1 := by
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hk'Pos : 1 ≤ (lineNo + 1).toNat := by omega
          have hk' : (lineNo + 1).toNat ≤ endLine.toNat := by omega
          have h1'F : u64Lt endLine (lineNo + 1) = false := by
            rw [u64Lt_eq_decide he (by omega)]; exact decide_eq_false (by omega)
          simp only [heqF, h1'F, Bool.false_eq_true, ↓reduceIte]
          have hih := ih (lineNo + 1) hk'Pos hk' (b :: outRev)
          rw [hIncNat] at hih
          simpa [List.reverse_cons, List.append_assoc] using hih
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        rw [filterRangeNat_splitLinesAux_in_range startLine.toNat endLine.toNat lineNo.toNat
          (Nat.le_of_not_lt hks) hk [b] rest]
        have hih := ih lineNo hkPos hk (b :: outRev)
        simpa [List.reverse_cons, List.append_assoc] using hih

/-- **Exact functional specification of `linesAll`:** for any 1-indexed bounds
`1 ≤ startLine < 2^63` and `endLine < 2^63`, streaming `linesAll startLine endLine bs`
produces the exact flattened bytes of `sliceLines startLine.toNat endLine.toNat (allLines bs)`. -/
theorem linesAll_eq_sliceLines (startLine endLine : UInt64) (bs : List UInt8)
    (hStartPos : 1 ≤ startLine.toNat)
    (hStartLt : startLine.toNat < 2 ^ 63)
    (hEndLt : endLine.toNat < 2 ^ 63) :
    linesAll startLine endLine bs =
      (sliceLines startLine.toNat endLine.toNat (allLines bs)).flatten := by
  by_cases hgt : endLine.toNat < startLine.toNat
  · rw [linesAll_gt_empty_of_lt startLine endLine bs hStartLt hEndLt hgt]
    simp [sliceLines, hgt]
  · have hse : startLine.toNat ≤ endLine.toNat := Nat.le_of_not_lt hgt
    have hgeF : u64Lt endLine startLine = false := by
      rw [u64Lt_eq_decide hEndLt hStartLt]; exact decide_eq_false hgt
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have h10F : u64Eq (1 : UInt64) 0 = false := rfl
    have he1F : u64Lt endLine 1 = false := by
      rw [u64Lt_eq_decide hEndLt (by decide), h1n]
      exact decide_eq_false (by omega)
    have h1pos : 1 ≤ (1 : UInt64).toNat := by omega
    have h1k : (1 : UInt64).toNat ≤ endLine.toNat := by omega
    have hstep := linesStepRev_eq_filterRangeNat startLine endLine 1 hStartLt hEndLt hse h1pos h1k [] bs
    simp only [List.reverse_nil, List.nil_append, h1n] at hstep
    have hflt : filterRangeNat startLine.toNat endLine.toNat 1 (allLines bs) =
        sliceLines startLine.toNat endLine.toNat (allLines bs) := by
      rw [filterRangeNat_eq]
      have hmax : max startLine.toNat 1 = startLine.toNat := Nat.max_eq_left hStartPos
      rw [hmax]
      rfl
    unfold linesAll linesStepChunk
    simp only [h10F, hgeF, he1F, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hstep]
    change (filterRangeNat startLine.toNat endLine.toNat 1 (allLines bs)).flatten =
      (sliceLines startLine.toNat endLine.toNat (allLines bs)).flatten
    rw [hflt]

/-- **End-to-end parsed-bounds specification:** directly bridges the executed startup parser
`parseLineBoundStr` in `runStreamLinesPair` to exact `sliceLines` equivalence without any
unchecked caller bounds. -/
theorem linesAll_eq_sliceLines_of_parsed (startStr endStr : String)
    (startLine endLine : UInt64) (bs : List UInt8)
    (hs : parseLineBoundStr startStr = some startLine)
    (he : parseLineBoundStr endStr = some endLine) :
    linesAll startLine endLine bs =
      (sliceLines startLine.toNat endLine.toNat (allLines bs)).flatten := by
  have ⟨hStartPos, hStartLt⟩ := parseLineBoundStr_bounds hs
  have ⟨_, hEndLt⟩ := parseLineBoundStr_bounds he
  exact linesAll_eq_sliceLines startLine endLine bs hStartPos hStartLt hEndLt

/-- **Contiguous slice property:** `linesAll startLine endLine bs` is always a contiguous
slice of `bs` (never invents, reorders, or modifies bytes). -/
theorem linesAll_isSlice (startLine endLine : UInt64) (bs : List UInt8)
    (hStartPos : 1 ≤ startLine.toNat)
    (hStartLt : startLine.toNat < 2 ^ 63)
    (hEndLt : endLine.toNat < 2 ^ 63) :
    ∃ pre suf, pre ++ linesAll startLine endLine bs ++ suf = bs := by
  rw [linesAll_eq_sliceLines startLine endLine bs hStartPos hStartLt hEndLt]
  unfold sliceLines
  by_cases hgt : endLine.toNat < startLine.toNat
  · refine ⟨[], bs, ?_⟩
    simp [hgt]
  · simp only [hgt, ↓reduceIte]
    let ls := allLines bs
    let d := startLine.toNat - 1
    let k := endLine.toNat + 1 - startLine.toNat
    refine ⟨(ls.take d).flatten, ((ls.drop d).drop k).flatten, ?_⟩
    rw [← List.flatten_append, ← List.flatten_append, List.append_assoc,
      List.take_append_drop, List.take_append_drop, allLines_flatten]

/-- **Length bound:** `linesAll startLine endLine bs` never exceeds the input byte length. -/
theorem linesAll_length_le (startLine endLine : UInt64) (bs : List UInt8) :
    (linesAll startLine endLine bs).length ≤ bs.length :=
  linesStepChunk_length_le startLine endLine 1 bs

/-- **Full-file pass-through:** requesting lines `1..endLine` when `endLine` is at least the
total number of logical lines in `bs` reproduces `bs` verbatim. -/
theorem linesAll_full_range (endLine : UInt64) (bs : List UInt8)
    (hEndLt : endLine.toNat < 2 ^ 63)
    (hGe : (allLines bs).length ≤ endLine.toNat) :
    linesAll 1 endLine bs = bs := by
  rw [linesAll_eq_sliceLines 1 endLine bs (by decide) (by decide) hEndLt]
  unfold sliceLines
  have h1n : (1 : UInt64).toNat = 1 := rfl
  rw [h1n]
  by_cases h0 : endLine.toNat < 1
  · have hlen0 : (allLines bs).length = 0 := by omega
    have hnil : allLines bs = [] := List.eq_nil_of_length_eq_zero hlen0
    have hbs : bs = [] := by rw [← allLines_flatten bs, hnil]; rfl
    simp [h0, hbs]
  · simp only [h0, ↓reduceIte, Nat.sub_self, List.drop_zero,
      show endLine.toNat + 1 - 1 = endLine.toNat by omega]
    rw [List.take_of_length_le hGe, allLines_flatten]

/-! ## 5. Pure-Ix Carry-Free Streaming Actor State Machine & Driver (`runStreamLinesPair`) -/

/-- State machine for `runStreamLinesPair` (`init` is nullary constructor tag 0; persistent
`waitIn` state is strictly O(1) words with zero cross-chunk carry buffer). -/
inductive LinesState where
  | init
  | waitIn      (startLine endLine lineNo outBytes outChunks : UInt64)
  | sendPending (startLine endLine lineNo : UInt64) (pending : List UInt8)
                (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **Carry-Free O(1)-State 1-Indexed Line-Range Extractor** actor driver
(`ix-lines`, `capStreamXformPair`):
- Starts on `okCfg (StreamConfig.pair startStr endStr) _`, validates both bounds via
  overflow-checked `parseLineBoundStr` (`1 ≤ n < 2^63`), and exits fail-closed with
  `errInval` (`22`) on non-`.pair` config, unparseable inputs, `0`, or decimal overflow `≥ 2^63`.
- `start > end` is a valid empty range: drains upstream cleanly with zero allocation and emits
  `StreamMsg.eof 0 0`.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Runs carry-free `linesStepChunk` across incoming chunks, slices output into `≤ maxChunkBytes`
  (4,093B) slabs via unbounded lazy `nextChunkSlice`, and immediately emits `StreamMsg.eof` on
  upstream `eof` (no carry flush needed).
- Once `u64Lt endLine lineNo` (past `endLine`), drains all remaining upstream chunks with zero
  allocation via `recv 0` until `StreamMsg.eof` or `StreamMsg.err`.
- Logs `tag=705 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on `StreamMsg.err`,
  and exits `32` (`EPIPE`) on downstream close. -/
def runStreamLinesPair (st : LinesState) (ev : StreamActorEvent) :
    StreamActorStep LinesState :=
  match st with
  | LinesState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pair startStr endStr) _ =>
      match parseLineBoundStr startStr, parseLineBoundStr endStr with
      | some startLine, some endLine =>
        StreamActorStep.recv 0 (LinesState.waitIn startLine endLine 1 0 0)
      | _, _ => StreamActorStep.exit errInval
    | _ => StreamActorStep.exit errInval
  | LinesState.waitIn startLine endLine lineNo outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        if u64Eq lineNo 0 || u64Lt endLine lineNo || u64Lt endLine startLine then
          StreamActorStep.recv 0
            (LinesState.waitIn startLine endLine lineNo outBytes outChunks)
        else
          let (outList, lineNo') :=
            linesStepChunk startLine endLine lineNo data.data.toList
          match outList with
          | [] =>
            StreamActorStep.recv 0
              (LinesState.waitIn startLine endLine lineNo' outBytes outChunks)
          | _ :: _ =>
            let (first, rest) := nextChunkSlice outList
            let n := byteArrayLenU64 first
            StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
              (LinesState.sendPending startLine endLine lineNo' rest
                (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (LinesState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (LinesState.afterErr e)
    | _ => StreamActorStep.exit 32
  | LinesState.sendPending startLine endLine lineNo pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0
          (LinesState.waitIn startLine endLine lineNo outBytes outChunks)
      | _ :: _ =>
        let (nextChunk, rest) := nextChunkSlice pending
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (LinesState.sendPending startLine endLine lineNo rest
            (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | LinesState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 705 outBytes outChunks (LinesState.done 0)
    | _ => StreamActorStep.exit 32
  | LinesState.afterErr e =>
    StreamActorStep.log 709 e 0 (LinesState.done e)
  | LinesState.done code =>
    StreamActorStep.exit code

/-- Fail-closed startup: invalid / `0` / overflowed `startStr` exits immediately with
`errInval` (`22`). -/
theorem runStreamLinesPair_invalid_start (startStr endStr : String) (info : UInt64)
    (h : parseLineBoundStr startStr = none) :
    runStreamLinesPair LinesState.init
      (StreamActorEvent.okCfg (StreamConfig.pair startStr endStr) info) =
    StreamActorStep.exit errInval := by
  simp [runStreamLinesPair, h]

/-- Fail-closed startup: invalid / `0` / overflowed `endStr` exits immediately with
`errInval` (`22`). -/
theorem runStreamLinesPair_invalid_end (startStr endStr : String) (info : UInt64)
    (h : parseLineBoundStr endStr = none) :
    runStreamLinesPair LinesState.init
      (StreamActorEvent.okCfg (StreamConfig.pair startStr endStr) info) =
    StreamActorStep.exit errInval := by
  cases hs : parseLineBoundStr startStr <;> simp [runStreamLinesPair, hs, h]

/-- Fail-closed startup: non-`.pair` `StreamConfig` (`.file`, `.pattern`) or `init` event
exits immediately with `errInval` (`22`). -/
theorem runStreamLinesPair_non_pair_cfg (s : String) (info : UInt64) :
    runStreamLinesPair LinesState.init (StreamActorEvent.okCfg (StreamConfig.file s) info) =
      StreamActorStep.exit errInval ∧
    runStreamLinesPair LinesState.init (StreamActorEvent.okCfg (StreamConfig.pattern s) info) =
      StreamActorStep.exit errInval ∧
    runStreamLinesPair LinesState.init StreamActorEvent.init =
      StreamActorStep.exit errInval :=
  ⟨rfl, rfl, rfl⟩

/-- Zero-allocation upstream drain at absorbing sentinel `lineNo = 0`: once `endLine` is
finished (including `endLine = 2^63 - 1`), `runStreamLinesPair` drains remaining chunks via
`recv 0` with zero allocation. -/
theorem runStreamLinesPair_drain_done
    (startLine endLine outBytes outChunks seq info : UInt64) (data : ByteArray) :
    runStreamLinesPair (LinesState.waitIn startLine endLine 0 outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
    StreamActorStep.recv 0
      (LinesState.waitIn startLine endLine 0 outBytes outChunks) := by
  have h0 : u64Eq 0 0 = true := rfl
  simp [runStreamLinesPair, h0]

/-- Zero-allocation upstream drain past `endLine`: whenever `u64Lt endLine lineNo = true`,
`runStreamLinesPair` drains incoming `StreamMsg.chunk` immediately via `recv 0` with unchanged
`(lineNo, outBytes, outChunks)` without scanning or emitting bytes. -/
theorem runStreamLinesPair_drain_past_end
    (startLine endLine lineNo outBytes outChunks seq info : UInt64) (data : ByteArray)
    (h : u64Lt endLine lineNo = true) :
    runStreamLinesPair (LinesState.waitIn startLine endLine lineNo outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
    StreamActorStep.recv 0
      (LinesState.waitIn startLine endLine lineNo outBytes outChunks) := by
  simp [runStreamLinesPair, h]

/-- Zero-allocation upstream drain on empty range (`startLine > endLine`): whenever
`u64Lt endLine startLine = true`, `runStreamLinesPair` drains incoming `StreamMsg.chunk`
immediately via `recv 0` with unchanged `(lineNo, outBytes, outChunks)`. -/
theorem runStreamLinesPair_drain_gt
    (startLine endLine lineNo outBytes outChunks seq info : UInt64) (data : ByteArray)
    (h : u64Lt endLine startLine = true) :
    runStreamLinesPair (LinesState.waitIn startLine endLine lineNo outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
    StreamActorStep.recv 0
      (LinesState.waitIn startLine endLine lineNo outBytes outChunks) := by
  simp [runStreamLinesPair, h]

/-- **Bounded non-empty chunk invariant on the executed `runStreamLinesPair`:** every
`StreamMsg.chunk seq data` emitted by `runStreamLinesPair` satisfies
`1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4,093` bytes). -/
theorem runStreamLinesPair_chunk_bounded (st : LinesState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : LinesState)
    (h : runStreamLinesPair st ev =
      StreamActorStep.sendFrozen ch (StreamMsg.chunk seq data) next) :
    1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat := by
  have hCapPos : 0 < maxChunkBytes.toNat := by decide
  have hSliceBounds : ∀ (b : UInt8) (bs : List UInt8),
      1 ≤ (nextChunkSlice (b :: bs)).1.size ∧
      (nextChunkSlice (b :: bs)).1.size ≤ maxChunkBytes.toNat := by
    intro b bs
    refine ⟨?_, nextChunkSlice_size_le (b :: bs)⟩
    have hsz : (nextChunkSlice (b :: bs)).1.size =
        (splitBytesSlice maxChunkBytes (b :: bs)).1.length := by
      simp [nextChunkSlice, ByteArray.size]
    rw [hsz]
    have hne := splitBytesSlice_fst_ne_nil maxChunkBytes hCapPos (b :: bs) (by simp)
    cases hhd : (splitBytesSlice maxChunkBytes (b :: bs)).1 with
    | nil => exact absurd hhd hne
    | cons _ _ => simp
  cases st with
  | init =>
    cases ev with
    | okCfg cfg _ =>
      cases cfg with
      | pair s e =>
        dsimp only [runStreamLinesPair] at h
        cases hs : parseLineBoundStr s <;> cases he : parseLineBoundStr e <;> simp [hs, he] at h
      | _ => simp [runStreamLinesPair] at h
    | _ => simp [runStreamLinesPair] at h
  | waitIn startLine endLine lineNo outBytes outChunks =>
    cases ev with
    | okObj msg _ =>
      cases msg with
      | chunk _ inData =>
        dsimp only [runStreamLinesPair] at h
        by_cases hdrain : (u64Eq lineNo 0 || u64Lt endLine lineNo || u64Lt endLine startLine) = true
        · simp [hdrain] at h
        · simp only [hdrain, Bool.false_eq_true, ↓reduceIte] at h
          cases hout : (linesStepChunk startLine endLine lineNo inData.data.toList).1 with
          | nil => simp [hout] at h
          | cons b bs =>
            simp only [hout] at h
            injection h with _ hmsg _
            injection hmsg with _ hdata
            subst hdata
            exact hSliceBounds b bs
      | eof _ _ => simp [runStreamLinesPair] at h
      | err _ => simp [runStreamLinesPair] at h
    | _ => simp [runStreamLinesPair] at h
  | sendPending startLine endLine lineNo pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamLinesPair] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamLinesPair] at h
  | afterEof _ _ => cases ev <;> simp [runStreamLinesPair] at h
  | afterErr _ => simp [runStreamLinesPair] at h
  | done _ => simp [runStreamLinesPair] at h

end IxOS.Util.Lines
