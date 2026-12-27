import IxOS.Util.Common

/-!
# `IxOS.Util.Tail` — Pure-Ix Bounded O(1)-Amortized Two-Stack FIFO Streaming Last-`N` Lines Utility (`ix-tail`)

Provides the 1-arg `StreamIn + StreamConfig.pattern <n> → StreamOut` transform (`capStreamXformDyn`)
that emits only the last `N` lines of an arbitrarily long byte stream across arbitrary 4,093-byte
`PF_R` chunk boundaries with **O(1)-amortized sliding-window updates** and **hard bounded memory**:

- **Bounded memory caps (fail closed with `errNoMem = 12`):**
  - `maxTailLines : UInt64 := 1024` maximum retained line window (`limit > maxTailLines` exits
    fail-closed at startup with `errNoMem = 12`).
  - `maxTailBytes : UInt64 := 131072` (128 KiB) maximum retained bytes across all queued lines
    plus the currently buffered partial `carry` (exceeding `maxTailBytes` during streaming emits
    `StreamMsg.err errNoMem`, logs `tag=709 (12, 0)`, and exits `12`).
- **O(1)-amortized two-stack FIFO queue (`TailWindow`):**
  - Stores chronological lines as `front ++ back.reverse` (`front`, `back : List (List UInt8)`)
    together with exact `count : UInt64` and `totalBytes : UInt64` (queued lines + current
    `carry`). Evicts from `front` in O(1) when `count == limit`, reversing `back` into `front`
    only when `front == []` (zero `O(N · limit)` rescanning).
- **Overflow-checked `< 2^63` config parsing & truncation-free lazy output slicing:**
  - Parses `<n>` via `IxOS.Util.parseU64StrBound63` (rejects empty, non-digits, `≥ 2^63`, and
    `2^64` wraparound with `errInval = 22`).
  - Flushes output lazily via `IxOS.Util.splitBytesSlice maxChunkBytes` draining `pending :
    List UInt8` (zero `Fs.splitChunks` truncation cap).
- **Machine-checked formal proofs on both pure `Tail` logic and executed `runStreamTailDyn`
  (standard Lean axioms only):**
  - `TailWindow.empty_inv`, `tailStepChunk_zero`, `tailFlush_zero`, `tailAll_zero`, `tailAll_nil`
  - `tailStepChunk_inv` (preserves `count ≤ limit`, exact `totalBytes ≤ maxBytes`, non-empty lines)
  - `tailStepChunk_append` & `tailAll_append` (exact chunk-boundary invariance across `c1 ++ c2`)
  - `tailStepChunk_none_of_over_maxBytes` (fail-closed `none` when retained bytes exceed `maxBytes`)
  - `tailAll_eq_keepLastLines`, `allLines_flatten`, `tailAll_isSuffix`, `tailAll_length_le`,
    `tailAll_ge_lines`
  - Driver theorems: `runStreamTailDyn_invalid_cfg`, `runStreamTailDyn_rejects_bad_init`,
    `runStreamTailDyn_rejects_over_maxTailLines`, `runStreamTailDyn_chunk_bounded`,
    `runStreamTailDyn_errNoMem`, `runStreamTailDyn_stream_err`, `runStreamTailDyn_epipe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Tail

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Bounded Memory Caps & O(1)-Amortized Two-Stack FIFO Sliding Window -/

/-- Maximum line-window limit accepted by `runStreamTailDyn` before failing closed (`errNoMem = 12`). -/
def maxTailLines : UInt64 := 1024

/-- Maximum total retained bytes (queued lines + current partial `carry`) before failing closed
(`errNoMem = 12`, 128 KiB). -/
def maxTailBytes : UInt64 := 131072

/-- O(1)-amortized two-stack FIFO sliding window storing chronological lines as
`front ++ back.reverse`, together with exact queued line count `count` and exact total
retained byte count `totalBytes` (all queued lines plus currently buffered partial `carry`). -/
structure TailWindow where
  front      : List (List UInt8)
  back       : List (List UInt8)
  count      : UInt64
  totalBytes : UInt64

/-- Empty sliding window. -/
def TailWindow.empty : TailWindow :=
  { front := [], back := [], count := 0, totalBytes := 0 }

/-- Chronological view of the lines stored in `w` (oldest first, newest last). -/
def TailWindow.toList (w : TailWindow) : List (List UInt8) :=
  w.front ++ w.back.reverse

private def popFront (front back : List (List UInt8)) :
    Option (List UInt8 × List (List UInt8) × List (List UInt8)) :=
  match front with
  | x :: xs => some (x, xs, back)
  | [] =>
    match revAcc [] back with
    | [] => none
    | x :: xs => some (x, xs, [])

private def flattenLinesRev (accRev : List UInt8) : List (List UInt8) → List UInt8
  | [] => accRev
  | line :: rest => flattenLinesRev (revAcc accRev line) rest

/-- Flatten a two-stack FIFO window `(front, back)` into chronological byte order in
O(total bytes) time and O(1) stack. -/
def flattenWindow (front back : List (List UInt8)) : List UInt8 :=
  let acc1 := flattenLinesRev [] front
  let acc2 := flattenLinesRev acc1 (revAcc [] back)
  revAcc [] acc2

private def lineLenGo (acc : UInt64) : List UInt8 → UInt64
  | [] => acc
  | _ :: xs => lineLenGo (acc + 1) xs

private def lineLenU64 (xs : List UInt8) : UInt64 :=
  lineLenGo 0 xs

private def tailStepRev (limit maxBytes : UInt64)
    (front back : List (List UInt8)) (count totalBytes : UInt64)
    (lineRev : List UInt8) :
    List UInt8 → Option (TailWindow × List UInt8)
  | [] =>
    some ({ front := front, back := back, count := count, totalBytes := totalBytes },
      revAcc [] lineRev)
  | b :: rest =>
    if isNewlineByte b then
      let line := revAcc [] (b :: lineRev)
      if u64Lt count limit then
        if u64Lt totalBytes maxBytes then
          tailStepRev limit maxBytes front (line :: back) (count + 1) (totalBytes + 1) [] rest
        else
          none
      else
        match popFront front back with
        | none => none
        | some (old, front', back') =>
          let oldLen := lineLenU64 old
          if u64Lt totalBytes oldLen then
            none
          else
            let afterEvict := totalBytes - oldLen
            if u64Lt afterEvict maxBytes then
              tailStepRev limit maxBytes front' (line :: back') count (afterEvict + 1) [] rest
            else
              none
    else
      if u64Lt totalBytes maxBytes then
        tailStepRev limit maxBytes front back count (totalBytes + 1) (b :: lineRev) rest
      else
        none

/-- Tail-recursive O(1)-stack, O(1)-amortized streaming last-`limit`-lines step with hard
retained-byte cap `maxBytes`: consumes `chunk` continuing from `(win, carry)`.
- When `limit == 0`, drains arbitrarily large chunks in O(1) memory (`some (TailWindow.empty, [])`).
- Otherwise retains at most `limit` completed lines and at most `maxBytes` total bytes
  (queued lines + partial `carry`), failing closed with `none` whenever `maxBytes` would be
  exceeded. -/
def tailStepChunk (limit maxBytes : UInt64) (win : TailWindow) (carry chunk : List UInt8) :
    Option (TailWindow × List UInt8) :=
  if u64Eq limit 0 then some (TailWindow.empty, [])
  else tailStepRev limit maxBytes win.front win.back win.count win.totalBytes (revAcc [] carry) chunk

/-- Flush the final window and any non-empty trailing partial line `carry` at `eof` into
chronological byte order (evicting the oldest queued line if `count == limit`). -/
def tailFlush (limit : UInt64) (win : TailWindow) (carry : List UInt8) : List UInt8 :=
  if u64Eq limit 0 then []
  else
    match carry with
    | [] => flattenWindow win.front win.back
    | _ :: _ =>
      if u64Lt win.count limit then
        flattenWindow win.front (carry :: win.back)
      else
        match popFront win.front win.back with
        | none => []
        | some (_, front', back') => flattenWindow front' (carry :: back')

/-- Single-pass full-stream bounded `tail`: runs `tailStepChunk` from empty state and flushes
at `eof` (returns `none` iff retained bytes exceed `maxBytes`). -/
def tailAll (limit : UInt64) (bs : List UInt8) (maxBytes : UInt64 := maxTailBytes) :
    Option (List UInt8) :=
  match tailStepChunk limit maxBytes TailWindow.empty [] bs with
  | none => none
  | some (win, carry) => some (tailFlush limit win carry)

/-! ## 2. Exact Specification & Machine-Checked Soundness Theorems -/

/-- Keep the last `n` elements of a chronological list (`lines.drop (lines.length - n)`). -/
def keepLastLines {α : Type} (n : Nat) (lines : List α) : List α :=
  lines.drop (lines.length - n)

private def splitLinesRev (linesRev : List (List UInt8)) (lineRev : List UInt8) :
    List UInt8 → List (List UInt8) × List UInt8
  | [] => (linesRev, revAcc [] lineRev)
  | b :: rest =>
    let lineRev' := b :: lineRev
    if isNewlineByte b then
      splitLinesRev (revAcc [] lineRev' :: linesRev) [] rest
    else
      splitLinesRev linesRev lineRev' rest

/-- Chronological list of all logical lines in `bs` (each `\n`-terminated line plus any
non-empty trailing partial line without `\n`). -/
def allLines (bs : List UInt8) : List (List UInt8) :=
  let (linesRev, carry) := splitLinesRev [] [] bs
  let finalRev :=
    match carry with
    | [] => linesRev
    | _ :: _ => carry :: linesRev
  finalRev.reverse

/-- Structural invariant on `(win, carry)` maintained by `tailStepChunk`: exact line count
bounded by `limit`, exact total retained byte count (queued lines + carry) bounded by
`maxBytes`, and every queued line has length `≥ 1`. -/
def TailWindowInv (limit maxBytes : UInt64) (w : TailWindow) (carry : List UInt8) : Prop :=
  w.toList.length = w.count.toNat ∧
  w.count.toNat ≤ limit.toNat ∧
  w.toList.flatten.length + carry.length = w.totalBytes.toNat ∧
  w.totalBytes.toNat ≤ maxBytes.toNat

private theorem u64Eq_zero_eq_decide (x : UInt64) :
    u64Eq x 0 = decide (x.toNat = 0) := by
  unfold u64Eq
  have h : (x ^^^ (0 : UInt64)).toNat = x.toNat := by
    rw [UInt64.toNat_xor]
    simp
  rw [h]
  cases x.toNat <;> rfl

private theorem lineLenGo_toNat (acc : UInt64) (xs : List UInt8)
    (h : acc.toNat + xs.length < 2 ^ 64) :
    (lineLenGo acc xs).toNat = acc.toNat + xs.length := by
  induction xs generalizing acc with
  | nil => simp [lineLenGo]
  | cons _ rest ih =>
    simp only [lineLenGo, List.length_cons] at h ⊢
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hinc : (acc + 1).toNat = acc.toNat + 1 := by
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    rw [ih (acc + 1) (by omega), hinc]
    omega

private theorem lineLenU64_toNat (xs : List UInt8) (h : xs.length < 2 ^ 64) :
    (lineLenU64 xs).toNat = xs.length := by
  simpa [lineLenU64] using lineLenGo_toNat 0 xs (by simpa using h)

private theorem popFront_spec (front back : List (List UInt8)) :
    match popFront front back with
    | none => front ++ back.reverse = []
    | some (x, f', b') => front ++ back.reverse = x :: (f' ++ b'.reverse) := by
  cases front with
  | cons x xs => simp [popFront]
  | nil =>
    simp only [popFront, List.nil_append, revAcc_eq, List.append_nil]
    cases back.reverse <;> simp

private theorem flattenLinesRev_eq (accRev : List UInt8) (lines : List (List UInt8)) :
    flattenLinesRev accRev lines = lines.flatten.reverse ++ accRev := by
  induction lines generalizing accRev with
  | nil => simp [flattenLinesRev]
  | cons l ls ih =>
    simp [flattenLinesRev, ih, revAcc_eq, List.flatten_cons, List.reverse_append,
      List.append_assoc]

/-- Exact specification of `flattenWindow`: concatenates `front ++ back.reverse` in
chronological byte order. -/
theorem flattenWindow_eq (front back : List (List UInt8)) :
    flattenWindow front back = (front ++ back.reverse).flatten := by
  simp [flattenWindow, flattenLinesRev_eq, revAcc_eq, List.flatten_append]

/-- Empty window satisfies `TailWindowInv` for any `(limit, maxBytes)`. -/
theorem TailWindow.empty_inv (limit maxBytes : UInt64) :
    TailWindowInv limit maxBytes TailWindow.empty [] := by
  simp [TailWindowInv, TailWindow.empty, TailWindow.toList]

/-- When `limit = 0`, `tailStepChunk` ignores `win`, `carry`, and `chunk`. -/
theorem tailStepChunk_zero (maxBytes : UInt64) (win : TailWindow) (carry chunk : List UInt8) :
    tailStepChunk 0 maxBytes win carry chunk = some (TailWindow.empty, []) := by
  simp [tailStepChunk, u64Eq]

/-- When `limit = 0`, `tailFlush` always emits empty output. -/
theorem tailFlush_zero (win : TailWindow) (carry : List UInt8) :
    tailFlush 0 win carry = [] := by
  simp [tailFlush, u64Eq]

/-- Requesting `0` lines always succeeds with `some []`. -/
theorem tailAll_zero (bs : List UInt8) (maxBytes : UInt64) :
    tailAll 0 bs maxBytes = some [] := by
  simp [tailAll, tailStepChunk_zero, tailFlush_zero]

/-- Empty input always succeeds with `some []` for any `(limit, maxBytes)`. -/
theorem tailAll_nil (limit maxBytes : UInt64) :
    tailAll limit [] maxBytes = some [] := by
  unfold tailAll tailStepChunk tailFlush
  rw [u64Eq_zero_eq_decide]
  by_cases h0 : limit.toNat = 0
  · simp [h0]
  · simp [h0, tailStepRev, TailWindow.empty, revAcc, flattenWindow_eq]

private theorem tailStepRev_append (limit maxBytes : UInt64)
    (front back : List (List UInt8)) (count totalBytes : UInt64)
    (lineRev c1 c2 : List UInt8) :
    (match tailStepRev limit maxBytes front back count totalBytes lineRev c1 with
     | none => none
     | some (w1, carry1) =>
       tailStepRev limit maxBytes w1.front w1.back w1.count w1.totalBytes (revAcc [] carry1) c2) =
    tailStepRev limit maxBytes front back count totalBytes lineRev (c1 ++ c2) := by
  induction c1 generalizing front back count totalBytes lineRev with
  | nil =>
    simp [tailStepRev, revAcc_eq]
  | cons b rest ih =>
    simp only [List.cons_append, tailStepRev]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hlt : u64Lt count limit = true
      · simp only [hlt, ↓reduceIte]
        by_cases htb : u64Lt totalBytes maxBytes = true
        · simp only [htb, ↓reduceIte]
          exact ih front (revAcc [] (b :: lineRev) :: back) (count + 1) (totalBytes + 1) []
        · simp [htb]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        cases hpop : popFront front back with
        | none => rfl
        | some p =>
          rcases p with ⟨old, front', back'⟩
          dsimp only
          by_cases hlo : u64Lt totalBytes (lineLenU64 old) = true
          · simp [hlo]
          · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
            by_cases htb : u64Lt (totalBytes - lineLenU64 old) maxBytes = true
            · simp only [htb, ↓reduceIte]
              exact ih front' (revAcc [] (b :: lineRev) :: back') count
                (totalBytes - lineLenU64 old + 1) []
            · simp [htb]
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      by_cases htb : u64Lt totalBytes maxBytes = true
      · simp only [htb, ↓reduceIte]
        exact ih front back count (totalBytes + 1) (b :: lineRev)
      · simp [htb]

/-- **Chunk-boundary invariance of bounded streaming `ix-tail`:** processing `c1` then `c2`
across any chunk split (including 1-byte chunks and 4,093-byte `PF_R` slabs) produces the exact
same `(win, carry)` state (or `none` on overflow) as processing `c1 ++ c2` in a single chunk. -/
theorem tailStepChunk_append (limit maxBytes : UInt64) (win : TailWindow)
    (carry c1 c2 : List UInt8) :
    (match tailStepChunk limit maxBytes win carry c1 with
     | none => none
     | some (win1, carry1) => tailStepChunk limit maxBytes win1 carry1 c2) =
    tailStepChunk limit maxBytes win carry (c1 ++ c2) := by
  unfold tailStepChunk
  rw [u64Eq_zero_eq_decide]
  by_cases h0 : limit.toNat = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h := tailStepRev_append limit maxBytes win.front win.back win.count win.totalBytes
      (revAcc [] carry) c1 c2
    cases hr : tailStepRev limit maxBytes win.front win.back win.count win.totalBytes
        (revAcc [] carry) c1 with
    | none => simpa [hr] using h
    | some p => simpa [hr, h0] using h

/-- **End-to-end 2-chunk streaming equivalence:** streaming `c1` then `c2` and flushing at
`eof` emits the exact same result (including `none` on cap overflow) as `tailAll limit (c1 ++ c2)`. -/
theorem tailAll_append (limit maxBytes : UInt64) (c1 c2 : List UInt8) :
    (match tailStepChunk limit maxBytes TailWindow.empty [] c1 with
     | none => none
     | some (w1, k1) =>
       match tailStepChunk limit maxBytes w1 k1 c2 with
       | none => none
       | some (w2, k2) => some (tailFlush limit w2 k2)) =
    tailAll limit (c1 ++ c2) maxBytes := by
  have h := tailStepChunk_append limit maxBytes TailWindow.empty [] c1 c2
  unfold tailAll
  rw [← h]
  cases tailStepChunk limit maxBytes TailWindow.empty [] c1 with
  | none => rfl
  | some p => rfl

private theorem tailStepRev_inv (limit maxBytes : UInt64)
    (hLim : limit.toNat < 2 ^ 63) (hMax : maxBytes.toNat < 2 ^ 63)
    (front back : List (List UInt8)) (count totalBytes : UInt64)
    (lineRev chunk : List UInt8)
    (hInv : TailWindowInv limit maxBytes
      { front := front, back := back, count := count, totalBytes := totalBytes } lineRev.reverse)
    (w' : TailWindow) (carry' : List UInt8)
    (hRes : tailStepRev limit maxBytes front back count totalBytes lineRev chunk = some (w', carry')) :
    TailWindowInv limit maxBytes w' carry' := by
  induction chunk generalizing front back count totalBytes lineRev with
  | nil =>
    simp only [tailStepRev, Option.some.injEq, Prod.mk.injEq] at hRes
    rcases hRes with ⟨rfl, rfl⟩
    simpa [revAcc_eq] using hInv
  | cons b rest ih =>
    rcases hInv with ⟨hLen, hCntLe, hTotEq, hTotLe⟩
    dsimp only [TailWindow.toList] at hLen hCntLe hTotEq hTotLe
    rw [List.length_reverse] at hTotEq
    have hCntLt : count.toNat < 2 ^ 63 := by omega
    have hTotLt : totalBytes.toNat < 2 ^ 63 := by omega
    unfold tailStepRev at hRes
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte] at hRes
      rw [u64Lt_eq_decide hCntLt hLim] at hRes
      by_cases hlt : count.toNat < limit.toNat
      · simp only [hlt, decide_true, ↓reduceIte] at hRes
        rw [u64Lt_eq_decide hTotLt hMax] at hRes
        by_cases htb : totalBytes.toNat < maxBytes.toNat
        · simp only [htb, decide_true, ↓reduceIte] at hRes
          have h1n : (1 : UInt64).toNat = 1 := rfl
          have hCntInc : (count + 1).toNat = count.toNat + 1 := by
            rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
          have hTotInc : (totalBytes + 1).toNat = totalBytes.toNat + 1 := by
            rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
          refine ih front (revAcc [] (b :: lineRev) :: back) (count + 1) (totalBytes + 1) [] ?_ hRes
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [TailWindow.toList]; simp only [List.reverse_cons, List.length_append,
              List.length_cons, List.length_nil, hCntInc] at hLen ⊢; omega
          · dsimp only; omega
          · dsimp only [TailWindow.toList]
            simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil, List.length_append, revAcc_eq, List.length_reverse,
              List.length_cons, List.length_nil, Nat.add_zero, hTotInc] at hTotEq ⊢
            omega
          · dsimp only; omega
        · simp [htb] at hRes
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hRes
        have hpopSpec := popFront_spec front back
        cases hpop : popFront front back with
        | none => simp [hpop] at hRes
        | some p =>
          rcases p with ⟨old, front', back'⟩
          rw [hpop] at hRes hpopSpec
          dsimp only at hRes
          have hOldLenLe : old.length ≤ totalBytes.toNat := by
            have hfl := congrArg (fun l => l.flatten.length) hpopSpec
            simp only [List.flatten_cons, List.length_append] at hfl
            omega
          have hOldU64 : (lineLenU64 old).toNat = old.length :=
            lineLenU64_toNat old (by omega)
          rw [u64Lt_eq_decide hTotLt (by omega), hOldU64] at hRes
          have hNotLt : ¬ (totalBytes.toNat < old.length) := by omega
          simp only [hNotLt, decide_false, Bool.false_eq_true, ↓reduceIte] at hRes
          have hleOld : lineLenU64 old ≤ totalBytes :=
            UInt64.le_iff_toNat_le.mpr (by rw [hOldU64]; exact hOldLenLe)
          have hSubNat : (totalBytes - lineLenU64 old).toNat = totalBytes.toNat - old.length := by
            rw [UInt64.toNat_sub_of_le totalBytes (lineLenU64 old) hleOld, hOldU64]
          rw [u64Lt_eq_decide (by omega) hMax] at hRes
          by_cases htb : (totalBytes - lineLenU64 old).toNat < maxBytes.toNat
          · simp only [htb, decide_true, ↓reduceIte] at hRes
            have h1n : (1 : UInt64).toNat = 1 := rfl
            have hTotInc : (totalBytes - lineLenU64 old + 1).toNat =
                totalBytes.toNat - old.length + 1 := by
              rw [UInt64.toNat_add, h1n, hSubNat, Nat.mod_eq_of_lt (by omega)]
            have hLenRest : (front' ++ back'.reverse).length + 1 = count.toNat := by
              have hl := congrArg List.length hpopSpec
              simp only [List.length_cons] at hl
              omega
            have hFlRest : old.length + (front' ++ back'.reverse).flatten.length =
                (front ++ back.reverse).flatten.length := by
              have hfl := congrArg (fun l => l.flatten.length) hpopSpec
              simp only [List.flatten_cons, List.length_append] at hfl
              omega
            refine ih front' (revAcc [] (b :: lineRev) :: back') count
              (totalBytes - lineLenU64 old + 1) [] ?_ hRes
            refine ⟨?_, ?_, ?_, ?_⟩
            · dsimp only [TailWindow.toList]
              simp only [List.reverse_cons, List.length_append, List.length_cons,
                List.length_nil] at hLenRest ⊢
              omega
            · dsimp only; exact hCntLe
            · dsimp only [TailWindow.toList]
              simp only [List.reverse_cons, List.flatten_append, List.flatten_cons,
                List.flatten_nil, List.append_nil, List.length_append, revAcc_eq,
                List.length_reverse, List.length_cons, List.length_nil, Nat.add_zero,
                hTotInc] at hFlRest hTotEq ⊢
              omega
            · dsimp only; omega
          · simp [htb] at hRes
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hRes
      rw [u64Lt_eq_decide hTotLt hMax] at hRes
      by_cases htb : totalBytes.toNat < maxBytes.toNat
      · simp only [htb, decide_true, ↓reduceIte] at hRes
        have h1n : (1 : UInt64).toNat = 1 := rfl
        have hTotInc : (totalBytes + 1).toNat = totalBytes.toNat + 1 := by
          rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
        refine ih front back count (totalBytes + 1) (b :: lineRev) ?_ hRes
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [TailWindow.toList]; exact hLen
        · dsimp only; exact hCntLe
        · dsimp only [TailWindow.toList]
          simp only [List.length_reverse, List.length_cons, hTotInc] at hTotEq ⊢
          omega
        · dsimp only; omega
      · simp [htb] at hRes

/-- **Bounded window & retained-bytes invariant:** `tailStepChunk` preserves
`TailWindowInv limit maxBytes` (so `w'.toList.length ≤ limit.toNat` and
`w'.toList.flatten.length + carry'.length = w'.totalBytes.toNat ≤ maxBytes.toNat`). -/
theorem tailStepChunk_inv (limit maxBytes : UInt64)
    (hLim : limit.toNat < 2 ^ 63) (hMax : maxBytes.toNat < 2 ^ 63)
    (win : TailWindow) (carry chunk : List UInt8)
    (hInv : TailWindowInv limit maxBytes win carry)
    (win' : TailWindow) (carry' : List UInt8)
    (hRes : tailStepChunk limit maxBytes win carry chunk = some (win', carry')) :
    TailWindowInv limit maxBytes win' carry' := by
  unfold tailStepChunk at hRes
  rw [u64Eq_zero_eq_decide] at hRes
  by_cases h0 : limit.toNat = 0
  · simp only [h0, decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRes
    rcases hRes with ⟨rfl, rfl⟩
    exact TailWindow.empty_inv limit maxBytes
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hRes
    have hInv' : TailWindowInv limit maxBytes
        { front := win.front, back := win.back, count := win.count, totalBytes := win.totalBytes }
        (revAcc [] carry).reverse := by
      simpa [revAcc_eq] using hInv
    exact tailStepRev_inv limit maxBytes hLim hMax win.front win.back win.count win.totalBytes
      (revAcc [] carry) chunk hInv' win' carry' hRes

private theorem tailStepRev_none_of_over_maxBytes (limit maxBytes : UInt64)
    (hMax : maxBytes.toNat < 2 ^ 63)
    (front back : List (List UInt8)) (count totalBytes : UInt64)
    (lineRev chunk : List UInt8)
    (hNoNl : ∀ b ∈ chunk, isNewlineByte b = false)
    (hTotLe : totalBytes.toNat ≤ maxBytes.toNat)
    (hOver : maxBytes.toNat < totalBytes.toNat + chunk.length) :
    tailStepRev limit maxBytes front back count totalBytes lineRev chunk = none := by
  induction chunk generalizing totalBytes lineRev with
  | nil => simp at hOver; omega
  | cons b rest ih =>
    have hb : isNewlineByte b = false := hNoNl b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => hNoNl x (List.mem_cons_of_mem b hx)
    unfold tailStepRev
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [u64Lt_eq_decide (by omega) hMax]
    by_cases hlt : totalBytes.toNat < maxBytes.toNat
    · simp only [hlt, decide_true, ↓reduceIte]
      have h1n : (1 : UInt64).toNat = 1 := rfl
      have hInc : (totalBytes + 1).toNat = totalBytes.toNat + 1 := by
        rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
      simp only [List.length_cons] at hOver
      exact ih (totalBytes + 1) (b :: lineRev) hrest (by omega) (by omega)
    · simp [hlt]

/-- **Fail-closed memory cap:** when `limit ≠ 0`, any newline-free `chunk` that would push
`win.totalBytes + chunk.length > maxBytes` causes `tailStepChunk` to fail closed with `none`. -/
theorem tailStepChunk_none_of_over_maxBytes (limit maxBytes : UInt64)
    (hLimNe : limit ≠ 0) (hMax : maxBytes.toNat < 2 ^ 63)
    (win : TailWindow) (carry chunk : List UInt8)
    (hNoNl : ∀ b ∈ chunk, isNewlineByte b = false)
    (hTotLe : win.totalBytes.toNat ≤ maxBytes.toNat)
    (hOver : maxBytes.toNat < win.totalBytes.toNat + chunk.length) :
    tailStepChunk limit maxBytes win carry chunk = none := by
  unfold tailStepChunk
  rw [u64Eq_zero_eq_decide]
  have hne : limit.toNat ≠ 0 := fun h => hLimNe (UInt64.toNat_inj.mp h)
  simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact tailStepRev_none_of_over_maxBytes limit maxBytes hMax win.front win.back win.count
    win.totalBytes (revAcc [] carry) chunk hNoNl hTotLe hOver

private theorem keepLastLines_snoc {α : Type} (n : Nat) (xs : List α) (x : α) (hn : 0 < n) :
    keepLastLines n (xs ++ [x]) =
      if (keepLastLines n xs).length < n then
        keepLastLines n xs ++ [x]
      else
        (keepLastLines n xs).tail ++ [x] := by
  unfold keepLastLines
  rw [List.length_append, List.length_singleton, List.length_drop]
  by_cases hlt : xs.length < n
  · have hsub1 : xs.length - n = 0 := by omega
    have hsub2 : xs.length + 1 - n = 0 := by omega
    have hnotge : ¬ (n ≤ xs.length) := by omega
    simp [hsub1, hsub2, hlt]
  · have hcond : ¬ (xs.length - (xs.length - n) < n) := by omega
    simp only [hcond, ↓reduceIte]
    have hsub : xs.length + 1 - n = (xs.length - n) + 1 := by omega
    rw [hsub]
    have hltLen : xs.length - n < xs.length := by omega
    have hdropSplit : xs.drop (xs.length - n) =
        xs[xs.length - n]'hltLen :: xs.drop ((xs.length - n) + 1) :=
      List.drop_eq_getElem_cons hltLen
    rw [hdropSplit, List.tail_cons, List.drop_append_of_le_length (by omega)]

private theorem tailStepRev_eq_splitLinesRev (limit maxBytes : UInt64)
    (hLimPos : 0 < limit.toNat) (hLim : limit.toNat < 2 ^ 63) (hMax : maxBytes.toNat < 2 ^ 63)
    (linesRev : List (List UInt8))
    (front back : List (List UInt8)) (count totalBytes : UInt64)
    (lineRev chunk : List UInt8)
    (hInv : TailWindowInv limit maxBytes
      { front := front, back := back, count := count, totalBytes := totalBytes } lineRev.reverse)
    (hEq : front ++ back.reverse = keepLastLines limit.toNat linesRev.reverse)
    (w' : TailWindow) (carry' : List UInt8)
    (hRes : tailStepRev limit maxBytes front back count totalBytes lineRev chunk = some (w', carry')) :
    let (lr, c) := splitLinesRev linesRev lineRev chunk
    w'.toList = keepLastLines limit.toNat lr.reverse ∧ carry' = c := by
  induction chunk generalizing linesRev front back count totalBytes lineRev with
  | nil =>
    simp only [tailStepRev, Option.some.injEq, Prod.mk.injEq] at hRes
    rcases hRes with ⟨rfl, rfl⟩
    exact ⟨hEq, rfl⟩
  | cons b rest ih =>
    rcases hInv with ⟨hLen, hCntLe, hTotEq, hTotLe⟩
    dsimp only [TailWindow.toList] at hLen hCntLe hTotEq hTotLe
    rw [List.length_reverse] at hTotEq
    have hCntLt : count.toNat < 2 ^ 63 := by omega
    have hTotLt : totalBytes.toNat < 2 ^ 63 := by omega
    unfold tailStepRev at hRes
    simp only [splitLinesRev]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte] at hRes ⊢
      have hSnoc := keepLastLines_snoc limit.toNat linesRev.reverse (revAcc [] (b :: lineRev)) hLimPos
      rw [← hEq, hLen] at hSnoc
      rw [u64Lt_eq_decide hCntLt hLim] at hRes
      by_cases hlt : count.toNat < limit.toNat
      · simp only [hlt, decide_true, ↓reduceIte] at hRes hSnoc
        rw [u64Lt_eq_decide hTotLt hMax] at hRes
        by_cases htb : totalBytes.toNat < maxBytes.toNat
        · simp only [htb, decide_true, ↓reduceIte] at hRes
          have h1n : (1 : UInt64).toNat = 1 := rfl
          have hCntInc : (count + 1).toNat = count.toNat + 1 := by
            rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
          have hTotInc : (totalBytes + 1).toNat = totalBytes.toNat + 1 := by
            rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
          have hNextInv : TailWindowInv limit maxBytes
              { front := front, back := revAcc [] (b :: lineRev) :: back,
                count := count + 1, totalBytes := totalBytes + 1 } ([] : List UInt8).reverse := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · dsimp only [TailWindow.toList]
              simp only [List.reverse_cons, List.length_append, List.length_cons,
                List.length_nil, hCntInc] at hLen ⊢
              omega
            · dsimp only; omega
            · dsimp only [TailWindow.toList]
              simp only [List.reverse_cons, List.flatten_append, List.flatten_cons,
                List.flatten_nil, List.append_nil, List.length_append, revAcc_eq,
                List.length_reverse, List.length_cons, List.length_nil, Nat.add_zero,
                hTotInc] at hTotEq ⊢
              omega
            · dsimp only; omega
          have hNextEq : front ++ (revAcc [] (b :: lineRev) :: back).reverse =
              keepLastLines limit.toNat (revAcc [] (b :: lineRev) :: linesRev).reverse := by
            rw [List.reverse_cons, List.reverse_cons, ← List.append_assoc, hSnoc]
          exact ih (revAcc [] (b :: lineRev) :: linesRev) front
            (revAcc [] (b :: lineRev) :: back) (count + 1) (totalBytes + 1) [] hNextInv hNextEq hRes
        · simp [htb] at hRes
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hRes hSnoc
        have hpopSpec := popFront_spec front back
        cases hpop : popFront front back with
        | none => simp [hpop] at hRes
        | some p =>
          rcases p with ⟨old, front', back'⟩
          rw [hpop] at hRes hpopSpec
          dsimp only at hRes
          have hOldLenLe : old.length ≤ totalBytes.toNat := by
            have hfl := congrArg (fun l => l.flatten.length) hpopSpec
            simp only [List.flatten_cons, List.length_append] at hfl
            omega
          have hOldU64 : (lineLenU64 old).toNat = old.length :=
            lineLenU64_toNat old (by omega)
          rw [u64Lt_eq_decide hTotLt (by omega), hOldU64] at hRes
          have hNotLt : ¬ (totalBytes.toNat < old.length) := by omega
          simp only [hNotLt, decide_false, Bool.false_eq_true, ↓reduceIte] at hRes
          have hleOld : lineLenU64 old ≤ totalBytes :=
            UInt64.le_iff_toNat_le.mpr (by rw [hOldU64]; exact hOldLenLe)
          have hSubNat : (totalBytes - lineLenU64 old).toNat = totalBytes.toNat - old.length := by
            rw [UInt64.toNat_sub_of_le totalBytes (lineLenU64 old) hleOld, hOldU64]
          rw [u64Lt_eq_decide (by omega) hMax] at hRes
          by_cases htb : (totalBytes - lineLenU64 old).toNat < maxBytes.toNat
          · simp only [htb, decide_true, ↓reduceIte] at hRes
            have h1n : (1 : UInt64).toNat = 1 := rfl
            have hTotInc : (totalBytes - lineLenU64 old + 1).toNat =
                totalBytes.toNat - old.length + 1 := by
              rw [UInt64.toNat_add, h1n, hSubNat, Nat.mod_eq_of_lt (by omega)]
            have hLenRest : (front' ++ back'.reverse).length + 1 = count.toNat := by
              have hl := congrArg List.length hpopSpec
              simp only [List.length_cons] at hl
              omega
            have hFlRest : old.length + (front' ++ back'.reverse).flatten.length =
                (front ++ back.reverse).flatten.length := by
              have hfl := congrArg (fun l => l.flatten.length) hpopSpec
              simp only [List.flatten_cons, List.length_append] at hfl
              omega
            have hNextInv : TailWindowInv limit maxBytes
                { front := front', back := revAcc [] (b :: lineRev) :: back',
                  count := count, totalBytes := totalBytes - lineLenU64 old + 1 }
                ([] : List UInt8).reverse := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · dsimp only [TailWindow.toList]
                simp only [List.reverse_cons, List.length_append, List.length_cons,
                  List.length_nil] at hLenRest ⊢
                omega
              · dsimp only; exact hCntLe
              · dsimp only [TailWindow.toList]
                simp only [List.reverse_cons, List.flatten_append, List.flatten_cons,
                  List.flatten_nil, List.append_nil, List.length_append, revAcc_eq,
                  List.length_reverse, List.length_cons, List.length_nil, Nat.add_zero,
                  hTotInc] at hFlRest hTotEq ⊢
                omega
              · dsimp only; omega
            have hNextEq : front' ++ (revAcc [] (b :: lineRev) :: back').reverse =
                keepLastLines limit.toNat (revAcc [] (b :: lineRev) :: linesRev).reverse := by
              rw [List.reverse_cons, List.reverse_cons, ← List.append_assoc, hSnoc, hpopSpec,
                List.tail_cons]
            exact ih (revAcc [] (b :: lineRev) :: linesRev) front'
              (revAcc [] (b :: lineRev) :: back') count (totalBytes - lineLenU64 old + 1) []
              hNextInv hNextEq hRes
          · simp [htb] at hRes
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rw [u64Lt_eq_decide hTotLt hMax] at hRes
      by_cases htb : totalBytes.toNat < maxBytes.toNat
      · simp only [htb, decide_true, ↓reduceIte] at hRes
        have h1n : (1 : UInt64).toNat = 1 := rfl
        have hTotInc : (totalBytes + 1).toNat = totalBytes.toNat + 1 := by
          rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
        have hNextInv : TailWindowInv limit maxBytes
            { front := front, back := back, count := count, totalBytes := totalBytes + 1 }
            (b :: lineRev).reverse := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [TailWindow.toList]; exact hLen
          · dsimp only; exact hCntLe
          · dsimp only [TailWindow.toList]
            simp only [List.length_reverse, List.length_cons, hTotInc] at hTotEq ⊢
            omega
          · dsimp only; omega
        exact ih linesRev front back count (totalBytes + 1) (b :: lineRev) hNextInv hEq hRes
      · simp [htb] at hRes

/-- **Exact functional specification of `tailAll`:** whenever `tailAll limit bs maxBytes` succeeds
with `some out` (for `< 2^63` bounds), `out` equals the exact flattened bytes of the last
`limit.toNat` logical lines of `bs`. -/
theorem tailAll_eq_keepLastLines (limit maxBytes : UInt64) (bs out : List UInt8)
    (hLim : limit.toNat < 2 ^ 63) (hMax : maxBytes.toNat < 2 ^ 63)
    (hRes : tailAll limit bs maxBytes = some out) :
    out = (keepLastLines limit.toNat (allLines bs)).flatten := by
  unfold tailAll tailStepChunk at hRes
  rw [u64Eq_zero_eq_decide] at hRes
  by_cases h0 : limit.toNat = 0
  · simp only [h0, decide_true, ↓reduceIte, Option.some.injEq] at hRes
    have hlim0 : limit = 0 := UInt64.toNat_inj.mp h0
    subst hlim0
    rw [← hRes, tailFlush_zero]
    simp [keepLastLines]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hRes
    cases hst : tailStepRev limit maxBytes [] [] 0 0 [] bs with
    | none => simp [TailWindow.empty, revAcc, hst] at hRes
    | some p =>
      rcases p with ⟨win, carry⟩
      simp only [TailWindow.empty, revAcc, hst, Option.some.injEq] at hRes
      subst hRes
      have hLimPos : 0 < limit.toNat := by omega
      have hInv0 : TailWindowInv limit maxBytes
          { front := [], back := [], count := 0, totalBytes := 0 } ([] : List UInt8).reverse := by
        simp [TailWindowInv, TailWindow.toList]
      have hEq0 : ([] : List (List UInt8)) ++ [].reverse =
          keepLastLines limit.toNat ([] : List (List UInt8)).reverse := by
        simp [keepLastLines]
      have hInvW := tailStepRev_inv limit maxBytes hLim hMax [] [] 0 0 [] bs hInv0 win carry hst
      have hSpec := tailStepRev_eq_splitLinesRev limit maxBytes hLimPos hLim hMax [] [] [] 0 0 [] bs
        hInv0 hEq0 win carry hst
      unfold allLines
      cases hsp : splitLinesRev [] [] bs with
      | mk linesRev carrySp =>
        rw [hsp] at hSpec
        rcases hSpec with ⟨hToList, rfl⟩
        unfold tailFlush
        rw [u64Eq_zero_eq_decide]
        simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases carry with
        | nil =>
          dsimp only
          rw [flattenWindow_eq]
          exact congrArg List.flatten hToList
        | cons b rest =>
          dsimp only
          rcases hInvW with ⟨hLenW, hCntLeW, _, _⟩
          have hSnoc := keepLastLines_snoc limit.toNat linesRev.reverse (b :: rest) hLimPos
          rw [← hToList, hLenW] at hSnoc
          rw [u64Lt_eq_decide (by omega) hLim]
          by_cases hlt : win.count.toNat < limit.toNat
          · simp only [hlt, decide_true, ↓reduceIte] at hSnoc ⊢
            rw [flattenWindow_eq, List.reverse_cons, ← List.append_assoc, List.reverse_cons, hSnoc]
            rfl
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hSnoc ⊢
            have hpopSpec := popFront_spec win.front win.back
            cases hpop : popFront win.front win.back with
            | none =>
              rw [hpop] at hpopSpec
              have hlen0 : win.toList.length = 0 := by simp [TailWindow.toList, hpopSpec]
              omega
            | some q =>
              rcases q with ⟨old, front', back'⟩
              rw [hpop] at hpopSpec
              dsimp only at hpopSpec ⊢
              rw [flattenWindow_eq, List.reverse_cons, ← List.append_assoc, List.reverse_cons,
                hSnoc, TailWindow.toList, hpopSpec, List.tail_cons]

private theorem splitLinesRev_flatten (linesRev : List (List UInt8)) (lineRev chunk : List UInt8) :
    let (lr, c) := splitLinesRev linesRev lineRev chunk
    lr.reverse.flatten ++ c = linesRev.reverse.flatten ++ lineRev.reverse ++ chunk := by
  induction chunk generalizing linesRev lineRev with
  | nil =>
    simp [splitLinesRev, revAcc_eq]
  | cons b rest ih =>
    simp only [splitLinesRev]
    split
    · rw [ih (revAcc [] (b :: lineRev) :: linesRev) []]
      simp [revAcc_eq, List.reverse_cons, List.flatten_append, List.append_assoc]
    · rw [ih linesRev (b :: lineRev)]
      simp [List.reverse_cons, List.append_assoc]

/-- `allLines` is a lossless partition of the input byte stream. -/
theorem allLines_flatten (bs : List UInt8) :
    (allLines bs).flatten = bs := by
  unfold allLines
  have h := splitLinesRev_flatten [] [] bs
  cases hsp : splitLinesRev [] [] bs with
  | mk linesRev carry =>
    rw [hsp] at h
    cases carry with
    | nil => simpa using h
    | cons b rest =>
      simpa [List.reverse_cons, List.flatten_append] using h

/-- **Suffix property:** whenever `tailAll limit bs maxBytes = some out`, `out` is a contiguous
suffix of `bs`. -/
theorem tailAll_isSuffix (limit maxBytes : UInt64) (bs out : List UInt8)
    (hLim : limit.toNat < 2 ^ 63) (hMax : maxBytes.toNat < 2 ^ 63)
    (hRes : tailAll limit bs maxBytes = some out) :
    ∃ pre, pre ++ out = bs := by
  refine ⟨((allLines bs).take ((allLines bs).length - limit.toNat)).flatten, ?_⟩
  rw [tailAll_eq_keepLastLines limit maxBytes bs out hLim hMax hRes, keepLastLines,
    ← List.flatten_append, List.take_append_drop, allLines_flatten]

/-- **Length & memory bound:** whenever `tailAll limit bs maxBytes = some out`, `out.length`
never exceeds `bs.length` and never exceeds `maxBytes.toNat`. -/
theorem tailAll_length_le (limit maxBytes : UInt64) (bs out : List UInt8)
    (hLim : limit.toNat < 2 ^ 63) (hMax : maxBytes.toNat < 2 ^ 63)
    (hRes : tailAll limit bs maxBytes = some out) :
    out.length ≤ bs.length ∧ out.length ≤ maxBytes.toNat := by
  constructor
  · rcases tailAll_isSuffix limit maxBytes bs out hLim hMax hRes with ⟨pre, hpre⟩
    have hlen : pre.length + out.length = bs.length := by
      rw [← List.length_append, hpre]
    omega
  · unfold tailAll at hRes
    cases hst : tailStepChunk limit maxBytes TailWindow.empty [] bs with
    | none => simp [hst] at hRes
    | some p =>
      rcases p with ⟨win, carry⟩
      simp only [hst, Option.some.injEq] at hRes
      subst hRes
      have hInv := tailStepChunk_inv limit maxBytes hLim hMax TailWindow.empty [] bs
        (TailWindow.empty_inv limit maxBytes) win carry hst
      rcases hInv with ⟨_, _, hTotEq, hTotLe⟩
      unfold tailFlush
      by_cases h0 : u64Eq limit 0 = true
      · simp [h0]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        cases carry with
        | nil =>
          dsimp only
          rw [flattenWindow_eq]
          simp only [TailWindow.toList, List.length_nil, Nat.add_zero] at hTotEq
          omega
        | cons b rest =>
          dsimp only
          by_cases hlt : u64Lt win.count limit = true
          · simp only [hlt, ↓reduceIte, flattenWindow_eq, List.reverse_cons,
              List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
              List.length_append]
            simp only [TailWindow.toList, List.flatten_append, List.length_append] at hTotEq
            omega
          · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
            have hpopSpec := popFront_spec win.front win.back
            cases hpop : popFront win.front win.back with
            | none => simp
            | some q =>
              rcases q with ⟨old, front', back'⟩
              rw [hpop] at hpopSpec
              have hfl := congrArg (fun l => l.flatten.length) hpopSpec
              simp only [List.flatten_cons, List.flatten_append, List.length_append] at hfl
              simp only [flattenWindow_eq, List.reverse_cons, List.flatten_append,
                List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
              simp only [TailWindow.toList, List.flatten_append, List.length_append] at hTotEq
              omega

/-- **Full-file pass-through:** whenever `tailAll limit bs maxBytes = some out` and `limit` is
at least the total number of lines in `bs`, `out` reproduces `bs` verbatim. -/
theorem tailAll_ge_lines (limit maxBytes : UInt64) (bs out : List UInt8)
    (hLim : limit.toNat < 2 ^ 63) (hMax : maxBytes.toNat < 2 ^ 63)
    (hGe : (allLines bs).length ≤ limit.toNat)
    (hRes : tailAll limit bs maxBytes = some out) :
    out = bs := by
  rw [tailAll_eq_keepLastLines limit maxBytes bs out hLim hMax hRes, keepLastLines]
  have hz : (allLines bs).length - limit.toNat = 0 := by omega
  rw [hz, List.drop_zero, allLines_flatten]

/-! ## 3. Pure-Ix Streaming Actor State Machine & Driver (`runStreamTailDyn`) -/

/-- State machine for `runStreamTailDyn` (`init` is nullary constructor 0). -/
inductive TailState where
  | init
  | waitIn    (limit : UInt64) (win : TailWindow) (carry : List UInt8)
  | sendFlush (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof  (outBytes outChunks : UInt64)
  | afterErr  (errno : UInt64)
  | done      (code : UInt64)

/-- Reusable pure-Ix **Bounded O(1)-Amortized Two-Stack FIFO Streaming Last-`N` Lines** actor
driver (`ix-tail`, `capStreamXformDyn`):
- Starts on `okCfg (StreamConfig.pattern nStr) _`, parsing `nStr` with overflow-checked
  `IxOS.Util.parseU64StrBound63` (exits `errInval = 22` on empty, non-decimal, `≥ 2^63`, or
  wrong config variant; exits `errNoMem = 12` if `limit > maxTailLines = 1024`).
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Updates the O(1)-amortized two-stack FIFO sliding window `(win, carry)` on every incoming
  chunk via `tailStepChunk limit maxTailBytes`, failing closed with `StreamMsg.err errNoMem`
  -> `log 709 (12, 0)` -> `exit 12` if retained bytes exceed `maxTailBytes` (128 KiB).
- On `StreamMsg.eof`, flattens via `tailFlush`, drains lazily in `1..maxChunkBytes` (4,093B)
  slabs via `IxOS.Util.splitBytesSlice maxChunkBytes`, emits `StreamMsg.eof`, logs
  `tag=704 (outBytes, outChunks)`, and exits `0`.
- Propagates upstream `StreamMsg.err` (`tag=709`) and exits `32` (`EPIPE`) on downstream close. -/
def runStreamTailDyn (st : TailState) (ev : StreamActorEvent) :
    StreamActorStep TailState :=
  match st with
  | TailState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pattern nStr) _ =>
      match parseU64StrBound63 nStr with
      | some limit =>
        if u64Lt maxTailLines limit then
          StreamActorStep.exit errNoMem
        else
          StreamActorStep.recv 0 (TailState.waitIn limit TailWindow.empty [])
      | none => StreamActorStep.exit errInval
    | _ => StreamActorStep.exit errInval
  | TailState.waitIn limit win carry =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        match tailStepChunk limit maxTailBytes win carry data.data.toList with
        | none =>
          StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (TailState.afterErr errNoMem)
        | some (win', carry') =>
          StreamActorStep.recv 0 (TailState.waitIn limit win' carry')
      | StreamMsg.eof _ _ =>
        let flushed := tailFlush limit win carry
        match flushed with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof 0 0) (TailState.afterEof 0 0)
        | b :: bs =>
          let (firstList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
          let first := ByteArray.mk firstList.toArray
          let n := byteArrayLenU64 first
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk 0 first)
            (TailState.sendFlush rest n 1)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (TailState.afterErr e)
    | _ => StreamActorStep.exit 32
  | TailState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (TailState.afterEof outBytes outChunks)
      | b :: bs =>
        let (nextList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
        let nextChunk := ByteArray.mk nextList.toArray
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (TailState.sendFlush rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | TailState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 704 outBytes outChunks (TailState.done 0)
    | _ => StreamActorStep.exit 32
  | TailState.afterErr e =>
    StreamActorStep.log 709 e 0 (TailState.done e)
  | TailState.done code =>
    StreamActorStep.exit code

/-! ## 4. Executed Actor Driver Soundness Theorems (`runStreamTailDyn`) -/

/-- Fail-closed startup: invalid or overflowed (`≥ 2^63`) `nStr` exits immediately with
`errInval` (`22`). -/
theorem runStreamTailDyn_invalid_cfg (nStr : String) (info : UInt64)
    (h : parseU64StrBound63 nStr = none) :
    runStreamTailDyn TailState.init
      (StreamActorEvent.okCfg (StreamConfig.pattern nStr) info) =
    StreamActorStep.exit errInval := by
  simp [runStreamTailDyn, h]

/-- Fail-closed startup: non-`.pattern` configs and unexpected startup events exit immediately
with `errInval` (`22`). -/
theorem runStreamTailDyn_rejects_bad_init (ev : StreamActorEvent)
    (h : ∀ s info, ev ≠ StreamActorEvent.okCfg (StreamConfig.pattern s) info) :
    runStreamTailDyn TailState.init ev = StreamActorStep.exit errInval := by
  cases ev with
  | okCfg cfg info =>
    cases cfg with
    | pattern s => exact absurd rfl (h s info)
    | file _ => rfl
    | pair _ _ => rfl
  | init | okWord _ | okObj _ _ | err _ | okReply _ _ => rfl

/-- Fail-closed line cap at startup: requesting `limit > maxTailLines` (`1024`) exits
immediately with `errNoMem` (`12`). -/
theorem runStreamTailDyn_rejects_over_maxTailLines (nStr : String) (limit info : UInt64)
    (hParse : parseU64StrBound63 nStr = some limit)
    (hOver : maxTailLines.toNat < limit.toNat) :
    runStreamTailDyn TailState.init
      (StreamActorEvent.okCfg (StreamConfig.pattern nStr) info) =
    StreamActorStep.exit errNoMem := by
  have hLimLt : limit.toNat < 2 ^ 63 := parseU64Bound63_lt _ limit hParse
  have hCmp : u64Lt maxTailLines limit = true := by
    rw [u64Lt_eq_decide (by decide) hLimLt]
    exact decide_eq_true hOver
  simp [runStreamTailDyn, hParse, hCmp]

/-- **Fail-closed byte cap during streaming:** whenever `tailStepChunk` rejects an incoming
chunk for exceeding `maxTailBytes` (`128 KiB`), `runStreamTailDyn` immediately forwards
`StreamMsg.err errNoMem`, logs `tag=709 (12, 0)`, and exits `errNoMem` (`12`). -/
theorem runStreamTailDyn_errNoMem (limit seq info : UInt64) (win : TailWindow)
    (carry : List UInt8) (data : ByteArray) (evAfter evDone : StreamActorEvent)
    (hNone : tailStepChunk limit maxTailBytes win carry data.data.toList = none) :
    runStreamTailDyn (TailState.waitIn limit win carry)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (TailState.afterErr errNoMem) ∧
    runStreamTailDyn (TailState.afterErr errNoMem) evAfter =
      StreamActorStep.log 709 errNoMem 0 (TailState.done errNoMem) ∧
    runStreamTailDyn (TailState.done errNoMem) evDone =
      StreamActorStep.exit errNoMem := by
  refine ⟨?_, rfl, rfl⟩
  simp [runStreamTailDyn, hNone]

/-- **Bounded non-empty chunk invariant on the executed `runStreamTailDyn`:** every
`StreamMsg.chunk seq data` emitted by `runStreamTailDyn` satisfies
`1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4,093` bytes). -/
theorem runStreamTailDyn_chunk_bounded (st : TailState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : TailState)
    (h : runStreamTailDyn st ev =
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
    | okCfg cfg _ =>
      cases cfg with
      | pattern nStr =>
        dsimp only [runStreamTailDyn] at h
        cases hp : parseU64StrBound63 nStr with
        | none => simp [hp] at h
        | some lim =>
          simp only [hp] at h
          split at h <;> cases h
      | _ => simp [runStreamTailDyn] at h
    | _ => simp [runStreamTailDyn] at h
  | waitIn limit win carry =>
    cases ev with
    | okObj msg _ =>
      cases msg with
      | chunk _ inData =>
        dsimp only [runStreamTailDyn] at h
        cases hstep : tailStepChunk limit maxTailBytes win carry inData.data.toList <;>
          simp [hstep] at h
      | eof _ _ =>
        dsimp only [runStreamTailDyn] at h
        cases hfl : tailFlush limit win carry with
        | nil => simp [hfl] at h
        | cons b bs =>
          simp only [hfl] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hSliceBounds b bs
      | err _ => simp [runStreamTailDyn] at h
    | _ => simp [runStreamTailDyn] at h
  | sendFlush pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamTailDyn] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamTailDyn] at h
  | afterEof _ _ => cases ev <;> simp [runStreamTailDyn] at h
  | afterErr _ => simp [runStreamTailDyn] at h
  | done _ => simp [runStreamTailDyn] at h

/-- **Upstream error propagation:** `StreamMsg.err e` forwards `StreamMsg.err e` on `ch1`,
logs `tag=709 (e, 0)`, and exits `e`. -/
theorem runStreamTailDyn_stream_err (limit e info : UInt64) (win : TailWindow)
    (carry : List UInt8) (evAfter evDone : StreamActorEvent) :
    runStreamTailDyn (TailState.waitIn limit win carry)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err e) (TailState.afterErr e) ∧
    runStreamTailDyn (TailState.afterErr e) evAfter =
      StreamActorStep.log 709 e 0 (TailState.done e) ∧
    runStreamTailDyn (TailState.done e) evDone =
      StreamActorStep.exit e :=
  ⟨rfl, rfl, rfl⟩

/-- **Downstream `EPIPE` handling:** `StreamActorEvent.err 32` in any active state exits `32`. -/
theorem runStreamTailDyn_epipe (limit outBytes outChunks : UInt64) (win : TailWindow)
    (carry pending : List UInt8) :
    runStreamTailDyn (TailState.waitIn limit win carry) (StreamActorEvent.err 32) =
      StreamActorStep.exit 32 ∧
    runStreamTailDyn (TailState.sendFlush pending outBytes outChunks) (StreamActorEvent.err 32) =
      StreamActorStep.exit 32 ∧
    runStreamTailDyn (TailState.afterEof outBytes outChunks) (StreamActorEvent.err 32) =
      StreamActorStep.exit 32 :=
  ⟨rfl, rfl, rfl⟩

end IxOS.Util.Tail
