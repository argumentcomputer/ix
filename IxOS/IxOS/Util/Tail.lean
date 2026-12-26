import IxOS.Util.Common

/-!
# `IxOS.Util.Tail` — Pure-Ix Chunk-Invariant Streaming Last-`N` Lines Utility (`ix-tail`)

Provides the 1-arg `StreamIn + StreamConfig.pattern <n> → StreamOut` transform (`capStreamXformDyn`)
that emits only the last `N` lines of an arbitrarily long byte stream across arbitrary 4,093-byte
`PF_R` chunk boundaries while maintaining a bounded sliding window of at most `N` lines:

- Pure tail-recursive O(1)-stack streaming primitives (`takeU64`, `pushWindow`, `flattenRevLines`,
  `tailStepChunk`, `tailFlush`, `tailAll`) using zero `NatLib` and branchless `IxOS.Fs.u64Eq`.
- Machine-checked soundness theorems (standard Lean axioms only):
  - `takeU64_eq_take`, `pushWindow_eq_take`, `pushWindow_length_le`, `flattenRevLines_eq`
  - `tailStepChunk_zero`, `tailFlush_zero`, `tailAll_zero`, `tailAll_nil`
  - `tailStepChunk_append` (chunk-boundary invariance across arbitrary `c1 ++ c2`)
  - `tailAll_append` (end-to-end 2-chunk streaming equivalence)
  - `tailWindow_length_le` (bounded sliding-window invariant `win.length ≤ n.toNat`)
  - `tailAll_eq_keepLastLines`, `allLines_flatten`, `tailAll_isSuffix`, `tailAll_length_le`,
    `tailAll_ge_lines` (exact functional specification against `allLines` & `keepLastLines`)
- Pure-Ix `StreamActorEvent` / `StreamActorStep` state machine (`TailState` with nullary `init` at
  constructor tag 0) and actor driver `runStreamTailDyn`:
  - Parses `<n>` via `IxOS.Util.parseU64Str` (fails closed with `errInval = 22` on invalid input).
  - Streams `PF_R` chunks updating `(win, carry)`; on `StreamMsg.eof`, flushes via `tailFlush`,
    splits output into `≤ 4,093B` chunks via `splitChunks`, emits chunks + `StreamMsg.eof`,
    logs `tag=704 (outBytes, outChunks)`, and exits `0`.
  - Propagates upstream `StreamMsg.err` (`tag=709`) and handles downstream `EPIPE` (exit `32`).
-/

set_option autoImplicit false

namespace IxOS.Util.Tail

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Pure `UInt64` Bounded Window & Streaming Line-Tail Primitives -/

private theorem u64Eq_zero_eq_decide (x : UInt64) :
    u64Eq x 0 = decide (x.toNat = 0) := by
  unfold u64Eq
  have h : (x ^^^ (0 : UInt64)).toNat = x.toNat := by
    rw [UInt64.toNat_xor]
    simp
  rw [h]
  cases x.toNat <;> rfl

private def takeU64Rev {α : Type} (rem : UInt64) (acc : List α) : List α → List α
  | [] => acc
  | x :: xs =>
    if u64Eq rem 0 then acc
    else takeU64Rev (rem - 1) (x :: acc) xs

/-- Tail-recursive O(1)-stack prefix take bounded by `UInt64` (zero `NatLib`). -/
def takeU64 {α : Type} (n : UInt64) (xs : List α) : List α :=
  revAcc [] (takeU64Rev n [] xs)

/-- Push a completed `line` onto the newest-first bounded sliding window `win` and trim to at
most `limit` lines (`win.reverse` is chronological order; O(1) stack, zero `NatLib`). -/
def pushWindow (limit : UInt64) (win : List (List UInt8)) (line : List UInt8) :
    List (List UInt8) :=
  takeU64 limit (line :: win)

private def flattenRevLinesGo (acc : List UInt8) : List (List UInt8) → List UInt8
  | [] => acc
  | line :: older => flattenRevLinesGo (listApp line acc) older

/-- Flatten a newest-first list of lines into chronological byte order in O(total bytes) time
and O(1) stack (`flattenRevLines [L2, L1] = L1 ++ L2`). -/
def flattenRevLines (winRev : List (List UInt8)) : List UInt8 :=
  flattenRevLinesGo [] winRev

private def tailStepRev (n : UInt64) (win : List (List UInt8)) (lineRev : List UInt8) :
    List UInt8 → List (List UInt8) × List UInt8
  | [] => (win, revAcc [] lineRev)
  | b :: rest =>
    let lineRev' := b :: lineRev
    if isNewlineByte b then
      let line := revAcc [] lineRev'
      let win' := pushWindow n win line
      tailStepRev n win' [] rest
    else
      tailStepRev n win lineRev' rest

/-- Tail-recursive O(1)-stack streaming last-`n`-lines step: consumes `chunk` continuing from
newest-first window `win` and partial-line `carry`, pushing every `\n`-terminated line through
`pushWindow n` so the window stays bounded to at most `n` lines across arbitrary chunk splits. -/
def tailStepChunk (n : UInt64) (win : List (List UInt8)) (carry chunk : List UInt8) :
    List (List UInt8) × List UInt8 :=
  if u64Eq n 0 then ([], [])
  else tailStepRev n win (revAcc [] carry) chunk

/-- Flush the final window and any non-empty trailing partial line `carry` at `eof`, trimming
to the last `n` lines and flattening them in chronological byte order. -/
def tailFlush (n : UInt64) (win : List (List UInt8)) (carry : List UInt8) : List UInt8 :=
  if u64Eq n 0 then []
  else
    let win' :=
      match carry with
      | [] => takeU64 n win
      | _ :: _ => pushWindow n win carry
    flattenRevLines win'

/-- Single-pass full-stream `tail`: runs `tailStepChunk` from empty state and flushes at `eof`. -/
def tailAll (n : UInt64) (bs : List UInt8) : List UInt8 :=
  let (win, carry) := tailStepChunk n [] [] bs
  tailFlush n win carry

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

private theorem takeU64Rev_eq {α : Type} (rem : UInt64) (acc xs : List α) :
    takeU64Rev rem acc xs = (xs.take rem.toNat).reverse ++ acc := by
  induction xs generalizing rem acc with
  | nil => simp [takeU64Rev]
  | cons x xs ih =>
    unfold takeU64Rev
    rw [u64Eq_zero_eq_decide]
    cases h : rem.toNat with
    | zero => simp
    | succ k =>
      have hsub : (rem - 1).toNat = k := by
        have hle : (1 : UInt64) ≤ rem :=
          UInt64.le_iff_toNat_le.mpr (by rw [h]; exact Nat.succ_le_succ (Nat.zero_le k))
        rw [UInt64.toNat_sub_of_le rem 1 hle]
        simp [h]
      simp only [Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih (rem - 1) (x :: acc), hsub]
      simp [List.reverse_cons, List.append_assoc]

/-- Exact specification of `takeU64`: equals `xs.take n.toNat` for every `n : UInt64`. -/
theorem takeU64_eq_take {α : Type} (n : UInt64) (xs : List α) :
    takeU64 n xs = xs.take n.toNat := by
  simp [takeU64, revAcc_eq, takeU64Rev_eq]

/-- Exact specification of `pushWindow`. -/
theorem pushWindow_eq_take (limit : UInt64) (win : List (List UInt8)) (line : List UInt8) :
    pushWindow limit win line = (line :: win).take limit.toNat :=
  takeU64_eq_take limit (line :: win)

/-- `pushWindow` always enforces the upper bound `≤ limit.toNat` on window length. -/
theorem pushWindow_length_le (limit : UInt64) (win : List (List UInt8)) (line : List UInt8) :
    (pushWindow limit win line).length ≤ limit.toNat := by
  rw [pushWindow_eq_take, List.length_take]
  exact Nat.min_le_left _ _

private theorem flattenRevLinesGo_eq (acc : List UInt8) (winRev : List (List UInt8)) :
    flattenRevLinesGo acc winRev = winRev.reverse.flatten ++ acc := by
  induction winRev generalizing acc with
  | nil => simp [flattenRevLinesGo]
  | cons line older ih =>
    simp [flattenRevLinesGo, ih, listApp_eq, List.reverse_cons, List.flatten_append,
      List.append_assoc]

/-- Exact specification of `flattenRevLines`: reverses newest-first lines into chronological
order and concatenates their bytes. -/
theorem flattenRevLines_eq (winRev : List (List UInt8)) :
    flattenRevLines winRev = winRev.reverse.flatten := by
  simp [flattenRevLines, flattenRevLinesGo_eq]

/-- When `n = 0`, `tailStepChunk` keeps the window and carry empty. -/
theorem tailStepChunk_zero (win : List (List UInt8)) (carry chunk : List UInt8) :
    tailStepChunk 0 win carry chunk = ([], []) := by
  simp [tailStepChunk, u64Eq]

/-- When `n = 0`, `tailFlush` always emits empty output. -/
theorem tailFlush_zero (win : List (List UInt8)) (carry : List UInt8) :
    tailFlush 0 win carry = [] := by
  simp [tailFlush, u64Eq]

/-- Requesting `0` lines always emits empty output. -/
theorem tailAll_zero (bs : List UInt8) :
    tailAll 0 bs = [] := by
  simp [tailAll, tailFlush, u64Eq]

/-- Empty input always emits empty output for any `n`. -/
theorem tailAll_nil (n : UInt64) :
    tailAll n [] = [] := by
  unfold tailAll tailStepChunk tailFlush
  rw [u64Eq_zero_eq_decide]
  by_cases h0 : n.toNat = 0
  · simp [h0]
  · simp [h0, tailStepRev, revAcc, takeU64_eq_take, flattenRevLines_eq]

private theorem tailStepRev_append (n : UInt64) (win : List (List UInt8))
    (lineRev c1 c2 : List UInt8) :
    let r1 := tailStepRev n win lineRev c1
    tailStepRev n r1.1 (revAcc [] r1.2) c2 = tailStepRev n win lineRev (c1 ++ c2) := by
  induction c1 generalizing win lineRev with
  | nil =>
    simp [tailStepRev, revAcc_eq]
  | cons b rest ih =>
    simp only [List.cons_append, tailStepRev]
    split
    · exact ih (pushWindow n win (revAcc [] (b :: lineRev))) []
    · exact ih win (b :: lineRev)

/-- **Chunk-boundary invariance of streaming `ix-tail`:** processing `c1` then `c2` across
any chunk split (such as 4,093-byte `PF_R` slabs) yields the exact same `(win, carry)` state
as processing `c1 ++ c2` in a single chunk. -/
theorem tailStepChunk_append (n : UInt64) (win : List (List UInt8)) (carry c1 c2 : List UInt8) :
    let (win1, carry1) := tailStepChunk n win carry c1
    tailStepChunk n win1 carry1 c2 = tailStepChunk n win carry (c1 ++ c2) := by
  unfold tailStepChunk
  rw [u64Eq_zero_eq_decide]
  by_cases h0 : n.toNat = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact tailStepRev_append n win (revAcc [] carry) c1 c2

/-- **End-to-end 2-chunk streaming equivalence:** streaming `c1` then `c2` and flushing at
`eof` emits the exact same bytes as `tailAll n (c1 ++ c2)`. -/
theorem tailAll_append (n : UInt64) (c1 c2 : List UInt8) :
    let (win1, carry1) := tailStepChunk n [] [] c1
    let (win2, carry2) := tailStepChunk n win1 carry1 c2
    tailFlush n win2 carry2 = tailAll n (c1 ++ c2) := by
  have h := tailStepChunk_append n [] [] c1 c2
  dsimp only [tailAll] at h ⊢
  rw [← h]

private theorem tailStepRev_length_le (n : UInt64) (win : List (List UInt8))
    (lineRev chunk : List UInt8) (hwin : win.length ≤ n.toNat) :
    (tailStepRev n win lineRev chunk).1.length ≤ n.toNat := by
  induction chunk generalizing win lineRev with
  | nil => exact hwin
  | cons b rest ih =>
    unfold tailStepRev
    split
    · exact ih (pushWindow n win (revAcc [] (b :: lineRev))) []
        (pushWindow_length_le n win (revAcc [] (b :: lineRev)))
    · exact ih win (b :: lineRev) hwin

/-- **Bounded sliding-window invariant:** `tailStepChunk` preserves `win.length ≤ n.toNat`
across every chunk. -/
theorem tailWindow_length_le (n : UInt64) (win : List (List UInt8))
    (carry chunk : List UInt8) (hwin : win.length ≤ n.toNat) :
    (tailStepChunk n win carry chunk).1.length ≤ n.toNat := by
  unfold tailStepChunk
  rw [u64Eq_zero_eq_decide]
  by_cases h0 : n.toNat = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact tailStepRev_length_le n win (revAcc [] carry) chunk hwin

private theorem take_cons_take {α : Type} (n : Nat) (x : α) (xs : List α) :
    (x :: xs.take n).take n = (x :: xs).take n := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [List.take_succ_cons, List.take_take]
    have hmin : min k (k + 1) = k := Nat.min_eq_left (Nat.le_succ k)
    rw [hmin]

private theorem reverse_take_reverse {α : Type} (n : Nat) (xs : List α) :
    (xs.reverse.take n).reverse = keepLastLines n xs := by
  unfold keepLastLines
  have h : xs.reverse = (xs.drop (xs.length - n)).reverse ++ (xs.take (xs.length - n)).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [h, List.take_append]
  have hdropLen : (xs.drop (xs.length - n)).reverse.length = min n xs.length := by
    rw [List.length_reverse, List.length_drop]; omega
  by_cases hle : n ≤ xs.length
  · have heq : (xs.drop (xs.length - n)).reverse.length = n := by omega
    rw [heq, Nat.sub_self, List.take_zero, List.append_nil,
      List.take_of_length_le (by omega), List.reverse_reverse]
  · have hzero : xs.length - n = 0 := by omega
    rw [hzero, List.take_zero, List.drop_zero, List.reverse_nil, List.take_nil, List.append_nil,
      List.take_of_length_le (by rw [List.length_reverse]; omega), List.reverse_reverse]

private theorem reverse_take_eq_keepLastLines {α : Type} (n : Nat) (xsRev : List α) :
    (xsRev.take n).reverse = keepLastLines n xsRev.reverse := by
  simpa using reverse_take_reverse n xsRev.reverse

private theorem tailStepRev_eq_splitLinesRev (n : UInt64)
    (linesRev : List (List UInt8)) (lineRev chunk : List UInt8) :
    let (lr, c) := splitLinesRev linesRev lineRev chunk
    tailStepRev n (linesRev.take n.toNat) lineRev chunk = (lr.take n.toNat, c) := by
  induction chunk generalizing linesRev lineRev with
  | nil => rfl
  | cons b rest ih =>
    simp only [tailStepRev, splitLinesRev]
    split
    · rw [pushWindow_eq_take, take_cons_take]
      exact ih (revAcc [] (b :: lineRev) :: linesRev) []
    · exact ih linesRev (b :: lineRev)

/-- **Exact functional specification of `tailAll`:** streaming `tailAll n bs` produces the
exact flattened bytes of the last `n.toNat` logical lines of `bs`. -/
theorem tailAll_eq_keepLastLines (n : UInt64) (bs : List UInt8) :
    tailAll n bs = (keepLastLines n.toNat (allLines bs)).flatten := by
  unfold tailAll tailStepChunk tailFlush allLines
  rw [u64Eq_zero_eq_decide]
  by_cases h0 : n.toNat = 0
  · have hkeep0 : ∀ (l : List (List UInt8)), keepLastLines 0 l = [] := fun l => by
      simp [keepLastLines]
    simp [h0, hkeep0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hstep := tailStepRev_eq_splitLinesRev n [] [] bs
    simp only [List.take_nil] at hstep
    rw [revAcc, hstep]
    cases hsp : splitLinesRev [] [] bs with
    | mk linesRev carry =>
      cases carry with
      | nil =>
        simp only [takeU64_eq_take, List.take_take, Nat.min_self, flattenRevLines_eq,
          reverse_take_eq_keepLastLines]
      | cons b rest =>
        simp only [pushWindow_eq_take, take_cons_take, flattenRevLines_eq,
          reverse_take_eq_keepLastLines]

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

/-- **Suffix property:** `tailAll n bs` is always a contiguous suffix of `bs`. -/
theorem tailAll_isSuffix (n : UInt64) (bs : List UInt8) :
    ∃ pre, pre ++ tailAll n bs = bs := by
  refine ⟨((allLines bs).take ((allLines bs).length - n.toNat)).flatten, ?_⟩
  rw [tailAll_eq_keepLastLines, keepLastLines, ← List.flatten_append, List.take_append_drop,
    allLines_flatten]

/-- **Length bound:** `tailAll n bs` never exceeds the input length. -/
theorem tailAll_length_le (n : UInt64) (bs : List UInt8) :
    (tailAll n bs).length ≤ bs.length := by
  rcases tailAll_isSuffix n bs with ⟨pre, hpre⟩
  have hlen : pre.length + (tailAll n bs).length = bs.length := by
    rw [← List.length_append, hpre]
  omega

/-- **Full-file pass-through:** whenever `n` is at least the total number of lines in `bs`,
`tailAll n bs` reproduces `bs` verbatim. -/
theorem tailAll_ge_lines (n : UInt64) (bs : List UInt8)
    (h : (allLines bs).length ≤ n.toNat) :
    tailAll n bs = bs := by
  rw [tailAll_eq_keepLastLines, keepLastLines]
  have hz : (allLines bs).length - n.toNat = 0 := by omega
  rw [hz, List.drop_zero, allLines_flatten]

/-! ## 3. Pure-Ix Streaming Actor State Machine & Driver (`runStreamTailDyn`) -/

/-- State machine for `runStreamTailDyn` (`init` is nullary constructor 0). -/
inductive TailState where
  | init
  | waitIn    (limit : UInt64) (win : List (List UInt8)) (carry : List UInt8)
  | sendFlush (pending : List ByteArray) (outBytes outChunks : UInt64)
  | afterEof  (outBytes outChunks : UInt64)
  | afterErr  (errno : UInt64)
  | done      (code : UInt64)

/-- Reusable pure-Ix **Parameterized Chunk-Invariant Streaming Last-`N` Lines** actor driver
(`ix-tail`, `capStreamXformDyn`):
- Starts on `okCfg (StreamConfig.pattern nStr) _`, parsing `nStr` with `IxOS.Util.parseU64Str`
  (exits `errInval = 22` on empty, non-decimal, or wrong config variant).
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Updates the bounded sliding window `(win, carry)` on every incoming `PF_R` chunk via
  `tailStepChunk`; on `StreamMsg.eof`, flattens via `tailFlush`, splits output into
  `≤ maxChunkBytes` (4,093B) chunks via `splitChunks`, emits all chunks + `StreamMsg.eof`,
  logs `tag=704 (outBytes, outChunks)`, and exits `0`.
- Propagates upstream `StreamMsg.err` (`tag=709`) and exits `32` (`EPIPE`) if downstream
  closes early. -/
def runStreamTailDyn (st : TailState) (ev : StreamActorEvent) :
    StreamActorStep TailState :=
  match st with
  | TailState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pattern nStr) _ =>
      match parseU64Str nStr with
      | some limit => StreamActorStep.recv 0 (TailState.waitIn limit [] [])
      | none => StreamActorStep.exit errInval
    | _ => StreamActorStep.exit errInval
  | TailState.waitIn limit win carry =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let (win', carry') := tailStepChunk limit win carry data.data.toList
        StreamActorStep.recv 0 (TailState.waitIn limit win' carry')
      | StreamMsg.eof _ _ =>
        let flushed := tailFlush limit win carry
        match splitChunks flushed maxChunkBytes 4096 with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof 0 0) (TailState.afterEof 0 0)
        | first :: rest =>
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
      | nextChunk :: rest =>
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

end IxOS.Util.Tail
