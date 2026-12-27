import IxOS.Util.Common

/-!
# `IxOS.Util.Sort` — Pure-Ix Bounded-Memory Lexicographical Line Sort (`ix-sort`)

0-arg `StreamIn → StreamOut` transform (`capStreamXform`) implementing bounded-memory
POSIX lexicographical line sorting across arbitrary 4,093-byte `PF_R` chunk boundaries:

- **Bounded memory caps (fail closed with `errNoMem = 12`):**
  - `maxSortLines = 2048` logical lines (including any trailing partial line flushed at `eof`).
  - `maxSortBytes = 131072` (128 KiB) total buffered input bytes.
  - During `waitIn`, incoming `PF_R` chunks are extracted into owned `List UInt8` lines
    (retaining zero `PF_R` `ByteArray` references across `recv 0`), with wrap-free `< 2^63`
    cap checks (`u64LtCap`, `u64LeCap`) valid for all `UInt64` inputs.
  - Exceeding either cap immediately emits `StreamMsg.err errNoMem`, logs `tag=709 (12, 0)`,
    and exits `12`.
- **Line splitting & POSIX `\n` normalization:**
  - Splits on `\n` (`10`) storing line payloads without `\n`.
  - Empty input (`0` bytes) emits 0 chunks + `StreamMsg.eof 0 0` → `log 732 (0, 0)` → `exit 0`.
  - Non-empty trailing partial lines without `\n` are included in the sort; every sorted line
    is emitted terminated by `\n` so `ix-sort -> ix-uniq` composes cleanly.
- **Pure O(1)-stack tail-recursive bottom-up merge sort (`mergeSortLines`):**
  - Orders lines by `lineLe a b := !bytesLexLt b a` (non-decreasing lexicographical byte order).
  - `mergeTwoRev`, `mergePairsRev`, `mkSingletonsRev`, and `mergeRuns` are strictly
    tail-recursive with zero `NatLib`; `mergeRuns` terminates structurally via `runs.length`
    (strictly halving per pass, erased at runtime), yielding full sorting, permutation,
    length, and idempotence proofs for **all** lists with zero size hypotheses.
- **Lazy truncation-free output streaming (`splitBytesSlice maxChunkBytes`):**
  - Emits sorted bytes lazily in `1..4,093B` `StreamMsg.chunk` frames (no 64-chunk cap),
    logs `tag=732 (outBytes, outChunks)` on clean `eof`, logs `tag=709 (errno, 0)` on
    `StreamMsg.err` / `errNoMem`, exits `32` on `EPIPE`, and fails closed (`errInval = 22`)
    on any non-`init` startup event.
-/

set_option autoImplicit false

namespace IxOS.Util.Sort

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Bounded Memory Caps & Wrap-Free `UInt64` Cap Comparisons -/

/-- Maximum number of logical lines accepted by `runStreamSort` before failing closed (`errNoMem`). -/
def maxSortLines : UInt64 := 2048

/-- Maximum number of incoming bytes accepted by `runStreamSort` before failing closed (`errNoMem`). -/
def maxSortBytes : UInt64 := 131072

/-- Exact unsigned `x < cap` for any `x : UInt64` and any `cap < 2^63` (zero `NatLib`). -/
def u64LtCap (x cap : UInt64) : Bool :=
  u64Eq (x >>> (63 : UInt64)) 0 && u64Lt x cap

/-- Exact unsigned `x ≤ cap` for any `x : UInt64` and any `cap < 2^63` (zero `NatLib`). -/
def u64LeCap (x cap : UInt64) : Bool :=
  u64LtCap x cap || u64Eq x cap

/-! ## 2. Total Lexicographical Line Order & Tail-Recursive Bottom-Up Merge Sort -/

/-- Non-decreasing lexicographical byte-list comparison (`a ≤ b` iff `¬(b < a)`).
Zero `NatLib`. -/
def lineLe (a b : List UInt8) : Bool :=
  !bytesLexLt b a

/-- Tail-recursive O(1)-stack merge of two sorted runs into a reversed accumulator. -/
private def mergeTwoRev (acc : List (List UInt8)) :
    List (List UInt8) → List (List UInt8) → List (List UInt8)
  | [], ys => revAcc acc ys
  | xs, [] => revAcc acc xs
  | x :: xs, y :: ys =>
    if lineLe x y then
      mergeTwoRev (x :: acc) xs (y :: ys)
    else
      mergeTwoRev (y :: acc) (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- Tail-recursive O(1)-stack merge of two sorted runs in non-decreasing `lineLe` order. -/
def mergeTwo (xs ys : List (List UInt8)) : List (List UInt8) :=
  revAcc [] (mergeTwoRev [] xs ys)

/-- Tail-recursive O(1)-stack pairing pass merging adjacent sorted runs into a reversed run list. -/
private def mergePairsRev (acc : List (List (List UInt8))) :
    List (List (List UInt8)) → List (List (List UInt8))
  | [] => acc
  | [r] => r :: acc
  | r1 :: r2 :: rest => mergePairsRev (mergeTwo r1 r2 :: acc) rest

private theorem mergePairsRev_length (acc : List (List (List UInt8)))
    (runs : List (List (List UInt8))) :
    (mergePairsRev acc runs).length = acc.length + (runs.length + 1) / 2 := by
  fun_induction mergePairsRev acc runs with
  | case1 acc => simp
  | case2 acc r => simp
  | case3 acc r1 r2 rest ih =>
    rw [ih]
    simp only [List.length_cons]
    omega

/-- Tail-recursive O(1)-stack bottom-up merge loop combining runs in pairs until at most one
sorted run remains. Terminates structurally via `runs.length` (strictly halving per pass;
termination witness is erased at runtime, zero `NatLib`). -/
private def mergeRuns (runs : List (List (List UInt8))) : List (List UInt8) :=
  match runs with
  | [] => []
  | [r] => r
  | r1 :: r2 :: rest =>
    mergeRuns (mergePairsRev [] (r1 :: r2 :: rest))
termination_by runs.length
decreasing_by
  rw [mergePairsRev_length]
  simp only [List.length_nil, List.length_cons, Nat.zero_add]
  omega

/-- Tail-recursive O(1)-stack singleton-run builder (`ls` → reversed list of 1-element runs). -/
private def mkSingletonsRev (acc : List (List (List UInt8))) :
    List (List UInt8) → List (List (List UInt8))
  | [] => acc
  | l :: ls => mkSingletonsRev ([l] :: acc) ls

/-- Pure O(1)-stack tail-recursive bottom-up merge sort over byte-list lines in non-decreasing
lexicographical byte order (`lineLe`). Zero `NatLib`, unboundedly valid for all lists. -/
def mergeSortLines (ls : List (List UInt8)) : List (List UInt8) :=
  mergeRuns (mkSingletonsRev [] ls)

/-! ## 3. Line Splitting, Joining, Full-Stream `sortAll`, and Bounded Streaming Ingestion -/

/-- Tail-recursive O(1)-stack unbounded line splitter step (lines stored without `\n`). -/
def splitStepRev (linesRev : List (List UInt8)) (carryRev : List UInt8) :
    List UInt8 → List (List UInt8) × List UInt8
  | [] => (linesRev, carryRev)
  | b :: rest =>
    if isNewlineByte b then
      splitStepRev (revAcc [] carryRev :: linesRev) [] rest
    else
      splitStepRev linesRev (b :: carryRev) rest

/-- Split a byte stream on `\n` (`10`) into lines (without `\n`), including any non-empty
trailing partial line. Empty input yields `[]`. Zero `NatLib`. -/
def splitLines (bs : List UInt8) : List (List UInt8) :=
  let (linesRev, carryRev) := splitStepRev [] [] bs
  let allRev :=
    match carryRev with
    | [] => linesRev
    | _ :: _ => revAcc [] carryRev :: linesRev
  revAcc [] allRev

private def joinLinesRev (acc : List UInt8) : List (List UInt8) → List UInt8
  | [] => revAcc [] acc
  | line :: rest => joinLinesRev ((10 : UInt8) :: revAcc acc line) rest

/-- Tail-recursive O(1)-stack POSIX line joiner: terminates every line with `\n` (`10`).
Empty list yields `[]`. Zero `NatLib`. -/
def joinLines (ls : List (List UInt8)) : List UInt8 :=
  joinLinesRev [] ls

/-- Pure full-stream lexicographical line sort with POSIX trailing-`\n` normalization. -/
def sortAll (bs : List UInt8) : List UInt8 :=
  joinLines (mergeSortLines (splitLines bs))

/-- Tail-recursive O(1)-stack bounded streaming ingestion step:
copies bytes out of an incoming chunk into `linesRev`/`carryRev` while enforcing
`totalBytes ≤ maxSortBytes` and `lineCount ≤ maxSortLines` with wrap-free comparisons.
Returns `none` immediately if either cap is exceeded. Zero `NatLib`. -/
def ingestChunk
    (linesRev : List (List UInt8))
    (carryRev : List UInt8)
    (totalBytes lineCount : UInt64) :
    List UInt8 → Option (List (List UInt8) × List UInt8 × UInt64 × UInt64)
  | [] =>
    if u64LeCap totalBytes maxSortBytes && u64LeCap lineCount maxSortLines then
      some (linesRev, carryRev, totalBytes, lineCount)
    else
      none
  | b :: rest =>
    if u64LtCap totalBytes maxSortBytes then
      let totalBytes' := totalBytes + 1
      if isNewlineByte b then
        if u64LtCap lineCount maxSortLines then
          ingestChunk (revAcc [] carryRev :: linesRev) [] totalBytes' (lineCount + 1) rest
        else
          none
      else
        ingestChunk linesRev (b :: carryRev) totalBytes' lineCount rest
    else
      none

/-- Flush any trailing partial line at `eof` with cap checking against `maxSortBytes` and
`maxSortLines` (including the final partial line). Returns `none` if either cap is exceeded. -/
def flushLines
    (linesRev : List (List UInt8))
    (carryRev : List UInt8)
    (totalBytes lineCount : UInt64) :
    Option (List (List UInt8)) :=
  if u64LeCap totalBytes maxSortBytes then
    match carryRev with
    | [] =>
      if u64LeCap lineCount maxSortLines then
        some (revAcc [] linesRev)
      else
        none
    | _ :: _ =>
      if u64LtCap lineCount maxSortLines then
        some (revAcc [] (revAcc [] carryRev :: linesRev))
      else
        none
  else
    none

/-! ## 4. Machine-Checked Ordering, Merge-Sort & Idempotence Proofs -/

private theorem u64Eq_eq_decide (a b : UInt64) : decide (a = b) = u64Eq a b := by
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
    | succ _ => simp [h]

private theorem u64LtCap_eq_decide (x cap : UInt64) (hcap : cap.toNat < 2 ^ 63) :
    decide (x.toNat < cap.toNat) = u64LtCap x cap := by
  unfold u64LtCap
  rw [← u64Eq_eq_decide]
  have hshift : (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  by_cases hlt63 : x.toNat < 2 ^ 63
  · have hzero : x >>> (63 : UInt64) = 0 :=
      UInt64.toNat_inj.mp (by rw [hshift]; exact Nat.div_eq_of_lt hlt63)
    simp [hzero, u64Lt_eq_decide hlt63 hcap]
  · have hnz : x >>> (63 : UInt64) ≠ 0 := by
      intro hz
      have hdiv : x.toNat / 2 ^ 63 = 0 := by rw [← hshift, hz]; rfl
      have : x.toNat < 2 ^ 63 := by
        have hpos : 0 < 2 ^ 63 := by decide
        have := Nat.div_add_mod x.toNat (2 ^ 63)
        have := Nat.mod_lt x.toNat hpos
        omega
      exact hlt63 this
    have hnot : ¬ (x.toNat < cap.toNat) := by omega
    simp [hnz, hnot]

private theorem u64LeCap_eq_decide (x cap : UInt64) (hcap : cap.toNat < 2 ^ 63) :
    decide (x.toNat ≤ cap.toNat) = u64LeCap x cap := by
  unfold u64LeCap
  rw [← u64LtCap_eq_decide x cap hcap, ← u64Eq_eq_decide]
  by_cases hlt : x.toNat < cap.toNat
  · have hle : x.toNat ≤ cap.toNat := Nat.le_of_lt hlt
    simp [hlt, hle]
  · by_cases heq : x = cap
    · subst heq; simp
    · have hne : x.toNat ≠ cap.toNat := fun h => heq (UInt64.toNat_inj.mp h)
      have hnot : ¬ (x.toNat ≤ cap.toNat) := by omega
      simp [hlt, heq, hnot]

/-- **Asymmetry of `bytesLexLt`:** if `a < b`, then `¬(b < a)`. -/
theorem bytesLexLt_asymm (a b : List UInt8) :
    bytesLexLt a b = true → bytesLexLt b a = false := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [bytesLexLt]
    | cons _ _ => simp [bytesLexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesLexLt]
    | cons y ys =>
      intro h
      unfold bytesLexLt at h ⊢
      by_cases hxy : x = y
      · subst hxy
        simp only [u8Eq_eq_decide, decide_true, ↓reduceIte] at h ⊢
        exact ih ys h
      · have hyx : y ≠ x := fun heq => hxy heq.symm
        have hxLt : x.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; exact Nat.lt_trans x.toBitVec.isLt (by decide)
        have hyLt : y.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; exact Nat.lt_trans y.toBitVec.isLt (by decide)
        simp only [u8Eq_eq_decide, hxy, hyx, decide_false, Bool.false_eq_true, ↓reduceIte,
          u64Lt_eq_decide hxLt hyLt, u64Lt_eq_decide hyLt hxLt, UInt8.toNat_toUInt64,
          decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
        omega

/-- **Transitivity of `bytesLexLt`:** if `a < b` and `b < c`, then `a < c`. -/
theorem bytesLexLt_trans (a b c : List UInt8) :
    bytesLexLt a b = true → bytesLexLt b c = true → bytesLexLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [bytesLexLt]
    | cons _ _ =>
      cases c with
      | nil => simp [bytesLexLt]
      | cons _ _ => simp [bytesLexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesLexLt]
    | cons y ys =>
      cases c with
      | nil => simp [bytesLexLt]
      | cons z zs =>
        intro hab hbc
        unfold bytesLexLt at hab hbc ⊢
        have hxLt : x.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; exact Nat.lt_trans x.toBitVec.isLt (by decide)
        have hyLt : y.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; exact Nat.lt_trans y.toBitVec.isLt (by decide)
        have hzLt : z.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; exact Nat.lt_trans z.toBitVec.isLt (by decide)
        by_cases hxy : x = y
        · subst hxy
          simp only [u8Eq_eq_decide, decide_true, ↓reduceIte] at hab
          by_cases hyz : x = z
          · subst hyz
            simp only [u8Eq_eq_decide, decide_true, ↓reduceIte] at hbc ⊢
            exact ih ys zs hab hbc
          · simp only [u8Eq_eq_decide, hyz, decide_false, Bool.false_eq_true, ↓reduceIte] at hbc ⊢
            exact hbc
        · simp only [u8Eq_eq_decide, hxy, decide_false, Bool.false_eq_true, ↓reduceIte,
            u64Lt_eq_decide hxLt hyLt, UInt8.toNat_toUInt64, decide_eq_true_eq] at hab
          by_cases hyz : y = z
          · subst hyz
            simp only [u8Eq_eq_decide, hxy, decide_false, Bool.false_eq_true, ↓reduceIte,
              u64Lt_eq_decide hxLt hyLt, UInt8.toNat_toUInt64, decide_eq_true_eq]
            exact hab
          · simp only [u8Eq_eq_decide, hyz, decide_false, Bool.false_eq_true, ↓reduceIte,
              u64Lt_eq_decide hyLt hzLt, UInt8.toNat_toUInt64, decide_eq_true_eq] at hbc
            have hxz : x ≠ z := fun heq => by subst heq; omega
            simp only [u8Eq_eq_decide, hxz, decide_false, Bool.false_eq_true, ↓reduceIte,
              u64Lt_eq_decide hxLt hzLt, UInt8.toNat_toUInt64, decide_eq_true_eq]
            omega

/-- **Trichotomy of `bytesLexLt`:** for all `a b`, either `a < b`, `a = b`, or `b < a`. -/
theorem bytesLexLt_trichotomy (a b : List UInt8) :
    bytesLexLt a b = true ∨ a = b ∨ bytesLexLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        rcases ih ys with hlt | heq | hgt
        · left; simp [bytesLexLt, u8Eq_eq_decide, hlt]
        · right; left; subst heq; rfl
        · right; right; simp [bytesLexLt, u8Eq_eq_decide, hgt]
      · have hyx : y ≠ x := fun heq => hxy heq.symm
        have hneNat : x.toNat ≠ y.toNat := fun hn => hxy (UInt8.toNat_inj.mp hn)
        have hxLt : x.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; exact Nat.lt_trans x.toBitVec.isLt (by decide)
        have hyLt : y.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; exact Nat.lt_trans y.toBitVec.isLt (by decide)
        by_cases hlt : x.toNat < y.toNat
        · left
          simp [bytesLexLt, u8Eq_eq_decide, hxy, u64Lt_eq_decide hxLt hyLt,
            UInt8.toNat_toUInt64, hlt]
        · right; right
          have hgt : y.toNat < x.toNat := by omega
          simp [bytesLexLt, u8Eq_eq_decide, hyx, u64Lt_eq_decide hyLt hxLt,
            UInt8.toNat_toUInt64, hgt]

/-- **Reflexivity of `lineLe`.** -/
theorem lineLe_refl (a : List UInt8) : lineLe a a = true := by
  simp [lineLe, bytesLexLt_irrefl]

/-- **Totality of `lineLe`:** for all `a b`, either `a ≤ b` or `b ≤ a`. -/
theorem lineLe_total (a b : List UInt8) : lineLe a b = true ∨ lineLe b a = true := by
  unfold lineLe
  cases h : bytesLexLt b a with
  | false => left; rfl
  | true => right; simp [bytesLexLt_asymm b a h]

/-- **Antisymmetry of `lineLe`:** `a ≤ b` and `b ≤ a` imply `a = b`. -/
theorem lineLe_antisymm (a b : List UInt8)
    (hab : lineLe a b = true) (hba : lineLe b a = true) : a = b := by
  unfold lineLe at hab hba
  simp only [Bool.not_eq_true'] at hab hba
  rcases bytesLexLt_trichotomy a b with h1 | h2 | h3
  · rw [hba] at h1; cases h1
  · exact h2
  · rw [hab] at h3; cases h3

/-- **Transitivity of `lineLe`:** `a ≤ b` and `b ≤ c` imply `a ≤ c`. -/
theorem lineLe_trans (a b c : List UInt8)
    (hab : lineLe a b = true) (hbc : lineLe b c = true) : lineLe a c = true := by
  unfold lineLe at hab hbc ⊢
  simp only [Bool.not_eq_true'] at hab hbc ⊢
  cases hca : bytesLexLt c a with
  | false => rfl
  | true =>
    rcases bytesLexLt_trichotomy a b with h1 | h2 | h3
    · have hcb := bytesLexLt_trans c a b hca h1
      rw [hbc] at hcb; cases hcb
    · subst h2
      rw [hbc] at hca; cases hca
    · rw [hab] at h3; cases h3

private theorem mergeTwoRev_perm (acc xs ys : List (List UInt8)) :
    List.Perm (mergeTwoRev acc xs ys) (xs ++ ys ++ acc) := by
  induction xs generalizing acc ys with
  | nil =>
    unfold mergeTwoRev
    rw [revAcc_eq]
    simpa [List.nil_append] using (List.reverse_perm ys).append_right acc
  | cons x xs ihx =>
    induction ys generalizing acc with
    | nil =>
      unfold mergeTwoRev
      rw [revAcc_eq]
      simpa [List.append_nil] using (List.reverse_perm (x :: xs)).append_right acc
    | cons y ys ihy =>
      unfold mergeTwoRev
      by_cases hle : lineLe x y = true
      · simp only [hle, ↓reduceIte]
        have hp := ihx (x :: acc) (y :: ys)
        have hstep : List.Perm (xs ++ (y :: ys) ++ (x :: acc)) ((x :: xs) ++ (y :: ys) ++ acc) := by
          have h1 : List.Perm ((xs ++ (y :: ys)) ++ (x :: acc)) (x :: (xs ++ (y :: ys) ++ acc)) :=
            List.perm_middle
          simpa [List.cons_append, List.append_assoc] using h1
        exact hp.trans hstep
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]
        have hp := ihy (y :: acc)
        have h1 : List.Perm ((x :: xs) ++ ys ++ (y :: acc)) (y :: ((x :: xs) ++ ys ++ acc)) :=
          List.perm_middle
        have h2 : List.Perm (y :: ((x :: xs) ++ ys ++ acc)) ((x :: xs) ++ (y :: ys) ++ acc) := by
          simpa [List.cons_append, List.append_assoc] using
            (List.perm_middle (l₁ := x :: xs) (l₂ := ys ++ acc) (a := y)).symm
        exact hp.trans (h1.trans h2)

/-- **Permutation preservation of `mergeTwo`:** merging `xs` and `ys` is a permutation of `xs ++ ys`. -/
theorem mergeTwo_perm (xs ys : List (List UInt8)) :
    List.Perm (mergeTwo xs ys) (xs ++ ys) := by
  unfold mergeTwo
  rw [revAcc_eq, List.append_nil]
  have hp := mergeTwoRev_perm [] xs ys
  rw [List.append_nil] at hp
  exact (List.reverse_perm _).trans hp

private theorem mergeTwoRev_sorted (acc xs ys : List (List UInt8))
    (hacc : List.Pairwise (fun a b => lineLe a b = true) acc.reverse)
    (hxs : List.Pairwise (fun a b => lineLe a b = true) xs)
    (hys : List.Pairwise (fun a b => lineLe a b = true) ys)
    (hax : ∀ a ∈ acc, ∀ x ∈ xs, lineLe a x = true)
    (hay : ∀ a ∈ acc, ∀ y ∈ ys, lineLe a y = true) :
    List.Pairwise (fun a b => lineLe a b = true) (mergeTwoRev acc xs ys).reverse := by
  induction xs generalizing acc ys with
  | nil =>
    unfold mergeTwoRev
    rw [revAcc_eq, List.reverse_append, List.reverse_reverse]
    rw [List.pairwise_append]
    refine ⟨hacc, hys, ?_⟩
    intro a ha y hy
    exact hay a (List.mem_reverse.mp ha) y hy
  | cons x xs ihx =>
    induction ys generalizing acc with
    | nil =>
      unfold mergeTwoRev
      rw [revAcc_eq, List.reverse_append, List.reverse_reverse]
      rw [List.pairwise_append]
      refine ⟨hacc, hxs, ?_⟩
      intro a ha z hz
      exact hax a (List.mem_reverse.mp ha) z hz
    | cons y ys ihy =>
      unfold mergeTwoRev
      by_cases hle : lineLe x y = true
      · simp only [hle, ↓reduceIte]
        have ⟨hx_xs, hxs'⟩ := List.pairwise_cons.mp hxs
        have ⟨hy_ys, _⟩ := List.pairwise_cons.mp hys
        apply ihx (x :: acc) (y :: ys)
        · rw [List.reverse_cons, List.pairwise_append]
          refine ⟨hacc, List.pairwise_singleton _ _, ?_⟩
          intro a ha z hz
          have hzEq : z = x := List.mem_singleton.mp hz
          rw [hzEq]
          exact hax a (List.mem_reverse.mp ha) x (List.mem_cons_self ..)
        · exact hxs'
        · exact hys
        · intro a ha z hz
          cases List.mem_cons.mp ha with
          | inl haEq => rw [haEq]; exact hx_xs z hz
          | inr haAcc => exact hax a haAcc z (List.mem_cons_of_mem x hz)
        · intro a ha z hz
          cases List.mem_cons.mp ha with
          | inl haEq =>
            rw [haEq]
            cases List.mem_cons.mp hz with
            | inl hzEq => rw [hzEq]; exact hle
            | inr hzYs => exact lineLe_trans x y z hle (hy_ys z hzYs)
          | inr haAcc => exact hay a haAcc z hz
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]
        have hyx : lineLe y x = true := by
          rcases lineLe_total x y with h1 | h2
          · exact absurd h1 hle
          · exact h2
        have ⟨hx_xs, _⟩ := List.pairwise_cons.mp hxs
        have ⟨hy_ys, hys'⟩ := List.pairwise_cons.mp hys
        apply ihy (y :: acc)
        · rw [List.reverse_cons, List.pairwise_append]
          refine ⟨hacc, List.pairwise_singleton _ _, ?_⟩
          intro a ha z hz
          have hzEq : z = y := List.mem_singleton.mp hz
          rw [hzEq]
          exact hay a (List.mem_reverse.mp ha) y (List.mem_cons_self ..)
        · exact hys'
        · intro a ha z hz
          cases List.mem_cons.mp ha with
          | inl haEq =>
            rw [haEq]
            cases List.mem_cons.mp hz with
            | inl hzEq => rw [hzEq]; exact hyx
            | inr hzXs => exact lineLe_trans y x z hyx (hx_xs z hzXs)
          | inr haAcc => exact hax a haAcc z hz
        · intro a ha z hz
          cases List.mem_cons.mp ha with
          | inl haEq => rw [haEq]; exact hy_ys z hz
          | inr haAcc => exact hay a haAcc z (List.mem_cons_of_mem y hz)

/-- **Order preservation of `mergeTwo`:** merging two sorted runs produces a sorted run. -/
theorem mergeTwo_sorted (xs ys : List (List UInt8))
    (hxs : List.Pairwise (fun a b => bytesLexLt b a = false) xs)
    (hys : List.Pairwise (fun a b => bytesLexLt b a = false) ys) :
    List.Pairwise (fun a b => bytesLexLt b a = false) (mergeTwo xs ys) := by
  have hconv : ∀ (l : List (List UInt8)),
      List.Pairwise (fun a b => bytesLexLt b a = false) l ↔
      List.Pairwise (fun a b => lineLe a b = true) l := by
    intro l
    apply List.pairwise_iff_getElem.trans
    rw [List.pairwise_iff_getElem]
    constructor <;> intro h i j hi hj hij
    · have := h i j hi hj hij; simp [lineLe, this]
    · have := h i j hi hj hij; simpa [lineLe] using this
  rw [hconv] at hxs hys ⊢
  unfold mergeTwo
  rw [revAcc_eq, List.append_nil]
  exact mergeTwoRev_sorted [] xs ys (by simp) hxs hys (fun _ h => nomatch h) (fun _ h => nomatch h)

private theorem mergePairsRev_sorted (acc runs : List (List (List UInt8)))
    (hacc : ∀ r ∈ acc, List.Pairwise (fun a b => bytesLexLt b a = false) r)
    (hruns : ∀ r ∈ runs, List.Pairwise (fun a b => bytesLexLt b a = false) r) :
    ∀ r ∈ mergePairsRev acc runs, List.Pairwise (fun a b => bytesLexLt b a = false) r := by
  fun_induction mergePairsRev acc runs with
  | case1 acc => exact hacc
  | case2 acc r =>
    intro x hx
    cases List.mem_cons.mp hx with
    | inl hxEq => rw [hxEq]; exact hruns r (List.mem_cons_self ..)
    | inr hxAcc => exact hacc x hxAcc
  | case3 acc r1 r2 rest ih =>
    apply ih
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl hxEq =>
        subst hxEq
        exact mergeTwo_sorted r1 r2
          (hruns r1 (List.mem_cons_self ..))
          (hruns r2 (List.mem_cons_of_mem r1 (List.mem_cons_self ..)))
      | inr hxAcc => exact hacc x hxAcc
    · intro x hx
      exact hruns x (List.mem_cons_of_mem r1 (List.mem_cons_of_mem r2 hx))

private theorem mergePairsRev_perm (acc runs : List (List (List UInt8))) :
    List.Perm (mergePairsRev acc runs).flatten (acc.flatten ++ runs.flatten) := by
  fun_induction mergePairsRev acc runs with
  | case1 acc => simp
  | case2 acc r =>
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.perm_append_comm
  | case3 acc r1 r2 rest ih =>
    have h1 := ih
    have h2 : List.Perm ((mergeTwo r1 r2 :: acc).flatten ++ rest.flatten)
        (acc.flatten ++ (r1 :: r2 :: rest).flatten) := by
      simp only [List.flatten_cons]
      have hm : List.Perm (mergeTwo r1 r2 ++ acc.flatten ++ rest.flatten)
          ((r1 ++ r2) ++ acc.flatten ++ rest.flatten) :=
        ((mergeTwo_perm r1 r2).append_right acc.flatten).append_right rest.flatten
      have hcomm : List.Perm ((r1 ++ r2) ++ acc.flatten ++ rest.flatten)
          (acc.flatten ++ (r1 ++ (r2 ++ rest.flatten))) := by
        have hc := (List.perm_append_comm (l₁ := r1 ++ r2) (l₂ := acc.flatten)).append_right rest.flatten
        simpa [List.append_assoc] using hc
      simpa [List.append_assoc] using hm.trans hcomm
    exact h1.trans h2

private theorem mergeRuns_sorted (runs : List (List (List UInt8)))
    (hruns : ∀ r ∈ runs, List.Pairwise (fun a b => bytesLexLt b a = false) r) :
    List.Pairwise (fun a b => bytesLexLt b a = false) (mergeRuns runs) := by
  fun_induction mergeRuns runs with
  | case1 => exact List.Pairwise.nil
  | case2 r => exact hruns r (List.mem_cons_self ..)
  | case3 r1 r2 rest ih =>
    exact ih (mergePairsRev_sorted [] (r1 :: r2 :: rest) (fun _ h => nomatch h) hruns)

private theorem mergeRuns_perm (runs : List (List (List UInt8))) :
    List.Perm (mergeRuns runs) runs.flatten := by
  fun_induction mergeRuns runs with
  | case1 => simp
  | case2 r => simp
  | case3 r1 r2 rest ih =>
    exact ih.trans (by simpa using mergePairsRev_perm [] (r1 :: r2 :: rest))

private theorem mkSingletonsRev_sorted (acc : List (List (List UInt8))) (ls : List (List UInt8))
    (hacc : ∀ r ∈ acc, List.Pairwise (fun a b => bytesLexLt b a = false) r) :
    ∀ r ∈ mkSingletonsRev acc ls, List.Pairwise (fun a b => bytesLexLt b a = false) r := by
  induction ls generalizing acc with
  | nil => exact hacc
  | cons l rest ih =>
    apply ih
    intro r hr
    cases List.mem_cons.mp hr with
    | inl hrEq => subst hrEq; exact List.pairwise_singleton _ _
    | inr hrAcc => exact hacc r hrAcc

private theorem mkSingletonsRev_perm (acc : List (List (List UInt8))) (ls : List (List UInt8)) :
    List.Perm (mkSingletonsRev acc ls).flatten (acc.flatten ++ ls) := by
  induction ls generalizing acc with
  | nil => simp [mkSingletonsRev]
  | cons l rest ih =>
    unfold mkSingletonsRev
    have hp := ih ([l] :: acc)
    have hstep : List.Perm (([l] :: acc).flatten ++ rest) (acc.flatten ++ (l :: rest)) := by
      simp only [List.flatten_cons, List.singleton_append]
      exact List.perm_middle.symm
    exact hp.trans hstep

/-- **Full correctness (sortedness) of `mergeSortLines`:** for every list of byte-lines `ls`
(with zero length restriction), `mergeSortLines ls` is pairwise non-decreasing in
lexicographical byte order (`bytesLexLt b a = false`). -/
theorem mergeSortLines_sorted (ls : List (List UInt8)) :
    List.Pairwise (fun a b => bytesLexLt b a = false) (mergeSortLines ls) :=
  mergeRuns_sorted _ (mkSingletonsRev_sorted [] ls (fun _ h => nomatch h))

/-- **Full correctness (permutation) of `mergeSortLines`:** `mergeSortLines ls` is an exact
permutation of `ls` (preserves every line and exact multiplicity). -/
theorem mergeSortLines_perm (ls : List (List UInt8)) :
    List.Perm (mergeSortLines ls) ls := by
  unfold mergeSortLines
  exact (mergeRuns_perm _).trans (by simpa using mkSingletonsRev_perm [] ls)

/-- **Length preservation of `mergeSortLines`.** -/
theorem mergeSortLines_length (ls : List (List UInt8)) :
    (mergeSortLines ls).length = ls.length :=
  (mergeSortLines_perm ls).length_eq

private theorem pairwise_perm_eq (l1 l2 : List (List UInt8))
    (h1 : List.Pairwise (fun a b => bytesLexLt b a = false) l1)
    (h2 : List.Pairwise (fun a b => bytesLexLt b a = false) l2)
    (hp : List.Perm l1 l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => exact (List.perm_nil.mp hp.symm).symm
  | cons x xs ih =>
    cases l2 with
    | nil => exact absurd hp.symm (by simp)
    | cons y ys =>
      have ⟨hx_xs, hxs⟩ := List.pairwise_cons.mp h1
      have ⟨hy_ys, hys⟩ := List.pairwise_cons.mp h2
      have hxy : x = y := by
        have hxMem : x ∈ y :: ys := hp.subset (List.mem_cons_self ..)
        have hyMem : y ∈ x :: xs := hp.symm.subset (List.mem_cons_self ..)
        cases List.mem_cons.mp hxMem with
        | inl hEq => exact hEq
        | inr hxYs =>
          cases List.mem_cons.mp hyMem with
          | inl hEq => exact hEq.symm
          | inr hyXs =>
            have hle1 : lineLe x y = true := by simp [lineLe, hx_xs y hyXs]
            have hle2 : lineLe y x = true := by simp [lineLe, hy_ys x hxYs]
            exact lineLe_antisymm x y hle1 hle2
      subst hxy
      congr 1
      exact ih ys hxs hys ((List.perm_cons x).mp hp)

/-- **Idempotence of `mergeSortLines`:** sorting an already-sorted list leaves it unchanged. -/
theorem mergeSortLines_idem (ls : List (List UInt8)) :
    mergeSortLines (mergeSortLines ls) = mergeSortLines ls :=
  pairwise_perm_eq _ _
    (mergeSortLines_sorted (mergeSortLines ls))
    (mergeSortLines_sorted ls)
    (mergeSortLines_perm (mergeSortLines ls))

/-! ## 5. Line-Split / Join Roundtrip, `sortAll_idem` & Bounded-Ingestion Proofs -/

private theorem joinLinesRev_spec (acc : List UInt8) (ls : List (List UInt8)) :
    acc.reverse ++ (ls.flatMap fun line => line ++ [10]) = joinLinesRev acc ls := by
  induction ls generalizing acc with
  | nil => simp [joinLinesRev, revAcc_eq]
  | cons line rest ih =>
    unfold joinLinesRev
    rw [← ih ((10 : UInt8) :: revAcc acc line)]
    simp [revAcc_eq, List.reverse_cons, List.flatMap_cons, List.append_assoc]

private theorem splitStepRev_append (linesRev : List (List UInt8)) (carryRev c1 c2 : List UInt8) :
    (let r1 := splitStepRev linesRev carryRev c1
     splitStepRev r1.1 r1.2 c2) =
      splitStepRev linesRev carryRev (c1 ++ c2) := by
  induction c1 generalizing linesRev carryRev with
  | nil => rfl
  | cons b rest ih =>
    have h1 : splitStepRev linesRev carryRev (b :: rest) =
        if isNewlineByte b then splitStepRev (revAcc [] carryRev :: linesRev) [] rest
        else splitStepRev linesRev (b :: carryRev) rest := rfl
    have h2 : splitStepRev linesRev carryRev ((b :: rest) ++ c2) =
        if isNewlineByte b then splitStepRev (revAcc [] carryRev :: linesRev) [] (rest ++ c2)
        else splitStepRev linesRev (b :: carryRev) (rest ++ c2) := rfl
    dsimp only
    rw [h1, h2]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      exact ih (revAcc [] carryRev :: linesRev) []
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih linesRev (b :: carryRev)

private theorem splitStepRev_no_newline (linesRev : List (List UInt8)) (carryRev chunk : List UInt8)
    (h : ∀ b ∈ chunk, isNewlineByte b = false) :
    (linesRev, chunk.reverse ++ carryRev) = splitStepRev linesRev carryRev chunk := by
  induction chunk generalizing carryRev with
  | nil => rfl
  | cons b rest ih =>
    have hb : isNewlineByte b = false := h b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => h x (List.mem_cons_of_mem b hx)
    unfold splitStepRev
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [← ih (b :: carryRev) hrest]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitStepRev_no_newline_inv (linesRev : List (List UInt8)) (carryRev bs : List UInt8)
    (hlines : ∀ line ∈ linesRev, ∀ b ∈ line, isNewlineByte b = false)
    (hcarry : ∀ b ∈ carryRev, isNewlineByte b = false) :
    (∀ line ∈ (splitStepRev linesRev carryRev bs).1, ∀ b ∈ line, isNewlineByte b = false) ∧
    (∀ b ∈ (splitStepRev linesRev carryRev bs).2, isNewlineByte b = false) := by
  induction bs generalizing linesRev carryRev with
  | nil => exact ⟨hlines, hcarry⟩
  | cons b rest ih =>
    unfold splitStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      apply ih
      · intro line hline
        cases List.mem_cons.mp hline with
        | inl hEq =>
          subst hEq
          intro x hx
          rw [revAcc_eq, List.append_nil, List.mem_reverse] at hx
          exact hcarry x hx
        | inr hMem => exact hlines line hMem
      · intro _ h; cases h
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      have hbf : isNewlineByte b = false := by
        cases h : isNewlineByte b with
        | false => rfl
        | true => exact absurd h hnl
      apply ih linesRev (b :: carryRev) hlines
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hEq => subst hEq; exact hbf
      | inr hMem => exact hcarry x hMem

/-- Every line produced by `splitLines` is free of `\n` (`10`) bytes. -/
theorem splitLines_no_newline (bs : List UInt8) :
    ∀ line ∈ splitLines bs, ∀ b ∈ line, isNewlineByte b = false := by
  have ⟨h1, h2⟩ := splitStepRev_no_newline_inv [] [] bs (fun _ h => nomatch h) (fun _ h => nomatch h)
  unfold splitLines
  dsimp only
  cases hc : (splitStepRev [] [] bs).2 with
  | nil =>
    intro line hline
    rw [revAcc_eq, List.append_nil, List.mem_reverse] at hline
    exact h1 line hline
  | cons c cs =>
    intro line hline
    rw [revAcc_eq, List.append_nil, List.mem_reverse] at hline
    cases List.mem_cons.mp hline with
    | inl hEq =>
      subst hEq
      intro x hx
      rw [revAcc_eq, List.append_nil, List.mem_reverse] at hx
      exact h2 x (by rw [hc]; exact hx)
    | inr hMem => exact h1 line hMem

private theorem splitStepRev_joinLines (linesRev : List (List UInt8)) (ls : List (List UInt8))
    (h : ∀ line ∈ ls, ∀ b ∈ line, isNewlineByte b = false) :
    (ls.reverse ++ linesRev, []) = splitStepRev linesRev [] (joinLines ls) := by
  induction ls generalizing linesRev with
  | nil => simp [joinLines, joinLinesRev, revAcc_eq, splitStepRev]
  | cons line rest ih =>
    have hline : ∀ b ∈ line, isNewlineByte b = false := h line (List.mem_cons_self ..)
    have hrest : ∀ l ∈ rest, ∀ b ∈ l, isNewlineByte b = false :=
      fun l hl => h l (List.mem_cons_of_mem line hl)
    have hjoin : joinLines (line :: rest) = (line ++ [10]) ++ joinLines rest := by
      unfold joinLines
      rw [← joinLinesRev_spec [] (line :: rest), ← joinLinesRev_spec [] rest]
      simp [List.flatMap_cons]
    rw [hjoin]
    rw [← splitStepRev_append linesRev [] (line ++ [10]) (joinLines rest)]
    rw [← splitStepRev_append linesRev [] line [10]]
    rw [← splitStepRev_no_newline linesRev [] line hline]
    have hnl10 : isNewlineByte 10 = true := rfl
    have hstep10 : splitStepRev linesRev (line.reverse ++ []) [10] = (line :: linesRev, []) := by
      simp [splitStepRev, hnl10, revAcc_eq]
    dsimp only
    rw [hstep10]
    rw [← ih (line :: linesRev) hrest]
    simp [List.reverse_cons, List.append_assoc]

/-- **Exact roundtrip of `splitLines` and `joinLines`:** splitting joined newline-free lines
recovers the exact original line list (including empty lists and empty lines). -/
theorem splitLines_joinLines (ls : List (List UInt8))
    (h : ∀ line ∈ ls, ∀ b ∈ line, isNewlineByte b = false) :
    splitLines (joinLines ls) = ls := by
  unfold splitLines
  rw [← splitStepRev_joinLines [] ls h]
  simp [revAcc_eq]

/-- Empty input produces empty output under `sortAll`. -/
theorem sortAll_nil : sortAll [] = [] := by
  simp [sortAll, splitLines, splitStepRev, mergeSortLines, mkSingletonsRev, mergeRuns,
    joinLines, joinLinesRev, revAcc]

/-- **Full idempotence of `sortAll`:** sorting any byte stream twice produces the exact same
output bytes as sorting it once (including empty streams and trailing lines without `\n`). -/
theorem sortAll_idem (bs : List UInt8) :
    sortAll (sortAll bs) = sortAll bs := by
  unfold sortAll
  have hno : ∀ line ∈ mergeSortLines (splitLines bs), ∀ b ∈ line, isNewlineByte b = false := by
    intro line hline
    have hmem : line ∈ splitLines bs := (mergeSortLines_perm (splitLines bs)).subset hline
    exact splitLines_no_newline bs line hmem
  rw [splitLines_joinLines (mergeSortLines (splitLines bs)) hno]
  rw [mergeSortLines_idem]

/-- **Exact streaming ingestion soundness:** whenever `ingestChunk` succeeds, the accumulated
`(linesRev', carryRev')` equals unbounded `splitStepRev`, the byte and newline counts advance
exactly without wrap, and both stay within `(maxSortBytes, maxSortLines)`. -/
theorem ingestChunk_eq_splitStepRev
    (linesRev : List (List UInt8)) (carryRev : List UInt8)
    (totalBytes lineCount : UInt64) (bs : List UInt8)
    (linesRev' : List (List UInt8)) (carryRev' : List UInt8)
    (totalBytes' lineCount' : UInt64)
    (h : ingestChunk linesRev carryRev totalBytes lineCount bs =
         some (linesRev', carryRev', totalBytes', lineCount')) :
    (linesRev', carryRev') = splitStepRev linesRev carryRev bs ∧
    totalBytes'.toNat = totalBytes.toNat + bs.length ∧
    lineCount'.toNat = lineCount.toNat + (bs.filter isNewlineByte).length ∧
    totalBytes'.toNat ≤ maxSortBytes.toNat ∧
    lineCount'.toNat ≤ maxSortLines.toNat := by
  have hBytes63 : maxSortBytes.toNat < 2 ^ 63 := by decide
  have hLines63 : maxSortLines.toNat < 2 ^ 63 := by decide
  induction bs generalizing linesRev carryRev totalBytes lineCount with
  | nil =>
    unfold ingestChunk at h
    rw [← u64LeCap_eq_decide totalBytes maxSortBytes hBytes63,
        ← u64LeCap_eq_decide lineCount maxSortLines hLines63] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq
      injection hEq with h1 hEq2
      injection hEq2 with h2 hEq3
      injection hEq3 with h3 h4
      subst h1 h2 h3 h4
      exact ⟨rfl, by simp, by simp, hcond.1, hcond.2⟩
    · cases h
  | cons b rest ih =>
    unfold ingestChunk at h
    rw [← u64LtCap_eq_decide totalBytes maxSortBytes hBytes63] at h
    split at h
    · rename_i htb
      have htbLt : totalBytes.toNat < maxSortBytes.toNat := of_decide_eq_true htb
      have htbInc : (totalBytes + 1).toNat = totalBytes.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte] at h
        rw [← u64LtCap_eq_decide lineCount maxSortLines hLines63] at h
        split at h
        · rename_i hlc
          have hlcLt : lineCount.toNat < maxSortLines.toNat := of_decide_eq_true hlc
          have hlcInc : (lineCount + 1).toNat = lineCount.toNat + 1 := by
            rw [UInt64.toNat_add]
            have h1 : (1 : UInt64).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          have ⟨hs, hbt, hln, hbm, hlm⟩ := ih _ _ _ _ h
          refine ⟨?_, ?_, ?_, hbm, hlm⟩
          · simp only [splitStepRev, hnl, ↓reduceIte]; exact hs
          · simp only [List.length_cons]; omega
          · simp only [List.filter_cons, hnl, ↓reduceIte, List.length_cons]; omega
        · cases h
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hs, hbt, hln, hbm, hlm⟩ := ih _ _ _ _ h
        refine ⟨?_, ?_, ?_, hbm, hlm⟩
        · simp only [splitStepRev, hnl, Bool.false_eq_true, ↓reduceIte]; exact hs
        · simp only [List.length_cons]; omega
        · simp only [List.filter_cons, hnl, Bool.false_eq_true, ↓reduceIte]; exact hln
    · cases h

/-- **Fail-closed byte-cap enforcement:** whenever `totalBytes + bs.length > maxSortBytes`,
`ingestChunk` returns `none` (unconditionally for all `UInt64` counters). -/
theorem ingestChunk_exceeds_bytes
    (linesRev : List (List UInt8)) (carryRev : List UInt8)
    (totalBytes lineCount : UInt64) (bs : List UInt8)
    (h : maxSortBytes.toNat < totalBytes.toNat + bs.length) :
    ingestChunk linesRev carryRev totalBytes lineCount bs = none := by
  have hBytes63 : maxSortBytes.toNat < 2 ^ 63 := by decide
  induction bs generalizing linesRev carryRev totalBytes lineCount with
  | nil =>
    unfold ingestChunk
    rw [← u64LeCap_eq_decide totalBytes maxSortBytes hBytes63]
    have hnot : ¬ (totalBytes.toNat ≤ maxSortBytes.toNat) := by simp at h; omega
    simp [hnot]
  | cons b rest ih =>
    unfold ingestChunk
    rw [← u64LtCap_eq_decide totalBytes maxSortBytes hBytes63]
    by_cases hlt : totalBytes.toNat < maxSortBytes.toNat
    · have htbInc : (totalBytes + 1).toNat = totalBytes.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hrest : maxSortBytes.toNat < (totalBytes + 1).toNat + rest.length := by
        simp only [List.length_cons] at h; omega
      simp only [hlt, decide_true, ↓reduceIte]
      split
      · split
        · exact ih _ _ _ _ hrest
        · rfl
      · exact ih _ _ _ _ hrest
    · simp [hlt]

/-- **Fail-closed line-cap enforcement:** whenever `lineCount + newlines(bs) > maxSortLines`,
`ingestChunk` returns `none` (unconditionally for all `UInt64` counters). -/
theorem ingestChunk_exceeds_lines
    (linesRev : List (List UInt8)) (carryRev : List UInt8)
    (totalBytes lineCount : UInt64) (bs : List UInt8)
    (h : maxSortLines.toNat < lineCount.toNat + (bs.filter isNewlineByte).length) :
    ingestChunk linesRev carryRev totalBytes lineCount bs = none := by
  have hLines63 : maxSortLines.toNat < 2 ^ 63 := by decide
  induction bs generalizing linesRev carryRev totalBytes lineCount with
  | nil =>
    unfold ingestChunk
    rw [← u64LeCap_eq_decide lineCount maxSortLines hLines63]
    have hnot : ¬ (lineCount.toNat ≤ maxSortLines.toNat) := by simp at h; omega
    simp [hnot]
  | cons b rest ih =>
    unfold ingestChunk
    split
    · by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        rw [← u64LtCap_eq_decide lineCount maxSortLines hLines63]
        by_cases hlt : lineCount.toNat < maxSortLines.toNat
        · have hlcInc : (lineCount + 1).toNat = lineCount.toNat + 1 := by
            rw [UInt64.toNat_add]
            have h1 : (1 : UInt64).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          have hrest : maxSortLines.toNat <
              (lineCount + 1).toNat + (rest.filter isNewlineByte).length := by
            simp only [List.filter_cons, hnl, ↓reduceIte, List.length_cons] at h
            omega
          simp only [hlt, decide_true, ↓reduceIte]
          exact ih _ _ _ _ hrest
        · simp [hlt]
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        have hrest : maxSortLines.toNat <
            lineCount.toNat + (rest.filter isNewlineByte).length := by
          simpa [List.filter_cons, hnl] using h
        exact ih _ _ _ _ hrest
    · rfl

/-- **Fail-closed flush cap enforcement:** at `eof`, if `totalBytes > maxSortBytes` or if
including any non-empty trailing partial line causes `lineCount > maxSortLines`, `flushLines`
returns `none`. -/
theorem flushLines_exceeds_cap
    (linesRev : List (List UInt8)) (carryRev : List UInt8)
    (totalBytes lineCount : UInt64)
    (h : maxSortBytes.toNat < totalBytes.toNat ∨
         maxSortLines.toNat < lineCount.toNat + (if carryRev.isEmpty then 0 else 1)) :
    flushLines linesRev carryRev totalBytes lineCount = none := by
  have hBytes63 : maxSortBytes.toNat < 2 ^ 63 := by decide
  have hLines63 : maxSortLines.toNat < 2 ^ 63 := by decide
  unfold flushLines
  rw [← u64LeCap_eq_decide totalBytes maxSortBytes hBytes63]
  cases h with
  | inl hb =>
    have hnot : ¬ (totalBytes.toNat ≤ maxSortBytes.toNat) := by omega
    simp [hnot]
  | inr hl =>
    by_cases htb : totalBytes.toNat ≤ maxSortBytes.toNat
    · simp only [htb, decide_true, ↓reduceIte]
      cases carryRev with
      | nil =>
        rw [← u64LeCap_eq_decide lineCount maxSortLines hLines63]
        simp only [List.isEmpty_nil, ↓reduceIte, Nat.add_zero] at hl
        have hnot : ¬ (lineCount.toNat ≤ maxSortLines.toNat) := by omega
        simp [hnot]
      | cons _ _ =>
        rw [← u64LtCap_eq_decide lineCount maxSortLines hLines63]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hl
        have hnot : ¬ (lineCount.toNat < maxSortLines.toNat) := by omega
        simp [hnot]
    · simp [htb]

/-- **End-to-end 2-chunk streaming equivalence:** when two chunks `c1` and `c2` are ingested
within caps and flushed at `eof`, sorting and joining the flushed lines produces the exact same
output bytes as `sortAll (c1 ++ c2)`. -/
theorem streaming_two_chunks_eq_sortAll
    (c1 c2 : List UInt8)
    (l1 : List (List UInt8)) (k1 : List UInt8) (tb1 lc1 : UInt64)
    (l2 : List (List UInt8)) (k2 : List UInt8) (tb2 lc2 : UInt64)
    (lines : List (List UInt8))
    (h1 : ingestChunk [] [] 0 0 c1 = some (l1, k1, tb1, lc1))
    (h2 : ingestChunk l1 k1 tb1 lc1 c2 = some (l2, k2, tb2, lc2))
    (hf : flushLines l2 k2 tb2 lc2 = some lines) :
    joinLines (mergeSortLines lines) = sortAll (c1 ++ c2) := by
  have hs1 := (ingestChunk_eq_splitStepRev [] [] 0 0 c1 l1 k1 tb1 lc1 h1).1
  have hs2 := (ingestChunk_eq_splitStepRev l1 k1 tb1 lc1 c2 l2 k2 tb2 lc2 h2).1
  have hcomb : (l2, k2) = splitStepRev [] [] (c1 ++ c2) := by
    rw [hs2, ← splitStepRev_append [] [] c1 c2]
    dsimp only
    rw [← hs1]
  have hlines : lines = splitLines (c1 ++ c2) := by
    unfold flushLines at hf
    by_cases htb : u64LeCap tb2 maxSortBytes = true
    · simp only [htb, ↓reduceIte] at hf
      cases hk : k2 with
      | nil =>
        simp only [hk] at hf
        by_cases hlc : u64LeCap lc2 maxSortLines = true
        · simp only [hlc, ↓reduceIte, Option.some.injEq] at hf
          subst hf
          unfold splitLines
          rw [← hcomb, hk]
        · simp [hlc] at hf
      | cons c cs =>
        simp only [hk] at hf
        by_cases hlc : u64LtCap lc2 maxSortLines = true
        · simp only [hlc, ↓reduceIte, Option.some.injEq] at hf
          subst hf
          unfold splitLines
          rw [← hcomb, hk]
        · simp [hlc] at hf
    · simp [htb] at hf
  rw [hlines]
  rfl

/-! ## 6. Pure-Ix Streaming Actor State Machine & Driver (`ix-sort`) -/

/-- State machine for `runStreamSort` (`init` MUST remain nullary constructor 0 / tag 0).
- `waitIn` buffers extracted `List UInt8` lines (zero retained `PF_R` `ByteArray` references)
  while enforcing `(maxSortBytes, maxSortLines)`.
- `sendOut` drains the sorted output byte list lazily in `≤ maxChunkBytes` (4,093B) slices
  via `IxOS.Util.splitBytesSlice`, avoiding both slab overflow and 64-chunk truncation. -/
inductive SortState where
  | init
  | waitIn   (linesRev : List (List UInt8)) (carryRev : List UInt8)
             (totalBytes lineCount : UInt64)
  | sendOut  (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof (outBytes outChunks : UInt64)
  | afterErr (errno : UInt64)
  | done     (code : UInt64)

/-- Reusable pure-Ix **0-Arg Bounded-Memory Lexicographical Line Sort** actor driver
(`ix-sort`, `capStreamXform`):
- Startup requires `StreamActorEvent.init`; fails closed (`errInval = 22`) on any other event.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Buffers lines across incoming `PF_R` chunks up to `maxSortBytes = 131072` (128 KiB) and
  `maxSortLines = 2048` lines; fails closed immediately with `StreamMsg.err errNoMem` →
  `log 709 errNoMem 0` → `exit 12` if either cap is exceeded (including final flush at `eof`).
- On `StreamMsg.eof`, sorts buffered lines with `mergeSortLines`, normalizes each line with
  trailing `\n`, and streams output lazily in `1..maxChunkBytes` (4,093B) chunks via
  `splitBytesSlice`, logging `tag=732 (outBytes, outChunks)` on clean `eof`.
- Propagates upstream `StreamMsg.err` (`tag=709`, exit `errno`) and exits `32` (`EPIPE`) on
  downstream close. -/
def runStreamSort (st : SortState) (ev : StreamActorEvent) : StreamActorStep SortState :=
  match st with
  | SortState.init =>
    match ev with
    | StreamActorEvent.init =>
      StreamActorStep.recv 0 (SortState.waitIn [] [] 0 0)
    | _ => StreamActorStep.exit errInval
  | SortState.waitIn linesRev carryRev totalBytes lineCount =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        match ingestChunk linesRev carryRev totalBytes lineCount data.data.toList with
        | some (linesRev', carryRev', totalBytes', lineCount') =>
          StreamActorStep.recv 0 (SortState.waitIn linesRev' carryRev' totalBytes' lineCount')
        | none =>
          StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (SortState.afterErr errNoMem)
      | StreamMsg.eof _ _ =>
        match flushLines linesRev carryRev totalBytes lineCount with
        | none =>
          StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (SortState.afterErr errNoMem)
        | some lines =>
          let sortedBytes := joinLines (mergeSortLines lines)
          match sortedBytes with
          | [] =>
            StreamActorStep.sendFrozen 1 (StreamMsg.eof 0 0) (SortState.afterEof 0 0)
          | _ :: _ =>
            let (head, tail) := splitBytesSlice maxChunkBytes sortedBytes
            let n := listLenU64 head
            StreamActorStep.sendFrozen 1 (StreamMsg.chunk 0 (ByteArray.mk head.toArray))
              (SortState.sendOut tail n 1)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (SortState.afterErr e)
    | _ => StreamActorStep.exit 32
  | SortState.sendOut pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (SortState.afterEof outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitBytesSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (SortState.sendOut tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32 -- EPIPE: downstream closed early
  | SortState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 732 outBytes outChunks (SortState.done 0)
    | _ => StreamActorStep.exit 32
  | SortState.afterErr e =>
    StreamActorStep.log 709 e 0 (SortState.done e)
  | SortState.done code =>
    StreamActorStep.exit code

/-! ## 7. Actor Safety & Fail-Closed Theorems on the Executed Driver -/

/-- **Fail-closed startup:** any non-`init` startup event (including `okCfg`) causes
`runStreamSort` to exit immediately with `errInval` (`22`). -/
theorem runStreamSort_rejects_bad_init (ev : StreamActorEvent)
    (hne : ev ≠ StreamActorEvent.init) :
    runStreamSort SortState.init ev = StreamActorStep.exit errInval := by
  cases ev with
  | init => exact absurd rfl hne
  | _ => rfl

/-- **Bounded non-empty chunk invariant on the executed `runStreamSort`:** every
`StreamMsg.chunk seq data` emitted by `runStreamSort` across all states and events satisfies
`1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4,093` bytes), guaranteeing every
emitted `PF_R` slab fits within `IxCC` class-57 slabs with zero empty chunks. -/
theorem runStreamSort_chunk_bounded (st : SortState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : SortState)
    (h : runStreamSort st ev =
      StreamActorStep.sendFrozen ch (StreamMsg.chunk seq data) next) :
    1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat := by
  have hcapPos : 0 < maxChunkBytes.toNat := by decide
  have hslice : ∀ (b : UInt8) (rest : List UInt8),
      1 ≤ (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: rest)).1.toArray).size ∧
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
    cases ev <;> simp [runStreamSort] at h
  | waitIn linesRev carryRev totalBytes lineCount =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk s d =>
        dsimp only [runStreamSort] at h
        cases hi : ingestChunk linesRev carryRev totalBytes lineCount d.data.toList with
        | none => simp only [hi] at h; cases h
        | some res => simp only [hi] at h; cases h
      | eof tb tc =>
        dsimp only [runStreamSort] at h
        cases hf : flushLines linesRev carryRev totalBytes lineCount with
        | none => simp only [hf] at h; cases h
        | some lines =>
          simp only [hf] at h
          cases hs : joinLines (mergeSortLines lines) with
          | nil => simp only [hs] at h; cases h
          | cons b rest =>
            simp only [hs] at h
            injection h with _ hmsg _
            injection hmsg with _ hdata
            subst hdata
            exact hslice b rest
      | err e => simp only [runStreamSort] at h; cases h
    | _ => simp only [runStreamSort] at h; cases h
  | sendOut pending outBytes outChunks =>
    cases ev with
    | okWord w =>
      dsimp only [runStreamSort] at h
      cases pending with
      | nil => cases h
      | cons b rest =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hslice b rest
    | _ => simp [runStreamSort] at h
  | afterEof outBytes outChunks =>
    cases ev <;> simp [runStreamSort] at h
  | afterErr e => simp [runStreamSort] at h
  | done code => simp [runStreamSort] at h

/-- **Fail-closed cap enforcement on incoming chunks:** whenever an incoming chunk pushes
`totalBytes > maxSortBytes` or `lineCount > maxSortLines`, `runStreamSort` immediately emits
`StreamMsg.err errNoMem` → `log 709 errNoMem 0` → `exit errNoMem` (`12`). -/
theorem runStreamSort_cap_fails_closed
    (linesRev : List (List UInt8)) (carryRev : List UInt8)
    (totalBytes lineCount seq info : UInt64) (data : ByteArray)
    (hcap : maxSortBytes.toNat < totalBytes.toNat + data.size ∨
            maxSortLines.toNat < lineCount.toNat + (data.data.toList.filter isNewlineByte).length)
    (evLog evExit : StreamActorEvent) :
    runStreamSort (SortState.waitIn linesRev carryRev totalBytes lineCount)
        (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (SortState.afterErr errNoMem) ∧
    runStreamSort (SortState.afterErr errNoMem) evLog =
      StreamActorStep.log 709 errNoMem 0 (SortState.done errNoMem) ∧
    runStreamSort (SortState.done errNoMem) evExit =
      StreamActorStep.exit errNoMem := by
  have hnone : ingestChunk linesRev carryRev totalBytes lineCount data.data.toList = none := by
    cases hcap with
    | inl hb =>
      have hlen : data.data.toList.length = data.size := Array.length_toList
      exact ingestChunk_exceeds_bytes linesRev carryRev totalBytes lineCount data.data.toList
        (by rw [hlen]; exact hb)
    | inr hl =>
      exact ingestChunk_exceeds_lines linesRev carryRev totalBytes lineCount data.data.toList hl
  refine ⟨?_, rfl, rfl⟩
  simp [runStreamSort, hnone]

/-- **Fail-closed cap enforcement at `eof` flush:** whenever `totalBytes > maxSortBytes` or
flushing a non-empty trailing partial line causes `lineCount > maxSortLines`, `runStreamSort`
immediately emits `StreamMsg.err errNoMem` → `log 709 errNoMem 0` → `exit errNoMem` (`12`). -/
theorem runStreamSort_eof_cap_fails_closed
    (linesRev : List (List UInt8)) (carryRev : List UInt8)
    (totalBytes lineCount tb tc info : UInt64)
    (hcap : maxSortBytes.toNat < totalBytes.toNat ∨
            maxSortLines.toNat < lineCount.toNat + (if carryRev.isEmpty then 0 else 1))
    (evLog evExit : StreamActorEvent) :
    runStreamSort (SortState.waitIn linesRev carryRev totalBytes lineCount)
        (StreamActorEvent.okObj (StreamMsg.eof tb tc) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (SortState.afterErr errNoMem) ∧
    runStreamSort (SortState.afterErr errNoMem) evLog =
      StreamActorStep.log 709 errNoMem 0 (SortState.done errNoMem) ∧
    runStreamSort (SortState.done errNoMem) evExit =
      StreamActorStep.exit errNoMem := by
  have hnone : flushLines linesRev carryRev totalBytes lineCount = none :=
    flushLines_exceeds_cap linesRev carryRev totalBytes lineCount hcap
  refine ⟨?_, rfl, rfl⟩
  simp [runStreamSort, hnone]

end IxOS.Util.Sort
