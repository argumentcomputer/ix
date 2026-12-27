import IxOS.Util.Common

/-!
# `IxOS.Util.Grepn` — Pure-Ix Chunk-Invariant Streaming Line-Numbered Grep (`ix-grepn`)

Provides the tail-recursive, O(1)-stack, zero-`NatLib`, `Init`-only streaming line-numbered
pattern filter (`ix-grepn`, `capStreamXformDyn`), together with machine-checked soundness
proofs and its native `IxCC` actor driver:

- `grepnPrefix` / `grepnStepChunk` / `grepnFlushCarry` / `grepnAll`: tracks a 1-indexed
  `lineNo : UInt64` starting at `1`, incrementing by `1` on every `\n` byte regardless of
  whether the line matched, testing each line with `IxOS.Stream.listContains` (100% consistent
  with `ix-grep` / `IxOS.Stream.grepStepChunk`), and prefixing every matching line with
  `"<lineNo>:"` (`u64ToDecBytes lineNo ++ [58]`), including any non-empty matching trailing
  partial line flushed at `eof`.
- Machine-checked theorems (standard Lean axioms only):
  - `grepnPrefix_no_newline` (prefix bytes contain only ASCII digits + `':'`, never `\n`)
  - `grepnFlushCarry_nil`, `grepnAll_nil`
  - `grepnStepChunk_append` & `grepnAll_append` (exact chunk-boundary invariance across any `c1 ++ c2`)
  - `grepnStepChunk_lineNo` (exact line-number increment = `(chunk.filter isNewlineByte).length`
    mod `2^64`, even on non-matching lines)
  - `grepnStepChunk_line`, `grepnAll_line_match`, `grepnAll_line_nomatch` (exact match/no-match
    semantics on `\n`-terminated lines, tied directly to `IxOS.Stream.listContains_iff`)
  - Fail-closed startup theorems on `runStreamGrepnDyn`.
- `GrepnState` / `runStreamGrepnDyn`: `StreamIn + StreamConfig.pattern <needle> → StreamOut`
  actor driver (`init` at constructor tag 0) enforcing a hard `maxLineBytes = 65536` (64 KiB)
  single-line carry cap (failing closed with `StreamMsg.err errNoMem` / `tag=709 (12, 0)` /
  `exit 12`), lazily slicing output into `1..4,093B` slabs via
  `IxOS.Util.splitBytesSlice maxChunkBytes` (zero truncation cap), logging
  `tag=706 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on upstream
  `StreamMsg.err`, and exiting `32` (`EPIPE`) on downstream close.
-/

set_option autoImplicit false

namespace IxOS.Util.Grepn

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Tail-Recursive O(1)-Stack Streaming `grep -n` Core & Bounded Carry Cap -/

/-- Maximum single-line carry length (without `\n`) accepted by `runStreamGrepnDyn` before
failing closed with `errNoMem` (`12`, 64 KiB). -/
def maxLineBytes : UInt64 := 65536

/-- Format the 1-indexed `grep -n` line prefix `"<lineNo>:"` as ASCII bytes (`':'` = `58`,
zero `NatLib`). -/
def grepnPrefix (lineNo : UInt64) : List UInt8 :=
  listApp (u64ToDecBytes lineNo) [58]

private def grepnStepRev (needle : List UInt8) (lineNo : UInt64)
    (outRev lineRev : List UInt8) :
    List UInt8 → List UInt8 × List UInt8 × UInt64
  | [] => (revAcc [] outRev, revAcc [] lineRev, lineNo)
  | b :: rest =>
    let lineRev' := b :: lineRev
    if isNewlineByte b then
      let line := revAcc [] lineRev'
      let outRev' :=
        if listContains needle line then
          revAcc (revAcc outRev (grepnPrefix lineNo)) line
        else
          outRev
      grepnStepRev needle (lineNo + 1) outRev' [] rest
    else
      grepnStepRev needle lineNo outRev lineRev' rest

/-- Tail-recursive O(1)-stack streaming line-numbered pattern filter (`ix-grepn`):
processes `chunk` continuing from 1-indexed `lineNo` and partial line `carry`, returning
`(emittedBytes, newCarry, newLineNo)`.
- Every `\n`-terminated line `carry ++ ... ++ [10]` is tested with `listContains needle line`
  (matching `IxOS.Stream.grepStepChunk` semantics); matching lines are emitted prefixed with
  `grepnPrefix lineNo` (`"<lineNo>:"`).
- `lineNo` increments by `1` on every `\n` byte regardless of whether the line matched. -/
def grepnStepChunk (needle : List UInt8) (lineNo : UInt64) (carry chunk : List UInt8) :
    List UInt8 × List UInt8 × UInt64 :=
  grepnStepRev needle lineNo [] (revAcc [] carry) chunk

/-- Flush any trailing partial line remaining in `carry` at `eof`: emits
`grepnPrefix lineNo ++ carry` iff `carry` is non-empty and matches `needle`, otherwise `[]`. -/
def grepnFlushCarry (needle : List UInt8) (lineNo : UInt64) (carry : List UInt8) :
    List UInt8 :=
  match carry with
  | [] => []
  | _ :: _ =>
    if listContains needle carry then
      listApp (grepnPrefix lineNo) carry
    else
      []

/-- Single-pass full-file streaming `grep -n` (runs `grepnStepChunk` from `lineNo = 1` and
empty carry, then flushes any trailing partial line at `eof`). -/
def grepnAll (needle bs : List UInt8) : List UInt8 :=
  let (out, carry, lineNo) := grepnStepChunk needle 1 [] bs
  listApp out (grepnFlushCarry needle lineNo carry)

private def grepnStepRevBounded (maxBytes : UInt64) (needle : List UInt8) (lineNo : UInt64)
    (outRev lineRev : List UInt8) (carryLen : UInt64) :
    List UInt8 → Option (List UInt8 × List UInt8 × UInt64 × UInt64)
  | [] => some (revAcc [] outRev, revAcc [] lineRev, carryLen, lineNo)
  | b :: rest =>
    if isNewlineByte b then
      let line := revAcc [] (b :: lineRev)
      let outRev' :=
        if listContains needle line then
          revAcc (revAcc outRev (grepnPrefix lineNo)) line
        else
          outRev
      grepnStepRevBounded maxBytes needle (lineNo + 1) outRev' [] 0 rest
    else
      if u64Lt carryLen maxBytes then
        grepnStepRevBounded maxBytes needle lineNo outRev (b :: lineRev) (carryLen + 1) rest
      else
        none

/-- Bounded single-line-carry streaming step executed by `runStreamGrepnDyn`: matches
`grepnStepChunk` identically whenever every unfinished line stays `≤ maxBytes` non-newline
bytes, and fails closed with `none` (`errNoMem = 12`) as soon as a single line without `\n`
exceeds `maxBytes`. -/
def grepnStepChunkBounded (maxBytes : UInt64) (needle : List UInt8) (lineNo : UInt64)
    (carry : List UInt8) (carryLen : UInt64) (chunk : List UInt8) :
    Option (List UInt8 × List UInt8 × UInt64 × UInt64) :=
  grepnStepRevBounded maxBytes needle lineNo [] (revAcc [] carry) carryLen chunk

/-! ## 2. Formal Soundness & Chunk-Boundary Invariance Proofs -/

/-- `grepnPrefix lineNo` consists solely of ASCII decimal digits followed by `':'` (`58`)
and therefore never contains a newline (`\n` = `10`) byte. -/
theorem grepnPrefix_no_newline (lineNo : UInt64) :
    ∀ b ∈ grepnPrefix lineNo, isNewlineByte b = false := by
  intro b hb
  unfold grepnPrefix at hb
  rw [listApp_eq, List.mem_append] at hb
  rcases hb with hdig | hcol
  · have ⟨hlo, _⟩ := u64ToDecBytes_digits lineNo b hdig
    unfold isNewlineByte
    rw [u8Eq_eq_decide]
    have hne : b ≠ (10 : UInt8) := by
      intro heq
      subst heq
      exact absurd hlo (by decide)
    simp [hne]
  · simp only [List.mem_singleton] at hcol
    subst hcol
    rfl

/-- Flushing an empty trailing carry always emits `[]`. -/
theorem grepnFlushCarry_nil (needle : List UInt8) (lineNo : UInt64) :
    grepnFlushCarry needle lineNo [] = [] := rfl

/-- Flushing a non-empty trailing carry containing `needle` emits `grepnPrefix lineNo ++ carry`. -/
theorem grepnFlushCarry_match (needle : List UInt8) (lineNo : UInt64)
    (carry : List UInt8) (hNe : carry ≠ [])
    (hMatch : ∃ pre suf, carry = pre ++ needle ++ suf) :
    grepnFlushCarry needle lineNo carry = grepnPrefix lineNo ++ carry := by
  cases carry with
  | nil => exact absurd rfl hNe
  | cons b bs =>
    have hc : listContains needle (b :: bs) = true :=
      (listContains_iff needle (b :: bs)).mpr hMatch
    simp [grepnFlushCarry, hc, listApp_eq]

/-- Flushing a trailing carry not containing `needle` emits `[]`. -/
theorem grepnFlushCarry_nomatch (needle : List UInt8) (lineNo : UInt64)
    (carry : List UInt8)
    (hNoMatch : ¬ ∃ pre suf, carry = pre ++ needle ++ suf) :
    grepnFlushCarry needle lineNo carry = [] := by
  cases carry with
  | nil => rfl
  | cons b bs =>
    have hc : listContains needle (b :: bs) = false := by
      cases h : listContains needle (b :: bs) with
      | false => rfl
      | true => exact absurd ((listContains_iff needle _).mp h) hNoMatch
    simp [grepnFlushCarry, hc]

/-- Running `grepnAll` on an empty byte stream always emits `[]` (even when `needle = []`). -/
theorem grepnAll_nil (needle : List UInt8) :
    grepnAll needle [] = [] := by
  simp [grepnAll, grepnStepChunk, grepnStepRev, revAcc_eq, grepnFlushCarry_nil, listApp_eq]

private theorem grepnStepRev_outRev (needle : List UInt8) (lineNo : UInt64)
    (outRev lineRev chunk : List UInt8) :
    (let r := grepnStepRev needle lineNo [] lineRev chunk
     (outRev.reverse ++ r.1, r.2.1, r.2.2)) =
      grepnStepRev needle lineNo outRev lineRev chunk := by
  induction chunk generalizing lineNo outRev lineRev with
  | nil =>
    simp [grepnStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold grepnStepRev
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      cases hmatch : listContains needle (revAcc [] (b :: lineRev)) with
      | true =>
        simp only [↓reduceIte]
        rw [← ih (lineNo + 1)
          (revAcc (revAcc outRev (grepnPrefix lineNo)) (revAcc [] (b :: lineRev))) []]
        rw [← ih (lineNo + 1)
          (revAcc (revAcc [] (grepnPrefix lineNo)) (revAcc [] (b :: lineRev))) []]
        simp [revAcc_eq, List.append_assoc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (lineNo + 1) outRev []
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih lineNo outRev (b :: lineRev)

private theorem grepnStepRev_append (needle : List UInt8) (lineNo : UInt64)
    (outRev lineRev c1 c2 : List UInt8) :
    let r1 := grepnStepRev needle lineNo outRev lineRev c1
    let r2 := grepnStepChunk needle r1.2.2 r1.2.1 c2
    (r1.1 ++ r2.1, r2.2.1, r2.2.2) =
      grepnStepRev needle lineNo outRev lineRev (c1 ++ c2) := by
  induction c1 generalizing lineNo outRev lineRev with
  | nil =>
    simp only [List.nil_append, grepnStepRev, grepnStepChunk, revAcc_eq,
      List.append_nil, List.reverse_reverse]
    exact grepnStepRev_outRev needle lineNo outRev lineRev c2
  | cons b rest ih =>
    simp only [List.cons_append, grepnStepRev]
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      cases hmatch : listContains needle (revAcc [] (b :: lineRev)) with
      | true =>
        simp only [↓reduceIte]
        exact ih (lineNo + 1)
          (revAcc (revAcc outRev (grepnPrefix lineNo)) (revAcc [] (b :: lineRev))) []
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (lineNo + 1) outRev []
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih lineNo outRev (b :: lineRev)

/-- **Chunk-boundary invariance of streaming `ix-grepn`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs) produces the exact
same `(emittedBytes, carry, lineNo)` as stepping over `c1 ++ c2` at once. -/
theorem grepnStepChunk_append (needle : List UInt8) (lineNo : UInt64)
    (carry c1 c2 : List UInt8) :
    let (out1, carry1, lineNo1) := grepnStepChunk needle lineNo carry c1
    let (out2, carry2, lineNo2) := grepnStepChunk needle lineNo1 carry1 c2
    (out1 ++ out2, carry2, lineNo2) = grepnStepChunk needle lineNo carry (c1 ++ c2) := by
  simpa [grepnStepChunk] using grepnStepRev_append needle lineNo [] (revAcc [] carry) c1 c2

/-- **End-to-end 2-chunk streaming `ix-grepn` equivalence:** streaming `c1` then `c2` and
flushing the final carry yields the exact same output bytes as `grepnAll needle (c1 ++ c2)`. -/
theorem grepnAll_append (needle c1 c2 : List UInt8) :
    let (out1, carry1, lineNo1) := grepnStepChunk needle 1 [] c1
    let (out2, carry2, lineNo2) := grepnStepChunk needle lineNo1 carry1 c2
    out1 ++ out2 ++ grepnFlushCarry needle lineNo2 carry2 = grepnAll needle (c1 ++ c2) := by
  have h := grepnStepChunk_append needle 1 [] c1 c2
  dsimp only [grepnAll] at h ⊢
  rw [listApp_eq, ← h]

private theorem u64_add_one_add_ofNat (a : UInt64) (k : Nat) :
    (a + 1) + UInt64.ofNat k = a + UInt64.ofNat (k + 1) := by
  apply UInt64.toNat_inj.mp
  have hof : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun n => by
    change (BitVec.ofNat 64 n).toNat = n % 2 ^ 64
    exact BitVec.toNat_ofNat n 64
  have h1 : (1 : UInt64).toNat = 1 := rfl
  simp only [UInt64.toNat_add, hof, h1, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1
  omega

private theorem grepnStepRev_lineNo (needle : List UInt8) (lineNo : UInt64)
    (outRev lineRev chunk : List UInt8) :
    (grepnStepRev needle lineNo outRev lineRev chunk).2.2 =
      lineNo + UInt64.ofNat (chunk.filter isNewlineByte).length := by
  induction chunk generalizing lineNo outRev lineRev with
  | nil =>
    simp [grepnStepRev]
  | cons b rest ih =>
    unfold grepnStepRev
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte, List.filter_cons, hnl, List.length_cons]
      cases hmatch : listContains needle (revAcc [] (b :: lineRev)) with
      | true =>
        simp only [↓reduceIte]
        rw [ih, u64_add_one_add_ofNat]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih, u64_add_one_add_ofNat]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hnl]
      exact ih lineNo outRev (b :: lineRev)

/-- **Exact line-number tracking:** `grepnStepChunk` always advances `lineNo` by
`(chunk.filter isNewlineByte).length` modulo `2^64`, regardless of whether lines match
`needle` or what bytes are in `carry`. -/
theorem grepnStepChunk_lineNo (needle : List UInt8) (lineNo : UInt64)
    (carry chunk : List UInt8) :
    (grepnStepChunk needle lineNo carry chunk).2.2 =
      lineNo + UInt64.ofNat (chunk.filter isNewlineByte).length :=
  grepnStepRev_lineNo needle lineNo [] (revAcc [] carry) chunk

private theorem grepnStepRev_no_newline_append (needle : List UInt8) (lineNo : UInt64)
    (outRev lineRev body rest : List UInt8)
    (hNoNl : ∀ b ∈ body, isNewlineByte b = false) :
    grepnStepRev needle lineNo outRev lineRev (body ++ rest) =
      grepnStepRev needle lineNo outRev (body.reverse ++ lineRev) rest := by
  induction body generalizing lineRev with
  | nil => rfl
  | cons b bs ih =>
    have hb : isNewlineByte b = false := hNoNl b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, isNewlineByte x = false :=
      fun x hx => hNoNl x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, grepnStepRev, hb, Bool.false_eq_true, ↓reduceIte,
      List.reverse_cons, List.append_assoc]
    exact ih (b :: lineRev) hbs

/-- **Single `\n`-terminated line exactness:** stepping `grepnStepChunk` across a newline-free
`body ++ [10]` emits `(grepnPrefix lineNo ++ line, [], lineNo + 1)` iff `needle` occurs
contiguously in `line := carry ++ body ++ [10]`, and `([], [], lineNo + 1)` otherwise. -/
theorem grepnStepChunk_line (needle : List UInt8) (lineNo : UInt64)
    (carry body : List UInt8) (hNoNl : ∀ b ∈ body, isNewlineByte b = false) :
    let line := carry ++ body ++ [10]
    ((∃ pre suf, line = pre ++ needle ++ suf) →
      grepnStepChunk needle lineNo carry (body ++ [10]) =
        (grepnPrefix lineNo ++ line, [], lineNo + 1)) ∧
    ((¬ ∃ pre suf, line = pre ++ needle ++ suf) →
      grepnStepChunk needle lineNo carry (body ++ [10]) =
        ([], [], lineNo + 1)) := by
  dsimp only
  have hstep :
      grepnStepChunk needle lineNo carry (body ++ [10]) =
        grepnStepRev needle lineNo [] (body.reverse ++ carry.reverse) [10] := by
    unfold grepnStepChunk
    rw [grepnStepRev_no_newline_append needle lineNo [] (revAcc [] carry) body [10] hNoNl,
      revAcc_eq, List.append_nil]
  have hlineEq : revAcc [] ((10 : UInt8) :: (body.reverse ++ carry.reverse)) =
      carry ++ body ++ [10] := by
    simp [revAcc_eq, List.append_assoc]
  have hnl10 : isNewlineByte 10 = true := rfl
  constructor
  · intro hMatch
    have hc : listContains needle (carry ++ body ++ [10]) = true :=
      (listContains_iff needle (carry ++ body ++ [10])).mpr hMatch
    rw [hstep]
    unfold grepnStepRev
    simp only [hnl10, ↓reduceIte, hlineEq, hc]
    simp [grepnStepRev, revAcc_eq, List.append_assoc]
  · intro hNoMatch
    have hc : listContains needle (carry ++ body ++ [10]) = false := by
      cases h : listContains needle (carry ++ body ++ [10]) with
      | false => rfl
      | true => exact absurd ((listContains_iff needle _).mp h) hNoMatch
    rw [hstep]
    unfold grepnStepRev
    simp only [hnl10, ↓reduceIte, hlineEq, hc, Bool.false_eq_true]
    simp [grepnStepRev, revAcc_eq]

/-- **Single-line match specification for `grepnAll`:** a newline-terminated line matching
`needle` is emitted prefixed with `"1:"`. -/
theorem grepnAll_line_match (needle body : List UInt8)
    (hNoNl : ∀ b ∈ body, isNewlineByte b = false)
    (hMatch : ∃ pre suf, body ++ [10] = pre ++ needle ++ suf) :
    grepnAll needle (body ++ [10]) = grepnPrefix 1 ++ body ++ [10] := by
  have hline := (grepnStepChunk_line needle 1 [] body hNoNl).1 (by simpa using hMatch)
  unfold grepnAll
  rw [hline]
  simp [grepnFlushCarry_nil, listApp_eq, List.append_assoc]

/-- **Single-line non-match specification for `grepnAll`:** a newline-terminated line not
containing `needle` produces empty output `[]`. -/
theorem grepnAll_line_nomatch (needle body : List UInt8)
    (hNoNl : ∀ b ∈ body, isNewlineByte b = false)
    (hNoMatch : ¬ ∃ pre suf, body ++ [10] = pre ++ needle ++ suf) :
    grepnAll needle (body ++ [10]) = [] := by
  have hline := (grepnStepChunk_line needle 1 [] body hNoNl).2 (by simpa using hNoMatch)
  unfold grepnAll
  rw [hline]
  simp [grepnFlushCarry_nil, listApp_eq]

private theorem grepnStepRevBounded_eq_some (maxBytes : UInt64) (hMax : maxBytes.toNat < 2 ^ 63)
    (needle : List UInt8) (lineNo : UInt64) (outRev lineRev : List UInt8)
    (carryLen : UInt64) (chunk : List UInt8)
    (hLen : lineRev.length = carryLen.toNat) (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (out carry' : List UInt8) (carryLen' lineNo' : UInt64)
    (hRes : grepnStepRevBounded maxBytes needle lineNo outRev lineRev carryLen chunk =
      some (out, carry', carryLen', lineNo')) :
    (out, carry', lineNo') = grepnStepRev needle lineNo outRev lineRev chunk ∧
    carry'.length = carryLen'.toNat ∧ carryLen'.toNat ≤ maxBytes.toNat := by
  induction chunk generalizing lineNo outRev lineRev carryLen with
  | nil =>
    simp only [grepnStepRevBounded, Option.some.injEq, Prod.mk.injEq] at hRes
    rcases hRes with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, hLe⟩
    simp [revAcc_eq, hLen]
  | cons b rest ih =>
    unfold grepnStepRevBounded at hRes
    unfold grepnStepRev
    cases hnl : isNewlineByte b with
    | true =>
      simp only [hnl, ↓reduceIte] at hRes ⊢
      exact ih (lineNo + 1) _ [] 0 (by simp) (by show (0 : UInt64).toNat ≤ maxBytes.toNat; exact Nat.zero_le _) hRes
    | false =>
      simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rw [u64Lt_eq_decide (by omega) hMax] at hRes
      by_cases hlt : carryLen.toNat < maxBytes.toNat
      · simp only [hlt, decide_true, ↓reduceIte] at hRes
        have h1n : (1 : UInt64).toNat = 1 := rfl
        have hInc : (carryLen + 1).toNat = carryLen.toNat + 1 := by
          rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
        exact ih lineNo outRev (b :: lineRev) (carryLen + 1) (by simp [hLen, hInc]) (by omega) hRes
      · simp [hlt] at hRes

/-- **Exact refinement of the executed bounded `grepnStepChunkBounded`:** whenever accepted
(`some`), its `(out, carry', lineNo')` equals `grepnStepChunk` identically and maintains
`carry'.length = carryLen'.toNat ≤ maxBytes.toNat`. -/
theorem grepnStepChunkBounded_eq_some (maxBytes : UInt64) (hMax : maxBytes.toNat < 2 ^ 63)
    (needle : List UInt8) (lineNo : UInt64) (carry : List UInt8) (carryLen : UInt64)
    (chunk : List UInt8)
    (hLen : carry.length = carryLen.toNat) (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (out carry' : List UInt8) (carryLen' lineNo' : UInt64)
    (hRes : grepnStepChunkBounded maxBytes needle lineNo carry carryLen chunk =
      some (out, carry', carryLen', lineNo')) :
    (out, carry', lineNo') = grepnStepChunk needle lineNo carry chunk ∧
    carry'.length = carryLen'.toNat ∧ carryLen'.toNat ≤ maxBytes.toNat := by
  have hRevLen : (revAcc [] carry).length = carryLen.toNat := by
    simp [revAcc_eq, hLen]
  exact grepnStepRevBounded_eq_some maxBytes hMax needle lineNo [] (revAcc [] carry) carryLen chunk
    hRevLen hLe out carry' carryLen' lineNo' hRes

private theorem grepnStepRevBounded_outRev (maxBytes : UInt64) (needle : List UInt8)
    (lineNo : UInt64) (outRev lineRev : List UInt8) (carryLen : UInt64) (chunk : List UInt8) :
    (match grepnStepRevBounded maxBytes needle lineNo [] lineRev carryLen chunk with
     | none => none
     | some (o, c, cl, ln) => some (outRev.reverse ++ o, c, cl, ln)) =
    grepnStepRevBounded maxBytes needle lineNo outRev lineRev carryLen chunk := by
  induction chunk generalizing lineNo outRev lineRev carryLen with
  | nil => simp [grepnStepRevBounded, revAcc_eq]
  | cons b rest ih =>
    unfold grepnStepRevBounded
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      cases hmatch : listContains needle (revAcc [] (b :: lineRev)) with
      | true =>
        simp only [↓reduceIte]
        rw [← ih (lineNo + 1) (revAcc outRev (grepnPrefix lineNo) |> fun r => revAcc r (revAcc [] (b :: lineRev))) [] 0]
        rw [← ih (lineNo + 1) (revAcc (revAcc [] (grepnPrefix lineNo)) (revAcc [] (b :: lineRev))) [] 0]
        cases grepnStepRevBounded maxBytes needle (lineNo + 1) [] [] 0 rest with
        | none => rfl
        | some p => simp [revAcc_eq, List.append_assoc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (lineNo + 1) outRev [] 0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : u64Lt carryLen maxBytes = true
      · simp only [hlt, ↓reduceIte]
        exact ih lineNo outRev (b :: lineRev) (carryLen + 1)
      · simp [hlt]

private theorem grepnStepRevBounded_append (maxBytes : UInt64) (needle : List UInt8)
    (lineNo : UInt64) (outRev lineRev : List UInt8) (carryLen : UInt64) (c1 c2 : List UInt8) :
    (match grepnStepRevBounded maxBytes needle lineNo outRev lineRev carryLen c1 with
     | none => none
     | some (o1, k1, cl1, l1) =>
       match grepnStepChunkBounded maxBytes needle l1 k1 cl1 c2 with
       | none => none
       | some (o2, k2, cl2, l2) => some (o1 ++ o2, k2, cl2, l2)) =
    grepnStepRevBounded maxBytes needle lineNo outRev lineRev carryLen (c1 ++ c2) := by
  induction c1 generalizing lineNo outRev lineRev carryLen with
  | nil =>
    simp only [List.nil_append, grepnStepRevBounded, grepnStepChunkBounded, revAcc_eq,
      List.append_nil, List.reverse_reverse]
    exact grepnStepRevBounded_outRev maxBytes needle lineNo outRev lineRev carryLen c2
  | cons b rest ih =>
    simp only [List.cons_append, grepnStepRevBounded]
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      exact ih (lineNo + 1) _ [] 0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : u64Lt carryLen maxBytes = true
      · simp only [hlt, ↓reduceIte]
        exact ih lineNo outRev (b :: lineRev) (carryLen + 1)
      · simp [hlt]

/-- **Chunk-boundary invariance of executed `grepnStepChunkBounded`:** splitting any stream
across arbitrary chunks `c1 ++ c2` yields the exact same result (both `some` and `none`). -/
theorem grepnStepChunkBounded_append (maxBytes : UInt64) (needle : List UInt8)
    (lineNo : UInt64) (carry : List UInt8) (carryLen : UInt64) (c1 c2 : List UInt8) :
    (match grepnStepChunkBounded maxBytes needle lineNo carry carryLen c1 with
     | none => none
     | some (o1, k1, cl1, l1) =>
       match grepnStepChunkBounded maxBytes needle l1 k1 cl1 c2 with
       | none => none
       | some (o2, k2, cl2, l2) => some (o1 ++ o2, k2, cl2, l2)) =
    grepnStepChunkBounded maxBytes needle lineNo carry carryLen (c1 ++ c2) := by
  simpa [grepnStepChunkBounded] using
    grepnStepRevBounded_append maxBytes needle lineNo [] (revAcc [] carry) carryLen c1 c2

private theorem grepnStepRevBounded_none_of_long_line (maxBytes : UInt64)
    (hMax : maxBytes.toNat < 2 ^ 63) (needle : List UInt8) (lineNo : UInt64)
    (outRev lineRev : List UInt8) (carryLen : UInt64) (chunk : List UInt8)
    (hNoNl : ∀ b ∈ chunk, isNewlineByte b = false)
    (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (hOver : maxBytes.toNat < carryLen.toNat + chunk.length) :
    grepnStepRevBounded maxBytes needle lineNo outRev lineRev carryLen chunk = none := by
  induction chunk generalizing lineRev carryLen with
  | nil => simp at hOver; omega
  | cons b rest ih =>
    have hb : isNewlineByte b = false := hNoNl b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => hNoNl x (List.mem_cons_of_mem b hx)
    unfold grepnStepRevBounded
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
theorem grepnStepChunkBounded_none_of_long_line (maxBytes : UInt64)
    (hMax : maxBytes.toNat < 2 ^ 63) (needle : List UInt8) (lineNo : UInt64)
    (carry : List UInt8) (carryLen : UInt64) (chunk : List UInt8)
    (hNoNl : ∀ b ∈ chunk, isNewlineByte b = false)
    (hLe : carryLen.toNat ≤ maxBytes.toNat)
    (hOver : maxBytes.toNat < carryLen.toNat + chunk.length) :
    grepnStepChunkBounded maxBytes needle lineNo carry carryLen chunk = none :=
  grepnStepRevBounded_none_of_long_line maxBytes hMax needle lineNo [] (revAcc [] carry)
    carryLen chunk hNoNl hLe hOver

/-! ## 3. Pure-Ix Actor State Machine & Driver (`runStreamGrepnDyn`) -/

/-- State machine for `runStreamGrepnDyn` (`init` is nullary constructor tag 0). -/
inductive GrepnState where
  | init
  | waitIn      (needle : List UInt8) (lineNo : UInt64) (carry : List UInt8)
                (carryLen outBytes outChunks : UInt64)
  | sendPending (needle : List UInt8) (lineNo : UInt64) (carry : List UInt8)
                (carryLen : UInt64) (pending : List UInt8) (outBytes outChunks : UInt64)
  | sendFlush   (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **Parameterized Chunk-Invariant Streaming Line-Numbered Grep** actor
driver (`ix-grepn`, `capStreamXformDyn`):
- Starts on `okCfg (StreamConfig.pattern needleStr) _`, converts `needleStr` once to
  `List UInt8`, initializes `lineNo := 1`, `carryLen := 0`, and fails closed with `errInval`
  (`22`) on any non-`.pattern` config or unexpected init event.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Runs `grepnStepChunkBounded maxLineBytes` across incoming chunks, failing closed with
  `StreamMsg.err errNoMem` -> `log 709 (12, 0)` -> `exit 12` if any single line without `\n`
  exceeds `maxLineBytes` (64 KiB).
- Lazily slices emitted bytes via `IxOS.Util.splitBytesSlice maxChunkBytes` (`1..4,093B` slabs,
  zero 64-chunk truncation cap) and flushes `grepnFlushCarry` on `eof`.
- Logs `tag=706 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on upstream
  `StreamMsg.err`, and exits `32` (`EPIPE`) on downstream close. -/
def runStreamGrepnDyn (st : GrepnState) (ev : StreamActorEvent) :
    StreamActorStep GrepnState :=
  match st with
  | GrepnState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pattern needleStr) _ =>
      StreamActorStep.recv 0
        (GrepnState.waitIn needleStr.toByteArray.data.toList 1 [] 0 0 0)
    | _ => StreamActorStep.exit errInval
  | GrepnState.waitIn needle lineNo carry carryLen outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        match grepnStepChunkBounded maxLineBytes needle lineNo carry carryLen data.data.toList with
        | none =>
          StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (GrepnState.afterErr errNoMem)
        | some (outList, carry', carryLen', lineNo') =>
          match outList with
          | [] =>
            StreamActorStep.recv 0
              (GrepnState.waitIn needle lineNo' carry' carryLen' outBytes outChunks)
          | b :: bs =>
            let (firstList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
            let first := ByteArray.mk firstList.toArray
            let n := byteArrayLenU64 first
            StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
              (GrepnState.sendPending needle lineNo' carry' carryLen' rest
                (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        let flushed := grepnFlushCarry needle lineNo carry
        match flushed with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
            (GrepnState.afterEof outBytes outChunks)
        | b :: bs =>
          let (firstList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
          let first := ByteArray.mk firstList.toArray
          let n := byteArrayLenU64 first
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
            (GrepnState.sendFlush rest (outBytes + n) (outChunks + 1))
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (GrepnState.afterErr e)
    | _ => StreamActorStep.exit 32
  | GrepnState.sendPending needle lineNo carry carryLen pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0
          (GrepnState.waitIn needle lineNo carry carryLen outBytes outChunks)
      | b :: bs =>
        let (nextList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
        let nextChunk := ByteArray.mk nextList.toArray
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (GrepnState.sendPending needle lineNo carry carryLen rest
            (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | GrepnState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (GrepnState.afterEof outBytes outChunks)
      | b :: bs =>
        let (nextList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
        let nextChunk := ByteArray.mk nextList.toArray
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (GrepnState.sendFlush rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | GrepnState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 706 outBytes outChunks (GrepnState.done 0)
    | _ => StreamActorStep.exit 32
  | GrepnState.afterErr e =>
    StreamActorStep.log 709 e 0 (GrepnState.done e)
  | GrepnState.done code =>
    StreamActorStep.exit code

/-- Fail-closed startup: `StreamConfig.file` causes `runStreamGrepnDyn` to exit immediately
with `errInval` (`22`). -/
theorem runStreamGrepnDyn_invalid_file (path : String) (info : UInt64) :
    runStreamGrepnDyn GrepnState.init
      (StreamActorEvent.okCfg (StreamConfig.file path) info) =
    StreamActorStep.exit errInval := rfl

/-- Fail-closed startup: `StreamConfig.pair` causes `runStreamGrepnDyn` to exit immediately
with `errInval` (`22`). -/
theorem runStreamGrepnDyn_invalid_pair (a b : String) (info : UInt64) :
    runStreamGrepnDyn GrepnState.init
      (StreamActorEvent.okCfg (StreamConfig.pair a b) info) =
    StreamActorStep.exit errInval := rfl

/-- Fail-closed startup: bare `StreamActorEvent.init` (without `StreamConfig.pattern`) causes
`runStreamGrepnDyn` to exit immediately with `errInval` (`22`). -/
theorem runStreamGrepnDyn_invalid_init :
    runStreamGrepnDyn GrepnState.init StreamActorEvent.init =
    StreamActorStep.exit errInval := rfl

/-- **Fail-closed line-length cap (`errNoMem = 12`):** when `grepnStepChunkBounded` returns
`none` (single line without `\n` exceeds `maxLineBytes`), `runStreamGrepnDyn` forwards
`StreamMsg.err errNoMem`, logs `tag=709 (12, 0)`, and exits `12`. -/
theorem runStreamGrepnDyn_errNoMem (needle carry : List UInt8)
    (lineNo carryLen outBytes outChunks seq info : UInt64) (data : ByteArray)
    (evAfter evDone : StreamActorEvent)
    (hNone : grepnStepChunkBounded maxLineBytes needle lineNo carry carryLen data.data.toList = none) :
    runStreamGrepnDyn (GrepnState.waitIn needle lineNo carry carryLen outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err errNoMem) (GrepnState.afterErr errNoMem) ∧
    runStreamGrepnDyn (GrepnState.afterErr errNoMem) evAfter =
      StreamActorStep.log 709 errNoMem 0 (GrepnState.done errNoMem) ∧
    runStreamGrepnDyn (GrepnState.done errNoMem) evDone =
      StreamActorStep.exit errNoMem := by
  refine ⟨?_, rfl, rfl⟩
  simp [runStreamGrepnDyn, hNone]

/-- **Bounded non-empty chunk invariant on the executed `runStreamGrepnDyn`:** every
`StreamMsg.chunk seq data` emitted by `runStreamGrepnDyn` satisfies
`1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4,093` bytes). -/
theorem runStreamGrepnDyn_chunk_bounded (st : GrepnState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : GrepnState)
    (h : runStreamGrepnDyn st ev =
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
    | okCfg cfg _ => cases cfg <;> simp [runStreamGrepnDyn] at h
    | _ => simp [runStreamGrepnDyn] at h
  | waitIn needle lineNo carry carryLen outBytes outChunks =>
    cases ev with
    | okObj msg _ =>
      cases msg with
      | chunk _ inData =>
        dsimp only [runStreamGrepnDyn] at h
        cases hstep : grepnStepChunkBounded maxLineBytes needle lineNo carry carryLen inData.data.toList with
        | none => simp [hstep] at h
        | some p =>
          rcases p with ⟨outList, carry', carryLen', lineNo'⟩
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
        dsimp only [runStreamGrepnDyn] at h
        cases hfl : grepnFlushCarry needle lineNo carry with
        | nil => simp [hfl] at h
        | cons b bs =>
          simp only [hfl] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hSliceBounds b bs
      | err _ => simp [runStreamGrepnDyn] at h
    | _ => simp [runStreamGrepnDyn] at h
  | sendPending needle lineNo carry carryLen pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamGrepnDyn] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamGrepnDyn] at h
  | sendFlush pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamGrepnDyn] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamGrepnDyn] at h
  | afterEof _ _ => cases ev <;> simp [runStreamGrepnDyn] at h
  | afterErr _ => simp [runStreamGrepnDyn] at h
  | done _ => simp [runStreamGrepnDyn] at h

/-- **Upstream error propagation:** `StreamMsg.err e` forwards `StreamMsg.err e` on `ch1`,
logs `tag=709 (e, 0)`, and exits `e`. -/
theorem runStreamGrepnDyn_stream_err (needle carry : List UInt8)
    (lineNo carryLen outBytes outChunks e info : UInt64)
    (evAfter evDone : StreamActorEvent) :
    runStreamGrepnDyn (GrepnState.waitIn needle lineNo carry carryLen outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err e) (GrepnState.afterErr e) ∧
    runStreamGrepnDyn (GrepnState.afterErr e) evAfter =
      StreamActorStep.log 709 e 0 (GrepnState.done e) ∧
    runStreamGrepnDyn (GrepnState.done e) evDone =
      StreamActorStep.exit e :=
  ⟨rfl, rfl, rfl⟩

/-- **Downstream `EPIPE` handling:** `StreamActorEvent.err 32` in any active state exits `32`. -/
theorem runStreamGrepnDyn_epipe (needle carry pending : List UInt8)
    (lineNo carryLen outBytes outChunks : UInt64) :
    runStreamGrepnDyn (GrepnState.waitIn needle lineNo carry carryLen outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamGrepnDyn (GrepnState.sendPending needle lineNo carry carryLen pending outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamGrepnDyn (GrepnState.sendFlush pending outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamGrepnDyn (GrepnState.afterEof outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 :=
  ⟨rfl, rfl, rfl, rfl⟩

end IxOS.Util.Grepn
