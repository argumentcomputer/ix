import IxOS.Util.Common

/-!
# `IxOS.Util.Head` — Pure-Ix Chunk-Invariant Streaming First-`N` Lines Utility (`ix-head`)

Provides the tail-recursive, O(1)-stack, zero-`NatLib`, `Init`-only streaming line prefix
transform (`ix-head`, `capStreamXformDyn`), together with machine-checked soundness proofs
and its native `IxCC` actor driver:

- `headStepChunk` / `headFlushCarry` / `headAll`: streams the first `N` lines across arbitrary
  4,093-byte `PF_R` chunk boundaries (including a trailing partial line without `\n` when fewer
  than `N` complete lines were emitted), stopping immediately once `rem` reaches `0`.
- Machine-checked theorems (standard Lean axioms only):
  - `headFlushCarry_zero`, `headFlushCarry_nil`, `headStepChunk_zero`, `headAll_zero`, `headAll_nil`
  - `headStepChunk_append` & `headAll_append` (exact chunk-boundary invariance across any `c1 ++ c2`)
  - `headAll_isPrefix`, `headAll_length_le`, `headAll_newlines_le`,
    `headAll_eq_self_of_newlines_lt`, `headAll_idem`
  - Fail-closed startup & zero-allocation upstream drain properties on `runStreamHeadDyn`.
- `HeadState` / `runStreamHeadDyn`: `StreamIn + StreamConfig.pattern <n> → StreamOut` actor
  driver (`init` at constructor tag 0) that drains remaining upstream chunks with zero
  allocation after `rem == 0` so upstream producers complete cleanly without spurious `EPIPE`.
-/

set_option autoImplicit false

namespace IxOS.Util.Head

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Tail-Recursive O(1)-Stack Streaming `head` Core -/

private def headStepRev (rem : UInt64) (outRev lineRev : List UInt8) :
    List UInt8 → List UInt8 × List UInt8 × UInt64
  | [] =>
    if u64Eq rem 0 then
      (revAcc [] outRev, [], 0)
    else
      (revAcc [] outRev, revAcc [] lineRev, rem)
  | b :: rest =>
    if u64Eq rem 0 then
      (revAcc [] outRev, [], 0)
    else
      let lineRev' := b :: lineRev
      if isNewlineByte b then
        let outRev' := revAcc outRev (revAcc [] lineRev')
        let rem' := rem - 1
        if u64Eq rem' 0 then
          (revAcc [] outRev', [], 0)
        else
          headStepRev rem' outRev' [] rest
      else
        headStepRev rem outRev lineRev' rest

/-- Tail-recursive O(1)-stack streaming line prefix filter (`ix-head`):
processes `chunk` continuing from partial line `carry` with `rem` lines remaining, returning
`(emittedBytes, newCarry, newRem)`.
- When `rem == 0`, ignores `carry` and `chunk` immediately and returns `([], [], 0)`.
- Otherwise buffers bytes into `lineRev`; on `\n` (`isNewlineByte b`), emits the complete line
  and decrements `rem`, stopping immediately once `rem` hits `0` so no further bytes are
  buffered into `newCarry`. -/
def headStepChunk (rem : UInt64) (carry chunk : List UInt8) :
    List UInt8 × List UInt8 × UInt64 :=
  if u64Eq rem 0 then
    ([], [], 0)
  else
    headStepRev rem [] (revAcc [] carry) chunk

/-- Flush any trailing partial line remaining in `carry` at `eof`:
returns `[]` when `rem == 0` or `carry == []`, otherwise emits `carry`. -/
def headFlushCarry (rem : UInt64) (carry : List UInt8) : List UInt8 :=
  if u64Eq rem 0 then []
  else carry

/-- Single-pass full-file streaming `head` (runs `headStepChunk` from empty carry then flushes). -/
def headAll (n : UInt64) (bs : List UInt8) : List UInt8 :=
  let (out, carry, rem) := headStepChunk n [] bs
  listApp out (headFlushCarry rem carry)

/-! ## 2. Formal Soundness & Chunk-Boundary Invariance Proofs -/

private theorem u64Eq_zero_iff (a : UInt64) : u64Eq a 0 = true ↔ a = 0 := by
  unfold u64Eq
  have hxor : a ^^^ (0 : UInt64) = a := by simp
  rw [hxor]
  cases h : a.toNat with
  | zero =>
    have ha : a = 0 := UInt64.toNat_inj.mp h
    simp [ha]
  | succ k =>
    have ha : a ≠ 0 := fun hz => by subst hz; simp at h
    simp [ha]

private theorem u64Eq_zero_eq_decide (a : UInt64) : u64Eq a 0 = decide (a = 0) := by
  cases h : u64Eq a 0 with
  | true =>
    have ha : a = 0 := (u64Eq_zero_iff a).mp h
    simp [ha]
  | false =>
    have ha : a ≠ 0 := fun hz => by
      have ht : u64Eq a 0 = true := (u64Eq_zero_iff a).mpr hz
      simp [ht] at h
    simp [ha]

/-- Flushing carry when `rem = 0` always emits `[]`. -/
theorem headFlushCarry_zero (carry : List UInt8) : headFlushCarry 0 carry = [] := rfl

/-- Flushing an empty trailing carry always emits `[]`. -/
theorem headFlushCarry_nil (rem : UInt64) : headFlushCarry rem [] = [] := by
  simp [headFlushCarry]

/-- Stepping with `rem = 0` always ignores `carry` and `chunk` and returns `([], [], 0)`. -/
theorem headStepChunk_zero (carry chunk : List UInt8) :
    headStepChunk 0 carry chunk = ([], [], 0) := rfl

/-- Emitting `0` lines from any stream always yields `[]`. -/
theorem headAll_zero (bs : List UInt8) : headAll 0 bs = [] := by
  simp [headAll, headStepChunk_zero, headFlushCarry_zero, listApp_eq]

/-- Emitting `n` lines from an empty stream always yields `[]`. -/
theorem headAll_nil (n : UInt64) : headAll n [] = [] := by
  unfold headAll headStepChunk
  by_cases hn : u64Eq n 0 = true
  · simp [hn, headFlushCarry, listApp_eq]
  · simp [hn, headStepRev, revAcc_eq, headFlushCarry, listApp_eq]

private theorem headStepRev_outRev (rem : UInt64) (outRev lineRev chunk : List UInt8) :
    headStepRev rem outRev lineRev chunk =
      let r := headStepRev rem [] lineRev chunk
      (outRev.reverse ++ r.1, r.2.1, r.2.2) := by
  induction chunk generalizing rem outRev lineRev with
  | nil =>
    unfold headStepRev
    by_cases hr : u64Eq rem 0 = true <;> simp [hr, revAcc_eq]
  | cons b rest ih =>
    unfold headStepRev
    by_cases hr : u64Eq rem 0 = true
    · simp [hr, revAcc_eq]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        by_cases hr' : u64Eq (rem - 1) 0 = true
        · simp [hr', revAcc_eq, List.append_assoc]
        · simp only [hr', Bool.false_eq_true, ↓reduceIte]
          rw [ih (rem - 1) (revAcc outRev (revAcc [] (b :: lineRev))) []]
          rw [ih (rem - 1) (revAcc [] (revAcc [] (b :: lineRev))) []]
          simp [revAcc_eq, List.append_assoc]
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        exact ih rem outRev (b :: lineRev)

private theorem headStepRev_zero (outRev lineRev chunk : List UInt8) :
    headStepRev 0 outRev lineRev chunk = (outRev.reverse, [], 0) := by
  cases chunk <;> simp [headStepRev, revAcc_eq, u64Eq_zero_eq_decide]

private theorem headStepRev_append (rem : UInt64) (outRev lineRev c1 c2 : List UInt8) :
    let r1 := headStepRev rem outRev lineRev c1
    let r2 := headStepChunk r1.2.2 r1.2.1 c2
    (r1.1 ++ r2.1, r2.2.1, r2.2.2) = headStepRev rem outRev lineRev (c1 ++ c2) := by
  induction c1 generalizing rem outRev lineRev with
  | nil =>
    simp only [List.nil_append]
    by_cases hr : u64Eq rem 0 = true
    · have hrem0 : rem = 0 := (u64Eq_zero_iff rem).mp hr
      subst hrem0
      simp [headStepRev_zero, headStepChunk_zero]
    · simp only [headStepRev, hr, Bool.false_eq_true, ↓reduceIte, headStepChunk,
        revAcc_eq, List.append_nil, List.reverse_reverse]
      exact (headStepRev_outRev rem outRev lineRev c2).symm
  | cons b rest ih =>
    simp only [List.cons_append, headStepRev]
    by_cases hr : u64Eq rem 0 = true
    · simp [hr, headStepChunk_zero, revAcc_eq]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        by_cases hr' : u64Eq (rem - 1) 0 = true
        · simp [hr', headStepChunk_zero, revAcc_eq]
        · simp only [hr', Bool.false_eq_true, ↓reduceIte]
          exact ih (rem - 1) (revAcc outRev (revAcc [] (b :: lineRev))) []
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        exact ih rem outRev (b :: lineRev)

/-- **Chunk-boundary invariance of streaming `ix-head`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs) produces the exact
same `(emittedBytes, carry, rem)` as stepping over `c1 ++ c2` at once. -/
theorem headStepChunk_append (rem : UInt64) (carry c1 c2 : List UInt8) :
    let (out1, carry1, rem1) := headStepChunk rem carry c1
    let (out2, carry2, rem2) := headStepChunk rem1 carry1 c2
    (out1 ++ out2, carry2, rem2) = headStepChunk rem carry (c1 ++ c2) := by
  by_cases hr : u64Eq rem 0 = true
  · have hrem0 : rem = 0 := (u64Eq_zero_iff rem).mp hr
    subst hrem0
    simp [headStepChunk_zero]
  · unfold headStepChunk
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    simpa [headStepChunk] using headStepRev_append rem [] (revAcc [] carry) c1 c2

/-- **End-to-end 2-chunk streaming `ix-head` equivalence:** streaming `c1` then `c2` and
flushing the final carry yields the exact same output bytes as `headAll n (c1 ++ c2)`. -/
theorem headAll_append (n : UInt64) (c1 c2 : List UInt8) :
    let (out1, carry1, rem1) := headStepChunk n [] c1
    let (out2, carry2, rem2) := headStepChunk rem1 carry1 c2
    out1 ++ out2 ++ headFlushCarry rem2 carry2 = headAll n (c1 ++ c2) := by
  have h := headStepChunk_append n [] c1 c2
  dsimp only [headAll] at h ⊢
  rw [listApp_eq, ← h]

private theorem headStepRev_spec (rem : UInt64) (outRev lineRev chunk : List UInt8)
    (hLine : ∀ b ∈ lineRev, isNewlineByte b = false) :
    let r := headStepRev rem outRev lineRev chunk
    (∃ suf, outRev.reverse ++ lineRev.reverse ++ chunk = r.1 ++ r.2.1 ++ suf ∧
      (r.2.2 ≠ 0 → suf = [])) ∧
    (r.1.countP isNewlineByte + r.2.2.toNat = outRev.reverse.countP isNewlineByte + rem.toNat) ∧
    (∀ b ∈ r.2.1, isNewlineByte b = false) := by
  induction chunk generalizing rem outRev lineRev with
  | nil =>
    unfold headStepRev
    by_cases hr : u64Eq rem 0 = true
    · have hrem0 : rem = 0 := (u64Eq_zero_iff rem).mp hr
      subst hrem0
      refine ⟨⟨lineRev.reverse, ?_, fun hne => absurd rfl hne⟩, ?_, ?_⟩
      · simp [hr, revAcc_eq]
      · simp [hr, revAcc_eq]
      · simp [hr]
    · refine ⟨⟨[], ?_, fun _ => rfl⟩, ?_, ?_⟩
      · simp [hr, revAcc_eq]
      · simp [hr, revAcc_eq]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte, revAcc_eq, List.append_nil,
          List.mem_reverse]
        exact hLine
  | cons b rest ih =>
    unfold headStepRev
    by_cases hr : u64Eq rem 0 = true
    · have hrem0 : rem = 0 := (u64Eq_zero_iff rem).mp hr
      subst hrem0
      refine ⟨⟨lineRev.reverse ++ b :: rest, ?_, fun hne => absurd rfl hne⟩, ?_, ?_⟩
      · simp [hr, revAcc_eq, List.append_assoc]
      · simp [hr, revAcc_eq]
      · simp [hr]
    · have hremNe : rem ≠ 0 := fun hz => hr ((u64Eq_zero_iff rem).mpr hz)
      have hremPos : 0 < rem.toNat := by
        cases h : rem.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hremNe
        | succ k => omega
      have hsubNat : (rem - 1).toNat = rem.toNat - 1 := by
        have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hremPos
        rw [UInt64.toNat_sub_of_le rem 1 hle]
        rfl
      simp only [hr, Bool.false_eq_true, ↓reduceIte]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        have hLineCount : lineRev.reverse.countP isNewlineByte = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          rw [List.mem_reverse] at hx
          simp [hLine x hx]
        have hout'Rev : (revAcc outRev (revAcc [] (b :: lineRev))).reverse =
            outRev.reverse ++ lineRev.reverse ++ [b] := by
          simp [revAcc_eq, List.append_assoc]
        have hout'Count :
            (revAcc outRev (revAcc [] (b :: lineRev))).reverse.countP isNewlineByte =
            outRev.reverse.countP isNewlineByte + 1 := by
          rw [hout'Rev, List.countP_append, List.countP_append, hLineCount]
          simp [hnl]
        by_cases hr' : u64Eq (rem - 1) 0 = true
        · simp only [hr', ↓reduceIte]
          have hsub0 : rem - 1 = 0 := (u64Eq_zero_iff (rem - 1)).mp hr'
          have hrem1 : rem.toNat = 1 := by
            have hz : (rem - 1).toNat = 0 := by rw [hsub0]; rfl
            omega
          refine ⟨⟨rest, ?_, fun hne => absurd rfl hne⟩, ?_, ?_⟩
          · simp [revAcc_eq, List.append_assoc]
          · rw [revAcc_eq, List.append_nil, hout'Count, hrem1]
            rfl
          · simp
        · simp only [hr', Bool.false_eq_true, ↓reduceIte]
          have hih := ih (rem - 1) (revAcc outRev (revAcc [] (b :: lineRev))) []
            (fun _ hx => nomatch hx)
          rcases hih with ⟨⟨suf, hsuf, hne⟩, hcnt, hcarry⟩
          refine ⟨⟨suf, ?_, hne⟩, ?_, hcarry⟩
          · simpa [hout'Rev, List.append_assoc] using hsuf
          · rw [hout'Count, hsubNat] at hcnt
            omega
      · have hnlF : isNewlineByte b = false := by
          cases hb : isNewlineByte b
          · rfl
          · exact absurd hb hnl
        simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        have hLine' : ∀ x ∈ b :: lineRev, isNewlineByte x = false := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hnlF
          · exact hLine x hx'
        have hih := ih rem outRev (b :: lineRev) hLine'
        simpa [List.reverse_cons, List.append_assoc] using hih

/-- **Exact prefix soundness:** `headAll n bs` is always a prefix of `bs` (never invents or
alters bytes). -/
theorem headAll_isPrefix (n : UInt64) (bs : List UInt8) :
    ∃ suf, bs = headAll n bs ++ suf := by
  unfold headAll headStepChunk
  by_cases hn : u64Eq n 0 = true
  · exact ⟨bs, by simp [hn, headFlushCarry, listApp_eq]⟩
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, revAcc_eq, List.reverse_nil, List.append_nil,
      listApp_eq]
    have hsp := (headStepRev_spec n [] [] bs (fun _ hx => nomatch hx)).1
    rcases hsp with ⟨suf, hsuf, _⟩
    simp only [List.reverse_nil, List.nil_append] at hsuf
    unfold headFlushCarry
    by_cases hr : u64Eq (headStepRev n [] [] bs).2.2 0 = true
    · exact ⟨(headStepRev n [] [] bs).2.1 ++ suf, by simpa [hr, List.append_assoc] using hsuf⟩
    · exact ⟨suf, by simpa [hr, List.append_assoc] using hsuf⟩

/-- **Length bound:** `headAll n bs` never exceeds the input byte length. -/
theorem headAll_length_le (n : UInt64) (bs : List UInt8) :
    (headAll n bs).length ≤ bs.length := by
  rcases headAll_isPrefix n bs with ⟨suf, hsuf⟩
  have hlen : bs.length = (headAll n bs).length + suf.length := by
    conv => lhs; rw [hsuf]
    exact List.length_append
  omega

/-- **Line-count bound:** `headAll n bs` contains at most `n` newline (`\n`) bytes. -/
theorem headAll_newlines_le (n : UInt64) (bs : List UInt8) :
    (headAll n bs).countP isNewlineByte ≤ n.toNat := by
  unfold headAll headStepChunk
  by_cases hn : u64Eq n 0 = true
  · simp [hn, headFlushCarry, listApp_eq]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, revAcc_eq, List.reverse_nil, List.append_nil,
      listApp_eq]
    have hsp := headStepRev_spec n [] [] bs (fun _ hx => nomatch hx)
    rcases hsp with ⟨_, hcnt, hcarry⟩
    simp only [List.reverse_nil, List.countP_nil, Nat.zero_add] at hcnt
    have hCarryZero : (headFlushCarry (headStepRev n [] [] bs).2.2
        (headStepRev n [] [] bs).2.1).countP isNewlineByte = 0 := by
      unfold headFlushCarry
      by_cases hr : u64Eq (headStepRev n [] [] bs).2.2 0 = true
      · simp [hr]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        rw [List.countP_eq_zero]
        intro b hb
        simp [hcarry b hb]
    rw [List.countP_append, hCarryZero]
    omega

/-- **Full-passthrough completeness:** if `bs` contains fewer than `n` newlines, `headAll n bs`
emits the entire input stream unchanged (including any trailing partial line without `\n`). -/
theorem headAll_eq_self_of_newlines_lt (n : UInt64) (bs : List UInt8)
    (h : bs.countP isNewlineByte < n.toNat) :
    headAll n bs = bs := by
  have hnNe : n ≠ 0 := by
    intro hz; subst hz; simp at h
  have hnF : u64Eq n 0 = false := by
    rw [u64Eq_zero_eq_decide]; simp [hnNe]
  unfold headAll headStepChunk
  simp only [hnF, Bool.false_eq_true, ↓reduceIte, revAcc_eq, List.reverse_nil, List.append_nil,
    listApp_eq]
  have hsp := headStepRev_spec n [] [] bs (fun _ hx => nomatch hx)
  rcases hsp with ⟨⟨suf, hsuf, hne⟩, hcnt, _⟩
  simp only [List.reverse_nil, List.nil_append, List.countP_nil, Nat.zero_add] at hsuf hcnt
  have hCntBs : bs.countP isNewlineByte =
      (headStepRev n [] [] bs).1.countP isNewlineByte +
      (headStepRev n [] [] bs).2.1.countP isNewlineByte +
      suf.countP isNewlineByte := by
    conv => lhs; rw [hsuf]
    simp [List.countP_append, Nat.add_assoc]
  have hOutLe : (headStepRev n [] [] bs).1.countP isNewlineByte ≤ bs.countP isNewlineByte := by
    omega
  have hRemPos : 0 < (headStepRev n [] [] bs).2.2.toNat := by omega
  have hRemNe : (headStepRev n [] [] bs).2.2 ≠ 0 := by
    intro hz; rw [hz] at hRemPos; simp at hRemPos
  have hRemF : u64Eq (headStepRev n [] [] bs).2.2 0 = false := by
    rw [u64Eq_zero_eq_decide]; simp [hRemNe]
  have hSufNil : suf = [] := hne hRemNe
  unfold headFlushCarry
  simp only [hRemF, Bool.false_eq_true, ↓reduceIte]
  rw [hSufNil, List.append_nil] at hsuf
  exact hsuf.symm

/-- **Idempotence theorem:** taking the first `n` lines twice yields the exact same bytes as
taking the first `n` lines once. -/
theorem headAll_idem (n : UInt64) (bs : List UInt8) :
    headAll n (headAll n bs) = headAll n bs := by
  by_cases hn : u64Eq n 0 = true
  · have hn0 : n = 0 := (u64Eq_zero_iff n).mp hn
    subst hn0
    simp [headAll_zero]
  · rcases headAll_isPrefix n bs with ⟨suf, hsuf⟩
    have h1 := headAll_append n (headAll n bs) suf
    rw [← hsuf] at h1
    dsimp only at h1
    cases hr : headStepChunk n [] (headAll n bs) with
    | mk out1 rest1 =>
      cases rest1 with
      | mk carry1 rem1 =>
        rw [hr] at h1
        have hdef : ∀ x, headAll n x =
            let (out, carry, rem) := headStepChunk n [] x
            listApp out (headFlushCarry rem carry) := fun _ => rfl
        by_cases hrem : u64Eq rem1 0 = true
        · have hrem0 : rem1 = 0 := (u64Eq_zero_iff rem1).mp hrem
          subst hrem0
          simp only [headStepChunk_zero, headFlushCarry_zero, List.append_nil] at h1
          rw [hdef (headAll n bs), hr]
          dsimp only
          rw [headFlushCarry_zero, listApp_eq, List.append_nil]
          exact h1
        · have hremNe : rem1 ≠ 0 := fun hz => hrem ((u64Eq_zero_iff rem1).mpr hz)
          have hsp := (headStepRev_spec n [] [] (headAll n bs) (fun _ hx => nomatch hx)).1
          rcases hsp with ⟨suf1, hsuf1, hne1⟩
          simp only [List.reverse_nil, List.nil_append] at hsuf1
          have hStepEq : headStepRev n [] [] (headAll n bs) = (out1, carry1, rem1) := by
            simpa [headStepChunk, hn, revAcc_eq] using hr
          rw [hStepEq] at hsuf1 hne1
          have hSuf1Nil : suf1 = [] := hne1 hremNe
          rw [hdef (headAll n bs), hr]
          dsimp only
          rw [listApp_eq]
          unfold headFlushCarry
          simp only [hrem, Bool.false_eq_true, ↓reduceIte]
          rw [hSuf1Nil, List.append_nil] at hsuf1
          exact hsuf1.symm

/-! ## 3. Pure-Ix Actor State Machine & Driver (`runStreamHeadDyn`) -/

/-- State machine for `runStreamHeadDyn` (`init` is nullary constructor tag 0). -/
inductive HeadState where
  | init
  | waitIn      (rem : UInt64) (carry : List UInt8) (outBytes outChunks : UInt64)
  | sendPending (rem : UInt64) (carry : List UInt8) (pending : List ByteArray)
                (outBytes outChunks : UInt64)
  | sendFlush   (pending : List ByteArray) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **Parameterized Chunk-Invariant Streaming First-`N` Lines** actor driver
(`ix-head`, `capStreamXformDyn`):
- Starts on `okCfg (StreamConfig.pattern nStr) _`, parses `nStr` via `IxOS.Util.parseU64Str`
  and exits fail-closed with `errInval` (`22`) if invalid or unexpected.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Runs `headStepChunk` across incoming chunks, emits `≤ maxChunkBytes` (4,093B) chunks via
  `splitChunks`, and flushes `headFlushCarry` on `eof`.
- Once `rem` hits `0`, drains remaining upstream chunks cleanly with zero memory allocation
  until `StreamMsg.eof` or `StreamMsg.err` arrives so upstream producers never get spurious `EPIPE`.
- Logs `tag=703 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on `err`, and
  exits `32` on downstream `EPIPE`. -/
def runStreamHeadDyn (st : HeadState) (ev : StreamActorEvent) :
    StreamActorStep HeadState :=
  match st with
  | HeadState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pattern nStr) _ =>
      match parseU64Str nStr with
      | some n => StreamActorStep.recv 0 (HeadState.waitIn n [] 0 0)
      | none => StreamActorStep.exit errInval
    | _ => StreamActorStep.exit errInval
  | HeadState.waitIn rem carry outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        if u64Eq rem 0 then
          StreamActorStep.recv 0 (HeadState.waitIn 0 [] outBytes outChunks)
        else
          let (outList, carry', rem') := headStepChunk rem carry data.data.toList
          match splitChunks outList with
          | [] =>
            StreamActorStep.recv 0 (HeadState.waitIn rem' carry' outBytes outChunks)
          | first :: rest =>
            let n := byteArrayLenU64 first
            StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
              (HeadState.sendPending rem' carry' rest (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        let flushed := headFlushCarry rem carry
        match splitChunks flushed with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
            (HeadState.afterEof outBytes outChunks)
        | first :: rest =>
          let n := byteArrayLenU64 first
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
            (HeadState.sendFlush rest (outBytes + n) (outChunks + 1))
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (HeadState.afterErr e)
    | _ => StreamActorStep.exit 32
  | HeadState.sendPending rem carry pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0 (HeadState.waitIn rem carry outBytes outChunks)
      | nextChunk :: rest =>
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (HeadState.sendPending rem carry rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | HeadState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (HeadState.afterEof outBytes outChunks)
      | nextChunk :: rest =>
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (HeadState.sendFlush rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | HeadState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 703 outBytes outChunks (HeadState.done 0)
    | _ => StreamActorStep.exit 32
  | HeadState.afterErr e =>
    StreamActorStep.log 709 e 0 (HeadState.done e)
  | HeadState.done code =>
    StreamActorStep.exit code

/-- Fail-closed startup: invalid `nStr` causes `runStreamHeadDyn` to exit immediately with
`errInval` (`22`). -/
theorem runStreamHeadDyn_invalid_cfg (nStr : String) (info : UInt64)
    (h : parseU64Str nStr = none) :
    runStreamHeadDyn HeadState.init
      (StreamActorEvent.okCfg (StreamConfig.pattern nStr) info) =
    StreamActorStep.exit errInval := by
  simp [runStreamHeadDyn, h]

/-- Clean upstream drain: once `rem = 0`, incoming stream chunks are drained immediately via
`recv 0` with empty carry and unchanged `(outBytes, outChunks)`. -/
theorem runStreamHeadDyn_drain_zero (carry : List UInt8) (outBytes outChunks seq info : UInt64)
    (data : ByteArray) :
    runStreamHeadDyn (HeadState.waitIn 0 carry outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
    StreamActorStep.recv 0 (HeadState.waitIn 0 [] outBytes outChunks) := rfl

end IxOS.Util.Head
