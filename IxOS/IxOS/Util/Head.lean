import IxOS.Util.Common

/-!
# `IxOS.Util.Head` — Pure-Ix Carry-Free O(1)-State Streaming First-`N` Lines Utility (`ix-head`)

Provides the tail-recursive, carry-free, O(1)-state, O(1)-stack, zero-`NatLib`, `Init`-only
streaming line prefix transform (`ix-head`, `capStreamXformDyn`), together with machine-checked
soundness proofs and its native `IxCC` actor driver:

- `headStepChunk` / `headAll`: streams the first `N` lines immediately byte-by-byte across
  arbitrary 4,093-byte `PF_R` chunk boundaries with **zero line buffering** (emits bytes
  immediately while `rem ≠ 0`, decrementing `rem` on each `\n` and stopping immediately once
  `rem` hits `0`), so arbitrarily long newline-free lines (> 4,093B, > 270 KiB) stream in
  constant memory with zero truncation.
- Overflow-checked `< 2^63` config parsing via `IxOS.Util.parseU64StrBound63` (rejecting
  `≥ 2^63` and `2^64` wraparound fail-closed with `errInval = 22`).
- Unbounded lazy output slicing via `IxOS.Util.splitBytesSlice maxChunkBytes` draining
  `pending : List UInt8` (never `IxOS.Fs.splitChunks`, zero 64-chunk truncation cap).
- Machine-checked theorems (standard Lean axioms only):
  - `headStepChunk_zero`, `headAll_zero`, `headAll_nil`, `headStepChunk_length_le`
  - `headStep_append` / `headStepChunk_append` & `headAll_append` (exact chunk-boundary
    invariance across arbitrary `c1 ++ c2`)
  - `headAll_isPrefix`, `headAll_length_le`, `headAll_newlines_le`,
    `headAll_eq_self_of_newlines_lt`, `headAll_idem`
  - Driver theorems directly on `runStreamHeadDyn`:
    `runStreamHeadDyn_invalid_cfg`, `runStreamHeadDyn_rejects_bad_init`,
    `runStreamHeadDyn_drain_zero`, `runStreamHeadDyn_chunk_bounded`,
    `runStreamHeadDyn_stream_err`, `runStreamHeadDyn_epipe`.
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

/-! ## 1. Carry-Free Tail-Recursive O(1)-State Streaming `head` Core -/

private def headStepRev (rem : UInt64) (outRev : List UInt8) :
    List UInt8 → List UInt8 × UInt64
  | [] => (revAcc [] outRev, rem)
  | b :: rest =>
    if u64Eq rem 0 then
      (revAcc [] outRev, 0)
    else
      let outRev' := b :: outRev
      if isNewlineByte b then
        let rem' := rem - 1
        if u64Eq rem' 0 then
          (revAcc [] outRev', 0)
        else
          headStepRev rem' outRev' rest
      else
        headStepRev rem outRev' rest

/-- Tail-recursive, carry-free, O(1)-state, O(1)-stack streaming line prefix filter (`ix-head`):
processes `chunk` with `rem` lines remaining, emitting bytes immediately without cross-chunk
line buffering and returning `(emittedBytes, newRem)`.
- When `rem == 0`, ignores `chunk` immediately and returns `([], 0)`.
- Otherwise emits every byte immediately; on `\n` (`isNewlineByte b`), decrements `rem` and
  stops immediately once `rem` hits `0`. -/
def headStepChunk (rem : UInt64) (chunk : List UInt8) : List UInt8 × UInt64 :=
  if u64Eq rem 0 then
    ([], 0)
  else
    headStepRev rem [] chunk

/-- Single-pass full-file streaming `head` (`(headStepChunk n bs).1`). -/
def headAll (n : UInt64) (bs : List UInt8) : List UInt8 :=
  (headStepChunk n bs).1

/-! ## 2. Formal Soundness & Chunk-Boundary Invariance Proofs -/

private theorem u64Eq_zero_iff (a : UInt64) : u64Eq a 0 = true ↔ a = 0 := by
  unfold u64Eq
  have hxor : a ^^^ (0 : UInt64) = a := by simp
  rw [hxor]
  cases h : a.toNat with
  | zero =>
    have ha : a = 0 := UInt64.toNat_inj.mp h
    simp [ha]
  | succ _ =>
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

/-- Stepping with `rem = 0` always ignores `chunk` and returns `([], 0)`. -/
theorem headStepChunk_zero (chunk : List UInt8) :
    headStepChunk 0 chunk = ([], 0) := rfl

/-- Emitting `0` lines from any stream always yields `[]`. -/
theorem headAll_zero (bs : List UInt8) : headAll 0 bs = [] := rfl

/-- Emitting `n` lines from an empty stream always yields `[]`. -/
theorem headAll_nil (n : UInt64) : headAll n [] = [] := by
  unfold headAll headStepChunk
  by_cases hn : u64Eq n 0 = true
  · simp [hn]
  · simp [hn, headStepRev, revAcc_eq]

private theorem headStepRev_outRev (rem : UInt64) (outRev chunk : List UInt8) :
    (let r := headStepRev rem [] chunk
     (outRev.reverse ++ r.1, r.2)) =
      headStepRev rem outRev chunk := by
  induction chunk generalizing rem outRev with
  | nil =>
    simp [headStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold headStepRev
    by_cases hr : u64Eq rem 0 = true
    · simp [hr, revAcc_eq]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        by_cases hr' : u64Eq (rem - 1) 0 = true
        · simp [hr', revAcc_eq, List.reverse_cons]
        · simp only [hr', Bool.false_eq_true, ↓reduceIte]
          rw [← ih (rem - 1) (b :: outRev), ← ih (rem - 1) [b]]
          simp [List.reverse_cons, List.append_assoc]
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        rw [← ih rem (b :: outRev), ← ih rem [b]]
        simp [List.reverse_cons, List.append_assoc]

private theorem headStepRev_zero (outRev chunk : List UInt8) :
    headStepRev 0 outRev chunk = (outRev.reverse, 0) := by
  cases chunk <;> simp [headStepRev, revAcc_eq, u64Eq_zero_eq_decide]

private theorem headStepRev_append (rem : UInt64) (outRev c1 c2 : List UInt8) :
    let r1 := headStepRev rem outRev c1
    let r2 := headStepChunk r1.2 c2
    (r1.1 ++ r2.1, r2.2) = headStepRev rem outRev (c1 ++ c2) := by
  induction c1 generalizing rem outRev with
  | nil =>
    simp only [List.nil_append]
    by_cases hr : u64Eq rem 0 = true
    · have hrem0 : rem = 0 := (u64Eq_zero_iff rem).mp hr
      subst hrem0
      simp [headStepRev_zero, headStepChunk_zero]
    · simp only [headStepRev, headStepChunk, hr, Bool.false_eq_true, ↓reduceIte,
        revAcc_eq, List.append_nil]
      exact headStepRev_outRev rem outRev c2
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
          exact ih (rem - 1) (b :: outRev)
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        exact ih rem (b :: outRev)

/-- **Chunk-boundary invariance of carry-free streaming `ix-head`:** splitting a byte stream
across arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs or 1-byte
chunks) produces the exact same `(emittedBytes, rem)` as stepping over `c1 ++ c2` at once. -/
theorem headStep_append (rem : UInt64) (c1 c2 : List UInt8) :
    let (out1, rem1) := headStepChunk rem c1
    let (out2, rem2) := headStepChunk rem1 c2
    (out1 ++ out2, rem2) = headStepChunk rem (c1 ++ c2) := by
  by_cases hr : u64Eq rem 0 = true
  · have hrem0 : rem = 0 := (u64Eq_zero_iff rem).mp hr
    subst hrem0
    simp [headStepChunk_zero]
  · unfold headStepChunk
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    simpa [headStepChunk] using headStepRev_append rem [] c1 c2

/-- Alias for `headStep_append` preserving the `headStepChunk_append` name. -/
theorem headStepChunk_append (rem : UInt64) (c1 c2 : List UInt8) :
    let (out1, rem1) := headStepChunk rem c1
    let (out2, rem2) := headStepChunk rem1 c2
    (out1 ++ out2, rem2) = headStepChunk rem (c1 ++ c2) :=
  headStep_append rem c1 c2

/-- **End-to-end 2-chunk streaming `ix-head` equivalence:** streaming `c1` then `c2` yields
the exact same output bytes as `headAll n (c1 ++ c2)` (zero carry flush needed). -/
theorem headAll_append (n : UInt64) (c1 c2 : List UInt8) :
    let (out1, rem1) := headStepChunk n c1
    let (out2, _) := headStepChunk rem1 c2
    out1 ++ out2 = headAll n (c1 ++ c2) :=
  congrArg Prod.fst (headStep_append n c1 c2)

private theorem headStepRev_spec (rem : UInt64) (outRev chunk : List UInt8) :
    let r := headStepRev rem outRev chunk
    (∃ suf, outRev.reverse ++ chunk = r.1 ++ suf ∧ (r.2 ≠ 0 → suf = [])) ∧
    (r.1.countP isNewlineByte + r.2.toNat = outRev.reverse.countP isNewlineByte + rem.toNat) := by
  induction chunk generalizing rem outRev with
  | nil =>
    refine ⟨⟨[], ?_, fun _ => rfl⟩, ?_⟩
    · simp [headStepRev, revAcc_eq]
    · simp [headStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold headStepRev
    by_cases hr : u64Eq rem 0 = true
    · have hrem0 : rem = 0 := (u64Eq_zero_iff rem).mp hr
      subst hrem0
      refine ⟨⟨b :: rest, ?_, fun hne => absurd rfl hne⟩, ?_⟩
      · simp [hr, revAcc_eq]
      · simp [hr, revAcc_eq]
    · have hremNe : rem ≠ 0 := fun hz => hr ((u64Eq_zero_iff rem).mpr hz)
      have hremPos : 0 < rem.toNat := by
        cases h : rem.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hremNe
        | succ _ => omega
      have hsubNat : (rem - 1).toNat = rem.toNat - 1 := by
        have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hremPos
        rw [UInt64.toNat_sub_of_le rem 1 hle]
        rfl
      simp only [hr, Bool.false_eq_true, ↓reduceIte]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        have hout'Count : (b :: outRev).reverse.countP isNewlineByte =
            outRev.reverse.countP isNewlineByte + 1 := by
          simp [List.reverse_cons, List.countP_append, hnl]
        by_cases hr' : u64Eq (rem - 1) 0 = true
        · simp only [hr', ↓reduceIte]
          have hsub0 : rem - 1 = 0 := (u64Eq_zero_iff (rem - 1)).mp hr'
          have hrem1 : rem.toNat = 1 := by
            have hz : (rem - 1).toNat = 0 := by rw [hsub0]; rfl
            omega
          refine ⟨⟨rest, ?_, fun hne => absurd rfl hne⟩, ?_⟩
          · simp [revAcc_eq, List.reverse_cons, List.append_assoc]
          · rw [revAcc_eq, List.append_nil, hout'Count, hrem1]
            rfl
        · simp only [hr', Bool.false_eq_true, ↓reduceIte]
          have hih := ih (rem - 1) (b :: outRev)
          rcases hih with ⟨⟨suf, hsuf, hne⟩, hcnt⟩
          refine ⟨⟨suf, ?_, hne⟩, ?_⟩
          · simpa [List.reverse_cons, List.append_assoc] using hsuf
          · rw [hout'Count, hsubNat] at hcnt
            omega
      · have hnlF : isNewlineByte b = false := by
          cases hb : isNewlineByte b
          · rfl
          · exact absurd hb hnl
        simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        have hout'Count : (b :: outRev).reverse.countP isNewlineByte =
            outRev.reverse.countP isNewlineByte := by
          simp [List.reverse_cons, List.countP_append, hnlF]
        have hih := ih rem (b :: outRev)
        rcases hih with ⟨⟨suf, hsuf, hne⟩, hcnt⟩
        refine ⟨⟨suf, ?_, hne⟩, ?_⟩
        · simpa [List.reverse_cons, List.append_assoc] using hsuf
        · rw [hout'Count] at hcnt
          exact hcnt

/-- **Per-chunk non-expansion bound:** `headStepChunk` never emits more bytes than its
incoming `chunk`. -/
theorem headStepChunk_length_le (rem : UInt64) (chunk : List UInt8) :
    (headStepChunk rem chunk).1.length ≤ chunk.length := by
  unfold headStepChunk
  by_cases hr : u64Eq rem 0 = true
  · simp [hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    rcases (headStepRev_spec rem [] chunk).1 with ⟨suf, hsuf, _⟩
    simp only [List.reverse_nil, List.nil_append] at hsuf
    have hlen := congrArg List.length hsuf
    rw [List.length_append] at hlen
    omega

/-- **Exact prefix soundness:** `headAll n bs` is always a prefix of `bs` (never invents or
alters bytes). -/
theorem headAll_isPrefix (n : UInt64) (bs : List UInt8) :
    ∃ suf, bs = headAll n bs ++ suf := by
  unfold headAll headStepChunk
  by_cases hn : u64Eq n 0 = true
  · exact ⟨bs, by simp [hn]⟩
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    rcases (headStepRev_spec n [] bs).1 with ⟨suf, hsuf, _⟩
    exact ⟨suf, by simpa using hsuf⟩

/-- **Length bound:** `headAll n bs` never exceeds the input byte length. -/
theorem headAll_length_le (n : UInt64) (bs : List UInt8) :
    (headAll n bs).length ≤ bs.length :=
  headStepChunk_length_le n bs

/-- **Line-count bound:** `headAll n bs` contains at most `n` newline (`\n`) bytes. -/
theorem headAll_newlines_le (n : UInt64) (bs : List UInt8) :
    (headAll n bs).countP isNewlineByte ≤ n.toNat := by
  unfold headAll headStepChunk
  by_cases hn : u64Eq n 0 = true
  · simp [hn]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    have hcnt := (headStepRev_spec n [] bs).2
    simp only [List.reverse_nil, List.countP_nil, Nat.zero_add] at hcnt
    omega

/-- Combined `head_bounded` theorem: `headAll n bs` is bounded both in byte length (`≤ bs.length`)
and in newline count (`≤ n.toNat`). -/
theorem head_bounded (n : UInt64) (bs : List UInt8) :
    (headAll n bs).length ≤ bs.length ∧ (headAll n bs).countP isNewlineByte ≤ n.toNat :=
  ⟨headAll_length_le n bs, headAll_newlines_le n bs⟩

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
  simp only [hnF, Bool.false_eq_true, ↓reduceIte]
  rcases headStepRev_spec n [] bs with ⟨⟨suf, hsuf, hne⟩, hcnt⟩
  simp only [List.reverse_nil, List.nil_append, List.countP_nil, Nat.zero_add] at hsuf hcnt
  have hCntBs : bs.countP isNewlineByte =
      (headStepRev n [] bs).1.countP isNewlineByte + suf.countP isNewlineByte := by
    conv => lhs; rw [hsuf]
    exact List.countP_append
  have hRemPos : 0 < (headStepRev n [] bs).2.toNat := by omega
  have hRemNe : (headStepRev n [] bs).2 ≠ 0 := by
    intro hz; rw [hz] at hRemPos; simp at hRemPos
  have hSufNil : suf = [] := hne hRemNe
  rw [hSufNil, List.append_nil] at hsuf
  exact hsuf.symm

/-- **Idempotence theorem:** taking the first `n` lines twice yields the exact same bytes as
taking the first `n` lines once. -/
theorem headAll_idem (n : UInt64) (bs : List UInt8) :
    headAll n (headAll n bs) = headAll n bs := by
  by_cases hn : u64Eq n 0 = true
  · have hn0 : n = 0 := (u64Eq_zero_iff n).mp hn
    subst hn0
    rfl
  · rcases headAll_isPrefix n bs with ⟨suf, hsuf⟩
    have h1 := headAll_append n (headAll n bs) suf
    rw [← hsuf] at h1
    dsimp only at h1
    cases hr : headStepChunk n (headAll n bs) with
    | mk out1 rem1 =>
      rw [hr] at h1
      by_cases hrem : u64Eq rem1 0 = true
      · have hrem0 : rem1 = 0 := (u64Eq_zero_iff rem1).mp hrem
        subst hrem0
        simp only [headStepChunk_zero, List.append_nil] at h1
        change (headStepChunk n (headAll n bs)).1 = headAll n bs
        rw [hr]
        exact h1
      · have hremNe : rem1 ≠ 0 := fun hz => hrem ((u64Eq_zero_iff rem1).mpr hz)
        rcases (headStepRev_spec n [] (headAll n bs)).1 with ⟨suf1, hsuf1, hne1⟩
        simp only [List.reverse_nil, List.nil_append] at hsuf1
        have hStepEq : headStepRev n [] (headAll n bs) = (out1, rem1) := by
          simpa [headStepChunk, hn] using hr
        rw [hStepEq] at hsuf1 hne1
        have hSuf1Nil : suf1 = [] := hne1 hremNe
        rw [hSuf1Nil, List.append_nil] at hsuf1
        change (headStepChunk n (headAll n bs)).1 = headAll n bs
        rw [hr]
        exact hsuf1.symm

/-! ## 3. Pure-Ix Carry-Free Actor State Machine & Driver (`runStreamHeadDyn`) -/

/-- State machine for `runStreamHeadDyn` (`init` is nullary constructor tag 0; persistent
`waitIn` state is strictly O(1) words with zero cross-chunk line buffering). -/
inductive HeadState where
  | init
  | waitIn      (rem outBytes outChunks : UInt64)
  | sendPending (rem : UInt64) (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **Carry-Free O(1)-State Streaming First-`N` Lines** actor driver
(`ix-head`, `capStreamXformDyn`):
- Starts on `okCfg (StreamConfig.pattern nStr) _`, parses `nStr` via overflow-checked
  `IxOS.Util.parseU64StrBound63` (`< 2^63`), and exits fail-closed with `errInval` (`22`) if
  invalid, `≥ 2^63`, or unexpected.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Runs carry-free `headStepChunk` across incoming chunks, emitting `1..maxChunkBytes` (4,093B)
  slabs lazily via `IxOS.Util.splitBytesSlice maxChunkBytes` (zero truncation on arbitrarily
  oversized chunks) and emitting `StreamMsg.eof` directly on `eof` (no carry flush needed).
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
      match parseU64StrBound63 nStr with
      | some n => StreamActorStep.recv 0 (HeadState.waitIn n 0 0)
      | none => StreamActorStep.exit errInval
    | _ => StreamActorStep.exit errInval
  | HeadState.waitIn rem outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        if u64Eq rem 0 then
          StreamActorStep.recv 0 (HeadState.waitIn 0 outBytes outChunks)
        else
          let (outList, rem') := headStepChunk rem data.data.toList
          match outList with
          | [] =>
            StreamActorStep.recv 0 (HeadState.waitIn rem' outBytes outChunks)
          | b :: bs =>
            let (firstList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
            let first := ByteArray.mk firstList.toArray
            let n := byteArrayLenU64 first
            StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
              (HeadState.sendPending rem' rest (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (HeadState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (HeadState.afterErr e)
    | _ => StreamActorStep.exit 32
  | HeadState.sendPending rem pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0 (HeadState.waitIn rem outBytes outChunks)
      | b :: bs =>
        let (nextList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
        let nextChunk := ByteArray.mk nextList.toArray
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (HeadState.sendPending rem rest (outBytes + n) (outChunks + 1))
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

/-- Fail-closed startup: invalid or overflowed (`≥ 2^63`) `nStr` causes `runStreamHeadDyn` to
exit immediately with `errInval` (`22`). -/
theorem runStreamHeadDyn_invalid_cfg (nStr : String) (info : UInt64)
    (h : parseU64StrBound63 nStr = none) :
    runStreamHeadDyn HeadState.init
      (StreamActorEvent.okCfg (StreamConfig.pattern nStr) info) =
    StreamActorStep.exit errInval := by
  simp [runStreamHeadDyn, h]

/-- Fail-closed startup: non-`.pattern` configs and non-`okCfg` startup events exit immediately
with `errInval` (`22`). -/
theorem runStreamHeadDyn_rejects_bad_init (ev : StreamActorEvent)
    (h : ∀ s info, ev ≠ StreamActorEvent.okCfg (StreamConfig.pattern s) info) :
    runStreamHeadDyn HeadState.init ev = StreamActorStep.exit errInval := by
  cases ev with
  | okCfg cfg info =>
    cases cfg with
    | pattern s => exact absurd rfl (h s info)
    | file _ => rfl
    | pair _ _ => rfl
  | init | okWord _ | okObj _ _ | err _ | okReply _ _ => rfl

/-- Clean upstream drain: once `rem = 0`, incoming stream chunks are drained immediately via
`recv 0` with unchanged `(outBytes, outChunks)` and zero allocation. -/
theorem runStreamHeadDyn_drain_zero (outBytes outChunks seq info : UInt64)
    (data : ByteArray) :
    runStreamHeadDyn (HeadState.waitIn 0 outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
    StreamActorStep.recv 0 (HeadState.waitIn 0 outBytes outChunks) := rfl

/-- **Bounded non-empty chunk invariant on the executed `runStreamHeadDyn`:** every
`StreamMsg.chunk seq data` emitted by `runStreamHeadDyn` satisfies
`1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4,093` bytes). -/
theorem runStreamHeadDyn_chunk_bounded (st : HeadState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : HeadState)
    (h : runStreamHeadDyn st ev =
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
        dsimp only [runStreamHeadDyn] at h
        cases hp : parseU64StrBound63 nStr <;> simp [hp] at h
      | _ => simp [runStreamHeadDyn] at h
    | _ => simp [runStreamHeadDyn] at h
  | waitIn rem outBytes outChunks =>
    cases ev with
    | okObj msg _ =>
      cases msg with
      | chunk _ inData =>
        dsimp only [runStreamHeadDyn] at h
        by_cases hr : u64Eq rem 0 = true
        · simp [hr] at h
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
          cases hout : (headStepChunk rem inData.data.toList).1 with
          | nil => simp [hout] at h
          | cons b bs =>
            simp only [hout] at h
            injection h with _ hmsg _
            injection hmsg with _ hdata
            subst hdata
            exact hSliceBounds b bs
      | eof _ _ => simp [runStreamHeadDyn] at h
      | err _ => simp [runStreamHeadDyn] at h
    | _ => simp [runStreamHeadDyn] at h
  | sendPending rem pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamHeadDyn] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamHeadDyn] at h
  | afterEof _ _ => cases ev <;> simp [runStreamHeadDyn] at h
  | afterErr _ => simp [runStreamHeadDyn] at h
  | done _ => simp [runStreamHeadDyn] at h

/-- **Upstream error propagation:** `StreamMsg.err e` forwards `StreamMsg.err e` on `ch1`,
logs `tag=709 (e, 0)`, and exits `e`. -/
theorem runStreamHeadDyn_stream_err (rem outBytes outChunks e info : UInt64)
    (evAfter evDone : StreamActorEvent) :
    runStreamHeadDyn (HeadState.waitIn rem outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err e) (HeadState.afterErr e) ∧
    runStreamHeadDyn (HeadState.afterErr e) evAfter =
      StreamActorStep.log 709 e 0 (HeadState.done e) ∧
    runStreamHeadDyn (HeadState.done e) evDone =
      StreamActorStep.exit e :=
  ⟨rfl, rfl, rfl⟩

/-- **Downstream `EPIPE` handling:** `StreamActorEvent.err 32` in any active state exits `32`. -/
theorem runStreamHeadDyn_epipe (rem outBytes outChunks : UInt64) (pending : List UInt8) :
    runStreamHeadDyn (HeadState.waitIn rem outBytes outChunks) (StreamActorEvent.err 32) =
      StreamActorStep.exit 32 ∧
    runStreamHeadDyn (HeadState.sendPending rem pending outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamHeadDyn (HeadState.afterEof outBytes outChunks) (StreamActorEvent.err 32) =
      StreamActorStep.exit 32 :=
  ⟨rfl, rfl, rfl⟩

end IxOS.Util.Head
