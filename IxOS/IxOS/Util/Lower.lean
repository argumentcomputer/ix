import IxOS.Util.Common

/-!
# `IxOS.Util.Lower` — Pure-Ix Streaming ASCII Lowercase Utility (`ix-lower`)

Provides the tail-recursive, O(1)-stack, zero-`NatLib`, `Init`-only streaming ASCII lowercase
transform (`ix-lower`, `capStreamXform`), together with machine-checked soundness, upper/lower
duality, whitespace/word/line-count preservation, lossless chunk-slicing, and chunk-invariance
proofs, plus its native `IxCC` actor driver:

- `asciiLowerByte`: branchless ASCII `'A'..'Z'` (`65..90`) → `'a'..'z'` (`97..122`) using
  `IxOS.Fs.u64Lt` (zero `NatLib`).
- `asciiLowerList` / `asciiLowerBytes`: tail-recursive O(1)-stack byte transforms safe on
  4,093-byte `PF_R` slabs.
- `takeLowerChunk`: lazy, structurally recursive O(1)-stack per-step chunk slicer (zero
  `NatLib`, zero fixed chunk-count cap) slicing at most `maxChunkBytes` (`4,093`) transformed
  bytes per `sendFrozen` transition.
- Machine-checked theorems (standard Lean axioms only):
  - `asciiLowerByte_upper`, `asciiLowerByte_other`, `asciiLowerByte_idem`
  - Upper/lower duality with `IxOS.Stream.asciiUpperByte` / `asciiUpperList` / `asciiUpperBytes`:
    `asciiLowerByte_asciiUpperByte`, `asciiUpperByte_asciiLowerByte`,
    `asciiLowerList_asciiUpperList`, `asciiUpperList_asciiLowerList`,
    `asciiLowerBytes_asciiUpperBytes`, `asciiUpperBytes_asciiLowerBytes`
  - `asciiLowerList_eq_map`, `asciiLowerList_length`, `asciiLowerList_append`,
    `asciiLowerList_idem`, `asciiLowerBytes_size`, `asciiLowerBytes_idem`
  - `asciiLowerByte_preserves_space`, `asciiLowerByte_preserves_newline`,
    `textStats_updateList_asciiLowerList`
  - Lazy chunk slicer invariants: `takeLowerChunk_spec`, `takeLowerChunk_length_le`,
    `takeLowerChunk_lossless`, `takeLowerChunk_count`, `takeLowerChunk_tail_lt`
  - Actor driver properties on `runStreamLower` (startup, fail-closed config rejection, empty
    chunk skipping, `≤ maxChunkBytes` slab-cap safety, error propagation, `eof` accounting,
    and `EPIPE` exit `32`).
- `LowerState` / `runStreamLower`: `StreamIn → StreamOut` (`capStreamXform`) actor driver
  (`init` at constructor tag 0) that lazily slices `≤ maxChunkBytes` (`4,093B`) lowered chunks
  per step without any upper chunk-count cap, logs `tag=708 (outBytes, outChunks)` on clean
  `eof`, and logs `tag=709 (errno, 0)` on `StreamMsg.err`.
-/

set_option autoImplicit false

namespace IxOS.Util.Lower

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Tail-Recursive `IxCC`-Friendly ASCII Lowercase Transform & Lazy Chunk Slicer -/

/-- Convert uppercase ASCII `'A'..'Z'` (`65..90`) to lowercase `'a'..'z'` (`97..122`),
preserving all other bytes verbatim. Uses `IxOS.Fs.u64Lt` so `IxCC` emits zero `NatLib` calls. -/
def asciiLowerByte (b : UInt8) : UInt8 :=
  let n := b.toUInt64
  if u64Lt 64 n && u64Lt n 91 then b + 32 else b

private def asciiLowerListRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: rest => asciiLowerListRev (asciiLowerByte b :: acc) rest

/-- Tail-recursive O(1)-stack ASCII lowercase over a byte list (safe on 4,093-byte chunks). -/
def asciiLowerList (bs : List UInt8) : List UInt8 :=
  revAcc [] (asciiLowerListRev [] bs)

/-- Tail-recursive O(1)-stack ASCII lowercase over a `ByteArray` chunk. -/
def asciiLowerBytes (bs : ByteArray) : ByteArray :=
  ByteArray.mk (asciiLowerList bs.data.toList).toArray

private def takeLowerChunkRev (rem count : UInt64) (acc : List UInt8) :
    List UInt8 → List UInt8 × List UInt8 × UInt64
  | [] => (acc, [], count)
  | b :: bs =>
    if u64Eq rem 0 then (acc, b :: bs, count)
    else takeLowerChunkRev (rem - 1) (count + 1) (asciiLowerByte b :: acc) bs

/-- Lazily transform and slice up to `maxChunkBytes` (`4,093`) bytes from `bs` in one
tail-recursive O(1)-stack pass (zero `NatLib`, zero fixed chunk-count limit), returning
`(loweredChunkBytes, remainingRawBytes, chunkByteCount)`. -/
def takeLowerChunk (bs : List UInt8) : List UInt8 × List UInt8 × UInt64 :=
  let (chunkRev, tail, count) := takeLowerChunkRev maxChunkBytes 0 [] bs
  (revAcc [] chunkRev, tail, count)

/-! ## 2. Formal Soundness, Duality, Chunk-Invariance & Lossless Slicer Proofs -/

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

private theorem asciiLowerByte_spec (b : UInt8) :
    asciiLowerByte b = if 64 < b.toNat ∧ b.toNat < 91 then b + 32 else b := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have h1 : u64Lt 64 b.toUInt64 = decide (64 < b.toNat) := by
    rw [u64Lt_eq_decide (by decide) (by omega), hb64]; rfl
  have h2 : u64Lt b.toUInt64 91 = decide (b.toNat < 91) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  unfold asciiLowerByte
  simp [h1, h2]

private theorem asciiUpperByte_spec' (b : UInt8) :
    asciiUpperByte b = if 96 < b.toNat ∧ b.toNat < 123 then b - 32 else b := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have h1 : u64Lt 96 b.toUInt64 = decide (96 < b.toNat) := by
    rw [u64Lt_eq_decide (by decide) (by omega), hb64]; rfl
  have h2 : u64Lt b.toUInt64 123 = decide (b.toNat < 123) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  unfold asciiUpperByte
  simp [h1, h2]

private theorem u8_add32_toNat {b : UInt8} (hhi : b.toNat ≤ 90) :
    (b + 32).toNat = b.toNat + 32 := by
  rw [UInt8.toNat_add]
  have h32 : (32 : UInt8).toNat = 32 := rfl
  rw [h32, Nat.mod_eq_of_lt (by omega)]

private theorem u8_sub32_toNat {b : UInt8} (hlo : 97 ≤ b.toNat) :
    (b - 32).toNat = b.toNat - 32 := by
  have hle : (32 : UInt8) ≤ b := UInt8.le_iff_toNat_le.mpr (by show 32 ≤ b.toNat; omega)
  exact UInt8.toNat_sub_of_le b 32 hle

/-- Exact specification on uppercase ASCII `'A'..'Z'` (`65..90`). -/
theorem asciiLowerByte_upper (b : UInt8) (hlo : 65 ≤ b.toNat) (hhi : b.toNat ≤ 90) :
    asciiLowerByte b = b + 32 := by
  rw [asciiLowerByte_spec]
  have hr : 64 < b.toNat ∧ b.toNat < 91 := ⟨by omega, by omega⟩
  simp [hr]

/-- Exact specification outside uppercase ASCII (`b < 65 ∨ 90 < b`): byte is preserved verbatim. -/
theorem asciiLowerByte_other (b : UInt8) (h : b.toNat < 65 ∨ 90 < b.toNat) :
    asciiLowerByte b = b := by
  rw [asciiLowerByte_spec]
  have hnot : ¬ (64 < b.toNat ∧ b.toNat < 91) := by omega
  simp [hnot]

/-- **Idempotence theorem:** lowercasing a byte twice equals lowercasing it once. -/
theorem asciiLowerByte_idem (b : UInt8) :
    asciiLowerByte (asciiLowerByte b) = asciiLowerByte b := by
  rw [asciiLowerByte_spec b]
  split
  · rename_i hrange
    rw [asciiLowerByte_spec (b + 32)]
    have hadd := u8_add32_toNat (b := b) (by omega)
    split
    · omega
    · rfl
  · rename_i hnot
    rw [asciiLowerByte_spec b]
    split
    · contradiction
    · rfl

/-- **Upper/lower duality (byte):** lowercasing after uppercasing equals lowercasing directly. -/
theorem asciiLowerByte_asciiUpperByte (b : UInt8) :
    asciiLowerByte (asciiUpperByte b) = asciiLowerByte b := by
  rw [asciiUpperByte_spec' b]
  split
  · rename_i hloRange
    have hsub := u8_sub32_toNat (b := b) (by omega)
    have h1 : asciiLowerByte (b - 32) = (b - 32) + 32 :=
      asciiLowerByte_upper (b - 32) (by omega) (by omega)
    have h2 : asciiLowerByte b = b :=
      asciiLowerByte_other b (Or.inr (by omega))
    rw [h1, h2]
    apply UInt8.toNat_inj.mp
    rw [u8_add32_toNat (by omega), hsub]
    omega
  · rfl

/-- **Lower/upper duality (byte):** uppercasing after lowercasing equals uppercasing directly. -/
theorem asciiUpperByte_asciiLowerByte (b : UInt8) :
    asciiUpperByte (asciiLowerByte b) = asciiUpperByte b := by
  rw [asciiLowerByte_spec b]
  split
  · rename_i hupRange
    have hadd := u8_add32_toNat (b := b) (by omega)
    rw [asciiUpperByte_spec' (b + 32), asciiUpperByte_spec' b]
    split
    · split
      · omega
      · apply UInt8.toNat_inj.mp
        rw [u8_sub32_toNat (by omega), hadd]
        omega
    · omega
  · rfl

private theorem asciiLowerListRev_eq (acc xs : List UInt8) :
    asciiLowerListRev acc xs = (xs.map asciiLowerByte).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    simp [asciiLowerListRev, ih, List.map_cons, List.reverse_cons, List.append_assoc]

/-- Specification theorem: tail-recursive `asciiLowerList` equals `List.map asciiLowerByte`. -/
theorem asciiLowerList_eq_map (bs : List UInt8) :
    asciiLowerList bs = bs.map asciiLowerByte := by
  simp [asciiLowerList, revAcc_eq, asciiLowerListRev_eq]

/-- **Length preservation:** `asciiLowerList` never alters chunk length. -/
theorem asciiLowerList_length (bs : List UInt8) :
    (asciiLowerList bs).length = bs.length := by
  rw [asciiLowerList_eq_map, List.length_map]

/-- **Chunk-boundary invariance theorem:** streaming `asciiLowerList` across any chunk split
`bs₁ ++ bs₂` yields the exact same output bytes as transforming the whole stream at once. -/
theorem asciiLowerList_append (bs₁ bs₂ : List UInt8) :
    asciiLowerList (bs₁ ++ bs₂) = asciiLowerList bs₁ ++ asciiLowerList bs₂ := by
  rw [asciiLowerList_eq_map, asciiLowerList_eq_map, asciiLowerList_eq_map, List.map_append]

/-- **List idempotence:** applying `asciiLowerList` twice equals applying it once. -/
theorem asciiLowerList_idem (bs : List UInt8) :
    asciiLowerList (asciiLowerList bs) = asciiLowerList bs := by
  rw [asciiLowerList_eq_map, asciiLowerList_eq_map, List.map_map]
  exact List.map_congr_left fun b _ => asciiLowerByte_idem b

/-- **Upper/lower duality (list):** `asciiLowerList ∘ asciiUpperList = asciiLowerList`. -/
theorem asciiLowerList_asciiUpperList (bs : List UInt8) :
    asciiLowerList (asciiUpperList bs) = asciiLowerList bs := by
  rw [asciiLowerList_eq_map, asciiUpperList_eq_map, asciiLowerList_eq_map, List.map_map]
  exact List.map_congr_left fun b _ => asciiLowerByte_asciiUpperByte b

/-- **Lower/upper duality (list):** `asciiUpperList ∘ asciiLowerList = asciiUpperList`. -/
theorem asciiUpperList_asciiLowerList (bs : List UInt8) :
    asciiUpperList (asciiLowerList bs) = asciiUpperList bs := by
  rw [asciiUpperList_eq_map, asciiLowerList_eq_map, asciiUpperList_eq_map, List.map_map]
  exact List.map_congr_left fun b _ => asciiUpperByte_asciiLowerByte b

/-- `ByteArray` size preservation: `asciiLowerBytes` preserves chunk size exactly. -/
theorem asciiLowerBytes_size (bs : ByteArray) :
    (asciiLowerBytes bs).size = bs.size := by
  unfold asciiLowerBytes ByteArray.size
  simp [asciiLowerList_length]

/-- `ByteArray` idempotence: `asciiLowerBytes (asciiLowerBytes bs) = asciiLowerBytes bs`. -/
theorem asciiLowerBytes_idem (bs : ByteArray) :
    asciiLowerBytes (asciiLowerBytes bs) = asciiLowerBytes bs := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [asciiLowerBytes, asciiLowerList_idem]

/-- `ByteArray` upper/lower duality: `asciiLowerBytes (asciiUpperBytes bs) = asciiLowerBytes bs`. -/
theorem asciiLowerBytes_asciiUpperBytes (bs : ByteArray) :
    asciiLowerBytes (asciiUpperBytes bs) = asciiLowerBytes bs := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [asciiLowerBytes, asciiUpperBytes, asciiLowerList_asciiUpperList]

/-- `ByteArray` lower/upper duality: `asciiUpperBytes (asciiLowerBytes bs) = asciiUpperBytes bs`. -/
theorem asciiUpperBytes_asciiLowerBytes (bs : ByteArray) :
    asciiUpperBytes (asciiLowerBytes bs) = asciiUpperBytes bs := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [asciiLowerBytes, asciiUpperBytes, asciiUpperList_asciiLowerList]

/-- **Whitespace preservation:** `asciiLowerByte` never alters `isSpaceByte` classification. -/
theorem asciiLowerByte_preserves_space (b : UInt8) :
    isSpaceByte (asciiLowerByte b) = isSpaceByte b := by
  rw [asciiLowerByte_spec b]
  split
  · rename_i hrange
    have hadd := u8_add32_toNat (b := b) (by omega)
    unfold isSpaceByte
    simp only [u8Eq_eq_decide]
    have hne : ∀ (x c : UInt8), x.toNat ≠ c.toNat → decide (x = c) = false := fun x c h =>
      decide_eq_false (fun heq => h (by rw [heq]))
    have hc32 : (32 : UInt8).toNat = 32 := rfl
    have hc9  : (9  : UInt8).toNat = 9  := rfl
    have hc10 : (10 : UInt8).toNat = 10 := rfl
    have hc13 : (13 : UInt8).toNat = 13 := rfl
    rw [hne (b + 32) 32 (by omega), hne (b + 32) 9 (by omega),
        hne (b + 32) 10 (by omega), hne (b + 32) 13 (by omega),
        hne b 32 (by omega), hne b 9 (by omega),
        hne b 10 (by omega), hne b 13 (by omega)]
  · rfl

/-- **Newline preservation:** `asciiLowerByte` never alters `isNewlineByte` classification. -/
theorem asciiLowerByte_preserves_newline (b : UInt8) :
    isNewlineByte (asciiLowerByte b) = isNewlineByte b := by
  rw [asciiLowerByte_spec b]
  split
  · rename_i hrange
    have hadd := u8_add32_toNat (b := b) (by omega)
    unfold isNewlineByte
    simp only [u8Eq_eq_decide]
    have hc10 : (10 : UInt8).toNat = 10 := rfl
    have h1 : b + 32 ≠ 10 := fun h => by have := congrArg UInt8.toNat h; omega
    have h2 : b ≠ 10 := fun h => by have := congrArg UInt8.toNat h; omega
    simp [h1, h2]
  · rfl

private theorem textStats_updateList_map_lower (st1 st2 : TextStats) (bs : List UInt8)
    (hb : st1.bytes = st2.bytes) (hw : st1.words = st2.words)
    (hl : st1.lines = st2.lines) (hi : st1.inW = st2.inW) :
    let s1 := TextStats.updateList st1 (bs.map asciiLowerByte)
    let s2 := TextStats.updateList st2 bs
    s1.bytes = s2.bytes ∧ s1.words = s2.words ∧ s1.lines = s2.lines ∧ s1.inW = s2.inW := by
  induction bs generalizing st1 st2 with
  | nil => exact ⟨hb, hw, hl, hi⟩
  | cons b rest ih =>
    simp only [List.map_cons, TextStats.updateList]
    apply ih
    · simp only [TextStats.stepByte, asciiLowerByte_preserves_space, hb]
      split <;> rfl
    · simp only [TextStats.stepByte, asciiLowerByte_preserves_space, hw, hi]
      split <;> rfl
    · simp only [TextStats.stepByte, asciiLowerByte_preserves_newline, asciiLowerByte_preserves_space, hl]
      split <;> rfl
    · simp only [TextStats.stepByte, asciiLowerByte_preserves_space]
      split <;> rfl

/-- **`TextStats` word/line/byte preservation:** streaming `asciiLowerList` preserves exact
byte count, word count, line count, and word-boundary state `inW` for every byte stream. -/
theorem textStats_updateList_asciiLowerList (st : TextStats) (bs : List UInt8) :
    let s1 := TextStats.updateList st (asciiLowerList bs)
    let s2 := TextStats.updateList st bs
    s1.bytes = s2.bytes ∧ s1.words = s2.words ∧ s1.lines = s2.lines ∧ s1.inW = s2.inW := by
  rw [asciiLowerList_eq_map]
  exact textStats_updateList_map_lower st st bs rfl rfl rfl rfl

private theorem takeLowerChunkRev_spec (rem count : UInt64) (acc bs : List UInt8)
    (hbound : count.toNat + rem.toNat < 2 ^ 64) :
    let r := takeLowerChunkRev rem count acc bs
    r.1.reverse = acc.reverse ++ (bs.take rem.toNat).map asciiLowerByte ∧
    r.2.1 = bs.drop rem.toNat ∧
    r.2.2.toNat = count.toNat + min rem.toNat bs.length := by
  induction bs generalizing rem count acc with
  | nil =>
    simp [takeLowerChunkRev]
  | cons b rest ih =>
    unfold takeLowerChunkRev
    by_cases hr : u64Eq rem 0 = true
    · have hrem0 : rem = 0 := (u64Eq_zero_iff rem).mp hr
      subst hrem0
      simp [hr]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      have hremNe : rem ≠ 0 := fun hz => hr ((u64Eq_zero_iff rem).mpr hz)
      have hremPos : 0 < rem.toNat := by
        cases h : rem.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hremNe
        | succ k => omega
      have hsub : (rem - 1).toNat = rem.toNat - 1 := by
        have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hremPos
        rw [UInt64.toNat_sub_of_le rem 1 hle]
        rfl
      have hadd : (count + 1).toNat = count.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hbound' : (count + 1).toNat + (rem - 1).toNat < 2 ^ 64 := by omega
      rcases ih (rem - 1) (count + 1) (asciiLowerByte b :: acc) hbound' with ⟨h1, h2, h3⟩
      obtain ⟨k, hk⟩ : ∃ k, rem.toNat = k + 1 := ⟨rem.toNat - 1, by omega⟩
      have hsubk : (rem - 1).toNat = k := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [h1, hsubk, hk, List.take_succ_cons, List.map_cons, List.reverse_cons, List.append_assoc]
        rfl
      · rw [h2, hsubk, hk, List.drop_succ_cons]
      · rw [h3, hadd, hsubk, hk, List.length_cons]
        omega

/-- **Exact specification of `takeLowerChunk`:** slices the first `maxChunkBytes` (`4,093`)
bytes transformed via `asciiLowerList`, returns the untouched remaining `tail`, and reports
exact byte count `count.toNat = chunk.length`. -/
theorem takeLowerChunk_spec (bs : List UInt8) :
    let (chunk, tail, count) := takeLowerChunk bs
    chunk = asciiLowerList (bs.take maxChunkBytes.toNat) ∧
    tail = bs.drop maxChunkBytes.toNat ∧
    count.toNat = chunk.length := by
  unfold takeLowerChunk
  have hbound : (0 : UInt64).toNat + maxChunkBytes.toNat < 2 ^ 64 := by decide
  have h := takeLowerChunkRev_spec maxChunkBytes 0 [] bs hbound
  dsimp only at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  have hchunk : revAcc [] (takeLowerChunkRev maxChunkBytes 0 [] bs).1 =
      asciiLowerList (bs.take maxChunkBytes.toNat) := by
    rw [revAcc_eq, List.append_nil, h1, List.reverse_nil, List.nil_append, asciiLowerList_eq_map]
  refine ⟨hchunk, h2, ?_⟩
  rw [hchunk, asciiLowerList_length, List.length_take, h3]
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [h0, Nat.zero_add, Nat.min_comm]

/-- **Slab-cap bound:** every chunk produced by `takeLowerChunk` has length
`≤ maxChunkBytes.toNat` (`4,093B`), guaranteeing it fits in `IxCC` size class 57. -/
theorem takeLowerChunk_length_le (bs : List UInt8) :
    (takeLowerChunk bs).1.length ≤ maxChunkBytes.toNat := by
  have h : (takeLowerChunk bs).1 = asciiLowerList (bs.take maxChunkBytes.toNat) :=
    (takeLowerChunk_spec bs).1
  rw [h, asciiLowerList_length, List.length_take]
  exact Nat.min_le_left _ _

/-- **Lossless chunking:** concatenating the sliced chunk with `asciiLowerList tail` recovers
`asciiLowerList bs` with zero dropped bytes for inputs of arbitrary length. -/
theorem takeLowerChunk_lossless (bs : List UInt8) :
    let (chunk, tail, _) := takeLowerChunk bs
    chunk ++ asciiLowerList tail = asciiLowerList bs := by
  have h1 : (takeLowerChunk bs).1 = asciiLowerList (bs.take maxChunkBytes.toNat) :=
    (takeLowerChunk_spec bs).1
  have h2 : (takeLowerChunk bs).2.1 = bs.drop maxChunkBytes.toNat :=
    (takeLowerChunk_spec bs).2.1
  show (takeLowerChunk bs).1 ++ asciiLowerList (takeLowerChunk bs).2.1 = asciiLowerList bs
  rw [h1, h2, ← asciiLowerList_append, List.take_append_drop]

/-- **Exact byte-count accounting:** `takeLowerChunk`'s `UInt64` count matches the exact length
of its emitted chunk. -/
theorem takeLowerChunk_count (bs : List UInt8) :
    (takeLowerChunk bs).2.2.toNat = (takeLowerChunk bs).1.length :=
  (takeLowerChunk_spec bs).2.2

/-- **Strict progress:** on any non-empty input `b :: rest`, `takeLowerChunk` strictly reduces
the length of the remaining `tail` (so lazy draining always terminates). -/
theorem takeLowerChunk_tail_lt (b : UInt8) (rest : List UInt8) :
    (takeLowerChunk (b :: rest)).2.1.length < (b :: rest).length := by
  have htail : (takeLowerChunk (b :: rest)).2.1 = (b :: rest).drop maxChunkBytes.toNat :=
    (takeLowerChunk_spec (b :: rest)).2.1
  rw [htail, List.length_drop, List.length_cons]
  have hcap : 0 < maxChunkBytes.toNat := by decide
  omega

/-! ## 3. Pure-Ix Actor State Machine & Driver (`runStreamLower`) -/

/-- State machine for `runStreamLower` (`init` is nullary constructor tag 0). -/
inductive LowerState where
  | init
  | waitIn      (outBytes outChunks : UInt64)
  | sendPending (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **Streaming ASCII Lowercase** actor driver (`ix-lower`, `capStreamXform`):
- Expects startup `StreamActorEvent.init` (0-arg transform; fails closed with `errInval` (`22`)
  if invoked with an unexpected `StreamConfig` or non-`init` event).
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Lazily slices at most `maxChunkBytes` (`4,093B`) lowered bytes per `sendFrozen` step via
  `takeLowerChunk`, allocating at most one `≤ 4,093B` `ByteArray` per transition and never
  truncating regardless of incoming chunk size.
- Skips empty `0`-byte incoming chunks cleanly, tracks exact `(outBytes, outChunks)` for
  `StreamMsg.eof`, propagates `StreamMsg.err` downstream (`tag=709`), logs
  `tag=708 (outBytes, outChunks)` on clean `eof`, and exits `32` on `EPIPE`. -/
def runStreamLower (st : LowerState) (ev : StreamActorEvent) :
    StreamActorStep LowerState :=
  match st with
  | LowerState.init =>
    match ev with
    | StreamActorEvent.init =>
      StreamActorStep.recv 0 (LowerState.waitIn 0 0)
    | _ => StreamActorStep.exit errInval
  | LowerState.waitIn outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        match data.data.toList with
        | [] =>
          StreamActorStep.recv 0 (LowerState.waitIn outBytes outChunks)
        | bs =>
          let (chunkBytes, tail, n) := takeLowerChunk bs
          StreamActorStep.sendFrozen 1
            (StreamMsg.chunk outChunks (ByteArray.mk chunkBytes.toArray))
            (LowerState.sendPending tail (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (LowerState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (LowerState.afterErr e)
    | _ => StreamActorStep.exit 32
  | LowerState.sendPending pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0 (LowerState.waitIn outBytes outChunks)
      | _ :: _ =>
        let (chunkBytes, tail, n) := takeLowerChunk pending
        StreamActorStep.sendFrozen 1
          (StreamMsg.chunk outChunks (ByteArray.mk chunkBytes.toArray))
          (LowerState.sendPending tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | LowerState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 708 outBytes outChunks (LowerState.done 0)
    | _ => StreamActorStep.exit 32
  | LowerState.afterErr e =>
    StreamActorStep.log 709 e 0 (LowerState.done e)
  | LowerState.done code =>
    StreamActorStep.exit code

/-- Startup transition: on `StreamActorEvent.init`, `runStreamLower` immediately begins
receiving on `ch0` with zero byte/chunk counters. -/
theorem runStreamLower_init :
    runStreamLower LowerState.init StreamActorEvent.init =
    StreamActorStep.recv 0 (LowerState.waitIn 0 0) := rfl

/-- Fail-closed startup: passing an unexpected `StreamConfig` to the 0-arg `ix-lower` actor
exits immediately with `errInval` (`22`). -/
theorem runStreamLower_rejects_cfg (cfg : StreamConfig) (info : UInt64) :
    runStreamLower LowerState.init (StreamActorEvent.okCfg cfg info) =
    StreamActorStep.exit errInval := rfl

/-- Empty incoming `StreamMsg.chunk` is skipped via `recv 0` with unchanged `(outBytes, outChunks)`. -/
theorem runStreamLower_empty_chunk (outBytes outChunks seq info : UInt64) :
    runStreamLower (LowerState.waitIn outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq ByteArray.empty) info) =
    StreamActorStep.recv 0 (LowerState.waitIn outBytes outChunks) := rfl

/-- Slab-cap safety on `runStreamLower` (`waitIn`): for any non-empty incoming chunk of
arbitrary size, the emitted `StreamMsg.chunk` satisfies `outChunk.size ≤ maxChunkBytes.toNat`. -/
theorem runStreamLower_waitIn_chunk_size_le (outBytes outChunks seq info : UInt64)
    (data : ByteArray) (h : data.data.toList ≠ []) :
    let (chunkBytes, tail, n) := takeLowerChunk data.data.toList
    runStreamLower (LowerState.waitIn outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
    StreamActorStep.sendFrozen 1
      (StreamMsg.chunk outChunks (ByteArray.mk chunkBytes.toArray))
      (LowerState.sendPending tail (outBytes + n) (outChunks + 1)) ∧
    (ByteArray.mk chunkBytes.toArray).size ≤ maxChunkBytes.toNat := by
  cases hlist : data.data.toList with
  | nil => exact absurd hlist h
  | cons b rest =>
    refine ⟨?_, ?_⟩
    · simp only [runStreamLower, hlist]; rfl
    · show (ByteArray.mk (takeLowerChunk (b :: rest)).1.toArray).size ≤ maxChunkBytes.toNat
      have hsize : (ByteArray.mk (takeLowerChunk (b :: rest)).1.toArray).size =
          (takeLowerChunk (b :: rest)).1.length := by
        unfold ByteArray.size
        exact List.size_toArray
      rw [hsize]
      exact takeLowerChunk_length_le (b :: rest)

/-- Slab-cap safety & progress on `runStreamLower` (`sendPending`): every continuation chunk
emitted from non-empty `pending` fits in `maxChunkBytes` and strictly shrinks `pending`. -/
theorem runStreamLower_sendPending_chunk_size_le (b : UInt8) (rest : List UInt8)
    (outBytes outChunks w : UInt64) :
    let (chunkBytes, tail, n) := takeLowerChunk (b :: rest)
    runStreamLower (LowerState.sendPending (b :: rest) outBytes outChunks)
      (StreamActorEvent.okWord w) =
    StreamActorStep.sendFrozen 1
      (StreamMsg.chunk outChunks (ByteArray.mk chunkBytes.toArray))
      (LowerState.sendPending tail (outBytes + n) (outChunks + 1)) ∧
    (ByteArray.mk chunkBytes.toArray).size ≤ maxChunkBytes.toNat ∧
    tail.length < (b :: rest).length := by
  refine ⟨rfl, ?_, takeLowerChunk_tail_lt b rest⟩
  show (ByteArray.mk (takeLowerChunk (b :: rest)).1.toArray).size ≤ maxChunkBytes.toNat
  have hsize : (ByteArray.mk (takeLowerChunk (b :: rest)).1.toArray).size =
      (takeLowerChunk (b :: rest)).1.length := by
    unfold ByteArray.size
    exact List.size_toArray
  rw [hsize]
  exact takeLowerChunk_length_le (b :: rest)

/-- Upstream error propagation: `StreamMsg.err e` is forwarded downstream and transitions to
`afterErr e`. -/
theorem runStreamLower_err_propagates (outBytes outChunks e info : UInt64) :
    runStreamLower (LowerState.waitIn outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
    StreamActorStep.sendFrozen 1 (StreamMsg.err e) (LowerState.afterErr e) := rfl

/-- Clean `eof` emission: `StreamMsg.eof` emits exact accumulated `(outBytes, outChunks)` counts. -/
theorem runStreamLower_eof_emits_counts (outBytes outChunks totB totC info : UInt64) :
    runStreamLower (LowerState.waitIn outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.eof totB totC) info) =
    StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
      (LowerState.afterEof outBytes outChunks) := rfl

/-- Downstream `EPIPE` during `sendPending` exits immediately with `32`. -/
theorem runStreamLower_epipe_sendPending (pending : List UInt8)
    (outBytes outChunks code : UInt64) :
    runStreamLower (LowerState.sendPending pending outBytes outChunks)
      (StreamActorEvent.err code) =
    StreamActorStep.exit 32 := rfl

/-- Downstream `EPIPE` during `afterEof` exits immediately with `32`. -/
theorem runStreamLower_epipe_afterEof (outBytes outChunks code : UInt64) :
    runStreamLower (LowerState.afterEof outBytes outChunks)
      (StreamActorEvent.err code) =
    StreamActorStep.exit 32 := rfl

/-- Upstream receive error during `waitIn` exits immediately with `32`. -/
theorem runStreamLower_epipe_waitIn (outBytes outChunks code : UInt64) :
    runStreamLower (LowerState.waitIn outBytes outChunks)
      (StreamActorEvent.err code) =
    StreamActorStep.exit 32 := rfl

end IxOS.Util.Lower
