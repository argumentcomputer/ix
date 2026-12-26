import IxOS.Util.Common

/-!
# `IxOS.Util.Cut` — Pure-Ix O(1)-State Streaming Delimiter Field Extractor (`ix-cut`)

2-arg `StreamIn + StreamConfig.pair <delim> <field> → StreamOut` transform
(`capStreamXformPair`) that extracts the 1-indexed `<field>`-th `<delim>`-separated field from
every line of an arbitrarily long byte stream across arbitrary 4,093-byte `PF_R` chunk
boundaries in **strictly O(1) persistent state** and **O(n) streaming time** with **zero line
buffering**.

## Design & Machine-Checked Guarantees
- **Zero-buffering O(1)-state streaming (`curField : UInt64`):** Tracks only the current
  1-indexed field index on the active line (starting at `1` on each line start, with `0` as an
  absorbing overflow sentinel above `2^64 - 1` so wraparound can never alias any valid
  `targetField ≥ 1`):
  - On `\n` (`10`): emits `\n` immediately and resets `curField := 1`.
  - On `delim` (non-newline): advances `curField` via `nextField` without emitting `delim`.
  - On any other byte `b`: emits `b` immediately iff `curField ≠ 0 ∧ curField = targetField`.
  - At `eof`: nothing to flush (`cutAll` handles trailing partial lines without `\n` identically
    to `\n`-terminated lines, with zero line carry buffer and zero OOM on arbitrarily long lines).
- **Non-expanding output & truncation-free lazy slicing (`takeChunkSlice`):** Every chunk
  satisfies `(cutStepChunk delim targetField curField chunk).1.length ≤ chunk.length`, and
  `runStreamCutPair` slices emitted bytes lazily in `≤ maxChunkBytes` (4,093B) slabs via
  tail-recursive `takeChunkSlice` (zero fixed chunk-count cap, so even adversarial > 262 KiB
  incoming chunks emit losslessly without silent truncation).
- **Fail-closed configuration parsing (zero silent `UInt64` wraparound):** `runStreamCutPair`
  exits `errInval` (`22`) on any non-`.pair` config, unexpected startup event, empty or
  multi-byte `delimStr` (including multi-byte UTF-8), newline delimiter `"\n"`, invalid
  decimal `fieldStr`, `field = 0`, or any decimal integer `≥ 2^64`.
- **Machine-checked formal theorems (standard Lean axioms only, zero `NatLib`):**
  - `parseFieldBytes_iff`, `parseFieldBytes_sound`, `parseFieldBytes_overflow_none`,
    `parseFieldBytes_zero_none`, `parseFieldStr_iff`, `parseFieldStr_overflow_none`
  - `takeChunkSlice_eq`, `takeChunkSlice_append`, `takeChunkSlice_fst_le`,
    `takeChunkSlice_fst_ne_nil`, `takeChunkSlice_snd_lt`, `takeChunkSlice_of_le`
  - `cutStepChunk_nil`, `cutAll_nil`, `cutStepChunk_append`, `cutAll_append`
  - `cutStepChunk_length_le`, `cutAll_length_le`, `cutStepChunk_newlines`, `cutAll_newlines`
  - `cutAll_no_delim`, `cutAll_no_delim_field1`, `cutAll_field1_idem`
  - `cutStepChunk_content`, `cutStepChunk_line`, `cutAll_partial_line`, `cutAll_line`
  - Fail-closed startup (including decimal overflow) & bounded emitted chunk theorems
    directly on `runStreamCutPair`.
-/

set_option autoImplicit false

namespace IxOS.Util.Cut

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Fail-Closed Config Parsers, Lazy Chunk Slicer & O(1)-State Streaming `cut` Core -/

/-- Parse a single non-newline delimiter byte from `delimStr` (fails closed on empty strings,
multi-byte strings including multi-byte UTF-8 characters, or `\n` = `10`). -/
def parseDelimStr (delimStr : String) : Option UInt8 :=
  match delimStr.toByteArray.data.toList with
  | [b] => if isNewlineByte b then none else some b
  | _ => none

/-- `floor((2^64 - 1) / 10) = 1844674407370955161 < 2^63` (immediate 63-bit constant). -/
private def maxFieldDiv10 : UInt64 := 1844674407370955161

private def parseFieldGo (acc : UInt64) : List UInt8 → Option UInt64
  | [] => if u64Eq acc 0 then none else some acc
  | b :: rest =>
    let v := b.toUInt64
    if u64Lt 47 v && u64Lt v 58 then
      let d := v - 48
      if !u64Eq (acc >>> (63 : UInt64)) 0 then
        none
      else if u64Lt maxFieldDiv10 acc || (u64Eq acc maxFieldDiv10 && u64Lt 5 d) then
        none
      else
        parseFieldGo (acc * 10 + d) rest
    else
      none

/-- Overflow-checked, tail-recursive, zero-`NatLib` decimal parser for a 1-indexed field
number (`1 ≤ f < 2^64`). Fails closed (`none`) on empty input, non-ASCII-digit bytes,
value `0`, or any decimal integer `≥ 2^64` (zero silent `UInt64` wraparound). -/
def parseFieldBytes : List UInt8 → Option UInt64
  | [] => none
  | bs => parseFieldGo 0 bs

/-- Parse a 1-indexed field number (`1 ≤ f < 2^64`) from `fieldStr` with full overflow
checking (fails closed on empty, non-digit, `0`, or any value `≥ 2^64`). -/
def parseFieldStr (fieldStr : String) : Option UInt64 :=
  parseFieldBytes fieldStr.toByteArray.data.toList

/-- Unbounded mathematical base-10 value of an ASCII decimal byte list (`Nat`). -/
def decBytesVal (bs : List UInt8) : Nat :=
  bs.foldl (fun a b => a * 10 + (b.toNat - 48)) 0

private def takeChunkSliceRev (rem : UInt64) (acc : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (acc, [])
  | b :: rest =>
    if u64Eq rem 0 then (acc, b :: rest)
    else takeChunkSliceRev (rem - 1) (b :: acc) rest

/-- Tail-recursive O(1)-stack lazy byte-list slicer taking at most `cap` bytes from the front
of `bs` and returning `(slice, remainder)` (zero `NatLib`, zero chunk-count truncation cap). -/
def takeChunkSlice (cap : UInt64) (bs : List UInt8) : List UInt8 × List UInt8 :=
  let (preRev, rest) := takeChunkSliceRev cap [] bs
  (revAcc [] preRev, rest)

/-- Advance the 1-indexed field counter across a delimiter byte, saturating into absorbing
overflow sentinel `0` past `2^64 - 1` so `curField` can never wrap onto any valid
`targetField ≥ 1`. -/
private def nextField (curField : UInt64) : UInt64 :=
  if u64Eq curField 0 then 0 else curField + 1

private def cutStepRev (delim : UInt8) (targetField : UInt64)
    (outRev : List UInt8) (curField : UInt64) :
    List UInt8 → List UInt8 × UInt64
  | [] => (revAcc [] outRev, curField)
  | b :: rest =>
    if isNewlineByte b then
      cutStepRev delim targetField (b :: outRev) 1 rest
    else if u8Eq b delim then
      cutStepRev delim targetField outRev (nextField curField) rest
    else
      let outRev' :=
        if !u64Eq curField 0 && u64Eq curField targetField then b :: outRev else outRev
      cutStepRev delim targetField outRev' curField rest

/-- Tail-recursive O(1)-stack, O(1)-state streaming delimiter field extractor (`ix-cut`):
processes `chunk` continuing from 1-indexed `curField` (with `0` denoting overflow past
`2^64 - 1`) and returns `(emittedBytes, nextCurField)` with zero line buffering. -/
def cutStepChunk (delim : UInt8) (targetField curField : UInt64) (chunk : List UInt8) :
    List UInt8 × UInt64 :=
  cutStepRev delim targetField [] curField chunk

/-- Single-pass full-stream 1-indexed delimiter field extraction
(`(cutStepChunk delim targetField 1 bs).1`). -/
def cutAll (delim : UInt8) (targetField : UInt64) (bs : List UInt8) : List UInt8 :=
  (cutStepChunk delim targetField 1 bs).1

/-! ## 2. Single-Line Algebraic Field Extraction Specification -/

/-- Split a single line's content bytes (excluding `\n`) on delimiter byte `delim` into
chronological fields (`splitFields ':' "a::c" = ["a", "", "c"]`, `splitFields ':' "" = [""]`). -/
def splitFields (delim : UInt8) : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: rest =>
    if u8Eq b delim then
      [] :: splitFields delim rest
    else
      match splitFields delim rest with
      | [] => [[b]]
      | f :: fs => (b :: f) :: fs

/-- 1-indexed single-line field extraction specification: returns the `fieldIdx`-th
`delim`-separated field of `content`, or `[]` if `fieldIdx = 0` or fewer than `fieldIdx`
fields exist. -/
def extractField (delim : UInt8) (fieldIdx : UInt64) (content : List UInt8) : List UInt8 :=
  if u64Eq fieldIdx 0 then []
  else (splitFields delim content).getD (fieldIdx.toNat - 1) []

/-! ## 3. Machine-Checked Soundness, Bounds & Chunk-Boundary Invariance Proofs -/

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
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

private theorem u64Eq_zero_eq_decide (x : UInt64) : u64Eq x 0 = decide (x.toNat = 0) := by
  rw [u64Eq_eq_decide]
  by_cases h : x = 0
  · subst h; rfl
  · have hne : x.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp hz)
    simp [h, hne]

private theorem decFold_ge_init (init : Nat) (bs : List UInt8) :
    init ≤ bs.foldl (fun a b => a * 10 + (b.toNat - 48)) init := by
  induction bs generalizing init with
  | nil => exact Nat.le_refl init
  | cons b rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih (init * 10 + (b.toNat - 48)))

private theorem u64_shr63_eq_zero_decide (x : UInt64) :
    u64Eq (x >>> (63 : UInt64)) 0 = decide (x.toNat < 2 ^ 63) := by
  rw [u64Eq_zero_eq_decide, UInt64.toNat_shiftRight]
  have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
  rw [h63, Nat.shiftRight_eq_div_pow]
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  by_cases hlt : x.toNat < 2 ^ 63
  · rw [Nat.div_eq_of_lt hlt]
    simp [hlt]
  · have hpos : 1 ≤ x.toNat / 2 ^ 63 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63)).mpr (by omega)
    have hne : x.toNat / 2 ^ 63 ≠ 0 := by omega
    simp [hlt, hne]

private theorem parseFieldGo_iff (acc : UInt64) (bs : List UInt8) (f : UInt64) :
    parseFieldGo acc bs = some f ↔
      (∀ b ∈ bs, 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
      0 < bs.foldl (fun a b => a * 10 + (b.toNat - 48)) acc.toNat ∧
      bs.foldl (fun a b => a * 10 + (b.toNat - 48)) acc.toNat < 2 ^ 64 ∧
      f.toNat = bs.foldl (fun a b => a * 10 + (b.toNat - 48)) acc.toNat := by
  induction bs generalizing acc with
  | nil =>
    simp only [parseFieldGo, u64Eq_zero_eq_decide, List.foldl_nil]
    have haccLt : acc.toNat < 2 ^ 64 := acc.toBitVec.isLt
    by_cases hz : acc.toNat = 0
    · simp [hz]
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · intro hEq
        subst hEq
        exact ⟨(fun _ hm => nomatch hm), by omega, haccLt, rfl⟩
      · rintro ⟨_, _, _, hf⟩
        exact UInt64.toNat_inj.mp hf.symm
  | cons b rest ih =>
    unfold parseFieldGo
    have hb256 : b.toNat < 256 := b.toBitVec.isLt
    have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
    have h47 : u64Lt 47 b.toUInt64 = decide (47 < b.toNat) := by
      rw [u64Lt_eq_decide (by decide) (by omega), hb64]; rfl
    have h58 : u64Lt b.toUInt64 58 = decide (b.toNat < 58) := by
      rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
    simp only [h47, h58, List.foldl_cons]
    by_cases hdig : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · have h47t : 47 < b.toNat := by omega
      have h58t : b.toNat < 58 := by omega
      simp only [h47t, h58t, decide_true, Bool.and_self, ↓reduceIte]
      have h48 : (48 : UInt64).toNat = 48 := rfl
      have hle48 : (48 : UInt64) ≤ b.toUInt64 :=
        UInt64.le_iff_toNat_le.mpr (by rw [h48, hb64]; omega)
      have hdNat : (b.toUInt64 - 48).toNat = b.toNat - 48 := by
        rw [UInt64.toNat_sub_of_le b.toUInt64 48 hle48, hb64, h48]
      rw [u64_shr63_eq_zero_decide]
      by_cases hhi : acc.toNat < 2 ^ 63
      · simp only [hhi, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hMaxDiv : maxFieldDiv10.toNat = 1844674407370955161 := rfl
        have hLtDiv : u64Lt maxFieldDiv10 acc = decide (1844674407370955161 < acc.toNat) := by
          rw [u64Lt_eq_decide (by rw [hMaxDiv]; decide) hhi, hMaxDiv]
        have hEqDiv : u64Eq acc maxFieldDiv10 = decide (acc.toNat = 1844674407370955161) := by
          rw [u64Eq_eq_decide]
          by_cases h : acc = maxFieldDiv10
          · subst h; simp [hMaxDiv]
          · have hne : acc.toNat ≠ 1844674407370955161 :=
              fun heq => h (UInt64.toNat_inj.mp (by rw [heq, hMaxDiv]))
            simp [h, hne]
        have hLt5 : u64Lt 5 (b.toUInt64 - 48) = decide (5 < b.toNat - 48) := by
          rw [u64Lt_eq_decide (by decide) (by rw [hdNat]; omega), hdNat]; rfl
        rw [hLtDiv, hEqDiv, hLt5]
        by_cases hov : 2 ^ 64 ≤ acc.toNat * 10 + (b.toNat - 48)
        · have hcond :
              (decide (1844674407370955161 < acc.toNat) ||
               (decide (acc.toNat = 1844674407370955161) && decide (5 < b.toNat - 48))) = true := by
            by_cases hgt : 1844674407370955161 < acc.toNat
            · simp [hgt]
            · have heq : acc.toNat = 1844674407370955161 := by omega
              have hdgt : 5 < b.toNat - 48 := by omega
              simp [heq, hdgt]
          simp only [hcond, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨_, _, hlt, _⟩
          have hge := decFold_ge_init (acc.toNat * 10 + (b.toNat - 48)) rest
          omega
        · have hcond :
              (decide (1844674407370955161 < acc.toNat) ||
               (decide (acc.toNat = 1844674407370955161) && decide (5 < b.toNat - 48))) = false := by
            have hnotgt : ¬ (1844674407370955161 < acc.toNat) := by omega
            by_cases heq : acc.toNat = 1844674407370955161
            · have hnot5 : ¬ (5 < b.toNat - 48) := by omega
              simp [heq, hnot5]
            · simp [hnotgt, heq]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          have h10 : (10 : UInt64).toNat = 10 := rfl
          have hmul : (acc * 10).toNat = acc.toNat * 10 := by
            rw [UInt64.toNat_mul, h10, Nat.mod_eq_of_lt (by omega)]
          have hnext : (acc * 10 + (b.toUInt64 - 48)).toNat = acc.toNat * 10 + (b.toNat - 48) := by
            rw [UInt64.toNat_add, hmul, hdNat, Nat.mod_eq_of_lt (by omega)]
          rw [ih (acc * 10 + (b.toUInt64 - 48)), hnext]
          constructor
          · rintro ⟨hRest, hPos, hLt, hVal⟩
            refine ⟨?_, hPos, hLt, hVal⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact hdig
            · exact hRest x hmem
          · rintro ⟨hAll, hPos, hLt, hVal⟩
            exact ⟨fun x hx => hAll x (List.mem_cons_of_mem b hx), hPos, hLt, hVal⟩
      · simp only [hhi, decide_false, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨_, _, hlt, _⟩
        have hge := decFold_ge_init (acc.toNat * 10 + (b.toNat - 48)) rest
        omega
    · have hbad : (decide (47 < b.toNat) && decide (b.toNat < 58)) = false := by
        by_cases hlo : 47 < b.toNat
        · have hhi : ¬ (b.toNat < 58) := by omega
          simp [hlo, hhi]
        · simp [hlo]
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨hAll, _, _, _⟩
      exact hdig (hAll b (List.mem_cons_self ..))

/-- **Exact biconditional soundness of `parseFieldBytes`:** succeeds with `some f` iff `bs` is
a non-empty ASCII decimal byte list whose unbounded base-10 value satisfies `1 ≤ val < 2^64`
and equals `f.toNat` losslessly (zero silent `UInt64` wraparound). -/
theorem parseFieldBytes_iff (bs : List UInt8) (f : UInt64) :
    parseFieldBytes bs = some f ↔
      bs ≠ [] ∧ (∀ b ∈ bs, 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
      1 ≤ decBytesVal bs ∧ decBytesVal bs < 2 ^ 64 ∧ f.toNat = decBytesVal bs := by
  cases bs with
  | nil =>
    simp [parseFieldBytes]
  | cons b rest =>
    unfold parseFieldBytes decBytesVal
    rw [parseFieldGo_iff 0 (b :: rest) f]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0]
    constructor
    · rintro ⟨hDig, hPos, hLt, hVal⟩
      exact ⟨List.cons_ne_nil _ _, hDig, hPos, hLt, hVal⟩
    · rintro ⟨_, hDig, hGe, hLt, hVal⟩
      exact ⟨hDig, hGe, hLt, hVal⟩

/-- **Soundness of `parseFieldBytes`:** every accepted field `some f` originates from a
non-empty ASCII decimal string with exact base-10 value `1 ≤ f.toNat < 2^64`. -/
theorem parseFieldBytes_sound (bs : List UInt8) (f : UInt64)
    (h : parseFieldBytes bs = some f) :
    bs ≠ [] ∧ (∀ b ∈ bs, 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
      1 ≤ f.toNat ∧ f.toNat < 2 ^ 64 ∧ f.toNat = decBytesVal bs := by
  rcases (parseFieldBytes_iff bs f).mp h with ⟨hne, hdig, hge, hlt, heq⟩
  exact ⟨hne, hdig, by omega, by omega, heq⟩

/-- **Fail-closed decimal overflow rejection:** every byte list whose unbounded base-10 value
is `≥ 2^64` is unconditionally rejected with `none`. -/
theorem parseFieldBytes_overflow_none (bs : List UInt8)
    (hOverflow : 2 ^ 64 ≤ decBytesVal bs) :
    parseFieldBytes bs = none := by
  cases h : parseFieldBytes bs with
  | none => rfl
  | some f =>
    rcases (parseFieldBytes_iff bs f).mp h with ⟨_, _, _, hlt, _⟩
    omega

/-- **Fail-closed zero rejection:** any byte list whose base-10 value is `0` (including `"0"`,
`"00"`, etc.) is rejected with `none`. -/
theorem parseFieldBytes_zero_none (bs : List UInt8) (hZero : decBytesVal bs = 0) :
    parseFieldBytes bs = none := by
  cases h : parseFieldBytes bs with
  | none => rfl
  | some f =>
    rcases (parseFieldBytes_iff bs f).mp h with ⟨_, _, hge, _, _⟩
    omega

/-- **Exact specification of `parseFieldStr`:** lifts `parseFieldBytes_iff` directly to UTF-8
`String` inputs. -/
theorem parseFieldStr_iff (fieldStr : String) (f : UInt64) :
    parseFieldStr fieldStr = some f ↔
      fieldStr.toByteArray.data.toList ≠ [] ∧
      (∀ b ∈ fieldStr.toByteArray.data.toList, 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
      1 ≤ decBytesVal fieldStr.toByteArray.data.toList ∧
      decBytesVal fieldStr.toByteArray.data.toList < 2 ^ 64 ∧
      f.toNat = decBytesVal fieldStr.toByteArray.data.toList :=
  parseFieldBytes_iff fieldStr.toByteArray.data.toList f

/-- **String-level decimal overflow rejection:** any `fieldStr` representing a decimal integer
`≥ 2^64` is rejected with `none` by `parseFieldStr`. -/
theorem parseFieldStr_overflow_none (fieldStr : String)
    (hOverflow : 2 ^ 64 ≤ decBytesVal fieldStr.toByteArray.data.toList) :
    parseFieldStr fieldStr = none :=
  parseFieldBytes_overflow_none fieldStr.toByteArray.data.toList hOverflow

private theorem takeChunkSliceRev_eq (rem : UInt64) (acc bs : List UInt8) :
    takeChunkSliceRev rem acc bs =
      ((bs.take rem.toNat).reverse ++ acc, bs.drop rem.toNat) := by
  induction bs generalizing rem acc with
  | nil => simp [takeChunkSliceRev]
  | cons b rest ih =>
    unfold takeChunkSliceRev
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
      rw [ih (rem - 1) (b :: acc), hsub]
      simp [List.reverse_cons, List.append_assoc]

/-- Exact functional specification of `takeChunkSlice`: splits `bs` into `(bs.take cap, bs.drop cap)`. -/
theorem takeChunkSlice_eq (cap : UInt64) (bs : List UInt8) :
    takeChunkSlice cap bs = (bs.take cap.toNat, bs.drop cap.toNat) := by
  simp [takeChunkSlice, takeChunkSliceRev_eq, revAcc_eq]

/-- **Lossless slicing:** concatenating the prefix and remainder of `takeChunkSlice cap bs`
always reconstructs `bs` verbatim. -/
theorem takeChunkSlice_append (cap : UInt64) (bs : List UInt8) :
    let (pre, rest) := takeChunkSlice cap bs
    pre ++ rest = bs := by
  simp only [takeChunkSlice_eq]
  exact List.take_append_drop cap.toNat bs

/-- **Slice upper bound:** the first component of `takeChunkSlice cap bs` has length at most `cap`. -/
theorem takeChunkSlice_fst_le (cap : UInt64) (bs : List UInt8) :
    (takeChunkSlice cap bs).1.length ≤ cap.toNat := by
  rw [takeChunkSlice_eq, List.length_take]
  exact Nat.min_le_left _ _

/-- **Non-empty progress:** when `cap ≠ 0` and `bs ≠ []`, `takeChunkSlice cap bs` produces a
non-empty slice. -/
theorem takeChunkSlice_fst_ne_nil (cap : UInt64) (bs : List UInt8)
    (hCap : cap ≠ 0) (hBs : bs ≠ []) :
    (takeChunkSlice cap bs).1 ≠ [] := by
  rw [takeChunkSlice_eq]
  cases bs with
  | nil => exact absurd rfl hBs
  | cons b rest =>
    cases h : cap.toNat with
    | zero => exact absurd (UInt64.toNat_inj.mp h) hCap
    | succ k => simp

/-- **Strict termination progress:** when `cap ≠ 0` and `bs ≠ []`, the remainder returned by
`takeChunkSlice cap bs` is strictly shorter than `bs`. -/
theorem takeChunkSlice_snd_lt (cap : UInt64) (bs : List UInt8)
    (hCap : cap ≠ 0) (hBs : bs ≠ []) :
    (takeChunkSlice cap bs).2.length < bs.length := by
  rw [takeChunkSlice_eq, List.length_drop]
  have hCapPos : 0 < cap.toNat := by
    cases h : cap.toNat with
    | zero => exact absurd (UInt64.toNat_inj.mp h) hCap
    | succ k => omega
  have hBsPos : 0 < bs.length := by
    cases bs with
    | nil => exact absurd rfl hBs
    | cons _ _ => simp
  omega

/-- **Fast-path single-slab slicing:** when `bs.length ≤ cap.toNat`, `takeChunkSlice cap bs`
returns `(bs, [])`. -/
theorem takeChunkSlice_of_le (cap : UInt64) (bs : List UInt8) (h : bs.length ≤ cap.toNat) :
    takeChunkSlice cap bs = (bs, []) := by
  rw [takeChunkSlice_eq, List.take_of_length_le h, List.drop_of_length_le h]

/-- Stepping over an empty chunk emits `[]` and preserves `curField`. -/
theorem cutStepChunk_nil (delim : UInt8) (targetField curField : UInt64) :
    cutStepChunk delim targetField curField [] = ([], curField) := rfl

/-- Running `cutAll` on an empty byte stream always produces `[]`. -/
theorem cutAll_nil (delim : UInt8) (targetField : UInt64) :
    cutAll delim targetField [] = [] := rfl

private theorem cutStepRev_outRev (delim : UInt8) (targetField : UInt64)
    (outRev : List UInt8) (curField : UInt64) (chunk : List UInt8) :
    (let r := cutStepRev delim targetField [] curField chunk
     (outRev.reverse ++ r.1, r.2)) =
      cutStepRev delim targetField outRev curField chunk := by
  induction chunk generalizing outRev curField with
  | nil =>
    simp [cutStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold cutStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      rw [← ih (b :: outRev) 1, ← ih [b] 1]
      simp [List.reverse_cons, List.append_assoc]
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      by_cases hdel : u8Eq b delim = true
      · simp only [hdel, ↓reduceIte]
        exact ih outRev (nextField curField)
      · simp only [hdel, Bool.false_eq_true, ↓reduceIte]
        by_cases hmatch : (!u64Eq curField 0 && u64Eq curField targetField) = true
        · simp only [hmatch, ↓reduceIte]
          rw [← ih (b :: outRev) curField, ← ih [b] curField]
          simp [List.reverse_cons, List.append_assoc]
        · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
          exact ih outRev curField

private theorem cutStepRev_append (delim : UInt8) (targetField : UInt64)
    (outRev : List UInt8) (curField : UInt64) (c1 c2 : List UInt8) :
    let r1 := cutStepRev delim targetField outRev curField c1
    let r2 := cutStepRev delim targetField [] r1.2 c2
    (r1.1 ++ r2.1, r2.2) = cutStepRev delim targetField outRev curField (c1 ++ c2) := by
  induction c1 generalizing outRev curField with
  | nil =>
    simp only [List.nil_append, cutStepRev, revAcc_eq, List.append_nil]
    exact cutStepRev_outRev delim targetField outRev curField c2
  | cons b rest ih =>
    simp only [List.cons_append, cutStepRev]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      exact ih (b :: outRev) 1
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      by_cases hdel : u8Eq b delim = true
      · simp only [hdel, ↓reduceIte]
        exact ih outRev (nextField curField)
      · simp only [hdel, Bool.false_eq_true, ↓reduceIte]
        exact ih _ curField

/-- **Chunk-boundary invariance of streaming `ix-cut`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs) produces the exact
same emitted bytes and final `curField` as stepping over `c1 ++ c2` at once. -/
theorem cutStepChunk_append (delim : UInt8) (targetField curField : UInt64)
    (c1 c2 : List UInt8) :
    let (out1, cur1) := cutStepChunk delim targetField curField c1
    let (out2, cur2) := cutStepChunk delim targetField cur1 c2
    (out1 ++ out2, cur2) = cutStepChunk delim targetField curField (c1 ++ c2) := by
  simpa [cutStepChunk] using cutStepRev_append delim targetField [] curField c1 c2

/-- **End-to-end 2-chunk streaming `ix-cut` equivalence:** streaming `c1` then `c2` yields
the exact same output bytes as `cutAll delim targetField (c1 ++ c2)`. -/
theorem cutAll_append (delim : UInt8) (targetField : UInt64) (c1 c2 : List UInt8) :
    let (out1, cur1) := cutStepChunk delim targetField 1 c1
    let (out2, _) := cutStepChunk delim targetField cur1 c2
    out1 ++ out2 = cutAll delim targetField (c1 ++ c2) := by
  have h := cutStepChunk_append delim targetField 1 c1 c2
  exact congrArg Prod.fst h

private theorem cutStepRev_length_le (delim : UInt8) (targetField : UInt64)
    (outRev : List UInt8) (curField : UInt64) (chunk : List UInt8) :
    (cutStepRev delim targetField outRev curField chunk).1.length ≤
      outRev.length + chunk.length := by
  induction chunk generalizing outRev curField with
  | nil =>
    simp [cutStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold cutStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte, List.length_cons]
      have hih := ih (b :: outRev) 1
      rw [List.length_cons] at hih
      omega
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      by_cases hdel : u8Eq b delim = true
      · simp only [hdel, ↓reduceIte]
        have hih := ih outRev (nextField curField)
        omega
      · simp only [hdel, Bool.false_eq_true, ↓reduceIte]
        have hlen :
            (if (!u64Eq curField 0 && u64Eq curField targetField) = true
             then b :: outRev else outRev).length ≤ outRev.length + 1 := by
          split <;> simp
        have hih :=
          ih (if (!u64Eq curField 0 && u64Eq curField targetField) = true then b :: outRev else outRev)
            curField
        omega

/-- **Non-expanding chunk length bound:** `cutStepChunk` never emits more bytes than it consumes
(so every `≤ 4,093B` `PF_R` input chunk produces at most `≤ 4,093B` output). -/
theorem cutStepChunk_length_le (delim : UInt8) (targetField curField : UInt64)
    (chunk : List UInt8) :
    (cutStepChunk delim targetField curField chunk).1.length ≤ chunk.length := by
  simpa [cutStepChunk] using cutStepRev_length_le delim targetField [] curField chunk

/-- **Non-expanding full-stream length bound:** `cutAll` never exceeds input byte length. -/
theorem cutAll_length_le (delim : UInt8) (targetField : UInt64) (bs : List UInt8) :
    (cutAll delim targetField bs).length ≤ bs.length :=
  cutStepChunk_length_le delim targetField 1 bs

private theorem cutStepRev_newlines (delim : UInt8) (targetField : UInt64)
    (outRev : List UInt8) (curField : UInt64) (chunk : List UInt8) :
    (cutStepRev delim targetField outRev curField chunk).1.countP isNewlineByte =
      outRev.reverse.countP isNewlineByte + chunk.countP isNewlineByte := by
  induction chunk generalizing outRev curField with
  | nil =>
    simp [cutStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold cutStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte, List.countP_cons]
      rw [ih (b :: outRev) 1]
      simp [List.reverse_cons, List.countP_append, hnl]
      omega
    · have hnlF : isNewlineByte b = false := by
        cases hb : isNewlineByte b
        · rfl
        · exact absurd hb hnl
      simp only [hnl, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      by_cases hdel : u8Eq b delim = true
      · simp only [hdel, ↓reduceIte]
        exact ih outRev (nextField curField)
      · simp only [hdel, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ curField]
        split
        · simp [List.reverse_cons, List.countP_append, hnlF]
        · rfl

/-- **Exact newline preservation:** `cutStepChunk` emits one `\n` for every `\n` in `chunk`
and never introduces or deletes newlines. -/
theorem cutStepChunk_newlines (delim : UInt8) (targetField curField : UInt64)
    (chunk : List UInt8) :
    (cutStepChunk delim targetField curField chunk).1.countP isNewlineByte =
      chunk.countP isNewlineByte := by
  simpa [cutStepChunk] using cutStepRev_newlines delim targetField [] curField chunk

/-- **Full-stream newline preservation:** `cutAll` preserves line count 1-to-1. -/
theorem cutAll_newlines (delim : UInt8) (targetField : UInt64) (bs : List UInt8) :
    (cutAll delim targetField bs).countP isNewlineByte = bs.countP isNewlineByte :=
  cutStepChunk_newlines delim targetField 1 bs

private theorem cutStepRev_no_delim (delim : UInt8) (targetField : UInt64)
    (outRev : List UInt8) (curField : UInt64) (chunk : List UInt8)
    (hNe : delim ≠ 10) (hOut : delim ∉ outRev) :
    delim ∉ (cutStepRev delim targetField outRev curField chunk).1 := by
  induction chunk generalizing outRev curField with
  | nil =>
    simpa [cutStepRev, revAcc_eq] using hOut
  | cons b rest ih =>
    unfold cutStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      have hb10 : b = 10 := by
        unfold isNewlineByte at hnl
        rw [u8Eq_eq_decide] at hnl
        exact of_decide_eq_true hnl
      have hOut' : delim ∉ b :: outRev := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hNe hb10
        · exact hOut hrest
      exact ih (b :: outRev) 1 hOut'
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      by_cases hdel : u8Eq b delim = true
      · simp only [hdel, ↓reduceIte]
        exact ih outRev (nextField curField) hOut
      · simp only [hdel, Bool.false_eq_true, ↓reduceIte]
        have hbNe : delim ≠ b := by
          intro heq
          subst heq
          have ht : u8Eq delim delim = true := by rw [u8Eq_eq_decide]; simp
          exact hdel ht
        apply ih _ curField
        split
        · intro hmem
          rcases List.mem_cons.mp hmem with heq | hrest
          · exact hbNe heq
          · exact hOut hrest
        · exact hOut

/-- **Delimiter elimination:** when `delim ≠ 10` (`\n`), the output of `cutAll` never contains
the delimiter byte `delim`. -/
theorem cutAll_no_delim (delim : UInt8) (targetField : UInt64) (bs : List UInt8)
    (hNe : delim ≠ 10) :
    delim ∉ cutAll delim targetField bs :=
  cutStepRev_no_delim delim targetField [] 1 bs hNe (by simp)

private theorem cutStepRev_no_delim_field1 (delim : UInt8) (outRev chunk : List UInt8)
    (hNoDelim : delim ∉ chunk) :
    cutStepRev delim 1 outRev 1 chunk = (outRev.reverse ++ chunk, 1) := by
  induction chunk generalizing outRev with
  | nil =>
    simp [cutStepRev, revAcc_eq]
  | cons b rest ih =>
    have hbNe : b ≠ delim := fun h => hNoDelim (by subst h; exact List.mem_cons_self ..)
    have hRest : delim ∉ rest := fun h => hNoDelim (List.mem_cons_of_mem b h)
    have hdelF : u8Eq b delim = false := by
      rw [u8Eq_eq_decide]
      simp [hbNe]
    have h1match : (!u64Eq (1 : UInt64) 0 && u64Eq (1 : UInt64) 1) = true := rfl
    unfold cutStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      rw [ih (b :: outRev) hRest]
      simp [List.reverse_cons, List.append_assoc]
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte, hdelF, h1match]
      rw [ih (b :: outRev) hRest]
      simp [List.reverse_cons, List.append_assoc]

/-- **Delimiter-free field-1 identity:** whenever `delim ∉ bs`, extracting field `1`
preserves the entire stream verbatim (`cutAll delim 1 bs = bs`). -/
theorem cutAll_no_delim_field1 (delim : UInt8) (bs : List UInt8)
    (hNoDelim : delim ∉ bs) :
    cutAll delim 1 bs = bs := by
  unfold cutAll cutStepChunk
  rw [cutStepRev_no_delim_field1 delim [] bs hNoDelim]
  simp

/-- **Field-1 idempotence:** for any non-newline delimiter `delim`, extracting field `1` twice
produces the exact same byte stream as extracting field `1` once. -/
theorem cutAll_field1_idem (delim : UInt8) (bs : List UInt8) (hDelimNeNl : delim ≠ 10) :
    cutAll delim 1 (cutAll delim 1 bs) = cutAll delim 1 bs :=
  cutAll_no_delim_field1 delim (cutAll delim 1 bs)
    (cutAll_no_delim delim 1 bs hDelimNeNl)

/-! ### Exact Single-Line Field Extraction Equivalence (`cutStepChunk` ↔ `extractField`) -/

private def encodeField (k : Nat) : UInt64 :=
  if k < 2 ^ 64 then UInt64.ofNat k else 0

private theorem encodeField_one : encodeField 1 = 1 := rfl

private theorem nextField_encodeField {k : Nat} (hk : 1 ≤ k) :
    nextField (encodeField k) = encodeField (k + 1) := by
  unfold nextField encodeField
  by_cases hlt : k < 2 ^ 64
  · have htoNat : (UInt64.ofNat k).toNat = k := by
      change (BitVec.ofNat 64 k).toNat = k
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hnz : u64Eq (UInt64.ofNat k) 0 = false := by
      rw [u64Eq_zero_eq_decide, htoNat]
      simp [Nat.ne_of_gt hk]
    simp only [hlt, ↓reduceIte, hnz, Bool.false_eq_true]
    by_cases hlt' : k + 1 < 2 ^ 64
    · simp only [hlt', ↓reduceIte]
      apply UInt64.toNat_inj.mp
      have htoNat' : (UInt64.ofNat (k + 1)).toNat = k + 1 := by
        change (BitVec.ofNat 64 (k + 1)).toNat = k + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, htoNat, h1, htoNat', Nat.mod_eq_of_lt hlt']
    · simp only [hlt', ↓reduceIte]
      apply UInt64.toNat_inj.mp
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have heq : k + 1 = 2 ^ 64 := by omega
      rw [UInt64.toNat_add, htoNat, h1, heq, h0]
  · have hlt' : ¬ (k + 1 < 2 ^ 64) := by omega
    have hz : u64Eq (0 : UInt64) 0 = true := rfl
    simp [hlt, hlt', hz]

private theorem matchField_encodeField {k : Nat} (hk : 1 ≤ k) (targetField : UInt64) :
    (!u64Eq (encodeField k) 0 && u64Eq (encodeField k) targetField) =
      decide (k = targetField.toNat) := by
  have htfLt : targetField.toNat < 2 ^ 64 := targetField.toBitVec.isLt
  unfold encodeField
  by_cases hlt : k < 2 ^ 64
  · have htoNat : (UInt64.ofNat k).toNat = k := by
      change (BitVec.ofNat 64 k).toNat = k
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hnz : u64Eq (UInt64.ofNat k) 0 = false := by
      rw [u64Eq_zero_eq_decide, htoNat]
      simp [Nat.ne_of_gt hk]
    simp only [hlt, ↓reduceIte, hnz, Bool.not_false, Bool.true_and, u64Eq_eq_decide]
    by_cases heq : k = targetField.toNat
    · have hu : UInt64.ofNat k = targetField := UInt64.toNat_inj.mp (by rw [htoNat, heq])
      rw [hu]
      simp [heq]
    · simp only [heq, decide_false, decide_eq_false_iff_not]
      intro h
      exact heq (by rw [← htoNat, h])
  · have hne : k ≠ targetField.toNat := by omega
    have hz : u64Eq (0 : UInt64) 0 = true := rfl
    simp [hlt, hz, hne]

private theorem splitFields_ne_nil (delim : UInt8) (content : List UInt8) :
    splitFields delim content ≠ [] := by
  cases content with
  | nil => simp [splitFields]
  | cons b rest =>
    unfold splitFields
    split
    · simp
    · cases splitFields delim rest <;> simp

private theorem cutStepRev_content_spec (delim : UInt8) (targetField : UInt64)
    (outRev : List UInt8) (k : Nat) (hk : 1 ≤ k) (content : List UInt8)
    (hNoNl : ∀ b ∈ content, isNewlineByte b = false) :
    (cutStepRev delim targetField outRev (encodeField k) content).1 =
      outRev.reverse ++
        (if k ≤ targetField.toNat
         then (splitFields delim content).getD (targetField.toNat - k) []
         else []) := by
  induction content generalizing outRev k with
  | nil =>
    simp only [cutStepRev, revAcc_eq, List.append_nil, splitFields]
    split
    · cases (targetField.toNat - k) <;> simp
    · simp
  | cons b rest ih =>
    have hbNoNl : isNewlineByte b = false := hNoNl b (List.mem_cons_self ..)
    have hRestNoNl : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => hNoNl x (List.mem_cons_of_mem b hx)
    unfold cutStepRev
    simp only [hbNoNl, Bool.false_eq_true, ↓reduceIte]
    by_cases hdel : u8Eq b delim = true
    · simp only [hdel, ↓reduceIte, nextField_encodeField hk]
      rw [ih outRev (k + 1) (by omega) hRestNoNl]
      have hsfCons : splitFields delim (b :: rest) = [] :: splitFields delim rest := by
        simp [splitFields, hdel]
      rw [hsfCons]
      by_cases hle : k ≤ targetField.toNat
      · by_cases heq : k = targetField.toNat
        · have hnot : ¬ (k + 1 ≤ targetField.toNat) := by omega
          have hsub : targetField.toNat - k = 0 := by omega
          simp [hle, hnot, hsub]
        · have hle' : k + 1 ≤ targetField.toNat := by omega
          have hsub : targetField.toNat - k = (targetField.toNat - (k + 1)) + 1 := by omega
          simp [hle, hle', hsub]
      · have hnot : ¬ (k + 1 ≤ targetField.toNat) := by omega
        simp [hle, hnot]
    · simp only [hdel, Bool.false_eq_true, ↓reduceIte, matchField_encodeField hk]
      have hRestNe := splitFields_ne_nil delim rest
      cases hsf : splitFields delim rest with
      | nil => exact absurd hsf hRestNe
      | cons f fs =>
        have hsfCons : splitFields delim (b :: rest) = (b :: f) :: fs := by
          simp [splitFields, hdel, hsf]
        rw [hsfCons]
        by_cases heq : k = targetField.toNat
        · simp only [heq, decide_true, ↓reduceIte]
          rw [ih (b :: outRev) targetField.toNat (by omega) hRestNoNl]
          simp [hsf, Nat.sub_self, List.reverse_cons, List.append_assoc]
        · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [ih outRev k hk hRestNoNl]
          rw [hsf]
          by_cases hle : k ≤ targetField.toNat
          · cases hd : targetField.toNat - k with
            | zero => omega
            | succ m => simp [hle]
          · simp [hle]

/-- **Single-line content exactness:** stepping `cutStepChunk` from `curField = 1` across a
newline-free byte list `content` produces `extractField delim targetField content`. -/
theorem cutStepChunk_content (delim : UInt8) (targetField : UInt64) (content : List UInt8)
    (hNoNl : ∀ b ∈ content, isNewlineByte b = false) :
    (cutStepChunk delim targetField 1 content).1 =
      extractField delim targetField content := by
  unfold cutStepChunk extractField
  have h := cutStepRev_content_spec delim targetField [] 1 (Nat.le_refl 1) content hNoNl
  rw [encodeField_one, List.reverse_nil, List.nil_append] at h
  rw [h, u64Eq_zero_eq_decide]
  by_cases hz : targetField.toNat = 0
  · simp [hz]
  · have hle : 1 ≤ targetField.toNat := by omega
    simp [hz, hle]

/-- **Single `\n`-terminated line exactness:** stepping `cutStepChunk` from `curField = 1`
across `content ++ [10]` (where `content` contains no `\n`) emits
`extractField delim targetField content ++ [10]` and resets `curField` back to `1`. -/
theorem cutStepChunk_line (delim : UInt8) (targetField : UInt64) (content : List UInt8)
    (hNoNl : ∀ b ∈ content, isNewlineByte b = false) :
    cutStepChunk delim targetField 1 (content ++ [10]) =
      (extractField delim targetField content ++ [10], 1) := by
  have hApp := cutStepChunk_append delim targetField 1 content [10]
  have hNl : ∀ cf : UInt64, cutStepChunk delim targetField cf [10] = ([10], 1) := fun cf => by
    have h10 : isNewlineByte 10 = true := rfl
    simp [cutStepChunk, cutStepRev, h10, revAcc_eq]
  cases hc : cutStepChunk delim targetField 1 content with
  | mk out1 cur1 =>
    rw [hc] at hApp
    dsimp only at hApp
    rw [hNl cur1] at hApp
    dsimp only at hApp
    have hout : out1 = extractField delim targetField content := by
      have h1 := cutStepChunk_content delim targetField content hNoNl
      rw [hc] at h1
      exact h1
    rw [← hApp, hout]

/-- **Full-stream partial-line exactness:** for a newline-free stream `content`,
`cutAll delim targetField content = extractField delim targetField content`. -/
theorem cutAll_partial_line (delim : UInt8) (targetField : UInt64) (content : List UInt8)
    (hNoNl : ∀ b ∈ content, isNewlineByte b = false) :
    cutAll delim targetField content = extractField delim targetField content :=
  cutStepChunk_content delim targetField content hNoNl

/-- **Full-stream single-line exactness:** for a single `\n`-terminated line `content ++ [10]`,
`cutAll delim targetField (content ++ [10]) = extractField delim targetField content ++ [10]`. -/
theorem cutAll_line (delim : UInt8) (targetField : UInt64) (content : List UInt8)
    (hNoNl : ∀ b ∈ content, isNewlineByte b = false) :
    cutAll delim targetField (content ++ [10]) =
      extractField delim targetField content ++ [10] := by
  unfold cutAll
  rw [cutStepChunk_line delim targetField content hNoNl]

/-! ## 4. Pure-Ix O(1)-State Streaming Actor State Machine & Driver (`runStreamCutPair`) -/

/-- State machine for `runStreamCutPair` (`init` is nullary constructor tag 0).
Carries strictly O(1) persistent field-tracking state `(delim, targetField, curField)`
with zero line buffering, plus any lazy remaining slice `pending : List UInt8` when emitting
oversized incoming chunks without silent truncation. -/
inductive CutState where
  | init
  | waitIn      (delim : UInt8) (targetField curField outBytes outChunks : UInt64)
  | sendPending (delim : UInt8) (targetField curField : UInt64) (pending : List UInt8)
                (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **2-Arg O(1)-State Chunk-Invariant Streaming Field Extractor** actor
driver (`ix-cut`, `capStreamXformPair`):
- Starts on `okCfg (StreamConfig.pair delimStr fieldStr) _`; fails closed (`exit errInval` =
  `22`) on any non-`.pair` config, unexpected startup event, non-single-byte or `\n` delimiter,
  invalid decimal `fieldStr`, or `field = 0`.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Runs `cutStepChunk` across incoming chunks in strictly O(1) persistent state (`curField`),
  slicing any non-empty output lazily through `takeChunkSlice maxChunkBytes` so every emitted
  chunk has size `1..4,093` bytes with zero silent truncation even on > 262 KiB inputs.
- On `StreamMsg.eof`: emits `StreamMsg.eof outBytes outChunks` immediately (zero carry to flush),
  logs `tag=711 (outBytes, outChunks)`, and exits `0`.
- On `StreamMsg.err e`: forwards `StreamMsg.err e`, logs `tag=709 (e, 0)`, and exits `e`.
- On downstream close (`EPIPE`) or recv error: exits `32`. -/
def runStreamCutPair (st : CutState) (ev : StreamActorEvent) :
    StreamActorStep CutState :=
  match st with
  | CutState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pair delimStr fieldStr) _ =>
      match parseDelimStr delimStr, parseFieldStr fieldStr with
      | some delim, some fieldIdx =>
        StreamActorStep.recv 0 (CutState.waitIn delim fieldIdx 1 0 0)
      | _, _ => StreamActorStep.exit errInval
    | _ => StreamActorStep.exit errInval
  | CutState.waitIn delim targetField curField outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let (outList, curField') :=
          cutStepChunk delim targetField curField data.data.toList
        match outList with
        | [] =>
          StreamActorStep.recv 0
            (CutState.waitIn delim targetField curField' outBytes outChunks)
        | _ :: _ =>
          let (slice, rest) := takeChunkSlice maxChunkBytes outList
          let chunk := ByteArray.mk slice.toArray
          let n := listLenU64 slice
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks chunk)
            (CutState.sendPending delim targetField curField' rest (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (CutState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (CutState.afterErr e)
    | _ => StreamActorStep.exit 32
  | CutState.sendPending delim targetField curField pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0
          (CutState.waitIn delim targetField curField outBytes outChunks)
      | _ :: _ =>
        let (slice, rest) := takeChunkSlice maxChunkBytes pending
        let chunk := ByteArray.mk slice.toArray
        let n := listLenU64 slice
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks chunk)
          (CutState.sendPending delim targetField curField rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | CutState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 711 outBytes outChunks (CutState.done 0)
    | _ => StreamActorStep.exit 32
  | CutState.afterErr e =>
    StreamActorStep.log 709 e 0 (CutState.done e)
  | CutState.done code =>
    StreamActorStep.exit code

/-! ## 5. Fail-Closed Startup & Bounded-Chunk Actor Theorems -/

/-- Fail-closed startup: empty delimiter `""` exits immediately with `errInval` (`22`). -/
theorem runStreamCutPair_invalid_empty_delim (fieldStr : String) (info : UInt64) :
    runStreamCutPair CutState.init
      (StreamActorEvent.okCfg (StreamConfig.pair "" fieldStr) info) =
    StreamActorStep.exit errInval := rfl

/-- Fail-closed startup: any delimiter whose UTF-8 byte length is not `1` (empty or multi-byte,
including multi-byte UTF-8) exits immediately with `errInval` (`22`). -/
theorem runStreamCutPair_invalid_multibyte_delim (delimStr fieldStr : String) (info : UInt64)
    (hLen : delimStr.toByteArray.data.toList.length ≠ 1) :
    runStreamCutPair CutState.init
      (StreamActorEvent.okCfg (StreamConfig.pair delimStr fieldStr) info) =
    StreamActorStep.exit errInval := by
  have hNone : parseDelimStr delimStr = none := by
    unfold parseDelimStr
    cases h : delimStr.toByteArray.data.toList with
    | nil => rfl
    | cons b rest =>
      cases rest with
      | nil =>
        rw [h] at hLen
        exact absurd rfl hLen
      | cons _ _ => rfl
  simp [runStreamCutPair, hNone]

/-- Fail-closed startup: newline delimiter `"\n"` exits immediately with `errInval` (`22`). -/
theorem runStreamCutPair_invalid_newline_delim (fieldStr : String) (info : UInt64) :
    runStreamCutPair CutState.init
      (StreamActorEvent.okCfg (StreamConfig.pair "\n" fieldStr) info) =
    StreamActorStep.exit errInval := rfl

/-- Fail-closed startup: 0-indexed field `"0"` exits immediately with `errInval` (`22`). -/
theorem runStreamCutPair_invalid_field_zero (delimStr : String) (info : UInt64) :
    runStreamCutPair CutState.init
      (StreamActorEvent.okCfg (StreamConfig.pair delimStr "0") info) =
    StreamActorStep.exit errInval := by
  have hNone : parseFieldStr "0" = none := rfl
  simp only [runStreamCutPair, hNone]
  cases parseDelimStr delimStr <;> rfl

/-- Fail-closed startup: any `fieldStr` failing `parseFieldStr` (invalid decimal, `0`, or
`≥ 2^64` overflow) exits immediately with `errInval` (`22`). -/
theorem runStreamCutPair_invalid_field (delimStr fieldStr : String) (info : UInt64)
    (h : parseFieldStr fieldStr = none) :
    runStreamCutPair CutState.init
      (StreamActorEvent.okCfg (StreamConfig.pair delimStr fieldStr) info) =
    StreamActorStep.exit errInval := by
  simp only [runStreamCutPair, h]
  cases parseDelimStr delimStr <;> rfl

/-- Fail-closed startup: any decimal `fieldStr` representing an integer `≥ 2^64` exits
immediately with `errInval` (`22`) (zero silent `UInt64` wraparound). -/
theorem runStreamCutPair_overflow_field (delimStr fieldStr : String) (info : UInt64)
    (hOverflow : 2 ^ 64 ≤ decBytesVal fieldStr.toByteArray.data.toList) :
    runStreamCutPair CutState.init
      (StreamActorEvent.okCfg (StreamConfig.pair delimStr fieldStr) info) =
    StreamActorStep.exit errInval :=
  runStreamCutPair_invalid_field delimStr fieldStr info
    (parseFieldStr_overflow_none fieldStr hOverflow)

/-- Fail-closed startup: `StreamConfig.file` exits immediately with `errInval` (`22`). -/
theorem runStreamCutPair_invalid_file (path : String) (info : UInt64) :
    runStreamCutPair CutState.init
      (StreamActorEvent.okCfg (StreamConfig.file path) info) =
    StreamActorStep.exit errInval := rfl

/-- Fail-closed startup: `StreamConfig.pattern` exits immediately with `errInval` (`22`). -/
theorem runStreamCutPair_invalid_pattern (pat : String) (info : UInt64) :
    runStreamCutPair CutState.init
      (StreamActorEvent.okCfg (StreamConfig.pattern pat) info) =
    StreamActorStep.exit errInval := rfl

/-- Fail-closed startup: bare `StreamActorEvent.init` exits immediately with `errInval` (`22`). -/
theorem runStreamCutPair_invalid_init :
    runStreamCutPair CutState.init StreamActorEvent.init =
    StreamActorStep.exit errInval := rfl

/-- **Emitted chunk size bound on the shipped actor driver:** every `StreamMsg.chunk` emitted
by `runStreamCutPair` is strictly non-empty and bounded by `maxChunkBytes` (`4,093` bytes),
regardless of the incoming chunk size. -/
theorem runStreamCutPair_chunk_bounded (st : CutState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : CutState)
    (h : runStreamCutPair st ev =
      StreamActorStep.sendFrozen ch (StreamMsg.chunk seq data) next) :
    0 < data.size ∧ data.size ≤ maxChunkBytes.toNat := by
  have hMaxNe : maxChunkBytes ≠ 0 := by decide
  cases st with
  | init =>
    cases ev with
    | okCfg cfg _ =>
      cases cfg with
      | pair d f =>
        dsimp only [runStreamCutPair] at h
        cases hd : parseDelimStr d <;> cases hf : parseFieldStr f <;> simp [hd, hf] at h
      | file _ => simp [runStreamCutPair] at h
      | pattern _ => simp [runStreamCutPair] at h
    | init => simp [runStreamCutPair] at h
    | okWord _ => simp [runStreamCutPair] at h
    | okObj _ _ => simp [runStreamCutPair] at h
    | err _ => simp [runStreamCutPair] at h
    | okReply _ _ => simp [runStreamCutPair] at h
  | waitIn delim targetField curField outBytes outChunks =>
    cases ev with
    | okObj msg _ =>
      cases msg with
      | chunk _ inData =>
        dsimp only [runStreamCutPair] at h
        cases hout : cutStepChunk delim targetField curField inData.data.toList with
        | mk outList curField' =>
          rw [hout] at h
          dsimp only at h
          cases outList with
          | nil => simp at h
          | cons b bs =>
            dsimp only at h
            have hData : data = ByteArray.mk (takeChunkSlice maxChunkBytes (b :: bs)).1.toArray := by
              cases h; rfl
            rw [hData]
            have hSz : (ByteArray.mk (takeChunkSlice maxChunkBytes (b :: bs)).1.toArray).size =
                (takeChunkSlice maxChunkBytes (b :: bs)).1.length := by
              simp [ByteArray.size]
            rw [hSz]
            refine ⟨?_, takeChunkSlice_fst_le maxChunkBytes (b :: bs)⟩
            have hNe := takeChunkSlice_fst_ne_nil maxChunkBytes (b :: bs) hMaxNe (List.cons_ne_nil _ _)
            cases hsl : (takeChunkSlice maxChunkBytes (b :: bs)).1 with
            | nil => exact absurd hsl hNe
            | cons _ _ => simp
      | eof _ _ => simp [runStreamCutPair] at h
      | err _ => simp [runStreamCutPair] at h
    | init => simp [runStreamCutPair] at h
    | okWord _ => simp [runStreamCutPair] at h
    | err _ => simp [runStreamCutPair] at h
    | okReply _ _ => simp [runStreamCutPair] at h
    | okCfg _ _ => simp [runStreamCutPair] at h
  | sendPending delim targetField curField pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamCutPair] at h
      cases pending with
      | nil => simp at h
      | cons b bs =>
        dsimp only at h
        have hData : data = ByteArray.mk (takeChunkSlice maxChunkBytes (b :: bs)).1.toArray := by
          cases h; rfl
        rw [hData]
        have hSz : (ByteArray.mk (takeChunkSlice maxChunkBytes (b :: bs)).1.toArray).size =
            (takeChunkSlice maxChunkBytes (b :: bs)).1.length := by
          simp [ByteArray.size]
        rw [hSz]
        refine ⟨?_, takeChunkSlice_fst_le maxChunkBytes (b :: bs)⟩
        have hNe := takeChunkSlice_fst_ne_nil maxChunkBytes (b :: bs) hMaxNe (List.cons_ne_nil _ _)
        cases hsl : (takeChunkSlice maxChunkBytes (b :: bs)).1 with
        | nil => exact absurd hsl hNe
        | cons _ _ => simp
    | init => simp [runStreamCutPair] at h
    | okObj _ _ => simp [runStreamCutPair] at h
    | err _ => simp [runStreamCutPair] at h
    | okReply _ _ => simp [runStreamCutPair] at h
    | okCfg _ _ => simp [runStreamCutPair] at h
  | afterEof _ _ =>
    cases ev <;> simp [runStreamCutPair] at h
  | afterErr _ =>
    simp [runStreamCutPair] at h
  | done _ =>
    simp [runStreamCutPair] at h

end IxOS.Util.Cut
