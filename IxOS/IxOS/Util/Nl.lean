import IxOS.Util.Common

/-!
# `IxOS.Util.Nl` — Pure-Ix 1-Indexed Streaming Line-Numbering Utility (`ix-nl`)

0-arg `StreamIn → StreamOut` transform (`capStreamXform`) that prefixes every line with its
1-indexed decimal line number followed by `": "` (e.g. `1: first line\n2: second line\n`),
including any non-empty trailing line without `\n`, across arbitrary 4,093-byte `PF_R` chunk
boundaries in **strictly O(1) persistent state** and **O(n) streaming time**.

- **Zero-lookahead O(1)-state streaming (`atLineStart : Bool`):** Because `formatLinePrefix lineNo`
  is completely determined on the first byte of each line, `nlStepChunk` carries only
  `(lineNo : UInt64, atLineStart : Bool)` with zero line buffering. Empty inputs and empty
  chunks emit nothing without altering state; any `≤ 4,093B` chunk expands to at most
  `23 × 4,093 = 94,139B` (`≤ 23 < 64` chunks), provably preventing `splitChunks` truncation
  even on arbitrarily long (> 261 KiB) lines without `\n`.
- **Zero-`NatLib` tail-recursive core:** `u64DecBytes`, `formatLinePrefix`, `nlStepChunk`,
  `nlAll` use `IxOS.Util.{revAcc, listApp}`, pure `UInt64`/`UInt8` decimal arithmetic, and
  `IxOS.Fs.isNewlineByte` with zero `NatLib` dependencies.
- **Machine-checked formal theorems (standard Lean axioms only):**
  - `u64DecBytes_digits`, `u64DecBytes_nonempty`, `u64DecBytes_length_le`,
    `u64DecBytes_zero`, `u64DecBytes_head_ne_zero`, `u64DecBytes_val`,
    `formatLinePrefix_length_le`, `formatLinePrefix_no_newline` — exact canonical base-10
    ASCII encoding soundness and length bounds for all `UInt64` values
  - `nlStepChunk_append`, `nlAll_append` — chunk-boundary invariance across arbitrary splits
  - `nlStepChunk_length_le`, `nlStepChunk_maxChunk_fits_splitChunks` — worst-case `23×`
    expansion bound guaranteeing `≤ 23 < 64` output chunks per `≤ 4,093B` input chunk
  - `nlStepChunk_line`, `nlAll_no_newline`, `nlAll_line`, `nlStepChunk_lineNo` — exact
    line-prefixing and line-counting semantics on the executed functions
- **Actor driver:** `runStreamNl` (`ch0 = StreamIn`, `ch1 = StreamOut`), lazily slicing
  expanded outputs via `IxOS.Util.splitBytesSlice maxChunkBytes` (every emitted `PF_R` slab
  is `1..4,093B` with zero 64-chunk truncation cap even on oversized incoming chunks), logging
  `tag=702 (outBytes, outChunks)` on `eof` and `tag=709 (errno, 0)` on `err`, exiting `32`
  (`EPIPE`) on downstream close, and failing closed (`errInval = 22`) on unexpected startup events.
-/

set_option autoImplicit false

namespace IxOS.Util.Nl

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Pure Tail-Recursive O(1)-State Streaming Line-Numbering Core -/

private def decFuel20 : List Unit :=
  [(), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), ()]

private def u64DecGo : List Unit → UInt64 → List UInt8 → List UInt8
  | [], _, acc => acc
  | _ :: rem, n, acc =>
    let q := n / 10
    let d := n - q * 10
    let acc' := ((48 : UInt8) + d.toUInt8) :: acc
    if u64Eq q 0 then acc' else u64DecGo rem q acc'

/-- Render a `UInt64` as canonical ASCII decimal bytes using pure `UInt64`/`UInt8` arithmetic
and structural recursion (1 to 20 digits, no leading zeros for `n ≠ 0`, zero `NatLib`, zero
`rem.toNat` pattern matching). -/
def u64DecBytes (n : UInt64) : List UInt8 :=
  u64DecGo decFuel20 n []

/-- Format a 1-indexed line number prefix `"<lineNo>: "` as ASCII bytes (`[58, 32]` = `": "`). -/
def formatLinePrefix (lineNo : UInt64) : List UInt8 :=
  listApp (u64DecBytes lineNo) [58, 32]

private def nlStepRev (outRev : List UInt8) (lineNo : UInt64) (atLineStart : Bool) :
    List UInt8 → List UInt8 × UInt64 × Bool
  | [] => (revAcc [] outRev, lineNo, atLineStart)
  | b :: rest =>
    let outRev1 := if atLineStart then revAcc outRev (formatLinePrefix lineNo) else outRev
    let outRev2 := b :: outRev1
    if isNewlineByte b then
      nlStepRev outRev2 (lineNo + 1) true rest
    else
      nlStepRev outRev2 lineNo false rest

/-- Tail-recursive O(1)-stack, O(1)-state streaming line-numbering step:
for each byte `b` in `chunk`, emits `formatLinePrefix lineNo` before `b` whenever
`atLineStart = true`, emits `b`, and advances to `(lineNo + 1, true)` on `\n` or
`(lineNo, false)` otherwise. -/
def nlStepChunk (lineNo : UInt64) (atLineStart : Bool) (chunk : List UInt8) :
    List UInt8 × UInt64 × Bool :=
  nlStepRev [] lineNo atLineStart chunk

/-- Single-pass full-stream 1-indexed line numbering (`(nlStepChunk 1 true bs).1`). -/
def nlAll (bs : List UInt8) : List UInt8 :=
  (nlStepChunk 1 true bs).1

/-! ## 2. Machine-Checked Formal Soundness, Bounds & Chunk-Boundary Invariance Proofs -/

/-- Exact byte specification of `formatLinePrefix`. -/
theorem formatLinePrefix_eq (lineNo : UInt64) :
    formatLinePrefix lineNo = u64DecBytes lineNo ++ [58, 32] :=
  listApp_eq (u64DecBytes lineNo) [58, 32]

private theorem u64Eq_zero_iff (q : UInt64) : u64Eq q 0 = true ↔ q = 0 := by
  unfold u64Eq
  have hxor : q ^^^ 0 = q := UInt64.toNat_inj.mp (by simp)
  rw [hxor]
  cases h : q.toNat with
  | zero =>
    have hq : q = 0 := UInt64.toNat_inj.mp h
    simp [hq]
  | succ k =>
    have hne : q ≠ 0 := fun hq => by simp [hq] at h
    simp [hne]

private theorem u64Dec_digit_toNat (n : UInt64) :
    let q := n / 10
    let d := n - q * 10
    q.toNat = n.toNat / 10 ∧ ((48 : UInt8) + d.toUInt8).toNat = 48 + n.toNat % 10 := by
  have hn : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  have hq : (n / 10).toNat = n.toNat / 10 := by
    rw [UInt64.toNat_div]; rfl
  have hmul : ((n / 10) * 10).toNat = (n.toNat / 10) * 10 := by
    rw [UInt64.toNat_mul, hq]
    have h10 : (10 : UInt64).toNat = 10 := rfl
    rw [h10, Nat.mod_eq_of_lt (by omega)]
  have hle : (n / 10) * 10 ≤ n := UInt64.le_iff_toNat_le.mpr (by rw [hmul]; omega)
  have hd : (n - (n / 10) * 10).toNat = n.toNat % 10 := by
    rw [UInt64.toNat_sub_of_le n ((n / 10) * 10) hle, hmul]; omega
  have hdu8 : (n - (n / 10) * 10).toUInt8.toNat = n.toNat % 10 := by
    rw [UInt64.toNat_toUInt8, hd, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hq, ?_⟩
  rw [UInt8.toNat_add, hdu8]
  have h48 : (48 : UInt8).toNat = 48 := rfl
  rw [h48, Nat.mod_eq_of_lt (by omega)]

private theorem u64DecGo_digits (rem : List Unit) (n : UInt64) (acc : List UInt8)
    (hacc : ∀ b ∈ acc, 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    ∀ b ∈ u64DecGo rem n acc, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  induction rem generalizing n acc with
  | nil => exact hacc
  | cons _ rest ih =>
    unfold u64DecGo
    have hdig := (u64Dec_digit_toNat n).2
    have hacc' : ∀ b ∈ (((48 : UInt8) + (n - (n / 10) * 10).toUInt8) :: acc),
        48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
      intro b hb
      cases hb with
      | head => omega
      | tail _ hm => exact hacc b hm
    by_cases hq : u64Eq (n / 10) 0 = true
    · simp only [hq, ↓reduceIte]
      exact hacc'
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      exact ih (n / 10) _ hacc'

/-- Every byte produced by `u64DecBytes` is an ASCII decimal digit (`'0'..'9'`). -/
theorem u64DecBytes_digits (n : UInt64) :
    ∀ b ∈ u64DecBytes n, 48 ≤ b.toNat ∧ b.toNat ≤ 57 :=
  u64DecGo_digits decFuel20 n [] (fun _ h => nomatch h)

private theorem u64DecGo_nonempty (rem : List Unit) (n : UInt64) (acc : List UInt8)
    (h : 0 < rem.length ∨ acc ≠ []) : u64DecGo rem n acc ≠ [] := by
  induction rem generalizing n acc with
  | nil =>
    rcases h with hpos | hne
    · simp at hpos
    · exact hne
  | cons _ rest ih =>
    unfold u64DecGo
    by_cases hq : u64Eq (n / 10) 0 = true
    · simp [hq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      exact ih (n / 10) _ (Or.inr (List.cons_ne_nil _ _))

/-- `u64DecBytes n` always emits at least one decimal digit. -/
theorem u64DecBytes_nonempty (n : UInt64) : u64DecBytes n ≠ [] :=
  u64DecGo_nonempty decFuel20 n [] (Or.inl (by decide))

private theorem u64DecGo_length_le (rem : List Unit) (n : UInt64) (acc : List UInt8) :
    (u64DecGo rem n acc).length ≤ rem.length + acc.length := by
  induction rem generalizing n acc with
  | nil => simp [u64DecGo]
  | cons _ rest ih =>
    unfold u64DecGo
    by_cases hq : u64Eq (n / 10) 0 = true
    · simp only [hq, ↓reduceIte, List.length_cons]
      omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hle := ih (n / 10) (((48 : UInt8) + (n - (n / 10) * 10).toUInt8) :: acc)
      simp only [List.length_cons] at hle ⊢
      omega

/-- `u64DecBytes n` emits at most 20 ASCII decimal digits. -/
theorem u64DecBytes_length_le (n : UInt64) : (u64DecBytes n).length ≤ 20 := by
  have h := u64DecGo_length_le decFuel20 n []
  have h20 : decFuel20.length = 20 := rfl
  simpa [u64DecBytes, h20] using h

/-- `formatLinePrefix lineNo` emits at most 22 bytes (`≤ 20` digits + `": "`). -/
theorem formatLinePrefix_length_le (lineNo : UInt64) : (formatLinePrefix lineNo).length ≤ 22 := by
  rw [formatLinePrefix_eq, List.length_append]
  have h := u64DecBytes_length_le lineNo
  simp only [List.length_cons, List.length_nil]
  omega

/-- Canonical encoding of `0`: `u64DecBytes 0 = [48]` (`"0"`). -/
theorem u64DecBytes_zero : u64DecBytes 0 = [48] := rfl

private theorem u64DecGo_head_ne_zero (rem : List Unit) (n : UInt64) (acc : List UInt8)
    (hpos : 0 < rem.length) (hn : n ≠ 0) (hlt : n.toNat < 10 ^ rem.length) :
    (u64DecGo rem n acc).head? ≠ some 48 := by
  induction rem generalizing n acc with
  | nil => simp at hpos
  | cons _ rest ih =>
    unfold u64DecGo
    have ⟨hqNat, hdig⟩ := u64Dec_digit_toNat n
    by_cases hq : u64Eq (n / 10) 0 = true
    · simp only [hq, ↓reduceIte, List.head?_cons]
      have hqz : n / 10 = 0 := (u64Eq_zero_iff (n / 10)).mp hq
      have hq0 : n.toNat / 10 = 0 := by rw [← hqNat, hqz]; rfl
      have hnpos : 0 < n.toNat := Nat.pos_of_ne_zero fun hz => hn (UInt64.toNat_inj.mp hz)
      intro heq
      have hb : ((48 : UInt8) + (n - n / 10 * 10).toUInt8) = 48 := Option.some.inj heq
      have hbn : ((48 : UInt8) + (n - n / 10 * 10).toUInt8).toNat = 48 := by rw [hb]; rfl
      omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hqne : n / 10 ≠ 0 := fun hz => hq ((u64Eq_zero_iff (n / 10)).mpr hz)
      have hqpos : 0 < (n / 10).toNat :=
        Nat.pos_of_ne_zero fun hz => hqne (UInt64.toNat_inj.mp hz)
      have hqlt : (n / 10).toNat < 10 ^ rest.length := by
        rw [hqNat]; simp only [List.length_cons, Nat.pow_succ] at hlt; omega
      have hkpos : 0 < rest.length := by
        cases rest with
        | nil => simp at hqlt; omega
        | cons _ _ => simp
      exact ih (n / 10) _ hkpos hqne hqlt

/-- Canonical no-leading-zeros invariant: for every `n ≠ 0`, the first byte of
`u64DecBytes n` is never `'0'` (`48`). -/
theorem u64DecBytes_head_ne_zero {n : UInt64} (hn : n ≠ 0) :
    (u64DecBytes n).head? ≠ some 48 := by
  have hlt : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  have h20 : decFuel20.length = 20 := rfl
  exact u64DecGo_head_ne_zero decFuel20 n [] (by decide) hn (by rw [h20]; omega)

private theorem u64DecGo_acc (rem : List Unit) (n : UInt64) (acc : List UInt8) :
    u64DecGo rem n [] ++ acc = u64DecGo rem n acc := by
  induction rem generalizing n acc with
  | nil => rfl
  | cons _ rest ih =>
    unfold u64DecGo
    by_cases hq : u64Eq (n / 10) 0 = true
    · simp [hq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [← ih (n / 10) (_ :: acc), ← ih (n / 10) [_]]
      simp [List.append_assoc]

private theorem u64DecGo_val (rem : List Unit) (n : UInt64) (hpos : 0 < rem.length)
    (hlt : n.toNat < 10 ^ rem.length) :
    (u64DecGo rem n []).foldl (fun a b => a * 10 + (b.toNat - 48)) 0 = n.toNat := by
  induction rem generalizing n with
  | nil => simp at hpos
  | cons _ rest ih =>
    unfold u64DecGo
    have ⟨hqNat, hdig⟩ := u64Dec_digit_toNat n
    by_cases hq : u64Eq (n / 10) 0 = true
    · simp only [hq, ↓reduceIte, List.foldl_cons, List.foldl_nil]
      have hqz : n / 10 = 0 := (u64Eq_zero_iff (n / 10)).mp hq
      have hq0 : n.toNat / 10 = 0 := by rw [← hqNat, hqz]; rfl
      rw [hdig]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hqne : n / 10 ≠ 0 := fun hz => hq ((u64Eq_zero_iff (n / 10)).mpr hz)
      have hqpos : 0 < (n / 10).toNat :=
        Nat.pos_of_ne_zero fun hz => hqne (UInt64.toNat_inj.mp hz)
      have hqlt : (n / 10).toNat < 10 ^ rest.length := by
        rw [hqNat]; simp only [List.length_cons, Nat.pow_succ] at hlt; omega
      have hkpos : 0 < rest.length := by
        cases rest with
        | nil => simp at hqlt; omega
        | cons _ _ => simp
      rw [← u64DecGo_acc rest (n / 10) [_], List.foldl_append]
      rw [ih (n / 10) hkpos hqlt]
      simp only [List.foldl_cons, List.foldl_nil, hqNat, hdig]
      omega

/-- **Exact base-10 arithmetic soundness of `u64DecBytes`:** for every `n : UInt64`,
evaluating the emitted ASCII decimal digits in base 10 recovers `n.toNat` losslessly. -/
theorem u64DecBytes_val (n : UInt64) :
    (u64DecBytes n).foldl (fun a b => a * 10 + (b.toNat - 48)) 0 = n.toNat := by
  have hn : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  have h20 : decFuel20.length = 20 := rfl
  exact u64DecGo_val decFuel20 n (by decide) (by rw [h20]; omega)

/-- `formatLinePrefix lineNo` never contains a newline byte (`'\n'`). -/
theorem formatLinePrefix_no_newline (lineNo : UInt64) :
    ∀ b ∈ formatLinePrefix lineNo, isNewlineByte b = false := by
  intro b hb
  rw [formatLinePrefix_eq, List.mem_append] at hb
  rcases hb with hdig | hsep
  · have hrange := u64DecBytes_digits lineNo b hdig
    unfold isNewlineByte
    rw [u8Eq_eq_decide]
    have hne : b ≠ 10 := fun h => by subst h; simp at hrange
    simp [hne]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsep
    rcases hsep with rfl | rfl <;> rfl

/-- Processing an empty chunk emits `[]` and leaves `(lineNo, atLineStart)` unchanged. -/
theorem nlStepChunk_nil (lineNo : UInt64) (atLineStart : Bool) :
    nlStepChunk lineNo atLineStart [] = ([], lineNo, atLineStart) := rfl

/-- Empty input produces empty output. -/
theorem nlAll_nil : nlAll [] = [] := rfl

private theorem nlStepRev_outRev (outRev : List UInt8) (lineNo : UInt64) (atLineStart : Bool)
    (chunk : List UInt8) :
    (let r := nlStepRev [] lineNo atLineStart chunk
     (outRev.reverse ++ r.1, r.2.1, r.2.2)) =
      nlStepRev outRev lineNo atLineStart chunk := by
  induction chunk generalizing outRev lineNo atLineStart with
  | nil =>
    simp [nlStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold nlStepRev
    cases atLineStart with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        rw [← ih (b :: outRev) (lineNo + 1) true, ← ih [b] (lineNo + 1) true]
        simp [List.reverse_cons, List.append_assoc]
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        rw [← ih (b :: outRev) lineNo false, ← ih [b] lineNo false]
        simp [List.reverse_cons, List.append_assoc]
    | true =>
      simp only [↓reduceIte]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        rw [← ih (b :: revAcc outRev (formatLinePrefix lineNo)) (lineNo + 1) true]
        rw [← ih (b :: revAcc [] (formatLinePrefix lineNo)) (lineNo + 1) true]
        simp [revAcc_eq, List.reverse_cons, List.append_assoc]
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        rw [← ih (b :: revAcc outRev (formatLinePrefix lineNo)) lineNo false]
        rw [← ih (b :: revAcc [] (formatLinePrefix lineNo)) lineNo false]
        simp [revAcc_eq, List.reverse_cons, List.append_assoc]

private theorem nlStepRev_append (outRev : List UInt8) (lineNo : UInt64) (atLineStart : Bool)
    (c1 c2 : List UInt8) :
    let r1 := nlStepRev outRev lineNo atLineStart c1
    let r2 := nlStepRev [] r1.2.1 r1.2.2 c2
    (r1.1 ++ r2.1, r2.2.1, r2.2.2) = nlStepRev outRev lineNo atLineStart (c1 ++ c2) := by
  induction c1 generalizing outRev lineNo atLineStart with
  | nil =>
    simp only [List.nil_append, nlStepRev, revAcc_eq, List.append_nil]
    exact nlStepRev_outRev outRev lineNo atLineStart c2
  | cons b rest ih =>
    simp only [List.cons_append, nlStepRev]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      exact ih (b :: if atLineStart = true then revAcc outRev (formatLinePrefix lineNo) else outRev)
        (lineNo + 1) true
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih (b :: if atLineStart = true then revAcc outRev (formatLinePrefix lineNo) else outRev)
        lineNo false

/-- **Chunk-boundary invariance of streaming `ix-nl`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs) produces the exact
same emitted bytes, next line number, and line-start state as numbering `c1 ++ c2` at once. -/
theorem nlStepChunk_append (lineNo : UInt64) (atLineStart : Bool) (c1 c2 : List UInt8) :
    let (out1, lineNo1, atLineStart1) := nlStepChunk lineNo atLineStart c1
    let (out2, lineNo2, atLineStart2) := nlStepChunk lineNo1 atLineStart1 c2
    (out1 ++ out2, lineNo2, atLineStart2) = nlStepChunk lineNo atLineStart (c1 ++ c2) := by
  simpa [nlStepChunk] using nlStepRev_append [] lineNo atLineStart c1 c2

/-- **End-to-end 2-chunk streaming `ix-nl` equivalence:** streaming `c1` then `c2` yields the
exact same output bytes as `nlAll (c1 ++ c2)`. -/
theorem nlAll_append (c1 c2 : List UInt8) :
    let (out1, lineNo1, atLineStart1) := nlStepChunk 1 true c1
    let (out2, _, _) := nlStepChunk lineNo1 atLineStart1 c2
    out1 ++ out2 = nlAll (c1 ++ c2) := by
  have h := nlStepChunk_append 1 true c1 c2
  exact congrArg Prod.fst h

private theorem nlStepRev_length_le (outRev : List UInt8) (lineNo : UInt64) (atLineStart : Bool)
    (chunk : List UInt8) :
    (nlStepRev outRev lineNo atLineStart chunk).1.length ≤ outRev.length + 23 * chunk.length := by
  induction chunk generalizing outRev lineNo atLineStart with
  | nil =>
    simp [nlStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold nlStepRev
    have hpfx : (formatLinePrefix lineNo).length ≤ 22 := formatLinePrefix_length_le lineNo
    have hstep :
        (b :: if atLineStart = true then revAcc outRev (formatLinePrefix lineNo) else outRev).length ≤
          outRev.length + 23 := by
      cases atLineStart with
      | false => simp
      | true =>
        simp only [↓reduceIte, List.length_cons, revAcc_eq, List.length_append, List.length_reverse]
        omega
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte, List.length_cons]
      have hih := ih (b :: if atLineStart = true then revAcc outRev (formatLinePrefix lineNo) else outRev)
        (lineNo + 1) true
      omega
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hih := ih (b :: if atLineStart = true then revAcc outRev (formatLinePrefix lineNo) else outRev)
        lineNo false
      omega

/-- **Worst-case `23×` expansion bound:** every byte in `chunk` emits at most 1 prefix
(`≤ 22B`) plus itself (`1B`), so output length is at most `23 * chunk.length`. -/
theorem nlStepChunk_length_le (lineNo : UInt64) (atLineStart : Bool) (chunk : List UInt8) :
    (nlStepChunk lineNo atLineStart chunk).1.length ≤ 23 * chunk.length := by
  simpa [nlStepChunk] using nlStepRev_length_le [] lineNo atLineStart chunk

/-- **Truncation-freedom guarantee for `splitChunks`:** any incoming `PF_R` chunk of at most
`maxChunkBytes` (4,093) bytes expands to at most `23 * 4,093 = 94,139` bytes, strictly within
`splitChunks`'s `64 * maxChunkBytes` (261,952-byte) capacity (`23 < 64`). -/
theorem nlStepChunk_maxChunk_fits_splitChunks (lineNo : UInt64) (atLineStart : Bool)
    (chunk : List UInt8) (h : chunk.length ≤ maxChunkBytes.toNat) :
    (nlStepChunk lineNo atLineStart chunk).1.length ≤ 64 * maxChunkBytes.toNat := by
  have hle := nlStepChunk_length_le lineNo atLineStart chunk
  have hcap : maxChunkBytes.toNat = 4093 := rfl
  omega

private theorem nlStepRev_no_newline_mid (outRev : List UInt8) (lineNo : UInt64)
    (chunk : List UInt8) (h : ∀ b ∈ chunk, isNewlineByte b = false) :
    nlStepRev outRev lineNo false chunk = (outRev.reverse ++ chunk, lineNo, false) := by
  induction chunk generalizing outRev with
  | nil =>
    simp [nlStepRev, revAcc_eq]
  | cons b rest ih =>
    have hb : isNewlineByte b = false := h b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => h x (List.mem_cons_of_mem b hx)
    simp only [nlStepRev, Bool.false_eq_true, ↓reduceIte, hb]
    rw [ih (b :: outRev) hrest]
    simp [List.reverse_cons, List.append_assoc]

/-- Mid-line bytes containing no `\n` are emitted verbatim while keeping `(lineNo, false)`. -/
theorem nlStepChunk_no_newline_mid (lineNo : UInt64) (chunk : List UInt8)
    (h : ∀ b ∈ chunk, isNewlineByte b = false) :
    nlStepChunk lineNo false chunk = (chunk, lineNo, false) := by
  simpa [nlStepChunk] using nlStepRev_no_newline_mid [] lineNo chunk h

/-- A non-empty newline-free chunk starting at line start emits `formatLinePrefix lineNo ++ chunk`
and transitions to `(lineNo, false)`. -/
theorem nlStepChunk_no_newline_start (lineNo : UInt64) (chunk : List UInt8) (hne : chunk ≠ [])
    (h : ∀ b ∈ chunk, isNewlineByte b = false) :
    nlStepChunk lineNo true chunk = (formatLinePrefix lineNo ++ chunk, lineNo, false) := by
  cases chunk with
  | nil => exact absurd rfl hne
  | cons b rest =>
    have hb : isNewlineByte b = false := h b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => h x (List.mem_cons_of_mem b hx)
    unfold nlStepChunk nlStepRev
    simp only [↓reduceIte, hb, Bool.false_eq_true]
    rw [nlStepRev_no_newline_mid _ lineNo rest hrest]
    simp [revAcc_eq, List.reverse_cons, List.append_assoc]

/-- A single `\n` byte emits `formatLinePrefix lineNo ++ [10]` if `atLineStart` (blank line)
or `[10]` if mid-line, advancing to `(lineNo + 1, true)`. -/
theorem nlStepChunk_newline (lineNo : UInt64) (atLineStart : Bool) :
    nlStepChunk lineNo atLineStart [10] =
      ((if atLineStart then formatLinePrefix lineNo ++ [10] else [10]), lineNo + 1, true) := by
  have hnl : isNewlineByte 10 = true := rfl
  cases atLineStart <;> simp [nlStepChunk, nlStepRev, hnl, revAcc_eq]

/-- Exact single-line numbering specification: a newline-free `line` terminated by `\n` emits
`formatLinePrefix lineNo ++ line ++ [10]` when `atLineStart = true` (or `line ++ [10]` when
continuing mid-line) and advances to `(lineNo + 1, true)`. -/
theorem nlStepChunk_line (lineNo : UInt64) (atLineStart : Bool) (line : List UInt8)
    (h : ∀ b ∈ line, isNewlineByte b = false) :
    nlStepChunk lineNo atLineStart (line ++ [10]) =
      ((if atLineStart then formatLinePrefix lineNo ++ line ++ [10] else line ++ [10]),
        lineNo + 1, true) := by
  have hApp := nlStepChunk_append lineNo atLineStart line [10]
  cases atLineStart with
  | false =>
    rw [nlStepChunk_no_newline_mid lineNo line h] at hApp
    dsimp only at hApp
    rw [nlStepChunk_newline lineNo false] at hApp
    simpa using hApp.symm
  | true =>
    cases line with
    | nil =>
      simpa using nlStepChunk_newline lineNo true
    | cons b rest =>
      rw [nlStepChunk_no_newline_start lineNo (b :: rest) (List.cons_ne_nil _ _) h] at hApp
      dsimp only at hApp
      rw [nlStepChunk_newline lineNo false] at hApp
      simpa [List.append_assoc] using hApp.symm

/-- Exact full-stream specification on a non-empty newline-free input. -/
theorem nlAll_no_newline (bs : List UInt8) (hne : bs ≠ [])
    (h : ∀ b ∈ bs, isNewlineByte b = false) :
    nlAll bs = formatLinePrefix 1 ++ bs := by
  unfold nlAll
  rw [nlStepChunk_no_newline_start 1 bs hne h]

/-- Exact full-stream specification on a single `\n`-terminated line. -/
theorem nlAll_line (line : List UInt8) (h : ∀ b ∈ line, isNewlineByte b = false) :
    nlAll (line ++ [10]) = formatLinePrefix 1 ++ line ++ [10] := by
  unfold nlAll
  rw [nlStepChunk_line 1 true line h]
  simp

private theorem nlStepRev_lineNo (outRev : List UInt8) (lineNo : UInt64) (atLineStart : Bool)
    (chunk : List UInt8) :
    (nlStepRev outRev lineNo atLineStart chunk).2.1 =
      lineNo + UInt64.ofNat (chunk.filter isNewlineByte).length := by
  induction chunk generalizing outRev lineNo atLineStart with
  | nil =>
    simp [nlStepRev]
  | cons b rest ih =>
    unfold nlStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte, List.filter_cons, List.length_cons]
      rw [ih]
      have hadd : (1 : UInt64) + UInt64.ofNat (rest.filter isNewlineByte).length =
          UInt64.ofNat ((rest.filter isNewlineByte).length + 1) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
        change (1 + (rest.filter isNewlineByte).length % 2 ^ 64) % 2 ^ 64 =
          ((rest.filter isNewlineByte).length + 1) % 2 ^ 64
        rw [Nat.add_comm 1, Nat.mod_add_mod]
      rw [UInt64.add_assoc, hadd]
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      exact ih _ lineNo false

/-- Exact line-number advancement: `nlStepChunk` increments `lineNo` by the exact count of
`\n` bytes in `chunk` (mod `2^64`). -/
theorem nlStepChunk_lineNo (lineNo : UInt64) (atLineStart : Bool) (chunk : List UInt8) :
    (nlStepChunk lineNo atLineStart chunk).2.1 =
      lineNo + UInt64.ofNat (chunk.filter isNewlineByte).length :=
  nlStepRev_lineNo [] lineNo atLineStart chunk

/-! ## 3. Pure-Ix O(1)-State Streaming Actor State Machine & Driver (`ix-nl`) -/

/-- State machine for `runStreamNl` (`init` is nullary constructor 0, matching `ctor0Word 0 = 1`).
Carries strictly O(1) persistent line-tracking state `(lineNo, atLineStart)` and drains expanded
output lazily via `IxOS.Util.splitBytesSlice maxChunkBytes` with zero truncation cap. -/
inductive NlState where
  | init
  | waitIn      (lineNo : UInt64) (atLineStart : Bool) (outBytes outChunks : UInt64)
  | sendPending (lineNo : UInt64) (atLineStart : Bool) (pending : List UInt8)
                (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **0-Arg O(1)-State Chunk-Invariant 1-Indexed Line-Numbering** actor
driver (`ix-nl`):
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`)
- Runs `nlStepChunk` on every incoming chunk starting at `(lineNo = 1, atLineStart = true)`,
  lazily slices emitted bytes via `IxOS.Util.splitBytesSlice maxChunkBytes` (every emitted
  `PF_R` chunk is `1..4,093` bytes with zero chunk-count truncation cap), emits
  `StreamMsg.eof outBytes outChunks` immediately on `eof`, propagates `StreamMsg.err`,
  logs `tag=702 (outBytes, outChunks)` on clean `eof` or `tag=709 (errno, 0)` on `err`,
  exits `32` (`EPIPE`) if the downstream consumer closes early, and fails closed
  (`errInval = 22`) on unexpected startup events. -/
def runStreamNl (st : NlState) (ev : StreamActorEvent) : StreamActorStep NlState :=
  match st with
  | NlState.init =>
    match ev with
    | StreamActorEvent.init =>
      StreamActorStep.recv 0 (NlState.waitIn 1 true 0 0)
    | _ => StreamActorStep.exit errInval
  | NlState.waitIn lineNo atLineStart outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let (outList, lineNo', atLineStart') :=
          nlStepChunk lineNo atLineStart data.data.toList
        match outList with
        | [] =>
          StreamActorStep.recv 0 (NlState.waitIn lineNo' atLineStart' outBytes outChunks)
        | b :: bs =>
          let (firstList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
          let first := ByteArray.mk firstList.toArray
          let n := byteArrayLenU64 first
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
            (NlState.sendPending lineNo' atLineStart' rest (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (NlState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (NlState.afterErr e)
    | _ => StreamActorStep.exit 32
  | NlState.sendPending lineNo atLineStart pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0 (NlState.waitIn lineNo atLineStart outBytes outChunks)
      | b :: bs =>
        let (nextList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
        let nextChunk := ByteArray.mk nextList.toArray
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (NlState.sendPending lineNo atLineStart rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32 -- EPIPE: downstream closed early
  | NlState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 702 outBytes outChunks (NlState.done 0)
    | _ => StreamActorStep.exit 32
  | NlState.afterErr e =>
    StreamActorStep.log 709 e 0 (NlState.done e)
  | NlState.done code =>
    StreamActorStep.exit code

/-! ## 4. Executed Actor Driver Soundness Theorems (`runStreamNl`) -/

/-- **Fail-closed startup:** any non-`init` startup event causes `runStreamNl` to exit
immediately with `errInval` (`22`). -/
theorem runStreamNl_init_fail_closed (ev : StreamActorEvent)
    (hne : ev ≠ StreamActorEvent.init) :
    runStreamNl NlState.init ev = StreamActorStep.exit errInval := by
  cases ev with
  | init => exact absurd rfl hne
  | _ => rfl

/-- **Bounded non-empty chunk invariant on the executed `runStreamNl`:** every
`StreamMsg.chunk seq data` emitted by `runStreamNl` satisfies
`1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4,093` bytes). -/
theorem runStreamNl_chunk_bounded (st : NlState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : NlState)
    (h : runStreamNl st ev =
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
  | init => cases ev <;> simp [runStreamNl] at h
  | waitIn lineNo atLineStart outBytes outChunks =>
    cases ev with
    | okObj msg _ =>
      cases msg with
      | chunk _ inData =>
        dsimp only [runStreamNl] at h
        cases hout : (nlStepChunk lineNo atLineStart inData.data.toList).1 with
        | nil => simp [hout] at h
        | cons b bs =>
          simp only [hout] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hSliceBounds b bs
      | eof _ _ => simp [runStreamNl] at h
      | err _ => simp [runStreamNl] at h
    | _ => simp [runStreamNl] at h
  | sendPending lineNo atLineStart pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamNl] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamNl] at h
  | afterEof _ _ => cases ev <;> simp [runStreamNl] at h
  | afterErr _ => simp [runStreamNl] at h
  | done _ => simp [runStreamNl] at h

/-- **Upstream error propagation:** `StreamMsg.err e` forwards `StreamMsg.err e` on `ch1`,
logs `tag=709 (e, 0)`, and exits `e`. -/
theorem runStreamNl_stream_err (lineNo outBytes outChunks e info : UInt64)
    (atLineStart : Bool) (evAfter evDone : StreamActorEvent) :
    runStreamNl (NlState.waitIn lineNo atLineStart outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err e) (NlState.afterErr e) ∧
    runStreamNl (NlState.afterErr e) evAfter =
      StreamActorStep.log 709 e 0 (NlState.done e) ∧
    runStreamNl (NlState.done e) evDone =
      StreamActorStep.exit e :=
  ⟨rfl, rfl, rfl⟩

/-- **Downstream `EPIPE` handling:** `StreamActorEvent.err 32` in any active state exits `32`. -/
theorem runStreamNl_epipe (lineNo outBytes outChunks : UInt64) (atLineStart : Bool)
    (pending : List UInt8) :
    runStreamNl (NlState.waitIn lineNo atLineStart outBytes outChunks) (StreamActorEvent.err 32) =
      StreamActorStep.exit 32 ∧
    runStreamNl (NlState.sendPending lineNo atLineStart pending outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamNl (NlState.afterEof outBytes outChunks) (StreamActorEvent.err 32) =
      StreamActorStep.exit 32 :=
  ⟨rfl, rfl, rfl⟩

end IxOS.Util.Nl
