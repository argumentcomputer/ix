import IxOS.Fs
import IxOS.Util.Common

/-!
# `IxOS.AgentEdit` — Pure-Ix, Zero-`NatLib`, `IxCC`-Compilable Editing & Code Inspection

Provides the 100% pure-Ix, `Init` + `IxOS.Fs` + `IxOS.Util.Common`-only file editing,
multi-edit atomic splicing, line-range inspection, literal grep, compact unified-hunk
diff preview, and strict relative-path validation utilities for IxAgent (IxOS's
capability-confined AI coding agent SIP).

## Engineering Invariants
- **Zero `NatLib`:** Every runtime comparison, counter, and list traversal uses
  branchless `IxOS.Fs.{u8Eq, u64Eq, u64Lt}`, `IxOS.Util.{bytesEq, revAcc, listApp,
  listLenU64, u64ToDecBytes, strOfBytes, validRelPathBytes}`, and structural recursion
  with flat call chains (`IxCC` `NatCells.Box`-friendly).
- **Lossless UTF-8 preservation with ASCII fallback (`bytesToString`):** Validates
  RFC 3629 UTF-8 byte sequences in a single zero-`NatLib` pass with an erased
  `ByteArray.IsValidUTF8` proof so editing Ix/Unicode source files preserves multi-byte
  UTF-8 verbatim, falling back to `IxOS.Util.strOfBytes` on arbitrary binary bytes.
- **Atomic all-or-nothing multi-edit (`applyMultiEditBytes` / `applyMultiEdit`):**
  Matches every edit against the original file bytes, rejects empty, missing, ambiguous,
  or overlapping spans before mutating anything, then sorts matched spans and splices
  all replacements in a single O(N) pass.
- **Machine-checked soundness proofs (standard Lean axioms only):**
  - `stripPrefixBytes_some_iff`, `stripPrefixBytes_append`
  - `replaceAllBytes_nil_needle`, `replaceAllBytes_cons_match`,
    `replaceAllBytes_cons_nomatch`, `replaceAllBytes_no_match`
  - `applyEditBytes_rejects_empty`, `applyEditBytes_rejects_missing`,
    `applyEditBytes_rejects_ambiguous`, `applyEditBytes_unique_ok`,
    `applyEditBytes_unique_replaces`, `applyEdit_unique_roundtrip_sample`
  - `applyMultiEdit_rejects_overlap_sample`, `applyMultiEdit_atomic_sample`
  - `isSafeRelPath_rejects_traversal`, `isSafeDirPath_sample`
  - `sliceLines_sample`, `grepLines_sample`, `formatLineDiff_refl`,
    `formatLineDiff_sample`, `countLinesU64_sample`.
-/

set_option autoImplicit false

namespace IxOS.AgentEdit

open IxOS.Fs
open IxOS.Stream
open IxOS.Util

/-! ## 1. Error & Edit Types -/

/-- Structured editing error returned by surgical single-edit and atomic multi-edit
operations. -/
inductive EditError where
  | emptyTarget
  | notFound
  | ambiguous (count : UInt64)
  | invalidRange
  | overlap
  deriving Repr

/-- Single search-and-replace operation for `applyMultiEdit`. -/
structure EditOp where
  target      : String
  replacement : String
  replaceAll  : Bool := false
  deriving Repr

/-- Human-readable, zero-`NatLib` diagnostic message for LLM tool results. -/
def EditError.toMessage : EditError → String
  | .emptyTarget =>
    "edit error: target string must not be empty"
  | .notFound =>
    "edit error: target string not found in file"
  | .ambiguous count =>
    let pre := "edit error: target string is ambiguous (found ".toByteArray.data.toList
    let suf := " occurrences; include more context or set replaceAll=true)".toByteArray.data.toList
    strOfBytes (listApp pre (listApp (u64ToDecBytes count) suf))
  | .invalidRange =>
    "edit error: invalid line range"
  | .overlap =>
    "edit error: multiple edits match overlapping regions of the file"

/-! ## 2. Zero-`NatLib` Lossless UTF-8 Validation & String Construction -/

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

/-- Pure, structurally recursive, tail-recursive RFC 3629 UTF-8 byte validator
(zero `NatLib`, zero heap allocation). -/
def isValidUtf8Bytes : List UInt8 → Bool
  | [] => true
  | b0 :: rest =>
    if u64Lt b0.toUInt64 128 then
      isValidUtf8Bytes rest
    else if u64Lt 193 b0.toUInt64 && u64Lt b0.toUInt64 224 then
      match rest with
      | b1 :: rest1 =>
        if u64Lt 127 b1.toUInt64 && u64Lt b1.toUInt64 192 then
          isValidUtf8Bytes rest1
        else false
      | [] => false
    else if u64Lt 223 b0.toUInt64 && u64Lt b0.toUInt64 240 then
      match rest with
      | b1 :: b2 :: rest2 =>
        if u64Lt (if u64Eq b0.toUInt64 224 then 159 else 127) b1.toUInt64 &&
           u64Lt b1.toUInt64 (if u64Eq b0.toUInt64 237 then 160 else 192) &&
           u64Lt 127 b2.toUInt64 && u64Lt b2.toUInt64 192 then
          isValidUtf8Bytes rest2
        else false
      | _ => false
    else if u64Lt 239 b0.toUInt64 && u64Lt b0.toUInt64 245 then
      match rest with
      | b1 :: b2 :: b3 :: rest3 =>
        if u64Lt (if u64Eq b0.toUInt64 240 then 143 else 127) b1.toUInt64 &&
           u64Lt b1.toUInt64 (if u64Eq b0.toUInt64 244 then 144 else 192) &&
           u64Lt 127 b2.toUInt64 && u64Lt b2.toUInt64 192 &&
           u64Lt 127 b3.toUInt64 && u64Lt b3.toUInt64 192 then
          isValidUtf8Bytes rest3
        else false
      | _ => false
    else false

private theorem u8_u64Lt_iff (a : UInt64) (b : UInt8) (ha : a.toNat < 2 ^ 63) :
    u64Lt a b.toUInt64 = decide (a.toNat < b.toNat) := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  rw [u64Lt_eq_decide ha (by omega), hb64]

private theorem u8_u64Lt_const_iff (b : UInt8) (c : UInt64) (hc : c.toNat < 2 ^ 63) :
    u64Lt b.toUInt64 c = decide (b.toNat < c.toNat) := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  rw [u64Lt_eq_decide (by omega) hc, hb64]

private theorem utf8EncodeChar_1byte (b0 : UInt8) (h0 : b0.toNat < 128) :
    String.utf8EncodeChar (Char.ofNat b0.toNat) = [b0] := by
  have hval : Nat.isValidChar b0.toNat := Or.inl (by omega)
  have hch : (Char.ofNat b0.toNat).val.toNat = b0.toNat := by
    simp [Char.ofNat, hval, Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [hch]
  have hle : b0.toNat ≤ 127 := by omega
  simp [hle, UInt8.ofNat_toNat]

private theorem utf8EncodeChar_2byte (b0 b1 : UInt8)
    (h0lo : 194 ≤ b0.toNat) (h0hi : b0.toNat ≤ 223)
    (h1lo : 128 ≤ b1.toNat) (h1hi : b1.toNat ≤ 191) :
    let v := (b0.toNat - 192) * 64 + (b1.toNat - 128)
    String.utf8EncodeChar (Char.ofNat v) = [b0, b1] := by
  intro v
  have hvlo : 128 ≤ v := by omega
  have hvhi : v ≤ 2047 := by omega
  have hval : Nat.isValidChar v := Or.inl (by omega)
  have hch : (Char.ofNat v).val.toNat = v := by
    simp [Char.ofNat, hval, Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [hch]
  have hnot1 : ¬ v ≤ 127 := by omega
  simp only [hnot1, ↓reduceIte, hvhi]
  have he0 : v / 64 % 32 + 192 = b0.toNat := by omega
  have he1 : v % 64 + 128 = b1.toNat := by omega
  rw [he0, he1, UInt8.ofNat_toNat, UInt8.ofNat_toNat]

private theorem utf8EncodeChar_3byte (b0 b1 b2 : UInt8)
    (h0lo : 224 ≤ b0.toNat) (h0hi : b0.toNat ≤ 239)
    (h1lo : 128 ≤ b1.toNat) (h1hi : b1.toNat ≤ 191)
    (h2lo : 128 ≤ b2.toNat) (h2hi : b2.toNat ≤ 191)
    (he0 : b0.toNat = 224 → 160 ≤ b1.toNat)
    (hed : b0.toNat = 237 → b1.toNat ≤ 159) :
    let v := (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)
    String.utf8EncodeChar (Char.ofNat v) = [b0, b1, b2] := by
  intro v
  have hvlo : 2048 ≤ v := by
    by_cases h : b0.toNat = 224
    · have := he0 h; omega
    · omega
  have hvhi : v ≤ 65535 := by omega
  have hval : Nat.isValidChar v := by
    by_cases hlt : b0.toNat < 237
    · exact Or.inl (by omega)
    · by_cases heq : b0.toNat = 237
      · have := hed heq; exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
  have hch : (Char.ofNat v).val.toNat = v := by
    simp [Char.ofNat, hval, Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [hch]
  have hnot1 : ¬ v ≤ 127 := by omega
  have hnot2 : ¬ v ≤ 2047 := by omega
  simp only [hnot1, hnot2, ↓reduceIte, hvhi]
  have ha0 : v / 4096 % 16 + 224 = b0.toNat := by omega
  have ha1 : v / 64 % 64 + 128 = b1.toNat := by omega
  have ha2 : v % 64 + 128 = b2.toNat := by omega
  rw [ha0, ha1, ha2, UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat]

private theorem utf8EncodeChar_4byte (b0 b1 b2 b3 : UInt8)
    (h0lo : 240 ≤ b0.toNat) (h0hi : b0.toNat ≤ 244)
    (h1lo : 128 ≤ b1.toNat) (h1hi : b1.toNat ≤ 191)
    (h2lo : 128 ≤ b2.toNat) (h2hi : b2.toNat ≤ 191)
    (h3lo : 128 ≤ b3.toNat) (h3hi : b3.toNat ≤ 191)
    (hf0 : b0.toNat = 240 → 144 ≤ b1.toNat)
    (hf4 : b0.toNat = 244 → b1.toNat ≤ 143) :
    let v := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 +
             (b2.toNat - 128) * 64 + (b3.toNat - 128)
    String.utf8EncodeChar (Char.ofNat v) = [b0, b1, b2, b3] := by
  intro v
  have hvlo : 65536 ≤ v := by
    by_cases h : b0.toNat = 240
    · have := hf0 h; omega
    · omega
  have hvhi : v < 0x110000 := by
    by_cases h : b0.toNat = 244
    · have := hf4 h; omega
    · omega
  have hval : Nat.isValidChar v := Or.inr ⟨by omega, hvhi⟩
  have hch : (Char.ofNat v).val.toNat = v := by
    simp [Char.ofNat, hval, Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [hch]
  have hnot1 : ¬ v ≤ 127 := by omega
  have hnot2 : ¬ v ≤ 2047 := by omega
  have hnot3 : ¬ v ≤ 65535 := by omega
  simp only [hnot1, hnot2, hnot3, ↓reduceIte]
  have ha0 : v / 262144 % 8 + 240 = b0.toNat := by omega
  have ha1 : v / 4096 % 64 + 128 = b1.toNat := by omega
  have ha2 : v / 64 % 64 + 128 = b2.toNat := by omega
  have ha3 : v % 64 + 128 = b3.toNat := by omega
  rw [ha0, ha1, ha2, ha3, UInt8.ofNat_toNat, UInt8.ofNat_toNat,
    UInt8.ofNat_toNat, UInt8.ofNat_toNat]

private theorem isValidUtf8Bytes_exists_chars (bs : List UInt8)
    (h : isValidUtf8Bytes bs = true) :
    ∃ cs : List Char, List.flatMap String.utf8EncodeChar cs = bs := by
  fun_induction isValidUtf8Bytes bs with
  | case1 => exact ⟨[], rfl⟩
  | case2 b0 rest h1 ih =>
    rcases ih h with ⟨cs, hcs⟩
    have h0 : b0.toNat < 128 := by
      rw [u8_u64Lt_const_iff b0 128 (by decide)] at h1
      exact of_decide_eq_true h1
    refine ⟨Char.ofNat b0.toNat :: cs, ?_⟩
    simp [List.flatMap_cons, utf8EncodeChar_1byte b0 h0, hcs]
  | case3 b0 _ h2 b1 rest1 hc ih =>
    rcases ih h with ⟨cs, hcs⟩
    simp only [Bool.and_eq_true] at h2 hc
    have h0lo : 193 < b0.toNat := by
      rw [u8_u64Lt_iff 193 b0 (by decide)] at h2; exact of_decide_eq_true h2.1
    have h0hi : b0.toNat < 224 := by
      rw [u8_u64Lt_const_iff b0 224 (by decide)] at h2; exact of_decide_eq_true h2.2
    have h1lo : 127 < b1.toNat := by
      rw [u8_u64Lt_iff 127 b1 (by decide)] at hc; exact of_decide_eq_true hc.1
    have h1hi : b1.toNat < 192 := by
      rw [u8_u64Lt_const_iff b1 192 (by decide)] at hc; exact of_decide_eq_true hc.2
    have henc := utf8EncodeChar_2byte b0 b1 (by omega) (by omega) (by omega) (by omega)
    refine ⟨Char.ofNat ((b0.toNat - 192) * 64 + (b1.toNat - 128)) :: cs, ?_⟩
    rw [List.flatMap_cons, henc, hcs]
    rfl
  | case4 => cases h
  | case5 => cases h
  | case6 b0 _ _ h3 b1 b2 rest2 hc ih =>
    rcases ih h with ⟨cs, hcs⟩
    simp only [Bool.and_eq_true] at h3 hc
    have h0lo : 223 < b0.toNat := by
      rw [u8_u64Lt_iff 223 b0 (by decide)] at h3; exact of_decide_eq_true h3.1
    have h0hi : b0.toNat < 240 := by
      rw [u8_u64Lt_const_iff b0 240 (by decide)] at h3; exact of_decide_eq_true h3.2
    have h2lo : 127 < b2.toNat := by
      rw [u8_u64Lt_iff 127 b2 (by decide)] at hc; exact of_decide_eq_true hc.1.2
    have h2hi : b2.toNat < 192 := by
      rw [u8_u64Lt_const_iff b2 192 (by decide)] at hc; exact of_decide_eq_true hc.2
    have hlo1_lt : (if u64Eq b0.toUInt64 224 then (159 : UInt64) else 127).toNat < 2 ^ 63 := by
      split <;> decide
    have hhi1_lt : (if u64Eq b0.toUInt64 237 then (160 : UInt64) else 192).toNat < 2 ^ 63 := by
      split <;> decide
    have hv1lo : (if u64Eq b0.toUInt64 224 then (159 : UInt64) else 127).toNat < b1.toNat := by
      have h := hc.1.1.1
      rw [u8_u64Lt_iff _ b1 hlo1_lt] at h
      exact of_decide_eq_true h
    have hv1hi : b1.toNat < (if u64Eq b0.toUInt64 237 then (160 : UInt64) else 192).toNat := by
      have h := hc.1.1.2
      rw [u8_u64Lt_const_iff b1 _ hhi1_lt] at h
      exact of_decide_eq_true h
    have h1lo : 128 ≤ b1.toNat := by
      split at hv1lo
      · have : (159 : UInt64).toNat = 159 := rfl; omega
      · have : (127 : UInt64).toNat = 127 := rfl; omega
    have h1hi : b1.toNat ≤ 191 := by
      split at hv1hi
      · have : (160 : UInt64).toNat = 160 := rfl; omega
      · have : (192 : UInt64).toNat = 192 := rfl; omega
    have he0 : b0.toNat = 224 → 160 ≤ b1.toNat := by
      intro hb
      have heq : u64Eq b0.toUInt64 224 = true := by
        rw [u64Eq_eq_decide]
        have : b0.toUInt64 = 224 := UInt64.toNat_inj.mp (by rw [UInt8.toNat_toUInt64, hb]; rfl)
        simp [this]
      simp only [heq, ↓reduceIte] at hv1lo
      have : (159 : UInt64).toNat = 159 := rfl
      omega
    have hed : b0.toNat = 237 → b1.toNat ≤ 159 := by
      intro hb
      have heq : u64Eq b0.toUInt64 237 = true := by
        rw [u64Eq_eq_decide]
        have : b0.toUInt64 = 237 := UInt64.toNat_inj.mp (by rw [UInt8.toNat_toUInt64, hb]; rfl)
        simp [this]
      simp only [heq, ↓reduceIte] at hv1hi
      have : (160 : UInt64).toNat = 160 := rfl
      omega
    have henc := utf8EncodeChar_3byte b0 b1 b2 (by omega) (by omega) h1lo h1hi
      (by omega) (by omega) he0 hed
    refine ⟨Char.ofNat ((b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)) :: cs, ?_⟩
    rw [List.flatMap_cons, henc, hcs]
    rfl
  | case7 => cases h
  | case8 => cases h
  | case9 b0 _ _ _ h4 b1 b2 b3 rest3 hc ih =>
    rcases ih h with ⟨cs, hcs⟩
    simp only [Bool.and_eq_true] at h4 hc
    have h0lo : 239 < b0.toNat := by
      rw [u8_u64Lt_iff 239 b0 (by decide)] at h4; exact of_decide_eq_true h4.1
    have h0hi : b0.toNat < 245 := by
      rw [u8_u64Lt_const_iff b0 245 (by decide)] at h4; exact of_decide_eq_true h4.2
    have h2lo : 127 < b2.toNat := by
      rw [u8_u64Lt_iff 127 b2 (by decide)] at hc; exact of_decide_eq_true hc.1.1.1.2
    have h2hi : b2.toNat < 192 := by
      rw [u8_u64Lt_const_iff b2 192 (by decide)] at hc; exact of_decide_eq_true hc.1.1.2
    have h3lo : 127 < b3.toNat := by
      rw [u8_u64Lt_iff 127 b3 (by decide)] at hc; exact of_decide_eq_true hc.1.2
    have h3hi : b3.toNat < 192 := by
      rw [u8_u64Lt_const_iff b3 192 (by decide)] at hc; exact of_decide_eq_true hc.2
    have hlo1_lt : (if u64Eq b0.toUInt64 240 then (143 : UInt64) else 127).toNat < 2 ^ 63 := by
      split <;> decide
    have hhi1_lt : (if u64Eq b0.toUInt64 244 then (144 : UInt64) else 192).toNat < 2 ^ 63 := by
      split <;> decide
    have hv1lo : (if u64Eq b0.toUInt64 240 then (143 : UInt64) else 127).toNat < b1.toNat := by
      have h := hc.1.1.1.1.1
      rw [u8_u64Lt_iff _ b1 hlo1_lt] at h
      exact of_decide_eq_true h
    have hv1hi : b1.toNat < (if u64Eq b0.toUInt64 244 then (144 : UInt64) else 192).toNat := by
      have h := hc.1.1.1.1.2
      rw [u8_u64Lt_const_iff b1 _ hhi1_lt] at h
      exact of_decide_eq_true h
    have h1lo : 128 ≤ b1.toNat := by
      split at hv1lo
      · have : (143 : UInt64).toNat = 143 := rfl; omega
      · have : (127 : UInt64).toNat = 127 := rfl; omega
    have h1hi : b1.toNat ≤ 191 := by
      split at hv1hi
      · have : (144 : UInt64).toNat = 144 := rfl; omega
      · have : (192 : UInt64).toNat = 192 := rfl; omega
    have hf0 : b0.toNat = 240 → 144 ≤ b1.toNat := by
      intro hb
      have heq : u64Eq b0.toUInt64 240 = true := by
        rw [u64Eq_eq_decide]
        have : b0.toUInt64 = 240 := UInt64.toNat_inj.mp (by rw [UInt8.toNat_toUInt64, hb]; rfl)
        simp [this]
      simp only [heq, ↓reduceIte] at hv1lo
      have : (143 : UInt64).toNat = 143 := rfl
      omega
    have hf4 : b0.toNat = 244 → b1.toNat ≤ 143 := by
      intro hb
      have heq : u64Eq b0.toUInt64 244 = true := by
        rw [u64Eq_eq_decide]
        have : b0.toUInt64 = 244 := UInt64.toNat_inj.mp (by rw [UInt8.toNat_toUInt64, hb]; rfl)
        simp [this]
      simp only [heq, ↓reduceIte] at hv1hi
      have : (144 : UInt64).toNat = 144 := rfl
      omega
    have henc := utf8EncodeChar_4byte b0 b1 b2 b3 (by omega) (by omega) h1lo h1hi
      (by omega) (by omega) (by omega) (by omega) hf0 hf4
    refine ⟨Char.ofNat ((b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 +
      (b2.toNat - 128) * 64 + (b3.toNat - 128)) :: cs, ?_⟩
    rw [List.flatMap_cons, henc, hcs]
    rfl
  | case10 => cases h
  | case11 => cases h
  | case12 => cases h

private theorem isValidUtf8Bytes_valid (bs : List UInt8) (h : isValidUtf8Bytes bs = true) :
    (ByteArray.mk bs.toArray).IsValidUTF8 := by
  rcases isValidUtf8Bytes_exists_chars bs h with ⟨cs, hcs⟩
  refine ByteArray.IsValidUTF8.intro cs ?_
  unfold List.utf8Encode
  rw [hcs]

/-- Construct a `String` from `List UInt8` preserving all valid UTF-8 bytes verbatim
(including Unicode arrows/operators in Ix source files) and falling back to
`IxOS.Util.strOfBytes` on non-UTF-8 byte sequences. Zero `NatLib`. -/
def bytesToString (bs : List UInt8) : String :=
  match h : isValidUtf8Bytes bs with
  | true => String.ofByteArray (ByteArray.mk bs.toArray) (isValidUtf8Bytes_valid bs h)
  | false => strOfBytes bs

/-! ## 3. Exact Substring Search & Surgical Single/Multi Editing (Zero `NatLib`) -/

/-- Tail-recursive, structurally recursive byte-list prefix stripper using branchless
`IxOS.Fs.u8Eq` (zero `NatLib`). Returns `some rest` iff `pre ++ rest = xs`. -/
def stripPrefixBytes : List UInt8 → List UInt8 → Option (List UInt8)
  | [], xs => some xs
  | _ :: _, [] => none
  | p :: ps, x :: xs =>
    if u8Eq p x then stripPrefixBytes ps xs else none

private def countOccLoop (p : UInt8) (ps : List UInt8) (acc : UInt64)
    (skip : List UInt8) : List UInt8 → UInt64
  | [] => acc
  | b :: rest =>
    match skip with
    | _ :: skipRest => countOccLoop p ps acc skipRest rest
    | [] =>
      if u8Eq p b then
        match stripPrefixBytes ps rest with
        | some _ => countOccLoop p ps (acc + 1) ps rest
        | none => countOccLoop p ps acc [] rest
      else
        countOccLoop p ps acc [] rest

/-- Count non-overlapping left-to-right occurrences of `needle` in `haystack` (zero `NatLib`,
O(1) stack). Returns `0` when `needle = []`. -/
def countOccurrencesBytes (needle haystack : List UInt8) : UInt64 :=
  match needle with
  | [] => 0
  | p :: ps => countOccLoop p ps 0 [] haystack

private def replaceAllLoop (p : UInt8) (ps repl : List UInt8)
    (outRev skip : List UInt8) : List UInt8 → List UInt8
  | [] => revAcc [] outRev
  | b :: rest =>
    match skip with
    | _ :: skipRest => replaceAllLoop p ps repl outRev skipRest rest
    | [] =>
      if u8Eq p b then
        match stripPrefixBytes ps rest with
        | some _ => replaceAllLoop p ps repl (revAcc outRev repl) ps rest
        | none => replaceAllLoop p ps repl (b :: outRev) [] rest
      else
        replaceAllLoop p ps repl (b :: outRev) [] rest

/-- Non-overlapping left-to-right literal byte replacement (zero `NatLib`, O(1) stack).
Returns `haystack` unchanged when `needle = []`. -/
def replaceAllBytes (needle repl haystack : List UInt8) : List UInt8 :=
  match needle with
  | [] => haystack
  | p :: ps => replaceAllLoop p ps repl [] [] haystack

/-- Apply a single exact search-and-replace edit on raw bytes:
- Empty `target` → `.error .emptyTarget`
- 0 occurrences → `.error .notFound`
- `> 1` occurrences with `replaceAll = false` → `.error (.ambiguous cnt)`
- Otherwise → `.ok (replaceAllBytes target replacement content)`. -/
def applyEditBytes (content target replacement : List UInt8) (replaceAll : Bool := false) :
    Except EditError (List UInt8) :=
  match target with
  | [] => .error .emptyTarget
  | _ :: _ =>
    let cnt := countOccurrencesBytes target content
    if u64Eq cnt 0 then
      .error .notFound
    else if !replaceAll && !u64Eq cnt 1 then
      .error (.ambiguous cnt)
    else
      .ok (replaceAllBytes target replacement content)

/-- Apply a single exact search-and-replace edit on a `String` (zero `NatLib`). -/
def applyEdit (content target replacement : String) (replaceAll : Bool := false) :
    Except EditError String :=
  match applyEditBytes
    content.toByteArray.data.toList
    target.toByteArray.data.toList
    replacement.toByteArray.data.toList
    replaceAll with
  | .error e => .error e
  | .ok out => .ok (bytesToString out)

/-! ### Atomic Multi-Edit Engine (`applyMultiEditBytes` / `applyMultiEdit`) -/

private structure EditSpan where
  startOff : UInt64
  endOff   : UInt64
  repl     : List UInt8

private def collectSpansLoop (p : UInt8) (ps repl : List UInt8) (tLen : UInt64)
    (pos cnt : UInt64) (accRev : List EditSpan) (skip : List UInt8) :
    List UInt8 → UInt64 × List EditSpan
  | [] => (cnt, accRev)
  | b :: rest =>
    match skip with
    | _ :: skipRest =>
      collectSpansLoop p ps repl tLen (pos + 1) cnt accRev skipRest rest
    | [] =>
      if u8Eq p b then
        match stripPrefixBytes ps rest with
        | some _ =>
          let sp : EditSpan := { startOff := pos, endOff := pos + tLen, repl := repl }
          collectSpansLoop p ps repl tLen (pos + 1) (cnt + 1) (sp :: accRev) ps rest
        | none =>
          collectSpansLoop p ps repl tLen (pos + 1) cnt accRev [] rest
      else
        collectSpansLoop p ps repl tLen (pos + 1) cnt accRev [] rest

private def collectAllEditSpans (content : List UInt8) (accRev : List EditSpan) :
    List (List UInt8 × List UInt8 × Bool) → Except EditError (List EditSpan)
  | [] => .ok accRev
  | (target, repl, replaceAll) :: rest =>
    match target with
    | [] => .error .emptyTarget
    | p :: ps =>
      let tLen := listLenU64 target
      let (cnt, accRev') := collectSpansLoop p ps repl tLen 0 0 accRev [] content
      if u64Eq cnt 0 then
        .error .notFound
      else if !replaceAll && !u64Eq cnt 1 then
        .error (.ambiguous cnt)
      else
        collectAllEditSpans content accRev' rest

private def mergeSpansRev (acc : List EditSpan) :
    List EditSpan → List EditSpan → List EditSpan
  | [], ys => revAcc acc ys
  | xs, [] => revAcc acc xs
  | x :: xs, y :: ys =>
    if !u64Lt y.startOff x.startOff then
      mergeSpansRev (x :: acc) xs (y :: ys)
    else
      mergeSpansRev (y :: acc) (x :: xs) ys
termination_by xs ys => xs.length + ys.length

private def mergeSpans (xs ys : List EditSpan) : List EditSpan :=
  revAcc [] (mergeSpansRev [] xs ys)

private def mergeSpanPairsRev (acc : List (List EditSpan)) :
    List (List EditSpan) → List (List EditSpan)
  | [] => acc
  | [r] => r :: acc
  | r1 :: r2 :: rest => mergeSpanPairsRev (mergeSpans r1 r2 :: acc) rest

private theorem mergeSpanPairsRev_length (acc : List (List EditSpan))
    (runs : List (List EditSpan)) :
    (mergeSpanPairsRev acc runs).length = acc.length + (runs.length + 1) / 2 := by
  fun_induction mergeSpanPairsRev acc runs with
  | case1 acc => simp
  | case2 acc r => simp
  | case3 acc r1 r2 rest ih =>
    rw [ih]
    simp only [List.length_cons]
    omega

private def mergeSpanRuns (runs : List (List EditSpan)) : List EditSpan :=
  match runs with
  | [] => []
  | [r] => r
  | r1 :: r2 :: rest =>
    mergeSpanRuns (mergeSpanPairsRev [] (r1 :: r2 :: rest))
termination_by runs.length
decreasing_by
  rw [mergeSpanPairsRev_length]
  simp only [List.length_nil, List.length_cons, Nat.zero_add]
  omega

private def mkSpanSingletonsRev (acc : List (List EditSpan)) :
    List EditSpan → List (List EditSpan)
  | [] => acc
  | s :: rest => mkSpanSingletonsRev ([s] :: acc) rest

private def sortSpans (spans : List EditSpan) : List EditSpan :=
  mergeSpanRuns (mkSpanSingletonsRev [] spans)

private def hasOverlapSorted : List EditSpan → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest =>
    if u64Lt a.startOff b.endOff && u64Lt b.startOff a.endOff then true
    else hasOverlapSorted (b :: rest)

private def spliceSpansLoop (pos : UInt64) (outRev : List UInt8)
    (spans : List EditSpan) : List UInt8 → List UInt8
  | [] => revAcc [] outRev
  | b :: rest =>
    match spans with
    | [] => spliceSpansLoop (pos + 1) (b :: outRev) [] rest
    | sp :: more =>
      if u64Lt pos sp.startOff then
        spliceSpansLoop (pos + 1) (b :: outRev) (sp :: more) rest
      else if u64Eq pos sp.startOff then
        let outRev' := revAcc outRev sp.repl
        let nextPos := pos + 1
        if u64Lt nextPos sp.endOff then
          spliceSpansLoop nextPos outRev' (sp :: more) rest
        else
          spliceSpansLoop nextPos outRev' more rest
      else
        let nextPos := pos + 1
        if u64Lt nextPos sp.endOff then
          spliceSpansLoop nextPos outRev (sp :: more) rest
        else
          spliceSpansLoop nextPos outRev more rest

/-- Atomically locate ALL edits against the ORIGINAL `content`, reject empty, missing,
ambiguous, or overlapping match spans before mutating anything, then sort non-overlapping
spans by `startOff` ascending and splice all replacements in a single O(N) pass. Zero `NatLib`. -/
def applyMultiEditBytes (content : List UInt8)
    (edits : List (List UInt8 × List UInt8 × Bool)) : Except EditError (List UInt8) :=
  match collectAllEditSpans content [] edits with
  | .error e => .error e
  | .ok spans =>
    let sorted := sortSpans spans
    if hasOverlapSorted sorted then
      .error .overlap
    else
      .ok (spliceSpansLoop 0 [] sorted content)

private def encodeEditOpsRev (acc : List (List UInt8 × List UInt8 × Bool)) :
    List EditOp → List (List UInt8 × List UInt8 × Bool)
  | [] => revAcc [] acc
  | op :: rest =>
    encodeEditOpsRev
      ((op.target.toByteArray.data.toList,
        op.replacement.toByteArray.data.toList,
        op.replaceAll) :: acc)
      rest

/-- Atomically apply a list of `EditOp`s against the original `content` string (all-or-nothing,
zero partial mutations, zero `NatLib`). -/
def applyMultiEdit (content : String) (edits : List EditOp) : Except EditError String :=
  match applyMultiEditBytes content.toByteArray.data.toList (encodeEditOpsRev [] edits) with
  | .error e => .error e
  | .ok out => .ok (bytesToString out)

/-! ## 4. Line-Oriented Code Inspection, Diff Preview & Path Validation (Zero `NatLib`) -/

private def countLinesBytesGo (lines : UInt64) (hasPending : Bool) : List UInt8 → UInt64
  | [] => if hasPending then lines + 1 else lines
  | b :: rest =>
    if isNewlineByte b then
      countLinesBytesGo (lines + 1) false rest
    else
      countLinesBytesGo lines true rest

/-- Count logical `\n`-delimited lines in `content` as `UInt64` (empty string has `0` lines;
a final line without trailing `\n` counts as 1 line). O(1) space, zero `NatLib`. -/
def countLinesU64 (content : String) : UInt64 :=
  countLinesBytesGo 0 false content.toByteArray.data.toList

private def formatNumberedLineRev (outRev : List UInt8) (lineNo : UInt64)
    (line : List UInt8) : List UInt8 :=
  let r1 := revAcc outRev (u64ToDecBytes lineNo)
  let r2 := (32 : UInt8) :: (58 : UInt8) :: r1
  let r3 := revAcc r2 line
  (10 : UInt8) :: r3

private def sliceLinesGo (effStart endLine lineNo : UInt64) (unlimited : Bool)
    (curRev outRev : List UInt8) : List UInt8 → List UInt8
  | [] =>
    match curRev with
    | [] => revAcc [] outRev
    | _ :: _ =>
      let inRange := !u64Lt lineNo effStart && (unlimited || !u64Lt endLine lineNo)
      if inRange then
        revAcc [] (formatNumberedLineRev outRev lineNo (revAcc [] curRev))
      else
        revAcc [] outRev
  | b :: rest =>
    if !unlimited && u64Lt endLine lineNo then
      revAcc [] outRev
    else if isNewlineByte b then
      let inRange := !u64Lt lineNo effStart && (unlimited || !u64Lt endLine lineNo)
      let outRev' :=
        if inRange then
          formatNumberedLineRev outRev lineNo (revAcc [] curRev)
        else
          outRev
      sliceLinesGo effStart endLine (lineNo + 1) unlimited [] outRev' rest
    else
      let curRev' := if u64Lt lineNo effStart then curRev else b :: curRev
      sliceLinesGo effStart endLine lineNo unlimited curRev' outRev rest

/-- Extract 1-indexed inclusive line range `[startLine, endLine]` formatted as
`<lineNo>: <lineText>\n`:
- `startLine = 0` is treated as `1`,
- `endLine = 0` reads through EOF,
- `startLine > totalLines` (or `0 < endLine < effStart`) returns `""`. Zero `NatLib`. -/
def sliceLines (content : String) (startLine endLine : UInt64) : String :=
  let effStart := if u64Eq startLine 0 then 1 else startLine
  let unlimited := u64Eq endLine 0
  if !unlimited && u64Lt endLine effStart then
    ""
  else
    bytesToString (sliceLinesGo effStart endLine 1 unlimited [] [] content.toByteArray.data.toList)

private def grepLinesGo (pat : List UInt8) (maxMatches lineNo hitCount : UInt64)
    (curRev outRev : List UInt8) : List UInt8 → List UInt8
  | [] =>
    match curRev with
    | [] => revAcc [] outRev
    | _ :: _ =>
      if u64Lt hitCount maxMatches then
        let line := revAcc [] curRev
        if listContains pat line then
          revAcc [] (formatNumberedLineRev outRev lineNo line)
        else
          revAcc [] outRev
      else
        revAcc [] outRev
  | b :: rest =>
    if !u64Lt hitCount maxMatches then
      revAcc [] outRev
    else if isNewlineByte b then
      let line := revAcc [] curRev
      if listContains pat line then
        let outRev' := formatNumberedLineRev outRev lineNo line
        grepLinesGo pat maxMatches (lineNo + 1) (hitCount + 1) [] outRev' rest
      else
        grepLinesGo pat maxMatches (lineNo + 1) hitCount [] outRev rest
    else
      grepLinesGo pat maxMatches lineNo hitCount (b :: curRev) outRev rest

/-- Return 1-indexed lines containing literal `pattern` formatted as `<lineNo>: <lineText>\n`,
capped at `maxMatches` (default `50`). Returns `""` if `pattern` is empty or `maxMatches = 0`.
Zero `NatLib`. -/
def grepLines (content pattern : String) (maxMatches : UInt64 := 50) : String :=
  let pat := pattern.toByteArray.data.toList
  match pat with
  | [] => ""
  | _ :: _ =>
    if u64Eq maxMatches 0 then ""
    else bytesToString (grepLinesGo pat maxMatches 1 0 [] [] content.toByteArray.data.toList)

/-- Lookahead window (`32` lines) used to resync after a line mismatch in `formatLineDiff`. -/
private def maxDiffLookahead : UInt64 := 32

private def splitLinesRev (curRev : List UInt8) (linesRev : List (List UInt8)) :
    List UInt8 → List (List UInt8)
  | [] =>
    match curRev with
    | [] => linesRev
    | _ :: _ => revAcc [] curRev :: linesRev
  | b :: rest =>
    if isNewlineByte b then
      splitLinesRev [] (revAcc [] curRev :: linesRev) rest
    else
      splitLinesRev (b :: curRev) linesRev rest

private def splitLinesBytes (bs : List UInt8) : List (List UInt8) :=
  revAcc [] (splitLinesRev [] [] bs)

private def findMatchLineGo (rem idx : UInt64) (target : List UInt8) :
    List (List UInt8) → Option UInt64
  | [] => none
  | x :: xs =>
    if u64Eq rem 0 then none
    else if bytesEq target x then some idx
    else findMatchLineGo (rem - 1) (idx + 1) target xs

private def appendHunkHeaderRev (outRev : List UInt8) (lineA lineB : UInt64) : List UInt8 :=
  let r1 := (45 : UInt8) :: (32 : UInt8) :: (64 : UInt8) :: (64 : UInt8) :: outRev
  let r2 := revAcc r1 (u64ToDecBytes lineA)
  let r3 := (43 : UInt8) :: (32 : UInt8) :: r2
  let r4 := revAcc r3 (u64ToDecBytes lineB)
  (10 : UInt8) :: (64 : UInt8) :: (64 : UInt8) :: (32 : UInt8) :: r4

private def appendDiffLineRev (outRev : List UInt8) (prefixByte : UInt8)
    (line : List UInt8) : List UInt8 :=
  let r1 := (32 : UInt8) :: prefixByte :: outRev
  let r2 := revAcc r1 line
  (10 : UInt8) :: r2

private def diffFormatLoop (maxDiffLines lineA lineB emitted : UInt64)
    (inHunk : Bool) (outRev : List UInt8)
    (as bs : List (List UInt8)) : List UInt8 :=
  if !u64Lt emitted maxDiffLines then
    revAcc [] outRev
  else
    match as, bs with
    | [], [] => revAcc [] outRev
    | a :: as', [] =>
      let r0 := if inHunk then outRev else appendHunkHeaderRev outRev lineA lineB
      let r1 := appendDiffLineRev r0 45 a
      diffFormatLoop maxDiffLines (lineA + 1) lineB (emitted + 1) true r1 as' []
    | [], b :: bs' =>
      let r0 := if inHunk then outRev else appendHunkHeaderRev outRev lineA lineB
      let r1 := appendDiffLineRev r0 43 b
      diffFormatLoop maxDiffLines lineA (lineB + 1) (emitted + 1) true r1 [] bs'
    | a :: as', b :: bs' =>
      if bytesEq a b then
        diffFormatLoop maxDiffLines (lineA + 1) (lineB + 1) emitted false outRev as' bs'
      else
        let r0 := if inHunk then outRev else appendHunkHeaderRev outRev lineA lineB
        match findMatchLineGo maxDiffLookahead 1 a bs', findMatchLineGo maxDiffLookahead 1 b as' with
        | some _, none =>
          let r1 := appendDiffLineRev r0 43 b
          diffFormatLoop maxDiffLines lineA (lineB + 1) (emitted + 1) true r1 (a :: as') bs'
        | some idxA, some idxB =>
          if !u64Lt idxB idxA then
            let r1 := appendDiffLineRev r0 43 b
            diffFormatLoop maxDiffLines lineA (lineB + 1) (emitted + 1) true r1 (a :: as') bs'
          else
            let r1 := appendDiffLineRev r0 45 a
            diffFormatLoop maxDiffLines (lineA + 1) lineB (emitted + 1) true r1 as' (b :: bs')
        | none, some _ =>
          let r1 := appendDiffLineRev r0 45 a
          diffFormatLoop maxDiffLines (lineA + 1) lineB (emitted + 1) true r1 as' (b :: bs')
        | none, none =>
          let r1 := appendDiffLineRev r0 45 a
          let emitted1 := emitted + 1
          if u64Lt emitted1 maxDiffLines then
            let r2 := appendDiffLineRev r1 43 b
            diffFormatLoop maxDiffLines (lineA + 1) (lineB + 1) (emitted1 + 1) true r2 as' bs'
          else
            revAcc [] r1
termination_by as.length + bs.length

/-- Compact line-by-line diff preview emitting `- <old>\n` / `+ <new>\n` with 1-indexed
hunk markers `@@ -a +b @@\n`, bounded to at most `maxDiffLines` change lines (default `120`).
Returns `""` when `before` and `after` are identical or `maxDiffLines = 0`. Zero `NatLib`. -/
def formatLineDiff (before after : String) (maxDiffLines : UInt64 := 120) : String :=
  let bsA := before.toByteArray.data.toList
  let bsB := after.toByteArray.data.toList
  if u64Eq maxDiffLines 0 || bytesEq bsA bsB then
    ""
  else
    let linesA := splitLinesBytes bsA
    let linesB := splitLinesBytes bsB
    bytesToString (diffFormatLoop maxDiffLines 1 1 0 false [] linesA linesB)

/-- Strict relative file-path validator reusing `IxOS.Util.validRelPathBytes maxSafeFsPathBytes`:
rejects empty paths, leading/trailing `/`, `//`, `.`, `..`, `\`, NUL/control bytes,
non-ASCII bytes, and paths exceeding `maxSafeFsPathBytes` (249 bytes). Zero `NatLib`. -/
def isSafeRelPath (path : String) : Bool :=
  validRelPathBytes maxSafeFsPathBytes path.toByteArray.data.toList

/-- Strict relative directory-path validator for `list_dir`: accepts `"."` (workspace root)
or any path accepted by `isSafeRelPath`. Zero `NatLib`. -/
def isSafeDirPath (path : String) : Bool :=
  let bs := path.toByteArray.data.toList
  match bs with
  | [b] => if u8Eq b 46 then true else validRelPathBytes maxSafeFsPathBytes bs
  | _ => validRelPathBytes maxSafeFsPathBytes bs

/-! ## 5. Machine-Checked Soundness Theorems (Standard Lean Axioms Only) -/

/-- Exact specification of `stripPrefixBytes`: returns `some rest` iff `pre ++ rest = xs`. -/
theorem stripPrefixBytes_some_iff (pre xs rest : List UInt8) :
    stripPrefixBytes pre xs = some rest ↔ pre ++ rest = xs := by
  induction pre generalizing xs with
  | nil =>
    simp [stripPrefixBytes, eq_comm]
  | cons p ps ih =>
    cases xs with
    | nil => simp [stripPrefixBytes]
    | cons x xs' =>
      simp only [stripPrefixBytes, u8Eq_eq_decide, List.cons_append, List.cons.injEq]
      by_cases hpx : p = x
      · subst hpx
        simp [ih]
      · simp [hpx]

/-- Stripping prefix `pre` from `pre ++ rest` always yields `some rest`. -/
theorem stripPrefixBytes_append (pre rest : List UInt8) :
    stripPrefixBytes pre (pre ++ rest) = some rest :=
  (stripPrefixBytes_some_iff pre (pre ++ rest) rest).mpr rfl

/-- `applyEditBytes` always rejects an empty target with `.error .emptyTarget`. -/
theorem applyEditBytes_rejects_empty (content repl : List UInt8) (ra : Bool) :
    applyEditBytes content [] repl ra = .error .emptyTarget := rfl

/-- `applyEditBytes` rejects any non-empty target with 0 occurrences using `.error .notFound`. -/
theorem applyEditBytes_rejects_missing (content target repl : List UInt8) (ra : Bool)
    (hne : target ≠ []) (hz : countOccurrencesBytes target content = 0) :
    applyEditBytes content target repl ra = .error .notFound := by
  cases target with
  | nil => exact absurd rfl hne
  | cons p ps =>
    simp only [applyEditBytes, hz]
    have h0 : u64Eq 0 0 = true := by decide
    simp [h0]

/-- `applyEditBytes` rejects any non-empty target occurring more than once when
`replaceAll = false`, reporting `.error (.ambiguous cnt)`. -/
theorem applyEditBytes_rejects_ambiguous (content target repl : List UInt8)
    (hne : target ≠ []) (hgt : 1 < (countOccurrencesBytes target content).toNat) :
    applyEditBytes content target repl false =
      .error (.ambiguous (countOccurrencesBytes target content)) := by
  cases target with
  | nil => exact absurd rfl hne
  | cons p ps =>
    have hne0 : countOccurrencesBytes (p :: ps) content ≠ 0 := by
      intro h0; rw [h0] at hgt; exact absurd hgt (by decide)
    have hne1 : countOccurrencesBytes (p :: ps) content ≠ 1 := by
      intro h1; rw [h1] at hgt; exact absurd hgt (by decide)
    have hq0 : u64Eq (countOccurrencesBytes (p :: ps) content) 0 = false := by
      rw [u64Eq_eq_decide]; simp [hne0]
    have hq1 : u64Eq (countOccurrencesBytes (p :: ps) content) 1 = false := by
      rw [u64Eq_eq_decide]; simp [hne1]
    simp [applyEditBytes, hq0, hq1]

/-- Replacing an empty needle returns `haystack` unchanged. -/
theorem replaceAllBytes_nil_needle (repl haystack : List UInt8) :
    replaceAllBytes [] repl haystack = haystack := rfl

private theorem replaceAllLoop_outRev (p : UInt8) (ps repl outRev skip hay : List UInt8) :
    outRev.reverse ++ replaceAllLoop p ps repl [] skip hay =
      replaceAllLoop p ps repl outRev skip hay := by
  induction hay generalizing outRev skip with
  | nil =>
    simp [replaceAllLoop, revAcc_eq]
  | cons b rest ih =>
    unfold replaceAllLoop
    cases skip with
    | cons _ skipRest =>
      exact ih outRev skipRest
    | nil =>
      by_cases hpb : u8Eq p b = true
      · simp only [hpb, ↓reduceIte]
        cases hsp : stripPrefixBytes ps rest with
        | some _ =>
          rw [← ih (revAcc outRev repl) ps, ← ih (revAcc [] repl) ps]
          simp [revAcc_eq, List.append_assoc]
        | none =>
          rw [← ih (b :: outRev) [], ← ih [b] []]
          simp [List.reverse_cons, List.append_assoc]
      · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
        rw [← ih (b :: outRev) [], ← ih [b] []]
        simp [List.reverse_cons, List.append_assoc]

private theorem replaceAllLoop_skip (p : UInt8) (ps repl outRev skip hay after : List UInt8)
    (h : stripPrefixBytes skip hay = some after) :
    replaceAllLoop p ps repl outRev skip hay =
      replaceAllLoop p ps repl outRev [] after := by
  induction skip generalizing hay with
  | nil =>
    simp only [stripPrefixBytes, Option.some.injEq] at h
    subst h
    rfl
  | cons s ss ih =>
    cases hay with
    | nil => simp [stripPrefixBytes] at h
    | cons b rest =>
      simp only [stripPrefixBytes, u8Eq_eq_decide] at h
      by_cases hsb : s = b
      · subst hsb
        simp only [decide_true, ↓reduceIte] at h
        exact ih rest h
      · simp [hsb] at h

/-- Match-step specification of `replaceAllBytes`: when `p :: ps` matches at the head of
`b :: rest` leaving `after`, `replaceAllBytes` emits `repl` and continues non-overlappingly
at `after`. -/
theorem replaceAllBytes_cons_match (p : UInt8) (ps repl : List UInt8)
    (b : UInt8) (rest after : List UInt8)
    (hMatch : stripPrefixBytes (p :: ps) (b :: rest) = some after) :
    replaceAllBytes (p :: ps) repl (b :: rest) =
      repl ++ replaceAllBytes (p :: ps) repl after := by
  simp only [stripPrefixBytes] at hMatch
  cases hpb : u8Eq p b with
  | false => simp [hpb] at hMatch
  | true =>
    simp only [hpb, ↓reduceIte] at hMatch
    dsimp only [replaceAllBytes]
    rw [replaceAllLoop]
    simp only [hpb, ↓reduceIte, hMatch]
    rw [replaceAllLoop_skip p ps repl (revAcc [] repl) ps rest after hMatch,
      ← replaceAllLoop_outRev]
    simp [revAcc_eq]

/-- Non-match-step specification of `replaceAllBytes`: when `p :: ps` does not match at the
head of `b :: rest`, `replaceAllBytes` preserves `b` and continues at `rest`. -/
theorem replaceAllBytes_cons_nomatch (p : UInt8) (ps repl : List UInt8)
    (b : UInt8) (rest : List UInt8)
    (hNoMatch : stripPrefixBytes (p :: ps) (b :: rest) = none) :
    replaceAllBytes (p :: ps) repl (b :: rest) =
      b :: replaceAllBytes (p :: ps) repl rest := by
  simp only [stripPrefixBytes] at hNoMatch
  dsimp only [replaceAllBytes]
  rw [replaceAllLoop]
  cases hpb : u8Eq p b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← replaceAllLoop_outRev p ps repl [b] [] rest]
    rfl
  | true =>
    simp only [hpb, ↓reduceIte] at hNoMatch ⊢
    rw [hNoMatch, ← replaceAllLoop_outRev p ps repl [b] [] rest]
    rfl

/-- If `needle` does not occur anywhere in `haystack`, `replaceAllBytes` returns `haystack`
unchanged. -/
theorem replaceAllBytes_no_match (needle repl haystack : List UInt8)
    (hNo : ¬ ∃ pre suf, haystack = pre ++ needle ++ suf) :
    replaceAllBytes needle repl haystack = haystack := by
  cases needle with
  | nil => rfl
  | cons p ps =>
    induction haystack with
    | nil => rfl
    | cons b rest ih =>
      have hsp : stripPrefixBytes (p :: ps) (b :: rest) = none := by
        cases h : stripPrefixBytes (p :: ps) (b :: rest) with
        | none => rfl
        | some after =>
          exfalso
          have happ := (stripPrefixBytes_some_iff (p :: ps) (b :: rest) after).mp h
          exact hNo ⟨[], after, by simpa using happ.symm⟩
      rw [replaceAllBytes_cons_nomatch p ps repl b rest hsp]
      congr 1
      apply ih
      intro ⟨pre, suf, hEq⟩
      exact hNo ⟨b :: pre, suf, by simp [hEq]⟩

private theorem countOccLoop_acc (p : UInt8) (ps : List UInt8) (acc : UInt64)
    (skip hay : List UInt8) :
    countOccLoop p ps acc skip hay = acc + countOccLoop p ps 0 skip hay := by
  induction hay generalizing acc skip with
  | nil => simp [countOccLoop]
  | cons b rest ih =>
    unfold countOccLoop
    cases skip with
    | cons _ skipRest =>
      exact ih acc skipRest
    | nil =>
      by_cases hpb : u8Eq p b = true
      · simp only [hpb, ↓reduceIte]
        cases hsp : stripPrefixBytes ps rest with
        | some _ =>
          rw [ih (acc + 1) ps, ih (0 + 1) ps]
          simp [UInt64.add_assoc]
        | none =>
          exact ih acc []
      · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
        exact ih acc []

private theorem countOccLoop_skip (p : UInt8) (ps : List UInt8) (acc : UInt64)
    (skip hay after : List UInt8) (h : stripPrefixBytes skip hay = some after) :
    countOccLoop p ps acc skip hay = countOccLoop p ps acc [] after := by
  induction skip generalizing hay with
  | nil =>
    simp only [stripPrefixBytes, Option.some.injEq] at h
    subst h
    rfl
  | cons s ss ih =>
    cases hay with
    | nil => simp [stripPrefixBytes] at h
    | cons b rest =>
      simp only [stripPrefixBytes, u8Eq_eq_decide] at h
      by_cases hsb : s = b
      · subst hsb
        simp only [decide_true, ↓reduceIte] at h
        exact ih rest h
      · simp [hsb] at h

private theorem countOccurrencesBytes_cons_match (p : UInt8) (ps : List UInt8)
    (b : UInt8) (rest after : List UInt8)
    (hMatch : stripPrefixBytes (p :: ps) (b :: rest) = some after) :
    countOccurrencesBytes (p :: ps) (b :: rest) =
      1 + countOccurrencesBytes (p :: ps) after := by
  simp only [stripPrefixBytes] at hMatch
  cases hpb : u8Eq p b with
  | false => simp [hpb] at hMatch
  | true =>
    simp only [hpb, ↓reduceIte] at hMatch
    dsimp only [countOccurrencesBytes]
    rw [countOccLoop]
    simp only [hpb, ↓reduceIte, hMatch]
    rw [countOccLoop_skip p ps (0 + 1) ps rest after hMatch, countOccLoop_acc]
    simp

private theorem countOccurrencesBytes_cons_nomatch (p : UInt8) (ps : List UInt8)
    (b : UInt8) (rest : List UInt8)
    (hNoMatch : stripPrefixBytes (p :: ps) (b :: rest) = none) :
    countOccurrencesBytes (p :: ps) (b :: rest) =
      countOccurrencesBytes (p :: ps) rest := by
  simp only [stripPrefixBytes] at hNoMatch
  dsimp only [countOccurrencesBytes]
  rw [countOccLoop]
  cases hpb : u8Eq p b with
  | false => simp
  | true =>
    simp only [hpb, ↓reduceIte] at hNoMatch ⊢
    rw [hNoMatch]

/-- Pure `Nat` specification of `countOccurrencesBytes` used to prove wrap-free uniqueness. -/
private def countOccNatLoop (p : UInt8) (ps : List UInt8) (acc : Nat)
    (skip : List UInt8) : List UInt8 → Nat
  | [] => acc
  | b :: rest =>
    match skip with
    | _ :: skipRest => countOccNatLoop p ps acc skipRest rest
    | [] =>
      if u8Eq p b then
        match stripPrefixBytes ps rest with
        | some _ => countOccNatLoop p ps (acc + 1) ps rest
        | none => countOccNatLoop p ps acc [] rest
      else
        countOccNatLoop p ps acc [] rest

private theorem countOccNatLoop_le (p : UInt8) (ps : List UInt8) (acc : Nat)
    (skip hay : List UInt8) :
    countOccNatLoop p ps acc skip hay ≤ acc + hay.length := by
  induction hay generalizing acc skip with
  | nil => simp [countOccNatLoop]
  | cons b rest ih =>
    unfold countOccNatLoop
    cases skip with
    | cons _ skipRest =>
      have h := ih acc skipRest; simp; omega
    | nil =>
      by_cases hpb : u8Eq p b = true
      · simp only [hpb, ↓reduceIte]
        cases stripPrefixBytes ps rest with
        | some _ => have h := ih (acc + 1) ps; simp; omega
        | none => have h := ih acc []; simp; omega
      · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
        have h := ih acc []; simp; omega

private theorem countOccLoop_toNat_eq (p : UInt8) (ps : List UInt8) (acc : UInt64)
    (skip hay : List UInt8) (hbound : acc.toNat + hay.length < 2 ^ 64) :
    (countOccLoop p ps acc skip hay).toNat = countOccNatLoop p ps acc.toNat skip hay := by
  induction hay generalizing acc skip with
  | nil => simp [countOccLoop, countOccNatLoop]
  | cons b rest ih =>
    simp only [List.length_cons] at hbound
    unfold countOccLoop countOccNatLoop
    cases skip with
    | cons _ skipRest =>
      exact ih acc skipRest (by omega)
    | nil =>
      by_cases hpb : u8Eq p b = true
      · simp only [hpb, ↓reduceIte]
        cases stripPrefixBytes ps rest with
        | some _ =>
          have hadd : (acc + 1).toNat = acc.toNat + 1 := by
            rw [UInt64.toNat_add]
            have h1 : (1 : UInt64).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          rw [ih (acc + 1) ps (by omega), hadd]
        | none =>
          exact ih acc [] (by omega)
      · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
        exact ih acc [] (by omega)

private theorem countOccurrencesBytes_le_length (p : UInt8) (ps hay : List UInt8)
    (hlen : hay.length < 2 ^ 64) :
    (countOccurrencesBytes (p :: ps) hay).toNat ≤ hay.length := by
  have h1 := countOccLoop_toNat_eq p ps 0 [] hay (by simpa using hlen)
  have h2 := countOccNatLoop_le p ps 0 [] hay
  simpa [countOccurrencesBytes] using Nat.le_trans (Nat.le_of_eq h1) h2

private theorem countOccurrencesBytes_zero_no_match (p : UInt8) (ps hay : List UInt8)
    (hlen : hay.length < 2 ^ 64) (hz : countOccurrencesBytes (p :: ps) hay = 0) :
    ¬ ∃ pre suf, hay = pre ++ (p :: ps) ++ suf := by
  intro ⟨pre, suf, heq⟩
  induction pre generalizing hay with
  | nil =>
    simp only [List.nil_append, List.cons_append] at heq
    subst heq
    have hsp : stripPrefixBytes (p :: ps) (p :: (ps ++ suf)) = some suf :=
      stripPrefixBytes_append (p :: ps) suf
    have hstep := countOccurrencesBytes_cons_match p ps p (ps ++ suf) suf hsp
    have hle : (countOccurrencesBytes (p :: ps) suf).toNat ≤ suf.length :=
      countOccurrencesBytes_le_length p ps suf (by simp at hlen; omega)
    have hsum : (1 + countOccurrencesBytes (p :: ps) suf).toNat =
        1 + (countOccurrencesBytes (p :: ps) suf).toNat := by
      rw [UInt64.toNat_add]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by simp at hlen; omega)]
    rw [hz] at hstep
    have h0 : (0 : UInt64).toNat = (1 + countOccurrencesBytes (p :: ps) suf).toNat :=
      congrArg UInt64.toNat hstep
    rw [hsum] at h0
    have hzero : (0 : UInt64).toNat = 0 := rfl
    omega
  | cons b rest ih =>
    simp only [List.cons_append, List.append_assoc] at heq
    subst heq
    cases hsp : stripPrefixBytes (p :: ps) (b :: (rest ++ p :: (ps ++ suf))) with
    | some after =>
      have hstep := countOccurrencesBytes_cons_match p ps b (rest ++ p :: (ps ++ suf)) after hsp
      have happ := (stripPrefixBytes_some_iff (p :: ps) _ after).mp hsp
      have haLen : after.length < (b :: (rest ++ p :: (ps ++ suf))).length := by
        have := congrArg List.length happ
        simp at this ⊢; omega
      have hle : (countOccurrencesBytes (p :: ps) after).toNat ≤ after.length :=
        countOccurrencesBytes_le_length p ps after (by omega)
      have hsum : (1 + countOccurrencesBytes (p :: ps) after).toNat =
          1 + (countOccurrencesBytes (p :: ps) after).toNat := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hz] at hstep
      have h0 : (0 : UInt64).toNat = (1 + countOccurrencesBytes (p :: ps) after).toNat :=
        congrArg UInt64.toNat hstep
      rw [hsum] at h0
      have hzero : (0 : UInt64).toNat = 0 := rfl
      omega
    | none =>
      have hstep := countOccurrencesBytes_cons_nomatch p ps b (rest ++ p :: (ps ++ suf)) hsp
      rw [hz] at hstep
      exact ih (rest ++ p :: (ps ++ suf)) (by simp at hlen ⊢; omega) hstep.symm
        (by simp [List.append_assoc])

/-- When `target` is non-empty and occurs exactly once in `content`, `applyEditBytes`
succeeds and returns `.ok (replaceAllBytes target repl content)`. -/
theorem applyEditBytes_unique_ok (content target repl : List UInt8)
    (hne : target ≠ []) (huniq : countOccurrencesBytes target content = 1) :
    applyEditBytes content target repl false = .ok (replaceAllBytes target repl content) := by
  cases target with
  | nil => exact absurd rfl hne
  | cons p ps =>
    have h0 : u64Eq 1 0 = false := by decide
    have h1 : u64Eq 1 1 = true := by decide
    simp [applyEditBytes, huniq, h0, h1]

/-- **Universal unique-replacement soundness theorem (`applyEditBytes_unique_replaces`):**
whenever a non-empty `target` occurs exactly once in `content` (`content.length < 2^64`),
`content` decomposes uniquely at that match as `pre ++ target ++ suf` (with no further match
in `suf`) and `applyEditBytes content target repl false` succeeds with `.ok (pre ++ repl ++ suf)`. -/
theorem applyEditBytes_unique_replaces (content target repl : List UInt8)
    (hne : target ≠ []) (hlen : content.length < 2 ^ 64)
    (huniq : countOccurrencesBytes target content = 1) :
    ∃ pre suf,
      content = pre ++ target ++ suf ∧
      (¬ ∃ p s, suf = p ++ target ++ s) ∧
      applyEditBytes content target repl false = .ok (pre ++ repl ++ suf) := by
  cases target with
  | nil => exact absurd rfl hne
  | cons p ps =>
    rw [applyEditBytes_unique_ok content (p :: ps) repl (by simp) huniq]
    suffices h : ∃ pre suf,
        content = pre ++ (p :: ps) ++ suf ∧
        (¬ ∃ a b, suf = a ++ (p :: ps) ++ b) ∧
        replaceAllBytes (p :: ps) repl content = pre ++ repl ++ suf by
      rcases h with ⟨pre, suf, h1, h2, h3⟩
      exact ⟨pre, suf, h1, h2, by rw [h3]⟩
    induction content with
    | nil =>
      have : countOccurrencesBytes (p :: ps) [] = 0 := rfl
      rw [this] at huniq
      exact absurd huniq (by decide)
    | cons b rest ih =>
      cases hsp : stripPrefixBytes (p :: ps) (b :: rest) with
      | some after =>
        have happ := (stripPrefixBytes_some_iff (p :: ps) (b :: rest) after).mp hsp
        have haLen : after.length < (b :: rest).length := by
          have := congrArg List.length happ
          simp at this ⊢; omega
        have hstep := countOccurrencesBytes_cons_match p ps b rest after hsp
        rw [huniq] at hstep
        have hle : (countOccurrencesBytes (p :: ps) after).toNat ≤ after.length :=
          countOccurrencesBytes_le_length p ps after (by omega)
        have hsum : (1 + countOccurrencesBytes (p :: ps) after).toNat =
            1 + (countOccurrencesBytes (p :: ps) after).toNat := by
          rw [UInt64.toNat_add]
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        have h1eq : (1 : UInt64).toNat = (1 + countOccurrencesBytes (p :: ps) after).toNat :=
          congrArg UInt64.toNat hstep
        rw [hsum] at h1eq
        have h1v : (1 : UInt64).toNat = 1 := rfl
        have hazNat : (countOccurrencesBytes (p :: ps) after).toNat = 0 := by omega
        have haz : countOccurrencesBytes (p :: ps) after = 0 := UInt64.toNat_inj.mp hazNat
        have hNoAfter : ¬ ∃ a b, after = a ++ (p :: ps) ++ b :=
          countOccurrencesBytes_zero_no_match p ps after (by omega) haz
        refine ⟨[], after, by simpa using happ.symm, hNoAfter, ?_⟩
        rw [replaceAllBytes_cons_match p ps repl b rest after hsp,
          replaceAllBytes_no_match (p :: ps) repl after hNoAfter]
        simp
      | none =>
        have hstep := countOccurrencesBytes_cons_nomatch p ps b rest hsp
        rw [huniq] at hstep
        rcases ih (by simp at hlen; omega) hstep.symm with ⟨pre, suf, hEq, hNo, hRep⟩
        refine ⟨b :: pre, suf, by simp [hEq], hNo, ?_⟩
        rw [replaceAllBytes_cons_nomatch p ps repl b rest hsp, hRep]
        simp

/-- Concrete roundtrip witnesses for `applyEdit` (including multi-line, `replaceAll = true`,
ambiguity rejection, and lossless Unicode UTF-8 preservation). -/
theorem applyEdit_unique_roundtrip_sample :
    applyEdit "fn main() {\n  let x = 1;\n}\n" "let x = 1;" "let x = 42;" =
      .ok "fn main() {\n  let x = 42;\n}\n" ∧
    applyEdit "foo bar foo" "foo" "baz" true = .ok "baz bar baz" ∧
    applyEdit "foo bar foo" "foo" "baz" false = .error (.ambiguous 2) ∧
    applyEdit "def f : A → B" "A" "C" = .ok "def f : C → B" := by
  refine ⟨rfl, rfl, rfl, rfl⟩

private theorem bytesToString_eq_of_bytes (bs : List UInt8) (s : String)
    (hv : isValidUtf8Bytes bs = true)
    (hb : bs = s.toByteArray.data.toList) :
    bytesToString bs = s := by
  unfold bytesToString
  split
  · cases s with
    | ofByteArray ba hba =>
      cases ba with
      | mk arr =>
        congr 1
        apply ByteArray.ext
        apply Array.ext'
        simpa using hb
  · rename_i hne; exact absurd hv (by simp [hne])

/-- Concrete proof that overlapping edits (`"abcd"` and `"cdef"` on `"abcdef"`) fail closed
with `.error .overlap`. -/
theorem applyMultiEdit_rejects_overlap_sample :
    applyMultiEdit "abcdef"
      [{ target := "abcd", replacement := "XXXX" },
       { target := "cdef", replacement := "YYYY" }] = .error .overlap := by
  with_unfolding_all rfl

/-- Concrete proof of atomic multi-edit semantics: two disjoint edits apply simultaneously,
and if the second edit is missing or ambiguous, the entire call fails atomically with
`.error .notFound` or `.error (.ambiguous _)`. -/
theorem applyMultiEdit_atomic_sample :
    applyMultiEdit "alpha beta gamma"
      [{ target := "alpha", replacement := "ALPHA" },
       { target := "gamma", replacement := "GAMMA" }] = .ok "ALPHA beta GAMMA" ∧
    applyMultiEdit "alpha beta gamma"
      [{ target := "alpha", replacement := "ALPHA" },
       { target := "missing", replacement := "X" }] = .error .notFound ∧
    applyMultiEdit "alpha beta alpha"
      [{ target := "beta", replacement := "BETA" },
       { target := "alpha", replacement := "A" }] = .error (.ambiguous 2) := by
  refine ⟨?_, rfl, rfl⟩
  unfold applyMultiEdit
  have hbytes :
      applyMultiEditBytes "alpha beta gamma".toByteArray.data.toList
        (encodeEditOpsRev []
          [{ target := "alpha", replacement := "ALPHA" },
           { target := "gamma", replacement := "GAMMA" }]) =
      .ok "ALPHA beta GAMMA".toByteArray.data.toList := by
    with_unfolding_all rfl
  rw [hbytes]
  exact congrArg Except.ok (bytesToString_eq_of_bytes _ _ rfl rfl)

/-- Strict relative path validator rejects parent traversal, absolute paths, embedded `..`,
and empty paths while accepting clean relative paths. -/
theorem isSafeRelPath_rejects_traversal :
    isSafeRelPath "../etc/passwd" = false ∧
    isSafeRelPath "/etc/passwd" = false ∧
    isSafeRelPath "a/../b" = false ∧
    isSafeRelPath "" = false ∧
    isSafeRelPath "src/main.lean" = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Directory path validator accepts `"."` and clean relative directories while rejecting
traversal and absolute paths (`isSafeRelPath "." = false`). -/
theorem isSafeDirPath_sample :
    isSafeDirPath "." = true ∧
    isSafeRelPath "." = false ∧
    isSafeDirPath "../etc" = false ∧
    isSafeDirPath "/etc" = false ∧
    isSafeDirPath "src/util" = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete verified witnesses for `sliceLines` (inclusive range, `0` defaults, EOF, and
out-of-bounds start). -/
theorem sliceLines_sample :
    sliceLines "alpha\nbeta\ngamma\ndelta\n" 2 3 = "2: beta\n3: gamma\n" ∧
    sliceLines "alpha\nbeta\n" 0 0 = "1: alpha\n2: beta\n" ∧
    sliceLines "alpha\nbeta" 2 0 = "2: beta\n" ∧
    sliceLines "alpha\nbeta\n" 5 10 = "" := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold sliceLines; dsimp only
    exact bytesToString_eq_of_bytes _ _ (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  · unfold sliceLines; dsimp only
    exact bytesToString_eq_of_bytes _ _ (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  · unfold sliceLines; dsimp only
    exact bytesToString_eq_of_bytes _ _ (by with_unfolding_all rfl) (by with_unfolding_all rfl)

/-- Concrete verified witnesses for `grepLines` (matching lines, `maxMatches` cap, and empty
pattern rejection). -/
theorem grepLines_sample :
    grepLines "def foo\nval bar\ndef baz\ndef qux\n" "def" 2 =
      "1: def foo\n3: def baz\n" ∧
    grepLines "hello\nworld\n" "" 50 = "" ∧
    grepLines "a → b\nc → d\n" "→" 10 = "1: a → b\n2: c → d\n" := by
  refine ⟨?_, rfl, ?_⟩
  · unfold grepLines; dsimp only
    exact bytesToString_eq_of_bytes _ _ (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  · unfold grepLines; dsimp only
    exact bytesToString_eq_of_bytes _ _ (by with_unfolding_all rfl) (by with_unfolding_all rfl)

/-- Diffing identical strings always produces `""`. -/
theorem formatLineDiff_refl (s : String) (maxDiffLines : UInt64) :
    formatLineDiff s s maxDiffLines = "" := by
  unfold formatLineDiff
  dsimp only
  rw [bytesEq_refl]
  simp

/-- Concrete verified witnesses for `formatLineDiff` and `countLinesU64`. -/
theorem formatLineDiff_sample :
    formatLineDiff "a\nb\nc\n" "a\nB\nc\nd\n" =
      "@@ -2 +2 @@\n- b\n+ B\n@@ -4 +4 @@\n+ d\n" ∧
    countLinesU64 "" = 0 ∧
    countLinesU64 "a\nb\nc" = 3 ∧
    countLinesU64 "a\nb\nc\n" = 3 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold formatLineDiff; dsimp only
  exact bytesToString_eq_of_bytes _ _ (by with_unfolding_all rfl) (by with_unfolding_all rfl)

end IxOS.AgentEdit
