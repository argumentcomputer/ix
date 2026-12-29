module

public import IxCK.ConIx.Ingress.NdjsonStream

@[expose] public section

/-!
# Formal Refinement, Parity & Fail-Closed Proofs for `NdjsonFast` / `NdjsonStream` (`IxCK.ConIx.Ingress.NdjsonFastProofs`)

Pure TCB-clean verification module (imports ONLY `IxCK.ConIx.Ingress.NdjsonStream` — zero
`Model` imports, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):
1. **Declarative RFC 8259 / RFC 3629 / `lean4export 3.1/3.2` Reference Specifications:**
   - `ndSpecDigitsVal`, `NdSpecValidUtf8`, `NdSpecSimpleStr`, `ndBinderInfoBytes`, `ndQuotKindBytes`.
2. **Primitive Soundness, DoS-Bound & No-Overflow Theorems:**
   - `ndIsDigit_iff`, `ndIsLowerHex_iff`
   - `ndParseDecU64Loop_exact`, `ndParseCanonU64_sound` (strictly `< 10^18 < 2^60 < 2^63`, zero wraparound, no leading zeros!)
   - `ndParseJsonU32_lt` (`< 2^32` before `UInt32.ofNat`)
   - `ndValidateLowerHexSlice_sound` (even length + strictly lowercase `0-9a-f`)
   - `ndScanSimpleStrLoop_sound` (strict RFC 3629 UTF-8, rejects overlongs, surrogates `U+D800..U+DFFF`, `> U+10FFFF`, control `< 0x20`)
   - `ndSkipJsonVal_depth_zero_rejects_nested` (strict `ndMaxJsonDepth` container-nesting guard)
   - `ndClassifyBinderInfoSlice_sound` & `ndClassifyQuotKindSlice_sound`
3. **Fail-Closed & Table Invariants:**
   - `ndIdMap_insertSlot_rejects_dup` & `ndIdMap_insertSlot_rejects_sentinel`
   - `ndStreamApplyRec_meta_first`, `ndStreamApplyRec_meta_once`, `ndStreamApplyRec_meta_decline`
   - `ndStreamApplyLine_blank_reject`, `ndStreamApplyLine_overlong_reject` (`> ndMaxLineBytes`)
   - `ndStreamApplyRec_forward_ref_name_reject`, `ndStreamApplyRec_forward_ref_app_reject`
   - `ndStreamFeedChunk_sticky_err`, `ndParseByteArray_empty_ok`, `ndStreamFinish_no_meta_reject`
4. **Pure `List UInt8` Line-Split Model Chunk Associativity:**
   - `ndSplitLinesSpec_append`, `ndSpecRunLines_append`.
5. **Canonical Fast-Path ≡ General Scanner Parity (`bvar`):**
   - `ndScanCanonBvar_refines_general` (canonical `bvar` byte-prefix fast path agrees identically with `ndScanGeneralLine`).
-/

set_option autoImplicit false

namespace Ix.ConIx.Ndjson

open Ix.ConIx

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Basic Helper Lemmas -/

private theorem ndNatBle_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem ndNatBlt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true (by simpa [Nat.blt] using h)

private theorem ndNatBle_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  by_cases hle : a ≤ b
  · rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.noConfusion h
  · omega

private theorem ndNatBlt_false {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  by_cases hlt : a < b
  · have : Nat.blt a b = true := by unfold Nat.blt; exact Nat.ble_eq_true_of_le hlt
    rw [this] at h; exact Bool.noConfusion h
  · omega

private theorem ndNatBeq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem ndBeqU8_true {a b : UInt8} (h : beqU8 a b = true) : a = b := by
  unfold beqU8 at h
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))

private theorem ndBeqU8_refl (a : UInt8) : beqU8 a a = true := by
  unfold beqU8; exact Nat.beq_refl a.toNat

private theorem ndBeqU32_true {a b : UInt32} (h : beqU32 a b = true) : a = b := by
  unfold beqU32 at h
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))

def ndTenPow18 : Nat := 1000000000000000000

private theorem pow10_18_eq : 10 ^ 18 = ndTenPow18 := by
  have h3 : 10 ^ 3 = 1000 := by decide
  have h6 : 10 ^ 6 = 1000000 := by rw [show 6 = 3 + 3 from rfl, Nat.pow_add, h3]
  have h9 : 10 ^ 9 = 1000000000 := by rw [show 9 = 6 + 3 from rfl, Nat.pow_add, h6, h3]
  rw [show 18 = 9 + 9 from rfl, Nat.pow_add, h9]; rfl

private theorem ten_pow_18_lt_u64 : ndTenPow18 < UInt64.size := by
  unfold ndTenPow18 UInt64.size; omega

private theorem two32_lt_ten10 : 4294967296 < 10 ^ 10 := by
  have h5 : 10 ^ 5 = 100000 := by decide
  have h10 : 10 ^ 10 = 10 ^ 5 * 10 ^ 5 := by
    have : 10 = 5 + 5 := rfl
    rw [this, Nat.pow_add]
  rw [h10, h5]; omega

private theorem ndBeqU32_false {a b : UInt32} (h : beqU32 a b = false) : a ≠ b := by
  intro heq; subst heq
  have : beqU32 a a = true := Nat.beq_refl a.toNat
  rw [this] at h; exact Bool.noConfusion h

/-! ## Slice-to-List Bridge & Reference Specifications -/

/-- Extract `bs[pos .. pos + len)` as a pure `List UInt8` specification view. -/
def ndSliceList (bs : ByteArray) : Nat → Nat → List UInt8
  | _, 0 => []
  | pos, len + 1 => ndByteAt bs pos :: ndSliceList bs (pos + 1) len

theorem ndSliceList_length (bs : ByteArray) : ∀ pos len, (ndSliceList bs pos len).length = len
  | _, 0 => rfl
  | pos, len + 1 => by simp [ndSliceList, ndSliceList_length bs (pos + 1) len]

theorem ndSliceList_append (bs : ByteArray) :
    ∀ pos a b, ndSliceList bs pos (a + b) = ndSliceList bs pos a ++ ndSliceList bs (pos + a) b
  | pos, 0, b => by simp [ndSliceList]
  | pos, a + 1, b => by
    have hEq : a + 1 + b = (a + b) + 1 := by omega
    rw [hEq, ndSliceList, ndSliceList, List.cons_append, ndSliceList_append bs (pos + 1) a b]
    have hPos : pos + 1 + a = pos + (a + 1) := by omega
    rw [hPos]

theorem ndSliceList_getElem (bs : ByteArray) :
    ∀ pos len (i : Nat) (hi : i < (ndSliceList bs pos len).length),
      (ndSliceList bs pos len)[i] = ndByteAt bs (pos + i)
  | pos, 0, i, hi => by simp [ndSliceList] at hi
  | pos, len + 1, 0, _ => by simp [ndSliceList]
  | pos, len + 1, i + 1, hi => by
    simp only [ndSliceList, List.getElem_cons_succ]
    rw [ndSliceList_getElem bs (pos + 1) len i (by simpa [ndSliceList] using hi)]
    congr 1; omega

theorem ndSliceList_zero (bs : ByteArray) (pos : Nat) : ndSliceList bs pos 0 = [] := rfl
theorem ndSliceList_succ (bs : ByteArray) (pos len : Nat) :
    ndSliceList bs pos (len + 1) = ndByteAt bs pos :: ndSliceList bs (pos + 1) len := rfl

/-- Exact mathematical value of a decimal digit byte list (defined via `List.foldl`). -/
def ndSpecDigitsVal (acc : Nat) (bs : List UInt8) : Nat :=
  bs.foldl (fun a b => a * 10 + (b.toNat - 0x30)) acc

theorem ndSpecDigitsVal_nil (acc : Nat) : ndSpecDigitsVal acc [] = acc := List.foldl_nil
theorem ndSpecDigitsVal_cons (acc : Nat) (b : UInt8) (rest : List UInt8) :
    ndSpecDigitsVal acc (b :: rest) = ndSpecDigitsVal (acc * 10 + (b.toNat - 0x30)) rest :=
  List.foldl_cons

/-- Declarative RFC 3629 strict UTF-8 validation over byte lists (rejects overlong encodings,
UTF-8 encoded UTF-16 surrogates `U+D800..U+DFFF`, and codepoints `> U+10FFFF`). -/
inductive NdSpecValidUtf8 : List UInt8 → Prop where
  | nil : NdSpecValidUtf8 []
  | ascii {b0 : UInt8} {rest : List UInt8} :
      b0.toNat < 0x80 → NdSpecValidUtf8 rest → NdSpecValidUtf8 (b0 :: rest)
  | utf2 {b0 b1 : UInt8} {rest : List UInt8} :
      0xC2 ≤ b0.toNat → b0.toNat ≤ 0xDF →
      0x80 ≤ b1.toNat → b1.toNat ≤ 0xBF →
      NdSpecValidUtf8 rest → NdSpecValidUtf8 (b0 :: b1 :: rest)
  | utf3 {b0 b1 b2 : UInt8} {rest : List UInt8} :
      0xE0 ≤ b0.toNat → b0.toNat ≤ 0xEF →
      (b0.toNat = 0xE0 → 0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) →
      (b0.toNat = 0xED → 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F) →
      (b0.toNat ≠ 0xE0 → b0.toNat ≠ 0xED → 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) →
      0x80 ≤ b2.toNat → b2.toNat ≤ 0xBF →
      NdSpecValidUtf8 rest → NdSpecValidUtf8 (b0 :: b1 :: b2 :: rest)
  | utf4 {b0 b1 b2 b3 : UInt8} {rest : List UInt8} :
      0xF0 ≤ b0.toNat → b0.toNat ≤ 0xF4 →
      (b0.toNat = 0xF0 → 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) →
      (b0.toNat = 0xF4 → 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F) →
      (b0.toNat ≠ 0xF0 → b0.toNat ≠ 0xF4 → 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) →
      0x80 ≤ b2.toNat → b2.toNat ≤ 0xBF →
      0x80 ≤ b3.toNat → b3.toNat ≤ 0xBF →
      NdSpecValidUtf8 rest → NdSpecValidUtf8 (b0 :: b1 :: b2 :: b3 :: rest)

/-- Declarative specification of a clean unescaped JSON string body (RFC 8259 §7 + RFC 3629):
strictly valid UTF-8 with no `"`, `\`, or control character `< 0x20`. -/
def NdSpecSimpleStr (bytes : List UInt8) : Prop :=
  NdSpecValidUtf8 bytes ∧
  ∀ b ∈ bytes, b ≠ (0x22 : UInt8) ∧ b ≠ (0x5C : UInt8) ∧ 0x20 ≤ b.toNat

/-! ## 1. Digit, Hex & `UInt64`/`UInt32` No-Overflow Soundness Proofs -/

/-- Exact characterization of the wrapping-subtraction digit check `ndIsDigit`. -/
theorem ndIsDigit_iff (b : UInt8) :
    ndIsDigit b = true ↔ 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 := by
  unfold ndIsDigit
  have hSub : (b - (0x30 : UInt8)).toNat = (208 + b.toNat) % 256 := by
    simp [UInt8.toNat_sub]
  have hLt256 : b.toNat < 256 := b.toFin.isLt
  constructor
  · intro h
    have hlt := ndNatBlt_true h
    rw [hSub] at hlt
    omega
  · intro ⟨hlo, hhi⟩
    have hlt : (b - (0x30 : UInt8)).toNat < 10 := by rw [hSub]; omega
    unfold Nat.blt; exact Nat.ble_eq_true_of_le hlt

/-- Exact characterization of `ndIsLowerHex` (`0-9` or `a-f` ONLY — rejects uppercase `A-F`!). -/
theorem ndIsLowerHex_iff (b : UInt8) :
    ndIsLowerHex b = true ↔
      (0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39) ∨ (0x61 ≤ b.toNat ∧ b.toNat ≤ 0x66) := by
  unfold ndIsLowerHex
  have hSub0 : (b - (0x30 : UInt8)).toNat = (208 + b.toNat) % 256 := by
    simp [UInt8.toNat_sub]
  have hSubA : (b - (0x61 : UInt8)).toNat = (159 + b.toNat) % 256 := by
    simp [UInt8.toNat_sub]
  have hLt256 : b.toNat < 256 := b.toFin.isLt
  rw [Bool.or_eq_true]
  constructor
  · intro h
    rcases h with h1 | h2
    · left; have := ndNatBlt_true h1; rw [hSub0] at this; omega
    · right; have := ndNatBlt_true h2; rw [hSubA] at this; omega
  · intro h
    rcases h with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · left; unfold Nat.blt; apply Nat.ble_eq_true_of_le; rw [hSub0]; omega
    · right; unfold Nat.blt; apply Nat.ble_eq_true_of_le; rw [hSubA]; omega

theorem ndValidateLowerHexLoop_sound (bs : ByteArray) (endPos : Nat) :
    ∀ (rem pos : Nat),
      pos + rem = endPos →
      ndValidateLowerHexLoop bs endPos rem pos = true →
      ∀ k, pos ≤ k → k < endPos → ndIsLowerHex (ndByteAt bs k) = true
  | 0, pos, hsum, _, k, hpk, hke => by omega
  | rem + 1, pos, hsum, hok, k, hpk, hke => by
    unfold ndValidateLowerHexLoop at hok
    have hNotBle : Nat.ble endPos pos = false := by
      cases hb : Nat.ble endPos pos with
      | false => rfl
      | true => have := ndNatBle_true hb; omega
    simp only [hNotBle, Bool.false_eq_true, ↓reduceIte] at hok
    cases hx : ndIsLowerHex (ndByteAt bs pos) with
    | false => rw [hx] at hok; simp only [Bool.not_false, ↓reduceIte] at hok; exact Bool.noConfusion hok
    | true =>
      rw [hx] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hkp : k = pos
      · subst hkp; exact hx
      · exact ndValidateLowerHexLoop_sound bs endPos rem (pos + 1) (by omega) hok k (by omega) hke

/-- **Lowercase Hex Slice Soundness (`byteArrayVal`):**
Every accepted `byteArrayVal` slice has even byte length and strictly lowercase ASCII hex digits. -/
theorem ndValidateLowerHexSlice_sound {bs : ByteArray} {off len : Nat}
    (hok : ndValidateLowerHexSlice bs off len = true) :
    len % 2 = 0 ∧
    ∀ i, i < len →
      let bn := (ndByteAt bs (off + i)).toNat
      (0x30 ≤ bn ∧ bn ≤ 0x39) ∨ (0x61 ≤ bn ∧ bn ≤ 0x66) := by
  unfold ndValidateLowerHexSlice at hok
  obtain ⟨hEven, hLoop⟩ := Bool.and_eq_true _ _ |>.mp hok
  refine ⟨ndNatBeq_true hEven, fun i hi => ?_⟩
  have hx := ndValidateLowerHexLoop_sound bs (off + len) len off rfl hLoop (off + i) (by omega) (by omega)
  exact (ndIsLowerHex_iff _).mp hx

/-- **Unboxed `UInt64` Decimal Loop Exactness (Zero Overflow `< 10^18 < 2^60`):**
Whenever `acc.toNat < 10^(18 - rem)` and `rem ≤ 18`, `ndParseDecU64Loop` NEVER overflows `UInt64`
and returns the exact `ndSpecDigitsVal` of all consumed digits! -/
theorem ndParseDecU64Loop_exact (bs : ByteArray) (endPos : Nat) :
    ∀ (rem pos : Nat) (acc : UInt64),
      rem ≤ 18 →
      acc.toNat < 10 ^ (18 - rem) →
      let res := ndParseDecU64Loop bs endPos rem pos acc
      pos ≤ res.2 ∧ res.2 ≤ pos + rem ∧ (pos ≤ endPos → res.2 ≤ endPos) ∧
      res.1.toNat < ndTenPow18 ∧
      res.1.toNat = ndSpecDigitsVal acc.toNat (ndSliceList bs pos (res.2 - pos)) ∧
      (∀ k, pos ≤ k → k < res.2 → ndIsDigit (ndByteAt bs k) = true) ∧
      (res.2 < pos + rem → res.2 < endPos → ndIsDigit (ndByteAt bs res.2) = false)
  | 0, pos, acc, _, hAcc => by
    unfold ndParseDecU64Loop
    rw [Nat.sub_zero, pow10_18_eq] at hAcc
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun h => h, hAcc, ?_, fun k h1 h2 => by omega, fun h _ => by omega⟩
    rw [Nat.sub_self, ndSliceList_zero, ndSpecDigitsVal_nil]
  | rem + 1, pos, acc, hRem, hAcc => by
    unfold ndParseDecU64Loop
    cases hBle : Nat.ble endPos pos with
    | true =>
      have hGe := ndNatBle_true hBle
      have hPow : 10 ^ (18 - (rem + 1)) ≤ ndTenPow18 := by
        rw [← pow10_18_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
      simp only [↓reduceIte]
      refine ⟨Nat.le_refl _, Nat.le_add_right _ _, fun h => h, Nat.lt_of_lt_of_le hAcc hPow, ?_,
              fun k h1 h2 => by omega, fun _ hlt => by omega⟩
      rw [Nat.sub_self, ndSliceList_zero, ndSpecDigitsVal_nil]
    | false =>
      have hLtEnd := ndNatBle_false hBle
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hDig : Nat.blt (ndByteAt bs pos - (0x30 : UInt8)).toNat 10 with
      | false =>
        have hPow : 10 ^ (18 - (rem + 1)) ≤ ndTenPow18 := by
          rw [← pow10_18_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨Nat.le_refl _, Nat.le_add_right _ _, fun _ => Nat.le_of_lt hLtEnd, Nat.lt_of_lt_of_le hAcc hPow, ?_,
                fun k h1 h2 => by omega, fun _ _ => hDig⟩
        rw [Nat.sub_self, ndSliceList_zero, ndSpecDigitsVal_nil]
      | true =>
        simp only [↓reduceIte]
        have hDigT : ndIsDigit (ndByteAt bs pos) = true := hDig
        have ⟨hLo, hHi⟩ := (ndIsDigit_iff (ndByteAt bs pos)).mp hDigT
        have hDVal : (ndByteAt bs pos - (0x30 : UInt8)).toNat = (ndByteAt bs pos).toNat - 0x30 := by
          have hSub : (ndByteAt bs pos - (0x30 : UInt8)).toNat =
              (208 + (ndByteAt bs pos).toNat) % 256 := by simp [UInt8.toNat_sub]
          have hLt256 : (ndByteAt bs pos).toNat < 256 := (ndByteAt bs pos).toFin.isLt
          rw [hSub]; omega
        have hNextLt : acc.toNat * 10 + ((ndByteAt bs pos).toNat - 0x30) < 10 ^ (18 - rem) := by
          have hExp : 18 - rem = (18 - (rem + 1)) + 1 := by omega
          rw [hExp, Nat.pow_succ]
          omega
        have hNextU64 : acc.toNat * 10 + ((ndByteAt bs pos).toNat - 0x30) < UInt64.size := by
          have hPow : 10 ^ (18 - rem) ≤ ndTenPow18 := by
            rw [← pow10_18_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.lt_trans (Nat.lt_of_lt_of_le hNextLt hPow) ten_pow_18_lt_u64
        let nextAcc : UInt64 := acc * (10 : UInt64) + (ndByteAt bs pos - (0x30 : UInt8)).toUInt64
        have hNextToNat : nextAcc.toNat = acc.toNat * 10 + ((ndByteAt bs pos).toNat - 0x30) := by
          have hMul : (acc * (10 : UInt64)).toNat = acc.toNat * 10 := by
            rw [UInt64.toNat_mul, show (10 : UInt64).toNat = 10 by decide]
            exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hNextU64)
          change (acc * (10 : UInt64) + (ndByteAt bs pos - (0x30 : UInt8)).toUInt64).toNat = _
          rw [UInt64.toNat_add, UInt8.toNat_toUInt64, hMul, hDVal]
          exact Nat.mod_eq_of_lt hNextU64
        have hNextAccBound : nextAcc.toNat < 10 ^ (18 - rem) := by rw [hNextToNat]; exact hNextLt
        have ih := ndParseDecU64Loop_exact bs endPos rem (pos + 1) nextAcc (by omega) hNextAccBound
        rcases ih with ⟨hPosLe, hPosUp, hEndLe, hValLt, hValEq, hAllDig, hStop⟩
        change pos ≤ (ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2 ∧
          (ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2 ≤ pos + (rem + 1) ∧
          (pos ≤ endPos → (ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2 ≤ endPos) ∧
          (ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).1.toNat < ndTenPow18 ∧
          (ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).1.toNat =
            ndSpecDigitsVal acc.toNat (ndSliceList bs pos ((ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2 - pos)) ∧
          (∀ k, pos ≤ k → k < (ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2 → ndIsDigit (ndByteAt bs k) = true) ∧
          ((ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2 < pos + (rem + 1) →
           (ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2 < endPos →
           ndIsDigit (ndByteAt bs (ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2) = false)
        refine ⟨Nat.le_trans (Nat.le_succ pos) hPosLe,
                Nat.le_trans hPosUp (by omega),
                fun _ => hEndLe (by omega), hValLt, ?_, ?_,
                fun h1 h2 => hStop (by omega) h2⟩
        · have hSub1 : (ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2 - pos =
              ((ndParseDecU64Loop bs endPos rem (pos + 1) nextAcc).2 - (pos + 1)) + 1 := by
            omega
          rw [hSub1, ndSliceList_succ, ndSpecDigitsVal_cons, ← hNextToNat]
          exact hValEq
        · intro k hk1 hk2
          by_cases hkp : k = pos
          · subst hkp; exact hDigT
          · exact hAllDig k (by omega) hk2

/-- **Checked Unsigned Canonical `UInt64` Soundness (`ndParseCanonU64_sound`):**
Every accepted `ndParseCanonU64` consumes a non-empty canonical digit sequence (no leading zero),
NEVER overflows (`v < 10^18 < 2^60`), computes the exact decimal value `ndSpecDigitsVal`, and
stops at `endPos` or a non-digit byte! -/
theorem ndParseCanonU64_sound {bs : ByteArray} {endPos pos : Nat} {v : UInt64} {p1 : Nat}
    (hOk : ndParseCanonU64 bs endPos pos = (true, v, p1)) :
    pos < p1 ∧ p1 ≤ endPos ∧ v.toNat < ndTenPow18 ∧
    v.toNat = ndSpecDigitsVal 0 (ndSliceList bs pos (p1 - pos)) ∧
    (∀ k, pos ≤ k → k < p1 → ndIsDigit (ndByteAt bs k) = true) ∧
    (p1 - pos > 1 → ndByteAt bs pos ≠ (0x30 : UInt8)) ∧
    (p1 < endPos → ndIsDigit (ndByteAt bs p1) = false) := by
  unfold ndParseCanonU64 ndParseCanonU64Go at hOk
  cases hBle : Nat.ble endPos pos with
  | true => rw [hBle] at hOk; simp only [↓reduceIte] at hOk; cases hOk
  | false =>
    have hPosLt := ndNatBle_false hBle
    rw [hBle] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hZ : (ndByteAt bs pos == (0x30 : UInt8)) with
    | true =>
      have hB0 : ndByteAt bs pos = (0x30 : UInt8) := ndBeqU8_true hZ
      rw [hZ] at hOk; simp only [↓reduceIte] at hOk
      cases hNext : (Nat.blt (pos + 1) endPos && ndIsDigit (ndByteAt bs (pos + 1))) with
      | true => rw [hNext] at hOk; simp only [↓reduceIte] at hOk; cases hOk
      | false =>
        rw [hNext] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        cases hOk
        have h0Lt : (0 : UInt64).toNat < ndTenPow18 := by unfold ndTenPow18; decide
        refine ⟨by omega, by omega, h0Lt, ?_, ?_, fun h => by omega, ?_⟩
        · have hSub1 : pos + 1 - pos = 1 := by omega
          rw [hSub1, ndSliceList_succ, ndSliceList_zero, ndSpecDigitsVal_cons, ndSpecDigitsVal_nil, hB0]; decide
        · intro k hk1 hk2
          have hkeq : k = pos := by omega
          subst hkeq; rw [hB0]; decide
        · intro hlt
          have hblt : Nat.blt (pos + 1) endPos = true := by unfold Nat.blt; exact Nat.ble_eq_true_of_le hlt
          rw [hblt, Bool.true_and] at hNext; exact hNext
    | false =>
      have hB0Ne : ndByteAt bs pos ≠ (0x30 : UInt8) := by
        intro heq; rw [heq] at hZ; exact absurd hZ (by decide)
      rw [hZ] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      cases hDig0 : Nat.blt (ndByteAt bs pos - (0x30 : UInt8)).toNat 10 with
      | false => rw [hDig0] at hOk; simp only [Bool.not_false, ↓reduceIte] at hOk; cases hOk
      | true =>
        rw [hDig0] at hOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        have hDig0T : ndIsDigit (ndByteAt bs pos) = true := hDig0
        have ⟨hLo, hHi⟩ := (ndIsDigit_iff _).mp hDig0T
        have hD0Val : (ndByteAt bs pos - (0x30 : UInt8)).toNat = (ndByteAt bs pos).toNat - 0x30 := by
          have hSub : (ndByteAt bs pos - (0x30 : UInt8)).toNat =
              (208 + (ndByteAt bs pos).toNat) % 256 := by simp [UInt8.toNat_sub]
          have hLt256 : (ndByteAt bs pos).toNat < 256 := (ndByteAt bs pos).toFin.isLt
          rw [hSub]; omega
        have hAcc0Lt : (ndByteAt bs pos - (0x30 : UInt8)).toUInt64.toNat < 10 ^ (18 - 17) := by
          rw [UInt8.toNat_toUInt64, hD0Val]; omega
        have hLoop := ndParseDecU64Loop_exact bs endPos 17 (pos + 1)
          (ndByteAt bs pos - (0x30 : UInt8)).toUInt64 (by omega) hAcc0Lt
        rcases hRes : ndParseDecU64Loop bs endPos 17 (pos + 1) (ndByteAt bs pos - (0x30 : UInt8)).toUInt64 with ⟨acc, pEnd⟩
        rw [hRes] at hOk hLoop
        dsimp only at hOk hLoop
        rcases hLoop with ⟨hPLe, _, hEndLe, hValLt, hValEq, hAllDig, _⟩
        cases hMore : (Nat.blt pEnd endPos && ndIsDigit (ndByteAt bs pEnd)) with
        | true => rw [hMore] at hOk; simp only [↓reduceIte] at hOk; cases hOk
        | false =>
          rw [hMore] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
          cases hOk
          refine ⟨by omega, hEndLe (by omega), hValLt, ?_, ?_, fun _ => hB0Ne, ?_⟩
          · have hSub1 : p1 - pos = (p1 - (pos + 1)) + 1 := by omega
            rw [hSub1, ndSliceList_succ, ndSpecDigitsVal_cons]
            have hZero : 0 * 10 + ((ndByteAt bs pos).toNat - 0x30) =
                (ndByteAt bs pos - (0x30 : UInt8)).toUInt64.toNat := by
              rw [UInt8.toNat_toUInt64, hD0Val]; omega
            rw [hZero]; exact hValEq
          · intro k hk1 hk2
            by_cases hkp : k = pos
            · subst hkp; exact hDig0T
            · exact hAllDig k (by omega) hk2
          · intro hlt
            have hblt : Nat.blt p1 endPos = true := by unfold Nat.blt; exact Nat.ble_eq_true_of_le hlt
            rw [hblt, Bool.true_and] at hMore; exact hMore

/-- **Checked `UInt32` Bound Soundness (`ndParseJsonU32_lt`):**
Every integer accepted by `ndParseJsonU32` strictly satisfies `< 2^32` before `UInt32.ofNat`! -/
theorem ndParseJsonU32_lt {bs : ByteArray} {endPos pos : Nat} {allowNeg : Bool}
    {v : UInt32} {p1 : Nat}
    (hOk : ndParseJsonU32 bs endPos pos allowNeg = (true, v, p1)) :
    (ndParseJsonNat bs endPos pos 10 allowNeg).2.1 < ndTwoPow32 ∧
    v.toNat = (ndParseJsonNat bs endPos pos 10 allowNeg).2.1 := by
  unfold ndParseJsonU32 at hOk
  rcases hR : ndParseJsonNat bs endPos pos 10 allowNeg with ⟨ok, n, p⟩
  rw [hR] at hOk; dsimp only at hOk ⊢
  cases hBad : (!ok || Nat.ble ndTwoPow32 n) with
  | true => rw [hBad] at hOk; simp only [↓reduceIte] at hOk; cases hOk
  | false =>
    rw [hBad] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨_, hBleF⟩ := Bool.or_eq_false_iff.mp hBad
    have hlt : n < ndTwoPow32 := ndNatBle_false hBleF
    cases hOk
    refine ⟨hlt, ?_⟩
    unfold ndTwoPow32 at hlt
    exact UInt32.toNat_ofNat_of_lt hlt

/-! ## 2. Single-Pass Strict UTF-8 & Zero-Copy Simple String Soundness -/

theorem ndScanSimpleStrLoop_sound (bs : ByteArray) (endPos : Nat) :
    ∀ (rem pos pClose : Nat),
      ndScanSimpleStrLoop bs endPos rem pos = (1, pClose) →
      pos ≤ pClose ∧ pClose < endPos ∧ ndByteAt bs pClose = (0x22 : UInt8) ∧
      NdSpecSimpleStr (ndSliceList bs pos (pClose - pos))
  | 0, _, _, h => by cases h
  | rem + 1, pos, pClose, h => by
    unfold ndScanSimpleStrLoop at h
    cases hBle : Nat.ble endPos pos with
    | true => rw [hBle] at h; simp only [↓reduceIte] at h; cases h
    | false =>
      have hPosLt := ndNatBle_false hBle
      rw [hBle] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      let b0 := ndByteAt bs pos
      cases hAsc : Nat.blt b0.toNat 0x80 with
      | true =>
        have hAscLt := ndNatBlt_true hAsc
        rw [hAsc] at h; simp only [↓reduceIte] at h
        cases hQ : (b0 == (0x22 : UInt8)) with
        | true =>
          rw [hQ] at h; simp only [↓reduceIte] at h
          cases h
          refine ⟨Nat.le_refl _, hPosLt, ndBeqU8_true hQ, ?_⟩
          simp only [Nat.sub_self, ndSliceList]
          exact ⟨.nil, fun _ hm => nomatch hm⟩
        | false =>
          have hQNe : b0 ≠ (0x22 : UInt8) := by intro e; rw [e] at hQ; exact absurd hQ (by decide)
          rw [hQ] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hEsc : (b0 == (0x5C : UInt8)) with
          | true => rw [hEsc] at h; simp only [↓reduceIte] at h; cases h
          | false =>
            have hEscNe : b0 ≠ (0x5C : UInt8) := by intro e; rw [e] at hEsc; exact absurd hEsc (by decide)
            rw [hEsc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hCtrl : Nat.blt b0.toNat 0x20 with
            | true => rw [hCtrl] at h; simp only [↓reduceIte] at h; cases h
            | false =>
              have hGe20 := ndNatBlt_false hCtrl
              rw [hCtrl] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨hLe, hLt, hCl, hUtf, hBytes⟩ := ndScanSimpleStrLoop_sound bs endPos rem (pos + 1) pClose h
              have hSub : pClose - pos = (pClose - (pos + 1)) + 1 := by omega
              refine ⟨by omega, hLt, hCl, ?_, ?_⟩
              · rw [hSub, ndSliceList]; exact .ascii hAscLt hUtf
              · rw [hSub, ndSliceList]
                intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
                · exact ⟨hQNe, hEscNe, hGe20⟩
                · exact hBytes b hb'
      | false =>
        have hGe80 := ndNatBlt_false hAsc
        rw [hAsc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h2 : (Nat.ble 0xC2 b0.toNat && Nat.ble b0.toNat 0xDF) with
        | true =>
          obtain ⟨h2a, h2b⟩ := Bool.and_eq_true _ _ |>.mp h2
          have hb0Lo := ndNatBle_true h2a; have hb0Hi := ndNatBle_true h2b
          rw [h2] at h; simp only [↓reduceIte] at h
          cases hIn : Nat.blt (pos + 1) endPos with
          | false => rw [hIn] at h; simp only [Bool.not_false, ↓reduceIte] at h; cases h
          | true =>
            rw [hIn] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hb1 : (Nat.ble 0x80 (ndByteAt bs (pos + 1)).toNat &&
                         Nat.ble (ndByteAt bs (pos + 1)).toNat 0xBF) with
            | false => rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
              obtain ⟨h1a, h1b⟩ := Bool.and_eq_true _ _ |>.mp hb1
              have hb1Lo := ndNatBle_true h1a; have hb1Hi := ndNatBle_true h1b
              rw [hb1] at h; simp only [↓reduceIte] at h
              obtain ⟨hLe, hLt, hCl, hUtf, hBytes⟩ := ndScanSimpleStrLoop_sound bs endPos rem (pos + 2) pClose h
              have hSub : pClose - pos = ((pClose - (pos + 2)) + 1) + 1 := by omega
              refine ⟨by omega, hLt, hCl, ?_, ?_⟩
              · rw [hSub, ndSliceList, ndSliceList]
                exact .utf2 hb0Lo hb0Hi hb1Lo hb1Hi hUtf
              · rw [hSub, ndSliceList, ndSliceList]
                intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
                · dsimp only [b0] at hb0Lo
                  exact ⟨fun e => by rw [e] at hb0Lo; exact absurd hb0Lo (by decide),
                         fun e => by rw [e] at hb0Lo; exact absurd hb0Lo (by decide), by omega⟩
                · rcases List.mem_cons.mp hb' with rfl | hb''
                  · exact ⟨fun e => by rw [e] at hb1Lo; exact absurd hb1Lo (by decide),
                           fun e => by rw [e] at hb1Lo; exact absurd hb1Lo (by decide), by omega⟩
                  · exact hBytes b hb''
        | false =>
          rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases h3 : (Nat.ble 0xE0 b0.toNat && Nat.ble b0.toNat 0xEF) with
          | true =>
            obtain ⟨h3a, h3b⟩ := Bool.and_eq_true _ _ |>.mp h3
            have hb0Lo := ndNatBle_true h3a; have hb0Hi := ndNatBle_true h3b
            rw [h3] at h; simp only [↓reduceIte] at h
            cases hIn : Nat.blt (pos + 2) endPos with
            | false => rw [hIn] at h; simp only [Bool.not_false, ↓reduceIte] at h; cases h
            | true =>
              rw [hIn] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              let b1 := (ndByteAt bs (pos + 1)).toNat
              let b2 := (ndByteAt bs (pos + 2)).toNat
              let b1Ok :=
                if Nat.beq b0.toNat 0xE0 then Nat.ble 0xA0 b1 && Nat.ble b1 0xBF
                else if Nat.beq b0.toNat 0xED then Nat.ble 0x80 b1 && Nat.ble b1 0x9F
                else Nat.ble 0x80 b1 && Nat.ble b1 0xBF
              cases hChk : (b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF) with
              | false =>
                change (if (b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF) = true then _ else _) = _ at h
                rw [hChk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                change (if (b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF) = true then _ else _) = _ at h
                rw [hChk] at h; simp only [↓reduceIte] at h
                obtain ⟨h12, hb2HiB⟩ := Bool.and_eq_true _ _ |>.mp hChk
                obtain ⟨hb1OkT, hb2LoB⟩ := Bool.and_eq_true _ _ |>.mp h12
                have hb2Lo := ndNatBle_true hb2LoB; have hb2Hi := ndNatBle_true hb2HiB
                have hE0 : b0.toNat = 0xE0 → 0xA0 ≤ b1 ∧ b1 ≤ 0xBF := by
                  intro he; unfold b1Ok at hb1OkT; rw [he] at hb1OkT
                  have h' : (Nat.ble 0xA0 b1 && Nat.ble b1 0xBF) = true := by simpa using hb1OkT
                  obtain ⟨x, y⟩ := Bool.and_eq_true _ _ |>.mp h'; exact ⟨ndNatBle_true x, ndNatBle_true y⟩
                have hED : b0.toNat = 0xED → 0x80 ≤ b1 ∧ b1 ≤ 0x9F := by
                  intro he; unfold b1Ok at hb1OkT; rw [he] at hb1OkT
                  have h' : (Nat.ble 0x80 b1 && Nat.ble b1 0x9F) = true := by simpa using hb1OkT
                  obtain ⟨x, y⟩ := Bool.and_eq_true _ _ |>.mp h'; exact ⟨ndNatBle_true x, ndNatBle_true y⟩
                have hOth : b0.toNat ≠ 0xE0 → b0.toNat ≠ 0xED → 0x80 ≤ b1 ∧ b1 ≤ 0xBF := by
                  intro hne1 hne2; unfold b1Ok at hb1OkT
                  have hf1 : Nat.beq b0.toNat 0xE0 = false := by
                    cases hb : Nat.beq b0.toNat 0xE0 with | false => rfl | true => exact absurd (ndNatBeq_true hb) hne1
                  have hf2 : Nat.beq b0.toNat 0xED = false := by
                    cases hb : Nat.beq b0.toNat 0xED with | false => rfl | true => exact absurd (ndNatBeq_true hb) hne2
                  rw [hf1, hf2] at hb1OkT
                  simp only [Bool.false_eq_true, ↓reduceIte] at hb1OkT
                  obtain ⟨x, y⟩ := Bool.and_eq_true _ _ |>.mp hb1OkT; exact ⟨ndNatBle_true x, ndNatBle_true y⟩
                have hb1Ge80 : 0x80 ≤ b1 := by
                  by_cases he0 : b0.toNat = 0xE0
                  · have := hE0 he0; omega
                  · by_cases hed : b0.toNat = 0xED
                    · exact (hED hed).1
                    · exact (hOth he0 hed).1
                obtain ⟨hLe, hLt, hCl, hUtf, hBytes⟩ := ndScanSimpleStrLoop_sound bs endPos rem (pos + 3) pClose h
                have hSub : pClose - pos = (((pClose - (pos + 3)) + 1) + 1) + 1 := by omega
                refine ⟨by omega, hLt, hCl, ?_, ?_⟩
                · rw [hSub, ndSliceList, ndSliceList, ndSliceList]
                  exact .utf3 hb0Lo hb0Hi hE0 hED hOth hb2Lo hb2Hi hUtf
                · rw [hSub, ndSliceList, ndSliceList, ndSliceList]
                  intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
                  · dsimp only [b0] at hb0Lo
                    exact ⟨fun e => by rw [e] at hb0Lo; exact absurd hb0Lo (by decide),
                           fun e => by rw [e] at hb0Lo; exact absurd hb0Lo (by decide), by omega⟩
                  · rcases List.mem_cons.mp hb' with rfl | hb''
                    · dsimp only [b1] at hb1Ge80
                      exact ⟨fun e => by rw [e] at hb1Ge80; exact absurd hb1Ge80 (by decide),
                             fun e => by rw [e] at hb1Ge80; exact absurd hb1Ge80 (by decide), by omega⟩
                    · rcases List.mem_cons.mp hb'' with rfl | hb'''
                      · dsimp only [b2] at hb2Lo
                        exact ⟨fun e => by rw [e] at hb2Lo; exact absurd hb2Lo (by decide),
                               fun e => by rw [e] at hb2Lo; exact absurd hb2Lo (by decide),
                               Nat.le_trans (show 0x20 ≤ 0x80 by decide) (by simpa only [show pos + 1 + 1 = pos + 2 by omega] using hb2Lo)⟩
                      · exact hBytes b hb'''
          | false =>
            rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases h4 : (Nat.ble 0xF0 b0.toNat && Nat.ble b0.toNat 0xF4) with
            | false => rw [h4] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
              obtain ⟨h4a, h4b⟩ := Bool.and_eq_true _ _ |>.mp h4
              have hb0Lo := ndNatBle_true h4a; have hb0Hi := ndNatBle_true h4b
              rw [h4] at h; simp only [↓reduceIte] at h
              cases hIn : Nat.blt (pos + 3) endPos with
              | false => rw [hIn] at h; simp only [Bool.not_false, ↓reduceIte] at h; cases h
              | true =>
                rw [hIn] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                let b1 := (ndByteAt bs (pos + 1)).toNat
                let b2 := (ndByteAt bs (pos + 2)).toNat
                let b3 := (ndByteAt bs (pos + 3)).toNat
                let b1Ok :=
                  if Nat.beq b0.toNat 0xF0 then Nat.ble 0x90 b1 && Nat.ble b1 0xBF
                  else if Nat.beq b0.toNat 0xF4 then Nat.ble 0x80 b1 && Nat.ble b1 0x8F
                  else Nat.ble 0x80 b1 && Nat.ble b1 0xBF
                cases hChk : (b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF &&
                              Nat.ble 0x80 b3 && Nat.ble b3 0xBF) with
                | false =>
                  change (if (b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF &&
                              Nat.ble 0x80 b3 && Nat.ble b3 0xBF) = true then _ else _) = _ at h
                  rw [hChk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
                | true =>
                  change (if (b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF &&
                              Nat.ble 0x80 b3 && Nat.ble b3 0xBF) = true then _ else _) = _ at h
                  rw [hChk] at h; simp only [↓reduceIte] at h
                  obtain ⟨h1234, hb3HiB⟩ := Bool.and_eq_true _ _ |>.mp hChk
                  obtain ⟨h123, hb3LoB⟩ := Bool.and_eq_true _ _ |>.mp h1234
                  obtain ⟨h12, hb2HiB⟩ := Bool.and_eq_true _ _ |>.mp h123
                  obtain ⟨hb1OkT, hb2LoB⟩ := Bool.and_eq_true _ _ |>.mp h12
                  have hb2Lo := ndNatBle_true hb2LoB; have hb2Hi := ndNatBle_true hb2HiB
                  have hb3Lo := ndNatBle_true hb3LoB; have hb3Hi := ndNatBle_true hb3HiB
                  have hF0 : b0.toNat = 0xF0 → 0x90 ≤ b1 ∧ b1 ≤ 0xBF := by
                    intro he; unfold b1Ok at hb1OkT; rw [he] at hb1OkT
                    have h' : (Nat.ble 0x90 b1 && Nat.ble b1 0xBF) = true := by simpa using hb1OkT
                    obtain ⟨x, y⟩ := Bool.and_eq_true _ _ |>.mp h'; exact ⟨ndNatBle_true x, ndNatBle_true y⟩
                  have hF4 : b0.toNat = 0xF4 → 0x80 ≤ b1 ∧ b1 ≤ 0x8F := by
                    intro he; unfold b1Ok at hb1OkT; rw [he] at hb1OkT
                    have h' : (Nat.ble 0x80 b1 && Nat.ble b1 0x8F) = true := by simpa using hb1OkT
                    obtain ⟨x, y⟩ := Bool.and_eq_true _ _ |>.mp h'; exact ⟨ndNatBle_true x, ndNatBle_true y⟩
                  have hOth : b0.toNat ≠ 0xF0 → b0.toNat ≠ 0xF4 → 0x80 ≤ b1 ∧ b1 ≤ 0xBF := by
                    intro hne1 hne2; unfold b1Ok at hb1OkT
                    have hf1 : Nat.beq b0.toNat 0xF0 = false := by
                      cases hb : Nat.beq b0.toNat 0xF0 with | false => rfl | true => exact absurd (ndNatBeq_true hb) hne1
                    have hf2 : Nat.beq b0.toNat 0xF4 = false := by
                      cases hb : Nat.beq b0.toNat 0xF4 with | false => rfl | true => exact absurd (ndNatBeq_true hb) hne2
                    rw [hf1, hf2] at hb1OkT
                    simp only [Bool.false_eq_true, ↓reduceIte] at hb1OkT
                    obtain ⟨x, y⟩ := Bool.and_eq_true _ _ |>.mp hb1OkT; exact ⟨ndNatBle_true x, ndNatBle_true y⟩
                  have hb1Ge80 : 0x80 ≤ b1 := by
                    by_cases hf0 : b0.toNat = 0xF0
                    · have := hF0 hf0; omega
                    · by_cases hf4 : b0.toNat = 0xF4
                      · exact (hF4 hf4).1
                      · exact (hOth hf0 hf4).1
                  obtain ⟨hLe, hLt, hCl, hUtf, hBytes⟩ := ndScanSimpleStrLoop_sound bs endPos rem (pos + 4) pClose h
                  have hSub : pClose - pos = ((((pClose - (pos + 4)) + 1) + 1) + 1) + 1 := by omega
                  refine ⟨by omega, hLt, hCl, ?_, ?_⟩
                  · rw [hSub, ndSliceList, ndSliceList, ndSliceList, ndSliceList]
                    exact .utf4 hb0Lo hb0Hi hF0 hF4 hOth hb2Lo hb2Hi hb3Lo hb3Hi hUtf
                  · rw [hSub, ndSliceList, ndSliceList, ndSliceList, ndSliceList]
                    intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
                    · dsimp only [b0] at hb0Lo
                      exact ⟨fun e => by rw [e] at hb0Lo; exact absurd hb0Lo (by decide),
                             fun e => by rw [e] at hb0Lo; exact absurd hb0Lo (by decide), by omega⟩
                    · rcases List.mem_cons.mp hb' with rfl | hb''
                      · dsimp only [b1] at hb1Ge80
                        exact ⟨fun e => by rw [e] at hb1Ge80; exact absurd hb1Ge80 (by decide),
                               fun e => by rw [e] at hb1Ge80; exact absurd hb1Ge80 (by decide), by omega⟩
                      · rcases List.mem_cons.mp hb'' with rfl | hb'''
                        · dsimp only [b2] at hb2Lo
                          exact ⟨fun e => by rw [e] at hb2Lo; exact absurd hb2Lo (by decide),
                                 fun e => by rw [e] at hb2Lo; exact absurd hb2Lo (by decide),
                                 Nat.le_trans (show 0x20 ≤ 0x80 by decide) (by simpa only [show pos + 1 + 1 = pos + 2 by omega] using hb2Lo)⟩
                        · rcases List.mem_cons.mp hb''' with rfl | hb4
                          · dsimp only [b3] at hb3Lo
                            exact ⟨fun e => by rw [e] at hb3Lo; exact absurd hb3Lo (by decide),
                                   fun e => by rw [e] at hb3Lo; exact absurd hb3Lo (by decide),
                                   Nat.le_trans (show 0x20 ≤ 0x80 by decide) (by simpa only [show pos + 1 + 1 + 1 = pos + 3 by omega] using hb3Lo)⟩
                          · exact hBytes b hb4

/-! ## 3. Exact Spelling Soundness for `NdBinderInfo` & `NdQuotKind` -/

def ndBinderInfoBytes : NdBinderInfo → List UInt8
  | .default        => [0x64,0x65,0x66,0x61,0x75,0x6C,0x74]
  | .implicit       => [0x69,0x6D,0x70,0x6C,0x69,0x63,0x69,0x74]
  | .instImplicit   => [0x69,0x6E,0x73,0x74,0x49,0x6D,0x70,0x6C,0x69,0x63,0x69,0x74]
  | .strictImplicit => [0x73,0x74,0x72,0x69,0x63,0x74,0x49,0x6D,0x70,0x6C,0x69,0x63,0x69,0x74]

def ndQuotKindBytes : NdQuotKind → List UInt8
  | .type => [0x74,0x79,0x70,0x65]
  | .ctor => [0x63,0x74,0x6F,0x72]
  | .lift => [0x6C,0x69,0x66,0x74]
  | .ind  => [0x69,0x6E,0x64]

private theorem ndMatch3_bytes {bs : ByteArray} {endP off : Nat} {b0 b1 b2 : UInt8}
    (h : ndMatch3 bs endP off b0 b1 b2 = true) :
    ndSliceList bs off 3 = [b0, b1, b2] := by
  unfold ndMatch3 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨_, h0⟩, h1⟩, h2⟩
  simp only [ndSliceList, ndBeqU8_true h0, ndBeqU8_true h1, ndBeqU8_true h2]

private theorem ndMatch4_bytes {bs : ByteArray} {endP off : Nat} {b0 b1 b2 b3 : UInt8}
    (h : ndMatch4 bs endP off b0 b1 b2 b3 = true) :
    ndSliceList bs off 4 = [b0, b1, b2, b3] := by
  unfold ndMatch4 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩
  simp only [ndSliceList, ndBeqU8_true h0, ndBeqU8_true h1, ndBeqU8_true h2, ndBeqU8_true h3]

private theorem ndMatch6_bytes {bs : ByteArray} {endP off : Nat} {b0 b1 b2 b3 b4 b5 : UInt8}
    (h : ndMatch6 bs endP off b0 b1 b2 b3 b4 b5 = true) :
    ndSliceList bs off 6 = [b0, b1, b2, b3, b4, b5] := by
  unfold ndMatch6 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  simp only [ndSliceList, ndBeqU8_true h0, ndBeqU8_true h1, ndBeqU8_true h2,
             ndBeqU8_true h3, ndBeqU8_true h4, ndBeqU8_true h5]

private theorem ndMatch7_bytes {bs : ByteArray} {endP off : Nat} {b0 b1 b2 b3 b4 b5 b6 : UInt8}
    (h : ndMatch7 bs endP off b0 b1 b2 b3 b4 b5 b6 = true) :
    ndSliceList bs off 7 = [b0, b1, b2, b3, b4, b5, b6] := by
  unfold ndMatch7 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  simp only [ndSliceList, ndBeqU8_true h0, ndBeqU8_true h1, ndBeqU8_true h2,
             ndBeqU8_true h3, ndBeqU8_true h4, ndBeqU8_true h5, ndBeqU8_true h6]

private theorem ndMatch8_bytes {bs : ByteArray} {endP off : Nat}
    {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (h : ndMatch8 bs endP off b0 b1 b2 b3 b4 b5 b6 b7 = true) :
    ndSliceList bs off 8 = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  unfold ndMatch8 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  simp only [ndSliceList, ndBeqU8_true h0, ndBeqU8_true h1, ndBeqU8_true h2,
             ndBeqU8_true h3, ndBeqU8_true h4, ndBeqU8_true h5, ndBeqU8_true h6, ndBeqU8_true h7]

/-- Exact byte-spelling soundness of `ndClassifyBinderInfoSlice`. -/
theorem ndClassifyBinderInfoSlice_sound {bs : ByteArray} {off len : Nat} {bi : NdBinderInfo}
    (h : ndClassifyBinderInfoSlice bs off len = some bi) :
    ndSliceList bs off len = ndBinderInfoBytes bi := by
  unfold ndClassifyBinderInfoSlice at h
  dsimp only at h
  split at h
  · rename_i hc; cases h
    obtain ⟨hl, hm⟩ := Bool.and_eq_true _ _ |>.mp hc
    rw [ndNatBeq_true hl]; exact ndMatch7_bytes hm
  · split at h
    · rename_i hc; cases h
      obtain ⟨hl, hm⟩ := Bool.and_eq_true _ _ |>.mp hc
      rw [ndNatBeq_true hl]; exact ndMatch8_bytes hm
    · split at h
      · rename_i hc; cases h
        obtain ⟨h12, hm2⟩ := Bool.and_eq_true _ _ |>.mp hc
        obtain ⟨hl, hm1⟩ := Bool.and_eq_true _ _ |>.mp h12
        rw [ndNatBeq_true hl]
        change ndSliceList bs off (6 + 6) = _
        rw [ndSliceList_append, ndMatch6_bytes hm1, ndMatch6_bytes hm2]; rfl
      · split at h
        · rename_i hc; cases h
          obtain ⟨h12, hm2⟩ := Bool.and_eq_true _ _ |>.mp hc
          obtain ⟨hl, hm1⟩ := Bool.and_eq_true _ _ |>.mp h12
          rw [ndNatBeq_true hl]
          change ndSliceList bs off (7 + 7) = _
          rw [ndSliceList_append, ndMatch7_bytes hm1, ndMatch7_bytes hm2]; rfl
        · cases h

/-- Exact byte-spelling soundness of `ndClassifyQuotKindSlice`. -/
theorem ndClassifyQuotKindSlice_sound {bs : ByteArray} {off len : Nat} {qk : NdQuotKind}
    (h : ndClassifyQuotKindSlice bs off len = some qk) :
    ndSliceList bs off len = ndQuotKindBytes qk := by
  unfold ndClassifyQuotKindSlice at h
  dsimp only at h
  split at h
  · rename_i hc; cases h
    obtain ⟨hl, hm⟩ := Bool.and_eq_true _ _ |>.mp hc
    rw [ndNatBeq_true hl]; exact ndMatch4_bytes hm
  · split at h
    · rename_i hc; cases h
      obtain ⟨hl, hm⟩ := Bool.and_eq_true _ _ |>.mp hc
      rw [ndNatBeq_true hl]; exact ndMatch4_bytes hm
    · split at h
      · rename_i hc; cases h
        obtain ⟨hl, hm⟩ := Bool.and_eq_true _ _ |>.mp hc
        rw [ndNatBeq_true hl]; exact ndMatch4_bytes hm
      · split at h
        · rename_i hc; cases h
          obtain ⟨hl, hm⟩ := Bool.and_eq_true _ _ |>.mp hc
          rw [ndNatBeq_true hl]; exact ndMatch3_bytes hm
        · cases h

/-- **Container Nesting Depth Guard (`ndSkipJsonVal_depth_zero_rejects_nested`):**
At `depth = 0`, `ndSkipJsonVal` ALWAYS fails closed (`ok = false`) on any nested JSON object
`{` or array `[`, preventing unbounded C stack recursion DoS on adversarial `meta`/`mdata.data`. -/
theorem ndSkipJsonVal_depth_zero_rejects_nested {bs : ByteArray} {endPos fuel pos : Nat}
    (hContainer : let p := ndSkipWs bs endPos pos
      p < endPos ∧ (ndByteAt bs p = (0x7B : UInt8) ∨ ndByteAt bs p = (0x5B : UInt8))) :
    (ndSkipJsonVal bs endPos fuel 0 pos).1 = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold ndSkipJsonVal
    dsimp only at hContainer ⊢
    have hBle : Nat.ble endPos (ndSkipWs bs endPos pos) = false := by
      cases hb : Nat.ble endPos (ndSkipWs bs endPos pos) with
      | false => rfl
      | true => have := ndNatBle_true hb; omega
    simp only [hBle, Bool.false_eq_true, ↓reduceIte]
    rcases hContainer.2 with hBrace | hBrack
    · rw [hBrace]
      simp only [show ((0x7B : UInt8) == (0x7B : UInt8)) = true by decide,
                 show Nat.beq 0 0 = true by decide, ↓reduceIte]
    · rw [hBrack]
      simp only [show ((0x5B : UInt8) == (0x7B : UInt8)) = false by decide,
                 show ((0x5B : UInt8) == (0x5B : UInt8)) = true by decide,
                 show Nat.beq 0 0 = true by decide, Bool.false_eq_true, ↓reduceIte]

/-! ## 4. Fail-Closed Table & Streaming State-Machine Theorems -/

/-- **Sentinel Slot Rejection (`ndIdMap_insertSlot_rejects_sentinel`):**
`NdIdMap.insertSlot` NEVER binds `notFound32` (`0xFFFFFFFF`), ruling out sentinel aliasing. -/
theorem ndIdMap_insertSlot_rejects_sentinel (m : NdIdMap) (extId : Nat) :
    (m.insertSlot extId notFound32).1 = false := by
  unfold NdIdMap.insertSlot
  have hOr : (notFound32 ||| (0 : UInt32)) = notFound32 := by decide
  have hEq : (notFound32 == notFound32) = true := by decide
  simp only [hOr, hEq, ↓reduceIte]

/-- **Duplicate Index Rejection (`ndIdMap_insertSlot_rejects_dup`):**
If `extId` is ALREADY bound in `NdIdMap` (`m.getSlot extId ≠ notFound32`), `insertSlot`
ALWAYS fails closed (`ok = false`) — NEVER silently overwrites an existing table slot! -/
theorem ndIdMap_insertSlot_rejects_dup {m : NdIdMap} {extId : Nat} {slot : UInt32}
    (hBound : m.getSlot extId ≠ notFound32) :
    (m.insertSlot extId slot).1 = false := by
  rcases m with ⟨dp, ep, ds, sp, bk, bv⟩
  unfold NdIdMap.insertSlot
  dsimp only
  cases hSent : ((slot ||| (0 : UInt32)) == notFound32) with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hSeq : (Nat.beq extId ds && (sp.len == (0 : UInt32) && Nat.beq bk.size 0)) with
    | true =>
      exfalso
      obtain ⟨hEq, hDo⟩ := Bool.and_eq_true _ _ |>.mp hSeq
      have hIdEq : extId = ds := ndNatBeq_true hEq
      unfold NdIdMap.getSlot NdIdMap.isDenseOnly at hBound
      dsimp only at hBound
      have hNotLt : Nat.blt extId ds = false := by
        rw [hIdEq]; unfold Nat.blt
        cases hb : Nat.ble (ds + 1) ds with
        | false => rfl
        | true => have := ndNatBle_true hb; omega
      simp only [hNotLt, hDo, Bool.false_eq_true, ↓reduceIte] at hBound
      exact hBound rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hNe : (NdIdMap.getSlot ⟨dp, ep, ds, sp, bk, bv⟩ extId != notFound32) = true := by
        change (!beqU32 (NdIdMap.getSlot ⟨dp, ep, ds, sp, bk, bv⟩ extId) notFound32) = true
        cases hb : beqU32 (NdIdMap.getSlot ⟨dp, ep, ds, sp, bk, bv⟩ extId) notFound32 with
        | false => rfl
        | true => exact absurd (ndBeqU32_true hb) hBound
      simp only [hNe, ↓reduceIte]

/-- **`meta` Must Appear First (`ndStreamApplyRec_meta_first`):**
Any non-`meta` record before `hasMeta = true` is strictly REJECTED (`status = ndReject`). -/
theorem ndStreamApplyRec_meta_first {st : NdStreamState} {bs : ByteArray} {r : NdLineRec}
    (hOk : st.status = ndOk) (hNoMeta : st.hasMeta = false)
    (hNotMeta : ∀ ms, r ≠ .metaRec ms) :
    (ndStreamApplyRec st bs r).status = ndReject := by
  rcases st with ⟨status, hasMeta, hasAny, lc, carry, tbl⟩
  dsimp only at hOk hNoMeta; subst hOk; subst hNoMeta
  unfold ndStreamApplyRec
  have hNe : (ndOk != ndOk) = false := by decide
  simp only [hNe, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  cases r with
  | metaRec ms => exact absurd rfl (hNotMeta ms)
  | name _ _ | level _ _ | expr _ _ | decl _ => rfl

/-- **`meta` Must Appear At Most Once (`ndStreamApplyRec_meta_once`):**
A second `meta` record after `hasMeta = true` is strictly REJECTED (`status = ndReject`). -/
theorem ndStreamApplyRec_meta_once {st : NdStreamState} {bs : ByteArray} (ms : NdMetaStatus)
    (hOk : st.status = ndOk) (hMeta : st.hasMeta = true) :
    (ndStreamApplyRec st bs (.metaRec ms)).status = ndReject := by
  rcases st with ⟨status, hasMeta, hasAny, lc, carry, tbl⟩
  dsimp only at hOk hMeta; subst hOk; subst hMeta
  unfold ndStreamApplyRec
  have hNe : (ndOk != ndOk) = false := by decide
  simp only [hNe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **Unsupported `format.version` Always Declines (`ndStreamApplyRec_meta_decline`):** -/
theorem ndStreamApplyRec_meta_decline {st : NdStreamState} {bs : ByteArray}
    (hOk : st.status = ndOk) (hNoMeta : st.hasMeta = false) :
    (ndStreamApplyRec st bs (.metaRec .decline)).status = ndDecline := by
  rcases st with ⟨status, hasMeta, hasAny, lc, carry, tbl⟩
  dsimp only at hOk hNoMeta; subst hOk; subst hNoMeta
  unfold ndStreamApplyRec
  have hNe : (ndOk != ndOk) = false := by decide
  simp only [hNe, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

/-- **Overlong Line Rejection (`ndStreamApplyLine_overlong_reject`):**
Any single line exceeding `ndMaxLineBytes` (64 MiB) ALWAYS fails closed with `ndReject`. -/
theorem ndStreamApplyLine_overlong_reject {st : NdStreamState} {bs : ByteArray}
    {lineStart lineEnd : Nat} (hOk : st.status = ndOk)
    (hOver : ndMaxLineBytes < lineEnd - lineStart) :
    (ndStreamApplyLine st bs lineStart lineEnd).status = ndReject := by
  unfold ndStreamApplyLine
  have hNe : (st.status != ndOk) = false := by rw [hOk]; decide
  have hBlt : Nat.blt ndMaxLineBytes (lineEnd - lineStart) = true := by
    unfold Nat.blt; exact Nat.ble_eq_true_of_le hOver
  simp only [hNe, hBlt, Bool.false_eq_true, ↓reduceIte, ndStreamFail]

/-- **Blank / Whitespace-Only Lines Always Rejected (`ndStreamApplyLine_blank_reject`):** -/
theorem ndStreamApplyLine_blank_reject {st : NdStreamState} {bs : ByteArray}
    {lineStart lineEnd : Nat} (hOk : st.status = ndOk)
    (hBlank : let leTrim :=
        if Nat.blt lineStart lineEnd && ndByteAt bs (lineEnd - 1) == (0x0D : UInt8) then
          lineEnd - 1 else lineEnd
      leTrim ≤ ndSkipWs bs leTrim lineStart) :
    (ndStreamApplyLine st bs lineStart lineEnd).status = ndReject := by
  unfold ndStreamApplyLine
  have hNe : (st.status != ndOk) = false := by rw [hOk]; decide
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  cases hCap : Nat.blt ndMaxLineBytes (lineEnd - lineStart) with
  | true => simp only [↓reduceIte, ndStreamFail]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only at hBlank ⊢
    have hBle : Nat.ble (if (Nat.blt lineStart lineEnd && (ndByteAt bs (lineEnd - 1) == (0x0D : UInt8))) = true
        then lineEnd - 1 else lineEnd)
        (ndSkipWs bs (if (Nat.blt lineStart lineEnd && (ndByteAt bs (lineEnd - 1) == (0x0D : UInt8))) = true
        then lineEnd - 1 else lineEnd) lineStart) = true := Nat.ble_eq_true_of_le hBlank
    simp only [hBle, ↓reduceIte, ndStreamFail]

/-- **Forward Reference Rejection (`Name.str` / `Name.num`):**
Referencing an unbound parent `preExt` ALWAYS yields `status = ndReject`! -/
theorem ndStreamApplyRec_forward_ref_name_reject {st : NdStreamState} {bs : ByteArray}
    {extId preExt : Nat} {sv : NdStrVal}
    (hOk : st.status = ndOk) (hMeta : st.hasMeta = true)
    (hUnbound : st.tables.names.idMap.getSlot preExt = notFound32) :
    (ndStreamApplyRec st bs (.name extId (.str preExt sv))).status = ndReject := by
  rcases st with ⟨status, hasMeta, hasAny, lc, carry, ⟨nms, lvs, exs, dcs⟩⟩
  dsimp only at hOk hMeta hUnbound; subst hOk; subst hMeta
  unfold ndStreamApplyRec
  have hNe : (ndOk != ndOk) = false := by decide
  simp only [hNe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases nms with ⟨k, p, so, sl, sb, nv, im⟩
  dsimp only at hUnbound
  unfold NdNameTable.bindStr
  simp only [hUnbound, show (notFound32 == notFound32) = true by decide,
    Bool.true_or, Bool.false_eq_true, ↓reduceIte]

/-- **Forward Reference Rejection (`Expr.app`):**
Referencing an unbound `fn` or `arg` expression ALWAYS yields `status = ndReject`! -/
theorem ndStreamApplyRec_forward_ref_app_reject {st : NdStreamState} {bs : ByteArray}
    {extId fn arg : Nat}
    (hOk : st.status = ndOk) (hMeta : st.hasMeta = true)
    (hUnbound : st.tables.exprs.idMap.getSlot fn = notFound32 ∨
                st.tables.exprs.idMap.getSlot arg = notFound32) :
    (ndStreamApplyRec st bs (.expr extId (.app fn arg))).status = ndReject := by
  rcases st with ⟨status, hasMeta, hasAny, lc, carry, ⟨nms, lvs, exs, dcs⟩⟩
  dsimp only at hOk hMeta hUnbound; subst hOk; subst hMeta
  unfold ndStreamApplyRec applyNdExprRec
  have hNe : (ndOk != ndOk) = false := by decide
  have hBad : (exs.idMap.getSlot fn == notFound32 || exs.idMap.getSlot arg == notFound32) = true := by
    rcases hUnbound with h1 | h2
    · rw [h1]; simp [show (notFound32 == notFound32) = true by decide]
    · rw [h2]; simp [show (notFound32 == notFound32) = true by decide]
  have hRejNe : (ndReject == ndOk) = false := by decide
  simp only [hNe, hBad, hRejNe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **Sticky Error Monotonicity (`ndStreamFeedChunk_sticky_err`):**
Once `st.status ≠ ndOk`, feeding ANY further chunk leaves `st` completely unchanged (fail-closed)! -/
theorem ndStreamFeedChunk_sticky_err {st : NdStreamState} (chunk : ByteArray)
    (hErr : st.status ≠ ndOk) :
    ndStreamFeedChunk st chunk = st := by
  unfold ndStreamFeedChunk
  have hNe : (st.status != ndOk) = true := by
    change (!beqU32 st.status ndOk) = true
    cases hb : beqU32 st.status ndOk with
    | false => rfl
    | true => exact absurd (ndBeqU32_true hb) hErr
  simp only [hNe, Bool.true_or, ↓reduceIte]

/-- **Empty Stream Acceptance (`ndParseByteArray_empty_ok`):**
An empty 0-byte file (`empty_file.ndjson`) is accepted with `0` lines and `0` decls. -/
theorem ndParseByteArray_empty_ok :
    (ndParseByteArray ByteArray.empty).status = ndOk ∧
    (ndParseByteArray ByteArray.empty).lineCount = 0 ∧
    (ndParseByteArray ByteArray.empty).tables.decls.size = 0 := by
  decide

/-- **EOF Without `meta` Rejection (`ndStreamFinish_no_meta_reject`):**
Any non-empty stream that reaches EOF without a valid `meta` header is REJECTED! -/
theorem ndStreamFinish_no_meta_reject {st : NdStreamState}
    (hOk : st.status = ndOk) (hAny : st.hasAnyBytes = true)
    (hNoMeta : st.hasMeta = false) (hEmptyCarry : st.carry.size = 0) :
    (ndStreamFinish st).status = ndReject := by
  rcases st with ⟨status, hasMeta, hasAnyBytes, lineCount, carry, tables⟩
  dsimp only at hOk hAny hNoMeta hEmptyCarry
  subst hOk; subst hAny; subst hNoMeta
  unfold ndStreamFinish
  have hNe : (ndOk != ndOk) = false := by decide
  have hC0 : Nat.beq carry.size 0 = true := by rw [hEmptyCarry]; rfl
  simp only [hNe, hC0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ndStreamFail]

/-! ## 5. Pure `List UInt8` Line-Split Model Chunk Associativity (`ndSplitLinesSpec_append`) -/

/-- Pure specification of splitting a `List UInt8` into LF-delimited lines plus trailing carry. -/
def ndSplitLinesSpec : List UInt8 → List UInt8 → List (List UInt8) × List UInt8
  | [], revCur => ([], revCur.reverse)
  | b :: rest, revCur =>
    if beqU8 b (0x0A : UInt8) then
      let (ls, tail) := ndSplitLinesSpec rest []
      (revCur.reverse :: ls, tail)
    else
      ndSplitLinesSpec rest (b :: revCur)

/-- Folding `ndSplitLinesSpec` across an arbitrary chunk boundary `(a ++ b)` is associative:
splitting `a ++ b` yields the exact same complete lines as splitting `a` and feeding `b` with
`a`'s carry! -/
theorem ndSplitLinesSpec_append :
    ∀ (a b revCur : List UInt8),
      let (la, ca) := ndSplitLinesSpec a revCur
      let (lb, cb) := ndSplitLinesSpec b ca.reverse
      ndSplitLinesSpec (a ++ b) revCur = (la ++ lb, cb)
  | [], b, revCur => by
    simp only [List.nil_append, ndSplitLinesSpec, List.reverse_reverse]
  | c :: as, b, revCur => by
    simp only [List.cons_append, ndSplitLinesSpec]
    cases hc : beqU8 c (0x0A : UInt8) with
    | true =>
      simp only [↓reduceIte]
      have ih := ndSplitLinesSpec_append as b []
      dsimp only at ih ⊢
      rcases h1 : ndSplitLinesSpec as [] with ⟨la, ca⟩
      rw [h1] at ih
      dsimp only at ih ⊢
      rcases h2 : ndSplitLinesSpec b ca.reverse with ⟨lb, cb⟩
      rw [h2] at ih
      rw [ih]
      simp only [List.cons_append]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ndSplitLinesSpec_append as b (c :: revCur)

/-- Reference multi-line specification runner over split byte lines. -/
def ndSpecRunLines (st : NdStreamState) : List (List UInt8) → NdStreamState
  | [] => st
  | ln :: rest =>
    let ba := ByteArray.mk ln.toArray
    ndSpecRunLines (ndStreamApplyLine st ba 0 ba.size) rest

theorem ndSpecRunLines_append (st : NdStreamState) :
    ∀ (l1 l2 : List (List UInt8)),
      ndSpecRunLines st (l1 ++ l2) = ndSpecRunLines (ndSpecRunLines st l1) l2
  | [], _ => rfl
  | ln :: l1, l2 => by
    simp only [List.cons_append, ndSpecRunLines]
    exact ndSpecRunLines_append _ l1 l2

/-! ## 6. Canonical Fast-Path ≡ General Scanner Parity (`ndScanCanonBvar_refines_general`) -/

private theorem ndParseCanonU64_eq_jsonNat {bs : ByteArray} {endPos pos : Nat} {v : UInt64} {p1 : Nat}
    (hOk : ndParseCanonU64 bs endPos pos = (true, v, p1)) :
    ndParseJsonNat bs endPos pos 32 true = (true, v.toNat, p1) := by
  unfold ndParseCanonU64 ndParseCanonU64Go at hOk
  unfold ndParseJsonNat ndParseJsonNatGo
  cases hBle : Nat.ble endPos pos with
  | true => simp only [hBle, ↓reduceIte] at hOk; cases hOk
  | false =>
    simp only [hBle, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
    cases hZ : (ndByteAt bs pos == (0x30 : UInt8)) with
    | true =>
      have hB0 : ndByteAt bs pos = (0x30 : UInt8) := ndBeqU8_true hZ
      have hNotMinus : (ndByteAt bs pos == (0x2D : UInt8)) = false := by rw [hB0]; decide
      simp only [hZ, hNotMinus, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hNext : (Nat.blt (pos + 1) endPos && ndIsDigit (ndByteAt bs (pos + 1))) with
      | true => simp only [hNext, ↓reduceIte] at hOk; cases hOk
      | false =>
        simp only [hNext, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        cases hOk; rfl
    | false =>
      simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hDig : Nat.blt (ndByteAt bs pos - (0x30 : UInt8)).toNat 10 with
      | false => simp only [hDig, Bool.not_false, ↓reduceIte] at hOk; cases hOk
      | true =>
        have ⟨hLo, _⟩ := (ndIsDigit_iff (ndByteAt bs pos)).mp hDig
        have hNotMinus : (ndByteAt bs pos == (0x2D : UInt8)) = false := by
          cases hb : (ndByteAt bs pos == (0x2D : UInt8)) with
          | false => rfl
          | true => have heq := ndBeqU8_true hb; rw [heq] at hLo; exact absurd hLo (by decide)
        simp only [hDig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        simp only [hNotMinus, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hMin17 : natMin 17 (32 - 1) = 17 := by decide
        rw [hMin17]
        rcases hLoop : ndParseDecU64Loop bs endPos 17 (pos + 1) (ndByteAt bs pos - (0x30 : UInt8)).toUInt64 with ⟨acc, pEnd⟩
        rw [hLoop] at hOk; dsimp only at hOk ⊢
        cases hMore : (Nat.blt pEnd endPos && ndIsDigit (ndByteAt bs pEnd)) with
        | true => rw [hMore] at hOk; simp only [↓reduceIte] at hOk; cases hOk
        | false =>
          rw [hMore] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
          cases hOk
          have hDone : (Nat.ble endPos p1 || !ndIsDigit (ndByteAt bs p1)) = true := by
            cases hE : Nat.ble endPos p1 with
            | true => rfl
            | false =>
              have hlt : Nat.blt p1 endPos = true := by unfold Nat.blt; exact Nat.ble_eq_true_of_le (ndNatBle_false hE)
              rw [hlt, Bool.true_and] at hMore
              simp [hMore]
          simp only [hDone, ↓reduceIte]

private theorem ndSkipWs_nonWs {bs : ByteArray} {endPos pos : Nat}
    (hLt : pos < endPos) (hNotWs : ndIsWs (ndByteAt bs pos) = false) :
    ndSkipWs bs endPos pos = pos := by
  unfold ndSkipWs
  have hSub : endPos - pos = (endPos - pos - 1) + 1 := by omega
  rw [hSub, ndSkipWsLoop]
  have hBle : Nat.ble endPos pos = false := by
    cases hb : Nat.ble endPos pos with | false => rfl | true => have := ndNatBle_true hb; omega
  simp only [hBle, hNotWs, Bool.false_eq_true, ↓reduceIte]

private theorem ndSkipWs_at_end (bs : ByteArray) (endPos : Nat) :
    ndSkipWs bs endPos endPos = endPos := by
  unfold ndSkipWs; simp [Nat.sub_self, ndSkipWsLoop]

/-- **Canonical `bvar` Fast-Path Refinement (`ndScanCanonBvar_refines_general`):**
Every `{"bvar":K,"ie":ID}` line accepted by `ndScanCanonBvar` is accepted by `ndScanGeneralLine`
with the EXACT same `NdLineRec`! -/
theorem ndScanCanonBvar_refines_general {bs : ByteArray} {s lineEnd : Nat} {r : NdLineRec}
    (hLead : s + 8 < lineEnd ∧ ndByteAt bs s = (0x7B : UInt8) ∧ ndByteAt bs (s + 1) = (0x22 : UInt8))
    (hOk : ndScanCanonBvar bs s lineEnd = (true, r)) :
    ndScanGeneralLine bs s lineEnd = (true, r) := by
  unfold ndScanCanonBvar at hOk
  cases hM1 : ndMatch6 bs lineEnd (s + 2) 0x62 0x76 0x61 0x72 0x22 0x3A with
  | false => rw [hM1] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk
  | true =>
    rw [hM1] at hOk; simp only [↓reduceIte] at hOk
    rcases hB : ndParseCanonU64 bs lineEnd (s + 8) with ⟨okB, bv, p1⟩
    rw [hB] at hOk; dsimp only at hOk
    cases hBad1 : (!okB || !u64Lt bv (4294967296 : UInt64) ||
        !ndMatch6 bs lineEnd p1 0x2C 0x22 0x69 0x65 0x22 0x3A) with
    | true => rw [hBad1] at hOk; simp only [↓reduceIte] at hOk; cases hOk
    | false =>
      rw [hBad1] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨h12, hM2N⟩ := Bool.or_eq_false_iff.mp hBad1
      obtain ⟨hOkBN, hBvLtN⟩ := Bool.or_eq_false_iff.mp h12
      have hOkBT : okB = true := by cases okB <;> simp_all
      have hBvLt : u64Lt bv (4294967296 : UInt64) = true := by cases hb : u64Lt bv (4294967296 : UInt64) <;> simp_all
      have hM2 : ndMatch6 bs lineEnd p1 0x2C 0x22 0x69 0x65 0x22 0x3A = true := by
        cases hm : ndMatch6 bs lineEnd p1 0x2C 0x22 0x69 0x65 0x22 0x3A <;> simp_all
      subst hOkBT
      rcases hId : ndParseCanonU64 bs lineEnd (p1 + 6) with ⟨okId, extId, p2⟩
      rw [hId] at hOk; dsimp only at hOk
      cases hEnd : (okId && Nat.beq (p2 + 1) lineEnd && (ndByteAt bs p2 == (0x7D : UInt8))) with
      | false => rw [hEnd] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk
      | true =>
        rw [hEnd] at hOk; simp only [↓reduceIte] at hOk
        obtain ⟨hE12, hClB⟩ := Bool.and_eq_true _ _ |>.mp hEnd
        obtain ⟨hOkIdT, hP2EqB⟩ := Bool.and_eq_true _ _ |>.mp hE12
        subst hOkIdT
        have hP2Eq : p2 + 1 = lineEnd := ndNatBeq_true hP2EqB
        have hCl : ndByteAt bs p2 = (0x7D : UInt8) := ndBeqU8_true hClB
        cases hOk
        -- Extract exact bytes of `"bvar":` and `,"ie":`
        unfold ndMatch6 at hM1 hM2
        simp only [Bool.and_eq_true] at hM1 hM2
        rcases hM1 with ⟨⟨⟨⟨⟨⟨_, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩
        rcases hM2 with ⟨⟨⟨⟨⟨⟨hP1Bd, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩
        have hb2e := ndBeqU8_true hb2; have hb3e := ndBeqU8_true hb3
        have hb4e := ndBeqU8_true hb4; have hb5e := ndBeqU8_true hb5
        have hb6e := ndBeqU8_true hb6; have hb7e := ndBeqU8_true hb7
        have hc0e := ndBeqU8_true hc0; have hc1e := ndBeqU8_true hc1
        have hc2e := ndBeqU8_true hc2; have hc3e := ndBeqU8_true hc3
        have hc4e := ndBeqU8_true hc4; have hc5e := ndBeqU8_true hc5
        have hP1Bound := ndNatBle_true hP1Bd
        have hBProps := ndParseCanonU64_sound hB
        have hIdProps := ndParseCanonU64_sound hId
        have hB0Dig : ndIsDigit (ndByteAt bs (s + 8)) = true := hBProps.2.2.2.2.1 (s + 8) (Nat.le_refl _) hBProps.1
        have hB0NotWs : ndIsWs (ndByteAt bs (s + 8)) = false := by
          have ⟨hlo, _⟩ := (ndIsDigit_iff _).mp hB0Dig
          unfold ndIsWs
          cases hw1 : (ndByteAt bs (s + 8) == (0x20 : UInt8)) with
          | true => have := ndBeqU8_true hw1; rw [this] at hlo; exact absurd hlo (by decide)
          | false =>
            cases hw2 : (ndByteAt bs (s + 8) == (0x09 : UInt8)) with
            | true => have := ndBeqU8_true hw2; rw [this] at hlo; exact absurd hlo (by decide)
            | false =>
              cases hw3 : (ndByteAt bs (s + 8) == (0x0D : UInt8)) with
              | true => have := ndBeqU8_true hw3; rw [this] at hlo; exact absurd hlo (by decide)
              | false => simp only [Bool.or_false]
        have hId0Dig : ndIsDigit (ndByteAt bs (p1 + 6)) = true := hIdProps.2.2.2.2.1 (p1 + 6) (Nat.le_refl _) hIdProps.1
        have hId0NotWs : ndIsWs (ndByteAt bs (p1 + 6)) = false := by
          have ⟨hlo, _⟩ := (ndIsDigit_iff _).mp hId0Dig
          unfold ndIsWs
          cases hw1 : (ndByteAt bs (p1 + 6) == (0x20 : UInt8)) with
          | true => have := ndBeqU8_true hw1; rw [this] at hlo; exact absurd hlo (by decide)
          | false =>
            cases hw2 : (ndByteAt bs (p1 + 6) == (0x09 : UInt8)) with
            | true => have := ndBeqU8_true hw2; rw [this] at hlo; exact absurd hlo (by decide)
            | false =>
              cases hw3 : (ndByteAt bs (p1 + 6) == (0x0D : UInt8)) with
              | true => have := ndBeqU8_true hw3; rw [this] at hlo; exact absurd hlo (by decide)
              | false => simp only [Bool.or_false]
        -- Prove `ndScanMemberKey` at `s + 1` yields `.kBvar` at `s + 8`
        have hKey1 : ndScanMemberKey bs lineEnd (s + 1) = (true, .kBvar, s + 8) := by
          unfold ndScanMemberKey ndScanMemberKeyGo
          rw [ndSkipWs_nonWs (by omega) (by rw [hLead.2.2]; decide)]
          have hBle1 : Nat.ble lineEnd (s + 1) = false := by
            cases hb : Nat.ble lineEnd (s + 1) with | false => rfl | true => have := ndNatBle_true hb; omega
          simp only [hBle1, hLead.2.2, show ((0x22 : UInt8) != (0x22 : UInt8)) = false by decide,
            Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          have hRem1 : lineEnd - (s + 1 + 1) = (lineEnd - (s + 7)) + 5 := by omega
          rw [hRem1]
          have hScanBvar : ndScanSimpleStrLoop bs lineEnd ((lineEnd - (s + 7)) + 5) (s + 1 + 1) = (1, s + 6) := by
            have hlt2 : Nat.ble lineEnd (s + 2) = false := by
              cases hb : Nat.ble lineEnd (s + 2) with | false => rfl | true => have := ndNatBle_true hb; omega
            have hlt3 : Nat.ble lineEnd (s + 3) = false := by
              cases hb : Nat.ble lineEnd (s + 3) with | false => rfl | true => have := ndNatBle_true hb; omega
            have hlt4 : Nat.ble lineEnd (s + 4) = false := by
              cases hb : Nat.ble lineEnd (s + 4) with | false => rfl | true => have := ndNatBle_true hb; omega
            have hlt5 : Nat.ble lineEnd (s + 5) = false := by
              cases hb : Nat.ble lineEnd (s + 5) with | false => rfl | true => have := ndNatBle_true hb; omega
            have hlt6 : Nat.ble lineEnd (s + 6) = false := by
              cases hb : Nat.ble lineEnd (s + 6) with | false => rfl | true => have := ndNatBle_true hb; omega
            have hEq1 : s + 1 + 1 = s + 2 := by omega
            rw [hEq1]
            unfold ndScanSimpleStrLoop; simp only [hlt2, hb2e, Bool.false_eq_true, ↓reduceIte,
              show Nat.blt (0x62 : UInt8).toNat 0x80 = true by decide,
              show ((0x62 : UInt8) == (0x22 : UInt8)) = false by decide,
              show ((0x62 : UInt8) == (0x5C : UInt8)) = false by decide,
              show Nat.blt (0x62 : UInt8).toNat 0x20 = false by decide]
            unfold ndScanSimpleStrLoop; simp only [hlt3, hb3e, Bool.false_eq_true, ↓reduceIte,
              show Nat.blt (0x76 : UInt8).toNat 0x80 = true by decide,
              show ((0x76 : UInt8) == (0x22 : UInt8)) = false by decide,
              show ((0x76 : UInt8) == (0x5C : UInt8)) = false by decide,
              show Nat.blt (0x76 : UInt8).toNat 0x20 = false by decide]
            unfold ndScanSimpleStrLoop; simp only [hlt4, hb4e, Bool.false_eq_true, ↓reduceIte,
              show Nat.blt (0x61 : UInt8).toNat 0x80 = true by decide,
              show ((0x61 : UInt8) == (0x22 : UInt8)) = false by decide,
              show ((0x61 : UInt8) == (0x5C : UInt8)) = false by decide,
              show Nat.blt (0x61 : UInt8).toNat 0x20 = false by decide]
            unfold ndScanSimpleStrLoop; simp only [hlt5, hb5e, Bool.false_eq_true, ↓reduceIte,
              show Nat.blt (0x72 : UInt8).toNat 0x80 = true by decide,
              show ((0x72 : UInt8) == (0x22 : UInt8)) = false by decide,
              show ((0x72 : UInt8) == (0x5C : UInt8)) = false by decide,
              show Nat.blt (0x72 : UInt8).toNat 0x20 = false by decide]
            unfold ndScanSimpleStrLoop; simp only [hlt6, hb6e, Bool.false_eq_true, ↓reduceIte,
              show Nat.blt (0x22 : UInt8).toNat 0x80 = true by decide,
              show ((0x22 : UInt8) == (0x22 : UInt8)) = true by decide]
          rw [hScanBvar]; dsimp only
          have hCls : ndClassifyKeySlice bs (s + 1 + 1) (s + 6 - (s + 1 + 1)) = .kBvar := by
            have hEq1 : s + 1 + 1 = s + 2 := by omega
            have hLen : s + 6 - (s + 2) = 4 := by omega
            rw [hEq1, hLen]
            have hBleM3 : Nat.ble (s + 2 + 1 + 3) (s + 2 + 4) = true := Nat.ble_eq_true_of_le (by omega)
            have hS3 : s + 2 + 1 = s + 3 := by omega
            have hS4 : s + 2 + 1 + 1 = s + 4 := by omega
            have hS5 : s + 2 + 1 + 2 = s + 5 := by omega
            unfold ndClassifyKeySlice ndClassifyKeySliceGo ndClassifyKeyAC ndMatch3
            simp only [hb2e, hS3, hS4, hS5, hb3e, hb4e, hb5e, hBleM3,
              show Nat.beq 4 0 = false by decide,
              show ((0x62 : UInt8) == (0x69 : UInt8)) = false by decide,
              show ((0x62 : UInt8) == (0x6E : UInt8)) = false by decide,
              show Nat.ble (0x62 : UInt8).toNat 0x68 = true by decide,
              show ((0x62 : UInt8) == (0x61 : UInt8)) = false by decide,
              show ((0x62 : UInt8) == (0x62 : UInt8)) = true by decide,
              show Nat.beq 4 4 = true by decide,
              show ((0x76 : UInt8) == (0x6F : UInt8)) = false by decide,
              show ((0x61 : UInt8) == (0x64 : UInt8)) = false by decide,
              show ((0x72 : UInt8) == (0x79 : UInt8)) = false by decide,
              show ((0x76 : UInt8) == (0x76 : UInt8)) = true by decide,
              show ((0x61 : UInt8) == (0x61 : UInt8)) = true by decide,
              show ((0x72 : UInt8) == (0x72 : UInt8)) = true by decide,
              Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
          rw [hCls]
          rw [ndSkipWs_nonWs (by omega) (by rw [hb7e]; decide)]
          have hBlt7 : Nat.blt (s + 6 + 1) lineEnd = true := by unfold Nat.blt; exact Nat.ble_eq_true_of_le (by omega)
          have hEq7 : s + 6 + 1 = s + 7 := by omega
          rw [hEq7] at hBlt7 ⊢
          simp only [hBlt7, hb7e, show ((0x3A : UInt8) == (0x3A : UInt8)) = true by decide,
            show ((1 : UInt8) == (1 : UInt8)) = true by decide, Bool.and_self, ↓reduceIte]
        -- Prove `ndParseJsonU32` at `s + 8` yields `bv.toUInt32` at `p1`
        have hBvU32 : ndParseJsonU32 bs lineEnd (s + 8) true = (true, bv.toUInt32, p1) := by
          have hJsonB := ndParseCanonU64_eq_jsonNat hB
          have hBvLtNat : bv.toNat < 4294967296 := ndNatBlt_true hBvLt
          have hJson10 : ndParseJsonNat bs lineEnd (s + 8) 10 true = (true, bv.toNat, p1) := by
            unfold ndParseCanonU64 ndParseCanonU64Go at hB
            unfold ndParseJsonNat ndParseJsonNatGo
            have hBle8 : Nat.ble lineEnd (s + 8) = false := by
              cases hb : Nat.ble lineEnd (s + 8) with | false => rfl | true => have := ndNatBle_true hb; omega
            rw [hBle8] at hB ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
            cases hZ : (ndByteAt bs (s + 8) == (0x30 : UInt8)) with
            | true =>
              have h0 := ndBeqU8_true hZ
              have hNM : (ndByteAt bs (s + 8) == (0x2D : UInt8)) = false := by rw [h0]; decide
              simp only [hZ, hNM, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hB ⊢
              cases hN : (Nat.blt (s + 8 + 1) lineEnd && ndIsDigit (ndByteAt bs (s + 8 + 1))) with
              | true => simp only [hN, ↓reduceIte] at hB; cases hB
              | false => simp only [hN, Bool.false_eq_true, ↓reduceIte] at hB ⊢; cases hB; rfl
            | false =>
              have hNM : (ndByteAt bs (s + 8) == (0x2D : UInt8)) = false := by
                have ⟨hlo, _⟩ := (ndIsDigit_iff _).mp hB0Dig
                cases hb : (ndByteAt bs (s + 8) == (0x2D : UInt8)) with
                | false => rfl
                | true => have := ndBeqU8_true hb; rw [this] at hlo; exact absurd hlo (by decide)
              have hDig8 : Nat.blt (ndByteAt bs (s + 8) - (0x30 : UInt8)).toNat 10 = true := hB0Dig
              simp only [hZ, hNM, Bool.and_false, hDig8, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hB ⊢
              have hMin9 : natMin 17 (10 - 1) = 9 := by decide
              rw [hMin9]
              -- Since bv < 2^32 < 10^10, bv has at most 10 digits total (at most 9 tail digits after d0)!
              have hTailEq : ndParseDecU64Loop bs lineEnd 9 (s + 8 + 1) (ndByteAt bs (s + 8) - (0x30 : UInt8)).toUInt64 = (bv, p1) := by
                have hLenLe10 : p1 - (s + 8) ≤ 10 := by
                  refine Nat.le_of_not_lt fun hGt => ?_
                  have hGe11 : 11 ≤ p1 - (s + 8) := hGt
                  have hD0Ge1 : 1 ≤ (ndByteAt bs (s + 8)).toNat - 0x30 := by
                    have ⟨hlo, _⟩ := (ndIsDigit_iff _).mp hB0Dig
                    have hNe0 : ndByteAt bs (s + 8) ≠ 0x30 := by
                      intro e; rw [e] at hZ; exact absurd hZ (by decide)
                    have hNe48 : (ndByteAt bs (s + 8)).toNat ≠ 0x30 := by
                      intro hn; exact hNe0 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
                    omega
                  have hPowLower : ∀ (acc : Nat) (ds : List UInt8),
                      acc * 10 ^ ds.length ≤ ndSpecDigitsVal acc ds := by
                    intro acc ds; induction ds generalizing acc with
                    | nil =>
                      rw [ndSpecDigitsVal_nil, List.length_nil, Nat.pow_zero, Nat.mul_one]
                      exact Nat.le_refl _
                    | cons d rest ih =>
                      rw [ndSpecDigitsVal_cons, List.length_cons, Nat.pow_succ']
                      have h1 := ih (acc * 10 + (d.toNat - 0x30))
                      have h2 : acc * 10 * 10 ^ rest.length ≤ (acc * 10 + (d.toNat - 0x30)) * 10 ^ rest.length :=
                        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
                      have h3 : acc * (10 * 10 ^ rest.length) = acc * 10 * 10 ^ rest.length := (Nat.mul_assoc _ _ _).symm
                      rw [h3]; exact Nat.le_trans h2 h1
                  have hValEq := hBProps.2.2.2.1
                  have hSub1 : p1 - (s + 8) = (p1 - (s + 9)) + 1 := by omega
                  rw [hSub1, ndSliceList_succ, ndSpecDigitsVal_cons] at hValEq
                  have hLB := hPowLower (0 * 10 + ((ndByteAt bs (s + 8)).toNat - 0x30))
                    (ndSliceList bs (s + 8 + 1) (p1 - (s + 9)))
                  rw [ndSliceList_length] at hLB
                  have hP10 : 10 ^ 10 ≤ 10 ^ (p1 - (s + 9)) := Nat.pow_le_pow_right (by decide) (by omega)
                  have hM : 10 ^ 10 ≤ (0 * 10 + ((ndByteAt bs (s + 8)).toNat - 0x30)) * 10 ^ (p1 - (s + 9)) := by
                    calc 10 ^ 10 = 1 * 10 ^ 10 := (Nat.one_mul _).symm
                      _ ≤ 1 * 10 ^ (p1 - (s + 9)) := Nat.mul_le_mul_left 1 hP10
                      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
                  have hContra : 4294967296 < bv.toNat := by
                    rw [hValEq]
                    exact Nat.lt_of_lt_of_le two32_lt_ten10 (Nat.le_trans hM hLB)
                  omega
                -- Any loop with `rem ≥ steps` produces the same result when terminated by non-digit/endPos!
                have hSame : ∀ (r1 r2 pos0 : Nat) (a0 : UInt64),
                    (ndParseDecU64Loop bs lineEnd r1 pos0 a0).2 - pos0 ≤ r2 →
                    ((ndParseDecU64Loop bs lineEnd r1 pos0 a0).2 < lineEnd →
                      ndIsDigit (ndByteAt bs (ndParseDecU64Loop bs lineEnd r1 pos0 a0).2) = false) →
                    ndParseDecU64Loop bs lineEnd r2 pos0 a0 = ndParseDecU64Loop bs lineEnd r1 pos0 a0 := by
                  intro r1; induction r1 with
                  | zero =>
                    intro r2 pos0 a0 _ hStop
                    rw [ndParseDecU64Loop] at hStop ⊢
                    cases r2 with
                    | zero => rfl
                    | succ r2' =>
                      rw [ndParseDecU64Loop]
                      cases hE : Nat.ble lineEnd pos0 with
                      | true => simp only [↓reduceIte]
                      | false =>
                        have hF := hStop (ndNatBle_false hE)
                        have hFd : Nat.blt (ndByteAt bs pos0 - (0x30 : UInt8)).toNat 10 = false := hF
                        simp only [hFd, Bool.false_eq_true, ↓reduceIte]
                  | succ r1' ih =>
                    intro r2 pos0 a0 hBound hStop
                    rw [ndParseDecU64Loop] at hBound hStop ⊢
                    cases hE : Nat.ble lineEnd pos0 with
                    | true =>
                      simp only [hE, ↓reduceIte] at hBound hStop ⊢
                      cases r2 with | zero => rfl | succ r2' => rw [ndParseDecU64Loop]; simp only [hE, ↓reduceIte]
                    | false =>
                      simp only [hE, Bool.false_eq_true, ↓reduceIte] at hBound hStop ⊢
                      cases hD : Nat.blt (ndByteAt bs pos0 - (0x30 : UInt8)).toNat 10 with
                      | false =>
                        simp only [hD, Bool.false_eq_true, ↓reduceIte] at hBound hStop ⊢
                        cases r2 with | zero => rfl | succ r2' => rw [ndParseDecU64Loop]; simp only [hE, hD, Bool.false_eq_true, ↓reduceIte]
                      | true =>
                        simp only [hD, ↓reduceIte] at hBound hStop ⊢
                        have hPosGe : pos0 + 1 ≤ (ndParseDecU64Loop bs lineEnd r1' (pos0 + 1)
                            (a0 * 10 + (ndByteAt bs pos0 - 0x30).toUInt64)).2 := by
                          clear ih hBound hStop
                          suffices ∀ k p a, p ≤ (ndParseDecU64Loop bs lineEnd k p a).2 from this _ _ _
                          intro k; induction k with
                          | zero => intro p a; exact Nat.le_refl _
                          | succ k' ihk =>
                            intro p a; rw [ndParseDecU64Loop]; dsimp only
                            split
                            · exact Nat.le_refl _
                            · split
                              · exact Nat.le_trans (Nat.le_succ p) (ihk _ _)
                              · exact Nat.le_refl _
                        cases r2 with
                        | zero => omega
                        | succ r2' =>
                          rw [ndParseDecU64Loop]
                          simp only [hE, hD, Bool.false_eq_true, ↓reduceIte]
                          exact ih r2' (pos0 + 1) _ (by omega) hStop
                rcases hL17 : ndParseDecU64Loop bs lineEnd 17 (s + 8 + 1) (ndByteAt bs (s + 8) - 0x30).toUInt64 with ⟨acc17, p17⟩
                rw [hL17] at hB; dsimp only at hB
                cases hMore : (Nat.blt p17 lineEnd && ndIsDigit (ndByteAt bs p17)) with
                | true => simp only [hMore, ↓reduceIte] at hB; cases hB
                | false =>
                  simp only [hMore, Bool.false_eq_true, ↓reduceIte] at hB
                  cases hB
                  have hStop17 : p1 < lineEnd → ndIsDigit (ndByteAt bs p1) = false := hBProps.2.2.2.2.2.2
                  have hResEq := hSame 17 9 (s + 8 + 1) (ndByteAt bs (s + 8) - 0x30).toUInt64
                    (by rw [hL17]; dsimp only; omega) (by rw [hL17]; exact hStop17)
                  rw [hL17] at hResEq; exact hResEq
              rw [hTailEq]; dsimp only
              have hDone : (Nat.ble lineEnd p1 || !ndIsDigit (ndByteAt bs p1)) = true := by
                cases hE : Nat.ble lineEnd p1 with
                | true => rfl
                | false => simp [hBProps.2.2.2.2.2.2 (ndNatBle_false hE)]
              simp only [hDone, ↓reduceIte]
          unfold ndParseJsonU32
          rw [hJson10]; dsimp only
          have hNotGe : Nat.ble ndTwoPow32 bv.toNat = false := by
            unfold ndTwoPow32
            cases hb : Nat.ble 4294967296 bv.toNat with
            | false => rfl
            | true => have := ndNatBle_true hb; omega
          simp only [hNotGe, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          have hU32Eq : UInt32.ofNat bv.toNat = bv.toUInt32 := rfl
          rw [hU32Eq]
        -- Prove `ndScanMemberKey` at `p1 + 1` yields `.kIe` at `p1 + 6`
        have hKey2 : ndScanMemberKey bs lineEnd (p1 + 1) = (true, .kIe, p1 + 6) := by
          unfold ndScanMemberKey ndScanMemberKeyGo
          rw [ndSkipWs_nonWs (by omega) (by rw [hc1e]; decide)]
          have hBle1 : Nat.ble lineEnd (p1 + 1) = false := by
            cases hb : Nat.ble lineEnd (p1 + 1) with | false => rfl | true => have := ndNatBle_true hb; omega
          simp only [hBle1, hc1e, show ((0x22 : UInt8) != (0x22 : UInt8)) = false by decide,
            Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          have hRem2 : lineEnd - (p1 + 1 + 1) = (lineEnd - (p1 + 5)) + 3 := by omega
          rw [hRem2]
          have hScanIe : ndScanSimpleStrLoop bs lineEnd ((lineEnd - (p1 + 5)) + 3) (p1 + 1 + 1) = (1, p1 + 4) := by
            have hlt2 : Nat.ble lineEnd (p1 + 2) = false := by
              cases hb : Nat.ble lineEnd (p1 + 2) with | false => rfl | true => have := ndNatBle_true hb; omega
            have hlt3 : Nat.ble lineEnd (p1 + 3) = false := by
              cases hb : Nat.ble lineEnd (p1 + 3) with | false => rfl | true => have := ndNatBle_true hb; omega
            have hlt4 : Nat.ble lineEnd (p1 + 4) = false := by
              cases hb : Nat.ble lineEnd (p1 + 4) with | false => rfl | true => have := ndNatBle_true hb; omega
            have hEq2 : p1 + 1 + 1 = p1 + 2 := by omega
            rw [hEq2]
            unfold ndScanSimpleStrLoop; simp only [hlt2, hc2e, Bool.false_eq_true, ↓reduceIte,
              show Nat.blt (0x69 : UInt8).toNat 0x80 = true by decide,
              show ((0x69 : UInt8) == (0x22 : UInt8)) = false by decide,
              show ((0x69 : UInt8) == (0x5C : UInt8)) = false by decide,
              show Nat.blt (0x69 : UInt8).toNat 0x20 = false by decide]
            unfold ndScanSimpleStrLoop; simp only [hlt3, hc3e, Bool.false_eq_true, ↓reduceIte,
              show Nat.blt (0x65 : UInt8).toNat 0x80 = true by decide,
              show ((0x65 : UInt8) == (0x22 : UInt8)) = false by decide,
              show ((0x65 : UInt8) == (0x5C : UInt8)) = false by decide,
              show Nat.blt (0x65 : UInt8).toNat 0x20 = false by decide]
            unfold ndScanSimpleStrLoop; simp only [hlt4, hc4e, Bool.false_eq_true, ↓reduceIte,
              show Nat.blt (0x22 : UInt8).toNat 0x80 = true by decide,
              show ((0x22 : UInt8) == (0x22 : UInt8)) = true by decide]
          rw [hScanIe]; dsimp only
          have hCls : ndClassifyKeySlice bs (p1 + 1 + 1) (p1 + 4 - (p1 + 1 + 1)) = .kIe := by
            have hEq2 : p1 + 1 + 1 = p1 + 2 := by omega
            have hLen : p1 + 4 - (p1 + 2) = 2 := by omega
            have hP3 : p1 + 2 + 1 = p1 + 3 := by omega
            rw [hEq2, hLen]
            unfold ndClassifyKeySlice ndClassifyKeySliceGo ndClassifyKeyI
            simp only [hc2e, hP3, hc3e,
              show Nat.beq 2 0 = false by decide,
              show ((0x69 : UInt8) == (0x69 : UInt8)) = true by decide,
              show Nat.beq 2 1 = false by decide,
              show Nat.beq 2 2 = true by decide,
              show ((0x65 : UInt8) == (0x65 : UInt8)) = true by decide,
              Bool.false_eq_true, ↓reduceIte]
          rw [hCls]
          rw [ndSkipWs_nonWs (by omega) (by rw [hc5e]; decide)]
          have hBlt5 : Nat.blt (p1 + 4 + 1) lineEnd = true := by unfold Nat.blt; exact Nat.ble_eq_true_of_le (by omega)
          have hEq5 : p1 + 4 + 1 = p1 + 5 := by omega
          rw [hEq5] at hBlt5 ⊢
          simp only [hBlt5, hc5e, show ((0x3A : UInt8) == (0x3A : UInt8)) = true by decide,
            show ((1 : UInt8) == (1 : UInt8)) = true by decide, Bool.and_self, ↓reduceIte]
        -- Assemble `ndScanGeneralLine`!
        unfold ndScanGeneralLine ndScanGeneralLineGo
        rw [ndSkipWs_nonWs (by omega) (by rw [hLead.2.1]; decide)]
        have hBleS : Nat.ble lineEnd s = false := by
          cases hb : Nat.ble lineEnd s with | false => rfl | true => have := ndNatBle_true hb; omega
        simp only [hBleS, hLead.2.1, show ((0x7B : UInt8) != (0x7B : UInt8)) = false by decide,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte, hKey1]
        have hIsExpr : ndIsExprPayloadKey .kBvar = true := by decide
        have hNotOthers :
            (NdKey.kBvar == .kMeta) = false ∧ (NdKey.kBvar == .kDef) = false ∧
            (NdKey.kBvar == .kThm) = false ∧ (NdKey.kBvar == .kOpaque) = false ∧
            (NdKey.kBvar == .kAxiom) = false ∧ (NdKey.kBvar == .kQuot) = false ∧
            (NdKey.kBvar == .kInductive) = false ∧ (NdKey.kBvar == .kIn) = false ∧
            (NdKey.kBvar == .kIl) = false ∧ (NdKey.kBvar == .kIe) = false ∧
            ndIsNamePayloadKey .kBvar = false ∧ ndIsLevelPayloadKey .kBvar = false := by decide
        simp only [hNotOthers.1, hNotOthers.2.1, hNotOthers.2.2.1, hNotOthers.2.2.2.1,
          hNotOthers.2.2.2.2.1, hNotOthers.2.2.2.2.2.1, hNotOthers.2.2.2.2.2.2.1,
          hNotOthers.2.2.2.2.2.2.2.1, hNotOthers.2.2.2.2.2.2.2.2.1,
          hNotOthers.2.2.2.2.2.2.2.2.2.1, hNotOthers.2.2.2.2.2.2.2.2.2.2.1,
          hNotOthers.2.2.2.2.2.2.2.2.2.2.2, hIsExpr, Bool.false_eq_true, ↓reduceIte]
        have hPay : ndParseExprPayload bs lineEnd (s + 8) .kBvar = (true, .bvar bv.toUInt32, p1) := by
          unfold ndParseExprPayload
          simp only [show (NdKey.kBvar == .kApp) = false by decide,
            show (NdKey.kBvar == .kLam) = false by decide,
            show (NdKey.kBvar == .kForallE) = false by decide,
            show (NdKey.kBvar == .kConst) = false by decide,
            show (NdKey.kBvar == .kBvar) = true by decide,
            Bool.false_eq_true, ↓reduceIte]
          rw [ndSkipWs_nonWs (by omega) hB0NotWs, hBvU32]
        rw [hPay]; dsimp only
        have hSep : ndNextObjSep bs lineEnd p1 = (1, p1 + 1) := by
          unfold ndNextObjSep
          rw [ndSkipWs_nonWs (by omega) (by rw [hc0e]; decide)]
          have hBleP1 : Nat.ble lineEnd p1 = false := by
            cases hb : Nat.ble lineEnd p1 with | false => rfl | true => have := ndNatBle_true hb; omega
          simp only [hBleP1, hc0e, show ((0x2C : UInt8) == (0x2C : UInt8)) = true by decide,
            Bool.false_eq_true, ↓reduceIte]
        rw [hSep]; dsimp only
        simp only [show ((1 : UInt8) != (1 : UInt8)) = false by decide, Bool.false_eq_true, ↓reduceIte, hKey2]
        simp only [show (NdKey.kIe != .kIe) = false by decide, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        rw [ndSkipWs_nonWs (by omega) hId0NotWs, ndParseCanonU64_eq_jsonNat hId]; dsimp only
        have hFin : ndFinishLineClose bs lineEnd p2 = true := by
          unfold ndFinishLineClose
          rw [ndSkipWs_nonWs (by omega) (by rw [hCl]; decide)]
          have hBleP2 : Nat.ble lineEnd p2 = false := by
            cases hb : Nat.ble lineEnd p2 with | false => rfl | true => have := ndNatBle_true hb; omega
          simp only [hBleP2, hCl, show ((0x7D : UInt8) != (0x7D : UInt8)) = false by decide,
            Bool.or_false, Bool.false_eq_true, ↓reduceIte, hP2Eq, ndSkipWs_at_end]
          exact Nat.beq_refl lineEnd
        simp only [hFin, Bool.and_self, ↓reduceIte]

end Ix.ConIx.Ndjson
