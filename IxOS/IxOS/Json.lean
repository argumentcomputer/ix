import IxOS.Fs
import IxOS.Util.Common

/-!
# `IxOS.Json` — Pure-Ix, Zero-`NatLib`, `IxCC`-Compilable RFC 8259 JSON Codec

Provides a strict, total, terminating RFC 8259 JSON AST, structural equality, string
escaping/unescaping (including `\uXXXX` and UTF-16 surrogate pairs), linear-time serializer,
depth-bounded parser (`maxJsonDepth := 32`), and ergonomic query helpers for IxOS SIPs
(including `IxAgent`).

## Design & `IxCC` Compilation Properties
- **Zero `NatLib`:** Every runtime comparison, arithmetic operation, list traversal, and UTF-8
  string construction uses branchless `IxOS.Fs.{u8Eq, u64Eq, u64Lt}`, `IxOS.Util.{revAcc,
  bytesEq, u64ToDecBytes}`, and structural recursion over `List UInt8`, `JsonFuel`, and
  `JsonVal`. Zero `Nat.beq`, `Nat.blt`, `List.length`, `String.length`, or `String.fromUTF8!`.
- **Flat `UInt64` call graph (`NatCells.Box`):** Uses non-Nat-shaped 2-constructor structural
  fuel (`JsonFuel`) for nesting depth and direct structural list budgets for array/object loops,
  avoiding 4+ hop nested `UInt64` parameter chains.
- **Full UTF-8 preservation with erased proof:** `utf8StrOfBytes` validates/sanitizes all 1-,
  2-, 3-, and 4-byte RFC 3629 UTF-8 sequences using pure `UInt8`/`UInt64` checks and attaches
  an erased `ByteArray.IsValidUTF8` proof (wrapped in `Step2` for compact `IxCC` codegen).
- **Strict RFC 8259 parser:** Rejects leading zeros (`01`), dangling decimals (`1.`), incomplete
  exponents (`1e+`), integers `≥ 2^63`, unescaped control bytes `< 0x20`, unterminated strings,
  unknown/truncated escapes, lone UTF-16 surrogates, trailing commas, missing colons,
  non-string or duplicate object keys, nesting depth `> 32`, and trailing non-whitespace bytes.
  Floating-point/exponent syntax (e.g. `0.7`, `1e5`) is strictly validated per RFC 8259 while
  retaining the signed integer magnitude (`jInt isNeg mag`).
-/

set_option autoImplicit false

namespace IxOS.Json

open IxOS.Fs
open IxOS.Util
open IxOS.Stream

/-! ## 1. JSON AST & Non-Nat-Shaped Structural Depth Fuel -/

/-- RFC 8259 JSON value AST. Numbers store `(isNeg, mag)` with `mag < 2^63` so every scalar
fits in an unboxed `IxCC` immediate word. -/
inductive JsonVal where
  | jNull
  | jBool (b : Bool)
  | jInt  (isNeg : Bool) (mag : UInt64)
  | jStr  (s : String)
  | jArr  (items : List JsonVal)
  | jObj  (fields : List (String × JsonVal))
  deriving Repr

/-- Maximum permitted container nesting depth (`[` / `{`). -/
def maxJsonDepth : UInt64 := 32

/-- Non-Nat-shaped 2-constructor structural depth fuel (the dummy `UInt64` field prevents `IxCC`
from recognizing `JsonFuel` as `Nat` and lowering `match` to `natPred`). -/
inductive JsonFuel where
  | stop
  | step (dummy : UInt64) (next : JsonFuel)

private def fuel4 (t : JsonFuel) : JsonFuel :=
  .step 0 (.step 0 (.step 0 (.step 0 t)))

private def fuel16 (t : JsonFuel) : JsonFuel :=
  fuel4 (fuel4 (fuel4 (fuel4 t)))

/-- Structural fuel granting exactly `maxJsonDepth` (`32`) levels of container nesting. -/
def jsonFuel32 : JsonFuel :=
  fuel16 (fuel16 .stop)

/-! ## 2. Branchless Primitives, Structural Equality & Zero-`NatLib` UTF-8 Strings -/

/-- Branchless `Bool` equality (zero typeclass lowering). -/
def boolEq : Bool → Bool → Bool
  | true, true   => true
  | false, false => true
  | _, _         => false

/-- Extract raw UTF-8 bytes of a `String` as `List UInt8` (zero `NatLib`). -/
def bytesOfStr (s : String) : List UInt8 :=
  s.toByteArray.data.toList

/-- Branchless `String` equality via `IxOS.Util.bytesEq` (zero `NatLib`). -/
def strEq (a b : String) : Bool :=
  bytesEq (bytesOfStr a) (bytesOfStr b)

mutual
  /-- Structural equality on `JsonVal` (zero `NatLib`). -/
  def JsonVal.eq : JsonVal → JsonVal → Bool
    | .jNull, .jNull => true
    | .jBool x, .jBool y => boolEq x y
    | .jInt nx mx, .jInt ny my => boolEq nx ny && u64Eq mx my
    | .jStr x, .jStr y => strEq x y
    | .jArr xs, .jArr ys => jsonArrEq xs ys
    | .jObj xs, .jObj ys => jsonObjEq xs ys
    | _, _ => false

  /-- Element-wise structural equality on `List JsonVal`. -/
  def jsonArrEq : List JsonVal → List JsonVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => if JsonVal.eq x y then jsonArrEq xs ys else false
    | _, _ => false

  /-- Field-wise structural equality on `List (String × JsonVal)`. -/
  def jsonObjEq : List (String × JsonVal) → List (String × JsonVal) → Bool
    | [], [] => true
    | (kx, vx) :: xs, (ky, vy) :: ys =>
      if strEq kx ky && JsonVal.eq vx vy then jsonObjEq xs ys else false
    | _, _ => false
end

/-! ### Full RFC 3629 UTF-8 Sanitizer & Erased `ByteArray.IsValidUTF8` Proof -/

/-- Check UTF-8 continuation byte `0x80..0xBF` (`128..191`). -/
def isUtf8Cont (b : UInt8) : Bool :=
  u64Lt 127 b.toUInt64 && u64Lt b.toUInt64 192

/-- Check UTF-8 2-byte lead `0xC2..0xDF` (`194..223`). -/
def isUtf8Lead2 (b : UInt8) : Bool :=
  u64Lt 193 b.toUInt64 && u64Lt b.toUInt64 224

/-- Check valid 3-byte RFC 3629 UTF-8 sequence (excludes overlongs and UTF-16 surrogates). -/
def isUtf8Valid3 (b0 b1 b2 : UInt8) : Bool :=
  if !isUtf8Cont b2 then false
  else if u8Eq b0 224 then u64Lt 159 b1.toUInt64 && u64Lt b1.toUInt64 192
  else if u8Eq b0 237 then u64Lt 127 b1.toUInt64 && u64Lt b1.toUInt64 160
  else (u64Lt 224 b0.toUInt64 && u64Lt b0.toUInt64 240) && isUtf8Cont b1

/-- Check valid 4-byte RFC 3629 UTF-8 sequence (`U+10000..U+10FFFF`). -/
def isUtf8Valid4 (b0 b1 b2 b3 : UInt8) : Bool :=
  if !(isUtf8Cont b2 && isUtf8Cont b3) then false
  else if u8Eq b0 240 then u64Lt 143 b1.toUInt64 && u64Lt b1.toUInt64 192
  else if u8Eq b0 244 then u64Lt 127 b1.toUInt64 && u64Lt b1.toUInt64 144
  else (u64Lt 240 b0.toUInt64 && u64Lt b0.toUInt64 244) && isUtf8Cont b1

/-- Check if `b0 :: rest` starts with a valid 2-byte RFC 3629 UTF-8 sequence. -/
def isUtf8Seq2 (b0 : UInt8) : List UInt8 → Bool
  | b1 :: _ => isUtf8Lead2 b0 && isUtf8Cont b1
  | _ => false

/-- Check if `b0 :: rest` starts with a valid 3-byte RFC 3629 UTF-8 sequence. -/
def isUtf8Seq3 (b0 : UInt8) : List UInt8 → Bool
  | b1 :: b2 :: _ => isUtf8Valid3 b0 b1 b2
  | _ => false

/-- Check if `b0 :: rest` starts with a valid 4-byte RFC 3629 UTF-8 sequence. -/
def isUtf8Seq4 (b0 : UInt8) : List UInt8 → Bool
  | b1 :: b2 :: b3 :: _ => isUtf8Valid4 b0 b1 b2 b3
  | _ => false

/-- Tail-recursive RFC 3629 UTF-8 sanitizer accumulating reversed bytes: preserves all valid
1-, 2-, 3-, and 4-byte UTF-8 sequences verbatim and replaces any invalid byte with `'?'` (63). -/
def sanitizeUtf8Rev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b0 :: rest =>
    if u64Lt b0.toUInt64 128 then
      sanitizeUtf8Rev (b0 :: acc) rest
    else if isUtf8Seq2 b0 rest then
      match rest with
      | b1 :: r1 => sanitizeUtf8Rev (b1 :: b0 :: acc) r1
      | [] => acc
    else if isUtf8Seq3 b0 rest then
      match rest with
      | b1 :: b2 :: r2 => sanitizeUtf8Rev (b2 :: b1 :: b0 :: acc) r2
      | _ => acc
    else if isUtf8Seq4 b0 rest then
      match rest with
      | b1 :: b2 :: b3 :: r3 => sanitizeUtf8Rev (b3 :: b2 :: b1 :: b0 :: acc) r3
      | _ => acc
    else
      sanitizeUtf8Rev (63 :: acc) rest

/-- Full RFC 3629 UTF-8 sanitizer (preserves all valid Unicode verbatim, replaces invalid bytes
with `'?'`). Zero `NatLib`. -/
def sanitizeUtf8 (bs : List UInt8) : List UInt8 :=
  revAcc [] (sanitizeUtf8Rev [] bs)

/-! #### Erased Proof That `sanitizeUtf8 bs` Always Satisfies `ByteArray.IsValidUTF8` -/

private theorem u8_u64Lt_iff (b : UInt8) (k : UInt64) (hk : k.toNat < 2 ^ 63) :
    u64Lt b.toUInt64 k = true ↔ b.toNat < k.toNat := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have h64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  rw [u64Lt_eq_decide (by omega) hk, h64]
  simp

private theorem u64Lt_u8_iff (k : UInt64) (b : UInt8) (hk : k.toNat < 2 ^ 63) :
    u64Lt k b.toUInt64 = true ↔ k.toNat < b.toNat := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have h64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  rw [u64Lt_eq_decide hk (by omega), h64]
  simp

private theorem isUtf8Cont_spec {b : UInt8} (h : isUtf8Cont b = true) :
    128 ≤ b.toNat ∧ b.toNat ≤ 191 := by
  unfold isUtf8Cont at h
  simp only [Bool.and_eq_true] at h
  have h1 := (u64Lt_u8_iff 127 b (by decide)).mp h.1
  have h2 := (u8_u64Lt_iff b 192 (by decide)).mp h.2
  have h127 : (127 : UInt64).toNat = 127 := rfl
  have h192 : (192 : UInt64).toNat = 192 := rfl
  omega

private theorem isUtf8Lead2_spec {b : UInt8} (h : isUtf8Lead2 b = true) :
    194 ≤ b.toNat ∧ b.toNat ≤ 223 := by
  unfold isUtf8Lead2 at h
  simp only [Bool.and_eq_true] at h
  have h1 := (u64Lt_u8_iff 193 b (by decide)).mp h.1
  have h2 := (u8_u64Lt_iff b 224 (by decide)).mp h.2
  have h193 : (193 : UInt64).toNat = 193 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  omega

private theorem utf8EncodeChar_1 {b : UInt8} (hb : b.toNat < 128) :
    String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  have hval : Nat.isValidChar b.toNat := Or.inl (by omega)
  have hch : (Char.ofNat b.toNat).val.toNat = b.toNat := by
    simp [Char.ofNat, hval, Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [hch]
  have hle : b.toNat ≤ 127 := by omega
  simp only [hle, ↓reduceIte, UInt8.ofNat_toNat]

private theorem utf8EncodeChar_2 {b0 b1 : UInt8}
    (h0 : 194 ≤ b0.toNat ∧ b0.toNat ≤ 223) (h1 : 128 ≤ b1.toNat ∧ b1.toNat ≤ 191) :
    String.utf8EncodeChar (Char.ofNat ((b0.toNat - 192) * 64 + (b1.toNat - 128))) = [b0, b1] := by
  let v := (b0.toNat - 192) * 64 + (b1.toNat - 128)
  have hv : v = (b0.toNat - 192) * 64 + (b1.toNat - 128) := rfl
  have hval : Nat.isValidChar v := Or.inl (by omega)
  have hch : (Char.ofNat v).val.toNat = v := by simp [Char.ofNat, hval, Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [← hv, hch]
  have hnot1 : ¬ v ≤ 127 := by omega
  have hle2 : v ≤ 2047 := by omega
  simp only [hnot1, ↓reduceIte, hle2]
  have e0 : v / 64 % 32 + 192 = b0.toNat := by omega
  have e1 : v % 64 + 128 = b1.toNat := by omega
  rw [e0, e1, UInt8.ofNat_toNat, UInt8.ofNat_toNat]

private theorem isUtf8Valid3_spec {b0 b1 b2 : UInt8} (h : isUtf8Valid3 b0 b1 b2 = true) :
    let v := (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)
    224 ≤ b0.toNat ∧ b0.toNat ≤ 239 ∧
    128 ≤ b1.toNat ∧ b1.toNat ≤ 191 ∧
    128 ≤ b2.toNat ∧ b2.toNat ≤ 191 ∧
    2048 ≤ v ∧ v ≤ 65535 ∧ Nat.isValidChar v := by
  unfold isUtf8Valid3 at h
  cases hc2 : isUtf8Cont b2
  · simp [hc2] at h
  · simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hb2 := isUtf8Cont_spec hc2
    cases h224 : u8Eq b0 224
    · simp only [h224, Bool.false_eq_true, ↓reduceIte] at h
      cases h237 : u8Eq b0 237
      · simp only [h237, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        have hb0ne237 : b0.toNat ≠ 237 := by
          intro heq
          have heqb : b0 = 237 := UInt8.toNat_inj.mp heq
          rw [u8Eq_eq_decide] at h237
          simp [heqb] at h237
        have hlo := (u64Lt_u8_iff 224 b0 (by decide)).mp h.1.1
        have hhi := (u8_u64Lt_iff b0 240 (by decide)).mp h.1.2
        have hb1 := isUtf8Cont_spec h.2
        have h224c : (224 : UInt64).toNat = 224 := rfl
        have h240c : (240 : UInt64).toNat = 240 := rfl
        have hvc : Nat.isValidChar ((b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)) := by
          by_cases hlt : b0.toNat < 237
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, by omega⟩
        refine ⟨by omega, by omega, hb1.1, hb1.2, hb2.1, hb2.2, by omega, by omega, hvc⟩
      · simp only [h237, ↓reduceIte, Bool.and_eq_true] at h
        have hb0 : b0.toNat = 237 := by
          rw [u8Eq_eq_decide] at h237
          have heq : b0 = 237 := of_decide_eq_true h237
          subst heq; rfl
        have h1 := (u64Lt_u8_iff 127 b1 (by decide)).mp h.1
        have h2 := (u8_u64Lt_iff b1 160 (by decide)).mp h.2
        have h127 : (127 : UInt64).toNat = 127 := rfl
        have h160 : (160 : UInt64).toNat = 160 := rfl
        refine ⟨by omega, by omega, by omega, by omega, hb2.1, hb2.2, by omega, by omega, Or.inl (by omega)⟩
    · simp only [h224, ↓reduceIte, Bool.and_eq_true] at h
      have hb0 : b0.toNat = 224 := by
        rw [u8Eq_eq_decide] at h224
        have heq : b0 = 224 := of_decide_eq_true h224
        subst heq; rfl
      have h1 := (u64Lt_u8_iff 159 b1 (by decide)).mp h.1
      have h2 := (u8_u64Lt_iff b1 192 (by decide)).mp h.2
      have h159 : (159 : UInt64).toNat = 159 := rfl
      have h192 : (192 : UInt64).toNat = 192 := rfl
      refine ⟨by omega, by omega, by omega, by omega, hb2.1, hb2.2, by omega, by omega, Or.inl (by omega)⟩

private theorem utf8EncodeChar_3 {b0 b1 b2 : UInt8} (h : isUtf8Valid3 b0 b1 b2 = true) :
    String.utf8EncodeChar (Char.ofNat ((b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128))) =
      [b0, b1, b2] := by
  have hs := isUtf8Valid3_spec h
  let v := (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)
  have hv : v = (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128) := rfl
  have hval : Nat.isValidChar v := hs.2.2.2.2.2.2.2.2
  have hch : (Char.ofNat v).val.toNat = v := by simp [Char.ofNat, hval, Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [← hv, hch]
  have hn1 : ¬ v ≤ 127 := by omega
  have hn2 : ¬ v ≤ 2047 := by omega
  have h3 : v ≤ 65535 := hs.2.2.2.2.2.2.2.1
  simp only [hn1, hn2, h3, ↓reduceIte]
  have e0 : v / 4096 % 16 + 224 = b0.toNat := by omega
  have e1 : v / 64 % 64 + 128 = b1.toNat := by omega
  have e2 : v % 64 + 128 = b2.toNat := by omega
  rw [e0, e1, e2, UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat]

private theorem isUtf8Valid4_spec {b0 b1 b2 b3 : UInt8} (h : isUtf8Valid4 b0 b1 b2 b3 = true) :
    let v := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64 + (b3.toNat - 128)
    240 ≤ b0.toNat ∧ b0.toNat ≤ 244 ∧
    128 ≤ b1.toNat ∧ b1.toNat ≤ 191 ∧
    128 ≤ b2.toNat ∧ b2.toNat ≤ 191 ∧
    128 ≤ b3.toNat ∧ b3.toNat ≤ 191 ∧
    65536 ≤ v ∧ v < 1114112 ∧ Nat.isValidChar v := by
  unfold isUtf8Valid4 at h
  cases hc2 : isUtf8Cont b2 <;> cases hc3 : isUtf8Cont b3
  · simp [hc2, hc3] at h
  · simp [hc2, hc3] at h
  · simp [hc2, hc3] at h
  · simp only [hc2, hc3, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hb2 := isUtf8Cont_spec hc2
    have hb3 := isUtf8Cont_spec hc3
    cases h240 : u8Eq b0 240
    · simp only [h240, Bool.false_eq_true, ↓reduceIte] at h
      cases h244 : u8Eq b0 244
      · simp only [h244, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        have hlo := (u64Lt_u8_iff 240 b0 (by decide)).mp h.1.1
        have hhi := (u8_u64Lt_iff b0 244 (by decide)).mp h.1.2
        have hb1 := isUtf8Cont_spec h.2
        have h240c : (240 : UInt64).toNat = 240 := rfl
        have h244c : (244 : UInt64).toNat = 244 := rfl
        refine ⟨by omega, by omega, hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2,
          by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
      · simp only [h244, ↓reduceIte, Bool.and_eq_true] at h
        have hb0 : b0.toNat = 244 := by
          rw [u8Eq_eq_decide] at h244
          have heq : b0 = 244 := of_decide_eq_true h244
          subst heq; rfl
        have h1 := (u64Lt_u8_iff 127 b1 (by decide)).mp h.1
        have h2 := (u8_u64Lt_iff b1 144 (by decide)).mp h.2
        have h127 : (127 : UInt64).toNat = 127 := rfl
        have h144 : (144 : UInt64).toNat = 144 := rfl
        refine ⟨by omega, by omega, by omega, by omega, hb2.1, hb2.2, hb3.1, hb3.2,
          by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
    · simp only [h240, ↓reduceIte, Bool.and_eq_true] at h
      have hb0 : b0.toNat = 240 := by
        rw [u8Eq_eq_decide] at h240
        have heq : b0 = 240 := of_decide_eq_true h240
        subst heq; rfl
      have h1 := (u64Lt_u8_iff 143 b1 (by decide)).mp h.1
      have h2 := (u8_u64Lt_iff b1 192 (by decide)).mp h.2
      have h143 : (143 : UInt64).toNat = 143 := rfl
      have h192 : (192 : UInt64).toNat = 192 := rfl
      refine ⟨by omega, by omega, by omega, by omega, hb2.1, hb2.2, hb3.1, hb3.2,
        by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩

private theorem utf8EncodeChar_4 {b0 b1 b2 b3 : UInt8} (h : isUtf8Valid4 b0 b1 b2 b3 = true) :
    String.utf8EncodeChar (Char.ofNat
      ((b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64 + (b3.toNat - 128))) =
      [b0, b1, b2, b3] := by
  have hs := isUtf8Valid4_spec h
  let v := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64 + (b3.toNat - 128)
  have hv : v = (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64 + (b3.toNat - 128) := rfl
  have hval : Nat.isValidChar v := hs.2.2.2.2.2.2.2.2.2.2
  have hch : (Char.ofNat v).val.toNat = v := by simp [Char.ofNat, hval, Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [← hv, hch]
  have hn1 : ¬ v ≤ 127 := by omega
  have hn2 : ¬ v ≤ 2047 := by omega
  have hn3 : ¬ v ≤ 65535 := by omega
  simp only [hn1, hn2, hn3, ↓reduceIte]
  have e0 : v / 262144 % 8 + 240 = b0.toNat := by omega
  have e1 : v / 4096 % 64 + 128 = b1.toNat := by omega
  have e2 : v / 64 % 64 + 128 = b2.toNat := by omega
  have e3 : v % 64 + 128 = b3.toNat := by omega
  rw [e0, e1, e2, e3, UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat]

private def sanitizeUtf8Chars : List UInt8 → List Char
  | [] => []
  | b0 :: rest =>
    if u64Lt b0.toUInt64 128 then
      Char.ofNat b0.toNat :: sanitizeUtf8Chars rest
    else if isUtf8Seq2 b0 rest then
      match rest with
      | b1 :: r1 =>
        Char.ofNat ((b0.toNat - 192) * 64 + (b1.toNat - 128)) :: sanitizeUtf8Chars r1
      | [] => []
    else if isUtf8Seq3 b0 rest then
      match rest with
      | b1 :: b2 :: r2 =>
        Char.ofNat ((b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)) ::
          sanitizeUtf8Chars r2
      | _ => []
    else if isUtf8Seq4 b0 rest then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        Char.ofNat ((b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 +
          (b2.toNat - 128) * 64 + (b3.toNat - 128)) :: sanitizeUtf8Chars r3
      | _ => []
    else
      Char.ofNat 63 :: sanitizeUtf8Chars rest

private theorem sanitizeUtf8Rev_eq_chars (acc bs : List UInt8) :
    sanitizeUtf8Rev acc bs = (List.flatMap String.utf8EncodeChar (sanitizeUtf8Chars bs)).reverse ++ acc := by
  fun_induction sanitizeUtf8Rev acc bs with
  | case1 acc =>
    simp [sanitizeUtf8Chars]
  | case2 acc b0 rest hlt ih =>
    have hb : b0.toNat < 128 := (u8_u64Lt_iff b0 128 (by decide)).mp hlt
    have hsc : sanitizeUtf8Chars (b0 :: rest) = Char.ofNat b0.toNat :: sanitizeUtf8Chars rest := by
      conv => lhs; unfold sanitizeUtf8Chars
      simp [hlt]
    rw [ih, hsc]
    simp [utf8EncodeChar_1 hb]
  | case3 acc b0 hnot1 b1 r1 hseq2 ih =>
    have h2 : isUtf8Lead2 b0 = true ∧ isUtf8Cont b1 = true := by
      simpa [isUtf8Seq2, Bool.and_eq_true] using hseq2
    have h0 := isUtf8Lead2_spec h2.1
    have h1 := isUtf8Cont_spec h2.2
    rw [ih, sanitizeUtf8Chars]
    simp [hnot1, hseq2, utf8EncodeChar_2 h0 h1]
  | case4 acc b0 hnot1 hseq2 =>
    simp [isUtf8Seq2] at hseq2
  | case5 acc b0 hnot1 b1 b2 r2 hnot2 hseq3 ih =>
    have hv3 : isUtf8Valid3 b0 b1 b2 = true := by simpa [isUtf8Seq3] using hseq3
    rw [ih, sanitizeUtf8Chars]
    simp [hnot1, hnot2, hseq3, utf8EncodeChar_3 hv3]
  | case6 acc b0 rest hnot1 hnot2 hseq3 hnot =>
    cases rest with
    | nil => simp [isUtf8Seq3] at hseq3
    | cons x xs =>
      cases xs with
      | nil => simp [isUtf8Seq3] at hseq3
      | cons y ys => exact absurd rfl (hnot x y ys)
  | case7 acc b0 hnot1 b1 b2 b3 r3 hnot2 hnot3 hseq4 ih =>
    have hv4 : isUtf8Valid4 b0 b1 b2 b3 = true := by simpa [isUtf8Seq4] using hseq4
    rw [ih, sanitizeUtf8Chars]
    simp [hnot1, hnot2, hnot3, hseq4, utf8EncodeChar_4 hv4]
  | case8 acc b0 rest hnot1 hnot2 hnot3 hseq4 hnot =>
    cases rest with
    | nil => simp [isUtf8Seq4] at hseq4
    | cons x xs =>
      cases xs with
      | nil => simp [isUtf8Seq4] at hseq4
      | cons y ys =>
        cases ys with
        | nil => simp [isUtf8Seq4] at hseq4
        | cons z zs => exact absurd rfl (hnot x y z zs)
  | case9 acc b0 rest hnot1 hnot2 hnot3 hnot4 ih =>
    have h63 : String.utf8EncodeChar (Char.ofNat 63) = [63] := utf8EncodeChar_1 (b := 63) (by decide)
    have hsc : sanitizeUtf8Chars (b0 :: rest) = Char.ofNat 63 :: sanitizeUtf8Chars rest := by
      conv => lhs; unfold sanitizeUtf8Chars
      simp [hnot1, hnot2, hnot3, hnot4]
    rw [ih, hsc]
    simp [h63]

private theorem sanitizeUtf8_isValidUTF8 (bs : List UInt8) :
    (ByteArray.mk (sanitizeUtf8 bs).toArray).IsValidUTF8 := by
  refine ByteArray.IsValidUTF8.intro (sanitizeUtf8Chars bs) ?_
  unfold List.utf8Encode sanitizeUtf8
  rw [revAcc_eq, sanitizeUtf8Rev_eq_chars]
  simp

private inductive Step2 where
  | stop
  | go (dummy : UInt64) (next : Step2)

private def utf8StrOfBytesGo (f : Step2) (bs : List UInt8) : String :=
  match f with
  | Step2.stop =>
    String.ofByteArray (ByteArray.mk (sanitizeUtf8 bs).toArray) (sanitizeUtf8_isValidUTF8 bs)
  | Step2.go _ s =>
    let r := utf8StrOfBytesGo s bs
    String.ofByteArray r.toByteArray r.isValidUTF8

/-- Construct a valid UTF-8 `String` from `List UInt8` preserving all valid 1-, 2-, 3-, and
4-byte UTF-8 sequences verbatim (invalid raw bytes map to `'?'`; erased `IsValidUTF8` proof,
zero `NatLib`, kept out-of-line for compact `IxCC` codegen). -/
def utf8StrOfBytes (bs : List UInt8) : String :=
  utf8StrOfBytesGo Step2.stop bs

/-! ## 3. RFC 8259 String Escaping & Unescaping (Zero `NatLib`) -/

/-- Lowercase ASCII hex digit for the low 4 bits of `nib` (`'0'..'9'`, `'a'..'f'`). -/
def hexDigitLower (nib : UInt64) : UInt8 :=
  let v := nib &&& 15
  if u64Lt v 10 then (48 : UInt8) + v.toUInt8
  else (87 : UInt8) + v.toUInt8

/-- Tail-recursive JSON string escaping into a reversed byte accumulator. -/
def escapeJsonStrRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: rest =>
    if u8Eq b 34 then escapeJsonStrRev (34 :: 92 :: acc) rest       -- \"
    else if u8Eq b 92 then escapeJsonStrRev (92 :: 92 :: acc) rest  -- \\
    else if u8Eq b 8 then escapeJsonStrRev (98 :: 92 :: acc) rest   -- \b
    else if u8Eq b 12 then escapeJsonStrRev (102 :: 92 :: acc) rest -- \f
    else if u8Eq b 10 then escapeJsonStrRev (110 :: 92 :: acc) rest -- \n
    else if u8Eq b 13 then escapeJsonStrRev (114 :: 92 :: acc) rest -- \r
    else if u8Eq b 9 then escapeJsonStrRev (116 :: 92 :: acc) rest  -- \t
    else if u64Lt b.toUInt64 32 then
      let hi := hexDigitLower (b.toUInt64 >>> 4)
      let lo := hexDigitLower (b.toUInt64 &&& 15)
      escapeJsonStrRev (lo :: hi :: 48 :: 48 :: 117 :: 92 :: acc) rest -- \u00XX
    else
      escapeJsonStrRev (b :: acc) rest

/-- Escape raw string bytes according to RFC 8259 (`\"`, `\\`, `\b`, `\f`, `\n`, `\r`, `\t`,
and remaining control bytes `< 0x20` as `\u00XX` lowercase hex). Zero `NatLib`. -/
def escapeJsonStrBytes (bs : List UInt8) : List UInt8 :=
  revAcc [] (escapeJsonStrRev [] bs)

/-- Decode one ASCII hex digit to `0..15`, or `255` on invalid byte (zero `NatLib`). -/
def hexValU8 (b : UInt8) : UInt8 :=
  let v := b.toUInt64
  if u64Lt 47 v && u64Lt v 58 then (v - 48).toUInt8
  else if u64Lt 64 v && u64Lt v 71 then (v - 55).toUInt8
  else if u64Lt 96 v && u64Lt v 103 then (v - 87).toUInt8
  else 255

/-- Decode 4 ASCII hex digits into a 16-bit code unit (`0..0xFFFF`). -/
def parseHex4 (h0 h1 h2 h3 : UInt8) : Option UInt64 :=
  let d0 := hexValU8 h0
  let d1 := hexValU8 h1
  let d2 := hexValU8 h2
  let d3 := hexValU8 h3
  if u8Eq d0 255 || u8Eq d1 255 || u8Eq d2 255 || u8Eq d3 255 then none
  else some ((d0.toUInt64 <<< 12) ||| (d1.toUInt64 <<< 8) ||| (d2.toUInt64 <<< 4) ||| d3.toUInt64)

/-- Tail-recursive RFC 8259 string unescaper accumulating reversed UTF-8 bytes.
Handles `\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`, `\uXXXX` (1-, 2-, 3-byte UTF-8 and
valid UTF-16 surrogate pairs to 4-byte UTF-8), rejecting unescaped control bytes `< 0x20`,
lone surrogates, and truncated/unknown escapes. -/
def unescapeJsonStrRev (acc : List UInt8) : List UInt8 → Option (List UInt8)
  | [] => some (revAcc [] acc)
  | b :: rest =>
    if u64Lt b.toUInt64 32 then none
    else if u8Eq b 92 then
      match rest with
      | [] => none
      | c :: more =>
        if u8Eq c 34 then unescapeJsonStrRev (34 :: acc) more       -- \"
        else if u8Eq c 92 then unescapeJsonStrRev (92 :: acc) more  -- \\
        else if u8Eq c 47 then unescapeJsonStrRev (47 :: acc) more  -- \/
        else if u8Eq c 98 then unescapeJsonStrRev (8 :: acc) more   -- \b
        else if u8Eq c 102 then unescapeJsonStrRev (12 :: acc) more -- \f
        else if u8Eq c 110 then unescapeJsonStrRev (10 :: acc) more -- \n
        else if u8Eq c 114 then unescapeJsonStrRev (13 :: acc) more -- \r
        else if u8Eq c 116 then unescapeJsonStrRev (9 :: acc) more  -- \t
        else if u8Eq c 117 then                                     -- \uXXXX
          match more with
          | h0 :: h1 :: h2 :: h3 :: after4 =>
            match parseHex4 h0 h1 h2 h3 with
            | none => none
            | some cp =>
              if u64Lt cp 128 then
                unescapeJsonStrRev (cp.toUInt8 :: acc) after4
              else if u64Lt cp 2048 then
                let u0 := ((0xC0 : UInt64) ||| (cp >>> 6)).toUInt8
                let u1 := ((0x80 : UInt64) ||| (cp &&& 0x3F)).toUInt8
                unescapeJsonStrRev (u1 :: u0 :: acc) after4
              else if u64Lt 0xD7FF cp && u64Lt cp 0xDC00 then
                -- High surrogate: must be followed immediately by `\uDC00..\uDFFF`
                match after4 with
                | s0 :: s1 :: l0 :: l1 :: l2 :: l3 :: afterPair =>
                  if u8Eq s0 92 && u8Eq s1 117 then
                    match parseHex4 l0 l1 l2 l3 with
                    | none => none
                    | some lo =>
                      if u64Lt 0xDBFF lo && u64Lt lo 0xE000 then
                        let u : UInt64 := (0x10000 : UInt64) + (((cp - 0xD800) <<< 10) ||| (lo - 0xDC00))
                        let u0 := ((0xF0 : UInt64) ||| (u >>> 18)).toUInt8
                        let u1 := ((0x80 : UInt64) ||| ((u >>> 12) &&& 0x3F)).toUInt8
                        let u2 := ((0x80 : UInt64) ||| ((u >>> 6) &&& 0x3F)).toUInt8
                        let u3 := ((0x80 : UInt64) ||| (u &&& 0x3F)).toUInt8
                        unescapeJsonStrRev (u3 :: u2 :: u1 :: u0 :: acc) afterPair
                      else none
                  else none
                | _ => none
              else if u64Lt 0xDBFF cp && u64Lt cp 0xE000 then
                -- Lone low surrogate rejected
                none
              else
                let u0 := ((0xE0 : UInt64) ||| (cp >>> 12)).toUInt8
                let u1 := ((0x80 : UInt64) ||| ((cp >>> 6) &&& 0x3F)).toUInt8
                let u2 := ((0x80 : UInt64) ||| (cp &&& 0x3F)).toUInt8
                unescapeJsonStrRev (u2 :: u1 :: u0 :: acc) after4
          | _ => none
        else none
    else
      unescapeJsonStrRev (b :: acc) rest

/-- Unescape RFC 8259 JSON string content bytes into raw UTF-8 bytes (zero `NatLib`). -/
def unescapeJsonStrBytes (bs : List UInt8) : Option (List UInt8) :=
  unescapeJsonStrRev [] bs

/-! ## 4. Linear-Time RFC 8259 Serializer (Zero `NatLib`) -/

mutual
  /-- Serialize a `JsonVal` into a reversed byte accumulator in linear time (zero `NatLib`). -/
  def encodeJsonRev (acc : List UInt8) : JsonVal → List UInt8
    | .jNull => 108 :: 108 :: 117 :: 110 :: acc
    | .jBool true => 101 :: 117 :: 114 :: 116 :: acc
    | .jBool false => 101 :: 115 :: 108 :: 97 :: 102 :: acc
    | .jInt isNeg mag =>
      let acc1 := if isNeg then 45 :: acc else acc
      revAcc acc1 (u64ToDecBytes mag)
    | .jStr s =>
      34 :: escapeJsonStrRev (34 :: acc) (bytesOfStr s)
    | .jArr items =>
      93 :: encodeArrItemsRev (91 :: acc) true items
    | .jObj fields =>
      125 :: encodeObjFieldsRev (123 :: acc) true fields

  /-- Serialize array elements separated by `,` into a reversed byte accumulator. -/
  def encodeArrItemsRev (acc : List UInt8) (isFirst : Bool) : List JsonVal → List UInt8
    | [] => acc
    | x :: xs =>
      let acc1 := if isFirst then acc else 44 :: acc
      encodeArrItemsRev (encodeJsonRev acc1 x) false xs

  /-- Serialize object `"key":value` pairs separated by `,` into a reversed byte accumulator. -/
  def encodeObjFieldsRev (acc : List UInt8) (isFirst : Bool) :
      List (String × JsonVal) → List UInt8
    | [] => acc
    | (k, v) :: rest =>
      let acc1 := if isFirst then acc else 44 :: acc
      let acc2 := 58 :: 34 :: escapeJsonStrRev (34 :: acc1) (bytesOfStr k)
      encodeObjFieldsRev (encodeJsonRev acc2 v) false rest
end

/-- Serialize a `JsonVal` to RFC 8259 UTF-8 bytes (zero `NatLib`). -/
def encodeJsonBytes (v : JsonVal) : List UInt8 :=
  revAcc [] (encodeJsonRev [] v)

/-- Serialize a `JsonVal` to a valid UTF-8 RFC 8259 JSON `String` (zero `NatLib`). -/
def encodeJson (v : JsonVal) : String :=
  utf8StrOfBytes (encodeJsonBytes v)

/-- Serialize a `JsonVal` to a `ByteArray` (zero `NatLib`). -/
def encodeJsonByteArray (v : JsonVal) : ByteArray :=
  ByteArray.mk (encodeJsonBytes v).toArray

/-! ## 5. Strict Depth-Bounded RFC 8259 Parser (Zero `NatLib`) -/

/-- Skip RFC 8259 whitespace (`0x20`, `0x09`, `0x0A`, `0x0D`). -/
def skipWs : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isSpaceByte b then skipWs rest else b :: rest

/-- Check ASCII decimal digit `'0'..'9'` (`48..57`). -/
def isDigitByte (b : UInt8) : Bool :=
  u64Lt 47 b.toUInt64 && u64Lt b.toUInt64 58

/-- Consume zero or more ASCII digits. -/
def skipDigits : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isDigitByte b then skipDigits rest else b :: rest

/-- Consume one or more ASCII digits; returns `none` if the next byte is not a digit. -/
def skipOnePlusDigits : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: rest => if isDigitByte b then some (skipDigits rest) else none

private def maxInt63Div10 : UInt64 := 922337203685477580

/-- Parse consecutive integer digits with strict `< 2^63` overflow guard. -/
def parseIntDigits (acc : UInt64) : List UInt8 → Option (UInt64 × List UInt8)
  | [] => some (acc, [])
  | b :: rest =>
    if isDigitByte b then
      let d := b.toUInt64 - 48
      if u64Lt maxInt63Div10 acc then none
      else if u64Eq acc maxInt63Div10 && u64Lt 7 d then none
      else parseIntDigits (acc * 10 + d) rest
    else
      some (acc, b :: rest)

/-- Validate optional RFC 8259 `[ frac ] [ exp ]` suffix on a number. -/
def skipFracExp (bs : List UInt8) : Option (List UInt8) :=
  let afterFrac :=
    match bs with
    | b :: rest =>
      if u8Eq b 46 then skipOnePlusDigits rest -- '.' 1*DIGIT
      else some (b :: rest)
    | [] => some []
  match afterFrac with
  | none => none
  | some rem =>
    match rem with
    | b :: rest =>
      if u8Eq b 101 || u8Eq b 69 then -- 'e' / 'E'
        match rest with
        | s :: more =>
          if u8Eq s 43 || u8Eq s 45 then skipOnePlusDigits more -- '+' / '-'
          else skipOnePlusDigits (s :: more)
        | [] => none
      else some (b :: rest)
    | [] => some []

/-- Strict RFC 8259 number parser: `[ '-' ] int [ frac ] [ exp ]` with `< 2^63` guard on the
integer magnitude. Rejects leading zeros (`01`), bare `-`, trailing `.`, and empty exponents. -/
def parseNum (bs : List UInt8) : Option (JsonVal × List UInt8) :=
  let (isNeg, digits) :=
    match bs with
    | b :: rest => if u8Eq b 45 then (true, rest) else (false, b :: rest)
    | [] => (false, [])
  match digits with
  | [] => none
  | d0 :: rest =>
    if u8Eq d0 48 then
      -- Leading '0' cannot be followed by another digit
      match rest with
      | next :: _ =>
        if isDigitByte next then none
        else
          match skipFracExp rest with
          | none => none
          | some rem => some (.jInt isNeg 0, rem)
      | [] => some (.jInt isNeg 0, [])
    else if u64Lt 48 d0.toUInt64 && u64Lt d0.toUInt64 58 then
      match parseIntDigits (d0.toUInt64 - 48) rest with
      | none => none
      | some (mag, afterInt) =>
        match skipFracExp afterInt with
        | none => none
        | some rem => some (.jInt isNeg mag, rem)
    else
      none

/-- Scan raw JSON string bytes up to the closing unescaped `"` (`34`), rejecting EOF and
unescaped control bytes `< 0x20`. -/
def scanJsonStrRaw (accRev : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 34 then some (revAcc [] accRev, rest)
    else if u8Eq b 92 then
      match rest with
      | [] => none
      | c :: more =>
        if u64Lt c.toUInt64 32 then none
        else scanJsonStrRaw (c :: 92 :: accRev) more
    else if u64Lt b.toUInt64 32 then none
    else scanJsonStrRaw (b :: accRev) rest

/-- Parse a JSON string starting right after the opening `"` (`34`). -/
def parseJsonStrAfterQuote (bs : List UInt8) : Option (String × List UInt8) :=
  match scanJsonStrRaw [] bs with
  | none => none
  | some (raw, rest) =>
    match unescapeJsonStrBytes raw with
    | none => none
    | some decoded => some (utf8StrOfBytes decoded, rest)

/-- Check whether `key` already occurs in an object's accumulated field list (duplicate-key check). -/
def hasFieldKey (key : String) : List (String × JsonVal) → Bool
  | [] => false
  | (k, _) :: rest => if strEq k key then true else hasFieldKey key rest

/-- Open container frame for the O(1)-stack iterative RFC 8259 parser. -/
inductive ParseFrame where
  | inArr (accRev : List JsonVal)
  | inObj (accRev : List (String × JsonVal)) (curKey : String)

/-- Parser state machine mode (`expectVal` vs `afterVal`). -/
inductive ParseMode where
  | expectVal
  | afterVal (v : JsonVal)

/-- Parse one RFC 8259 scalar value (`null`, `true`, `false`, string, or number). -/
def parseScalar (bs : List UInt8) : Option (JsonVal × List UInt8) :=
  match bs with
  | [] => none
  | b :: rest =>
    if u8Eq b 110 then -- 'n' -> null
      match rest with
      | b1 :: b2 :: b3 :: rem =>
        if u8Eq b1 117 && u8Eq b2 108 && u8Eq b3 108 then some (.jNull, rem) else none
      | _ => none
    else if u8Eq b 116 then -- 't' -> true
      match rest with
      | b1 :: b2 :: b3 :: rem =>
        if u8Eq b1 114 && u8Eq b2 117 && u8Eq b3 101 then some (.jBool true, rem) else none
      | _ => none
    else if u8Eq b 102 then -- 'f' -> false
      match rest with
      | b1 :: b2 :: b3 :: b4 :: rem =>
        if u8Eq b1 97 && u8Eq b2 108 && u8Eq b3 115 && u8Eq b4 101 then
          some (.jBool false, rem)
        else none
      | _ => none
    else if u8Eq b 34 then -- '"' -> string
      match parseJsonStrAfterQuote rest with
      | none => none
      | some (s, rem) => some (.jStr s, rem)
    else
      parseNum (b :: rest)

/-- Parse a `"key" :` object member header starting at non-whitespace bytes, checking that
`key` is not already in `accRev` (duplicate-key rejection). -/
def parseObjKeyColon (accRev : List (String × JsonVal)) (bs : List UInt8) :
    Option (String × List UInt8) :=
  match bs with
  | q :: afterQ =>
    if !u8Eq q 34 then none
    else
      match parseJsonStrAfterQuote afterQ with
      | none => none
      | some (k, rem1) =>
        if hasFieldKey k accRev then none
        else
          match skipWs rem1 with
          | col :: afterCol =>
            if u8Eq col 58 then some (k, skipWs afterCol) else none
          | [] => none
  | [] => none

/-- Tail-recursive, O(1)-stack, 100% structurally recursive RFC 8259 parser state machine
(zero `WellFounded.fix`, zero `@[irreducible]`, zero `NatLib`). Every recursive transition
strictly consumes at least 1 input byte, so initializing `steps := 0 :: bs` never exhausts
fuel before EOF. Nesting depth is strictly bounded by `depth : JsonFuel`. -/
def parseStep (steps : List UInt8) (depth : JsonFuel) (stack : List ParseFrame)
    (mode : ParseMode) (bs : List UInt8) : Option JsonVal :=
  match steps with
  | [] => none
  | _ :: sRest =>
    match mode with
    | .expectVal =>
      match bs with
      | [] => none
      | b :: rest =>
        if u8Eq b 91 then -- '[' -> array
          match depth with
          | .stop => none
          | .step _ nextDepth =>
            let cur0 := skipWs rest
            match cur0 with
            | [] => none
            | c :: cRest =>
              if u8Eq c 93 then
                parseStep sRest depth stack (.afterVal (.jArr [])) (skipWs cRest)
              else
                parseStep sRest nextDepth (.inArr [] :: stack) .expectVal cur0
        else if u8Eq b 123 then -- '{' -> object
          match depth with
          | .stop => none
          | .step _ nextDepth =>
            let cur0 := skipWs rest
            match cur0 with
            | [] => none
            | c :: cRest =>
              if u8Eq c 125 then
                parseStep sRest depth stack (.afterVal (.jObj [])) (skipWs cRest)
              else
                match parseObjKeyColon [] cur0 with
                | none => none
                | some (k, afterCol) =>
                  parseStep sRest nextDepth (.inObj [] k :: stack) .expectVal afterCol
        else
          match parseScalar (b :: rest) with
          | none => none
          | some (v, rem) =>
            parseStep sRest depth stack (.afterVal v) (skipWs rem)
    | .afterVal v =>
      match stack with
      | [] =>
        match bs with
        | [] => some v
        | _ :: _ => none
      | .inArr accRev :: outerStack =>
        match bs with
        | [] => none
        | sep :: afterSep =>
          if u8Eq sep 93 then -- ']'
            let arr := JsonVal.jArr (revAcc [] (v :: accRev))
            parseStep sRest (.step 0 depth) outerStack (.afterVal arr) (skipWs afterSep)
          else if u8Eq sep 44 then -- ','
            parseStep sRest depth (.inArr (v :: accRev) :: outerStack) .expectVal (skipWs afterSep)
          else none
      | .inObj accRev curKey :: outerStack =>
        match bs with
        | [] => none
        | sep :: afterSep =>
          if u8Eq sep 125 then -- '}'
            let obj := JsonVal.jObj (revAcc [] ((curKey, v) :: accRev))
            parseStep sRest (.step 0 depth) outerStack (.afterVal obj) (skipWs afterSep)
          else if u8Eq sep 44 then -- ','
            let accRev' := (curKey, v) :: accRev
            match parseObjKeyColon accRev' (skipWs afterSep) with
            | none => none
            | some (k2, afterCol) =>
              parseStep sRest depth (.inObj accRev' k2 :: outerStack) .expectVal afterCol
          else none

/-- Strict RFC 8259 JSON parser over UTF-8 bytes: bounded nesting depth (`maxJsonDepth := 32`),
rejects any trailing non-whitespace bytes after the root value. Zero `NatLib`. -/
def parseJsonBytes (bs : List UInt8) : Option JsonVal :=
  let start := skipWs bs
  parseStep (0 :: start) jsonFuel32 [] .expectVal start

/-- Strict RFC 8259 JSON parser over `String` (zero `NatLib`). -/
def parseJson (s : String) : Option JsonVal :=
  parseJsonBytes (bytesOfStr s)

/-- Strict RFC 8259 JSON parser over `ByteArray` (zero `NatLib`). -/
def parseJsonByteArray (ba : ByteArray) : Option JsonVal :=
  parseJsonBytes ba.data.toList

/-! ## 6. Ergonomic Query & Builder Helpers (Zero `NatLib`) -/

private def lookupField (key : String) : List (String × JsonVal) → Option JsonVal
  | [] => none
  | (k, val) :: rest => if strEq k key then some val else lookupField key rest

private def listGetU64 (idx : UInt64) : List JsonVal → Option JsonVal
  | [] => none
  | x :: xs => if u64Eq idx 0 then some x else listGetU64 (idx - 1) xs

/-- Look up a named field on a `jObj` value (returns `none` for non-objects or missing keys). -/
def JsonVal.getField (v : JsonVal) (key : String) : Option JsonVal :=
  match v with
  | .jObj fields => lookupField key fields
  | _ => none

/-- Extract the underlying `String` from a `jStr` value. -/
def JsonVal.asStr : JsonVal → Option String
  | .jStr s => some s
  | _ => none

/-- Extract the underlying `Bool` from a `jBool` value. -/
def JsonVal.asBool : JsonVal → Option Bool
  | .jBool b => some b
  | _ => none

/-- Extract a non-negative `UInt64` from a `jInt false mag` value. -/
def JsonVal.asU64 : JsonVal → Option UInt64
  | .jInt false mag => some mag
  | _ => none

/-- Extract the item list from a `jArr` value. -/
def JsonVal.asArr : JsonVal → Option (List JsonVal)
  | .jArr items => some items
  | _ => none

/-- Extract the field list from a `jObj` value. -/
def JsonVal.asObj : JsonVal → Option (List (String × JsonVal))
  | .jObj fields => some fields
  | _ => none

/-- Look up a string field on a `jObj`. -/
def JsonVal.getStr (v : JsonVal) (key : String) : Option String :=
  match v.getField key with
  | some fv => fv.asStr
  | none => none

/-- Look up a non-negative `UInt64` field on a `jObj`. -/
def JsonVal.getU64 (v : JsonVal) (key : String) : Option UInt64 :=
  match v.getField key with
  | some fv => fv.asU64
  | none => none

/-- Look up a `Bool` field on a `jObj`. -/
def JsonVal.getBool (v : JsonVal) (key : String) : Option Bool :=
  match v.getField key with
  | some fv => fv.asBool
  | none => none

/-- Look up an array field on a `jObj`. -/
def JsonVal.getArr (v : JsonVal) (key : String) : Option (List JsonVal) :=
  match v.getField key with
  | some fv => fv.asArr
  | none => none

/-- Look up an object field on a `jObj`. -/
def JsonVal.getObj (v : JsonVal) (key : String) : Option (List (String × JsonVal)) :=
  match v.getField key with
  | some fv => fv.asObj
  | none => none

/-- 0-indexed array element lookup on a `jArr` (zero `NatLib`). -/
def JsonVal.getIdx (v : JsonVal) (idx : UInt64) : Option JsonVal :=
  match v with
  | .jArr items => listGetU64 idx items
  | _ => none

end IxOS.Json
