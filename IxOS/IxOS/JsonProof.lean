import IxOS.Json

/-!
# Formal Soundness & RFC 8259 Verification Proofs for `IxOS.Json` (`IxOS.JsonProof`)

Machine-checked theorems proved directly about the executed functions in `IxOS.Json`
(standard Lean axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`,
zero `native_decide`, zero custom axioms):

1. **Structural Equality Soundness:**
   - `strEq_iff`, `jsonVal_eq_iff`, `jsonVal_eq_refl`
2. **Universal UTF-8 Preservation & String Escape Roundtrip:**
   - `sanitizeUtf8_utf8Encode`, `utf8StrOfBytes_bytesOfStr` (every Unicode `String` roundtrips
     losslessly through `bytesOfStr` / `utf8StrOfBytes`)
   - `unescapeJsonStrBytes_escapeJsonStrBytes` (universal `∀ bs : List UInt8` escape/unescape
     roundtrip including `"`, `\`, `\b`, `\f`, `\n`, `\r`, `\t`, and `\u00XX` control escapes)
   - `escape_unescape_plain_ascii`, `parseJson_encodeJson_str_all` (universal `∀ s : String`),
     `parseJson_encodeJson_str`, `parseJson_unicode_escape_u0041`,
     `parseJson_unicode_escapes_utf8` (2-, 3-, and 4-byte surrogate-pair UTF-8 decoding)
3. **Universal Scalar & Integer Roundtrips:**
   - `parseJson_jNull`, `parseJson_encodeJson_null`
   - `parseJson_jBool`, `parseJson_encodeJson_bool`
   - `parseJson_encodeJson_int` (universal `∀ isNeg mag, mag.toNat < 2^63`),
     `parseJson_encodeJson_u64_sample`
4. **Fail-Closed RFC 8259 Rejection Controls:**
   - Empty input, whitespace-only input, trailing garbage, unterminated string, unescaped
     control byte `< 0x20`, trailing comma in array/object, unclosed object, excess nesting
     depth (`> 32`, witnessed by 40 nested `[`s), duplicate object keys, non-string keys,
     missing colons, leading zeros, dangling decimals, incomplete exponents, integers `≥ 2^63`,
     and lone UTF-16 surrogates.
5. **Realistic Agent Protocol & Floating-Point Verification:**
   - `parseJson_openai_tool_call_sample`: parses a complete OpenAI `/v1/chat/completions` JSON
     response and proves exact extraction of `choices[0].message.tool_calls[0].function.{name,
     arguments}` (plus inner JSON `arguments` parsing) via `getArr`/`getIdx`/`getField`/`getStr`.
   - `parseJson_float_accepted`: parses `{"temperature": 0.7, "created": 1700000000, "neg": -42}`
     and proves exact field extraction.
-/

set_option autoImplicit false

namespace IxOS.JsonProof

open IxOS.Fs
open IxOS.Util
open IxOS.Stream
open IxOS.Json

/-! ## 1. Primitive Helper Lemmas & Structural Equality Soundness -/

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    have hx : (a ^^^ a).toNat = 0 := by
      have : a ^^^ a = 0 := by apply UInt64.toBitVec_inj.mp; simp
      rw [this]; rfl
    rw [hx]; simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      have h0 : a ^^^ b = 0 := UInt64.toNat_inj.mp hz
      have hxor : (a ^^^ b) ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) h0
      have hcancel : (a ^^^ b) ^^^ b = a := by
        apply UInt64.toBitVec_inj.mp; simp [BitVec.xor_assoc]
      have hzero : (0 : UInt64) ^^^ b = b := by
        apply UInt64.toBitVec_inj.mp; simp
      rw [hcancel, hzero] at hxor
      exact hxor
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ _ => simp [h]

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

private theorem boolEq_iff (a b : Bool) : boolEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [boolEq]

theorem strEq_iff (a b : String) : strEq a b = true ↔ a = b := by
  unfold strEq bytesOfStr
  rw [bytesEq_iff]
  constructor
  · intro h
    have harr : a.toByteArray.data = b.toByteArray.data := Array.ext' h
    have hba : a.toByteArray = b.toByteArray := ByteArray.ext harr
    exact String.toByteArray_inj.mp hba
  · intro h
    subst h
    rfl

mutual
  theorem jsonVal_eq_iff : ∀ (a b : JsonVal), JsonVal.eq a b = true ↔ a = b
    | .jNull, .jNull => by simp [JsonVal.eq]
    | .jBool x, .jBool y => by simp [JsonVal.eq, boolEq_iff]
    | .jInt nx mx, .jInt ny my => by
      simp [JsonVal.eq, Bool.and_eq_true, boolEq_iff, u64Eq_eq_decide]
    | .jStr x, .jStr y => by simp [JsonVal.eq, strEq_iff]
    | .jArr xs, .jArr ys => by
      simp [JsonVal.eq, jsonArrEq_iff xs ys]
    | .jObj xs, .jObj ys => by
      simp [JsonVal.eq, jsonObjEq_iff xs ys]
    | .jNull, .jBool _ | .jNull, .jInt _ _ | .jNull, .jStr _ | .jNull, .jArr _ | .jNull, .jObj _
    | .jBool _, .jNull | .jBool _, .jInt _ _ | .jBool _, .jStr _ | .jBool _, .jArr _ | .jBool _, .jObj _
    | .jInt _ _, .jNull | .jInt _ _, .jBool _ | .jInt _ _, .jStr _ | .jInt _ _, .jArr _ | .jInt _ _, .jObj _
    | .jStr _, .jNull | .jStr _, .jBool _ | .jStr _, .jInt _ _ | .jStr _, .jArr _ | .jStr _, .jObj _
    | .jArr _, .jNull | .jArr _, .jBool _ | .jArr _, .jInt _ _ | .jArr _, .jStr _ | .jArr _, .jObj _
    | .jObj _, .jNull | .jObj _, .jBool _ | .jObj _, .jInt _ _ | .jObj _, .jStr _ | .jObj _, .jArr _ => by
      simp [JsonVal.eq]

  theorem jsonArrEq_iff : ∀ (xs ys : List JsonVal), jsonArrEq xs ys = true ↔ xs = ys
    | [], [] => by simp [jsonArrEq]
    | x :: xs, y :: ys => by
      unfold jsonArrEq
      cases hxy : JsonVal.eq x y
      · have hne : x ≠ y := fun h => by rw [(jsonVal_eq_iff x y).mpr h] at hxy; cases hxy
        simp [hne]
      · have heq : x = y := (jsonVal_eq_iff x y).mp hxy
        subst heq
        simp [jsonArrEq_iff xs ys]
    | [], _ :: _ | _ :: _, [] => by simp [jsonArrEq]

  theorem jsonObjEq_iff : ∀ (xs ys : List (String × JsonVal)), jsonObjEq xs ys = true ↔ xs = ys
    | [], [] => by simp [jsonObjEq]
    | (kx, vx) :: xs, (ky, vy) :: ys => by
      unfold jsonObjEq
      cases hk : strEq kx ky <;> cases hv : JsonVal.eq vx vy
      · have hne : kx ≠ ky := fun h => by rw [(strEq_iff kx ky).mpr h] at hk; cases hk
        simp [hne]
      · have hne : kx ≠ ky := fun h => by rw [(strEq_iff kx ky).mpr h] at hk; cases hk
        simp [hne]
      · have hne : vx ≠ vy := fun h => by rw [(jsonVal_eq_iff vx vy).mpr h] at hv; cases hv
        simp [hne]
      · have hke : kx = ky := (strEq_iff kx ky).mp hk
        have hve : vx = vy := (jsonVal_eq_iff vx vy).mp hv
        subst hke; subst hve
        simp [jsonObjEq_iff xs ys]
    | [], _ :: _ | _ :: _, [] => by simp [jsonObjEq]
end

theorem jsonVal_eq_refl (v : JsonVal) : JsonVal.eq v v = true :=
  (jsonVal_eq_iff v v).mpr rfl

/-! ## 2. Universal UTF-8 Roundtrip (`utf8StrOfBytes_bytesOfStr`) -/

private theorem u8_ne_of_toNat {a b : UInt8} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun heq => h (congrArg UInt8.toNat heq)

private theorem u8_toUInt64_toUInt8 (b : UInt8) : b.toUInt64.toUInt8 = b := by
  apply UInt8.toNat_inj.mp
  have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt hb]

private theorem sanitizeUtf8Rev_utf8EncodeChar (acc : List UInt8) (c : Char) (tail : List UInt8) :
    sanitizeUtf8Rev acc (String.utf8EncodeChar c ++ tail) =
      sanitizeUtf8Rev ((String.utf8EncodeChar c).reverse ++ acc) tail := by
  have hval := c.valid
  unfold String.utf8EncodeChar
  let v := c.val.toNat
  have hv : v = c.val.toNat := rfl
  rw [← hv]
  have hvalid : v < 0xd800 ∨ (0xe000 ≤ v ∧ v < 0x110000) := hval
  by_cases h1 : v ≤ 127
  · simp only [h1, ↓reduceIte, List.singleton_append, List.reverse_cons, List.reverse_nil,
      List.nil_append]
    have hlt : u64Lt (UInt8.ofNat v).toUInt64 128 = true := by
      rw [u8_u64Lt_iff _ 128 (by decide)]
      have : (UInt8.ofNat v).toNat = v := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h128 : (128 : UInt64).toNat = 128 := rfl
      omega
    conv => lhs; unfold sanitizeUtf8Rev
    simp only [hlt, ↓reduceIte]
  · by_cases h2 : v ≤ 2047
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append,
        List.reverse_cons, List.reverse_nil]
      let b0 := UInt8.ofNat (v / 64 % 32 + 192)
      let b1 := UInt8.ofNat (v % 64 + 128)
      have hb0 : b0.toNat = v / 64 % 32 + 192 := by
        show (UInt8.ofNat (v / 64 % 32 + 192)).toNat = _
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hb1 : b1.toNat = v % 64 + 128 := by
        show (UInt8.ofNat (v % 64 + 128)).toNat = _
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hnot1 : u64Lt b0.toUInt64 128 = false := by
        cases hc : u64Lt b0.toUInt64 128
        · rfl
        · have := (u8_u64Lt_iff b0 128 (by decide)).mp hc
          have h128 : (128 : UInt64).toNat = 128 := rfl
          omega
      have hlead : isUtf8Lead2 b0 = true := by
        unfold isUtf8Lead2
        rw [Bool.and_eq_true, u64Lt_u8_iff 193 b0 (by decide), u8_u64Lt_iff b0 224 (by decide)]
        have h193 : (193 : UInt64).toNat = 193 := rfl
        have h224 : (224 : UInt64).toNat = 224 := rfl
        omega
      have hcont : isUtf8Cont b1 = true := by
        unfold isUtf8Cont
        rw [Bool.and_eq_true, u64Lt_u8_iff 127 b1 (by decide), u8_u64Lt_iff b1 192 (by decide)]
        have h127 : (127 : UInt64).toNat = 127 := rfl
        have h192 : (192 : UInt64).toNat = 192 := rfl
        omega
      have hseq2 : isUtf8Seq2 b0 (b1 :: tail) = true := by
        unfold isUtf8Seq2; simp only [hlead, hcont, Bool.and_self]
      change sanitizeUtf8Rev acc (b0 :: b1 :: tail) = sanitizeUtf8Rev (b1 :: b0 :: acc) tail
      conv => lhs; unfold sanitizeUtf8Rev
      simp only [hnot1, hseq2, Bool.false_eq_true, ↓reduceIte]
    · by_cases h3 : v ≤ 65535
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append,
          List.reverse_cons, List.reverse_nil]
        let b0 := UInt8.ofNat (v / 4096 % 16 + 224)
        let b1 := UInt8.ofNat (v / 64 % 64 + 128)
        let b2 := UInt8.ofNat (v % 64 + 128)
        have hb0 : b0.toNat = v / 4096 % 16 + 224 := by
          show (UInt8.ofNat _).toNat = _; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hb1 : b1.toNat = v / 64 % 64 + 128 := by
          show (UInt8.ofNat _).toNat = _; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hb2 : b2.toNat = v % 64 + 128 := by
          show (UInt8.ofNat _).toNat = _; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hnot1 : u64Lt b0.toUInt64 128 = false := by
          cases hc : u64Lt b0.toUInt64 128
          · rfl
          · have := (u8_u64Lt_iff b0 128 (by decide)).mp hc
            have h128 : (128 : UInt64).toNat = 128 := rfl; omega
        have hnot2 : isUtf8Seq2 b0 (b1 :: b2 :: tail) = false := by
          unfold isUtf8Seq2 isUtf8Lead2
          cases hc : u64Lt b0.toUInt64 224
          · simp
          · have := (u8_u64Lt_iff b0 224 (by decide)).mp hc
            have h224 : (224 : UInt64).toNat = 224 := rfl; omega
        have hc1 : isUtf8Cont b1 = true := by
          unfold isUtf8Cont
          rw [Bool.and_eq_true, u64Lt_u8_iff 127 b1 (by decide), u8_u64Lt_iff b1 192 (by decide)]
          have h127 : (127 : UInt64).toNat = 127 := rfl
          have h192 : (192 : UInt64).toNat = 192 := rfl; omega
        have hc2 : isUtf8Cont b2 = true := by
          unfold isUtf8Cont
          rw [Bool.and_eq_true, u64Lt_u8_iff 127 b2 (by decide), u8_u64Lt_iff b2 192 (by decide)]
          have h127 : (127 : UInt64).toNat = 127 := rfl
          have h192 : (192 : UInt64).toNat = 192 := rfl; omega
        have hval3 : isUtf8Valid3 b0 b1 b2 = true := by
          unfold isUtf8Valid3
          simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases h224 : u8Eq b0 224
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hne224 : b0.toNat ≠ 224 := by
              intro heq; rw [u8Eq_eq_decide] at h224
              have : b0 = 224 := UInt8.toNat_inj.mp heq; simp [this] at h224
            cases h237 : u8Eq b0 237
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
              rw [u64Lt_u8_iff 224 b0 (by decide), u8_u64Lt_iff b0 240 (by decide)]
              have h224c : (224 : UInt64).toNat = 224 := rfl
              have h240c : (240 : UInt64).toNat = 240 := rfl
              exact ⟨⟨by omega, by omega⟩, hc1⟩
            · simp only [↓reduceIte, Bool.and_eq_true]
              have heq237 : b0.toNat = 237 := by
                rw [u8Eq_eq_decide] at h237
                have : b0 = 237 := of_decide_eq_true h237; rw [this]; rfl
              rw [u64Lt_u8_iff 127 b1 (by decide), u8_u64Lt_iff b1 160 (by decide)]
              have h127c : (127 : UInt64).toNat = 127 := rfl
              have h160c : (160 : UInt64).toNat = 160 := rfl
              omega
          · simp only [↓reduceIte, Bool.and_eq_true]
            have heq224 : b0.toNat = 224 := by
              rw [u8Eq_eq_decide] at h224
              have : b0 = 224 := of_decide_eq_true h224; rw [this]; rfl
            rw [u64Lt_u8_iff 159 b1 (by decide), u8_u64Lt_iff b1 192 (by decide)]
            have h159c : (159 : UInt64).toNat = 159 := rfl
            have h192c : (192 : UInt64).toNat = 192 := rfl
            omega
        have hseq3 : isUtf8Seq3 b0 (b1 :: b2 :: tail) = true := hval3
        change sanitizeUtf8Rev acc (b0 :: b1 :: b2 :: tail) = sanitizeUtf8Rev (b2 :: b1 :: b0 :: acc) tail
        conv => lhs; unfold sanitizeUtf8Rev
        simp only [hnot1, hnot2, hseq3, Bool.false_eq_true, ↓reduceIte]
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append,
          List.reverse_cons, List.reverse_nil]
        let b0 := UInt8.ofNat (v / 262144 % 8 + 240)
        let b1 := UInt8.ofNat (v / 4096 % 64 + 128)
        let b2 := UInt8.ofNat (v / 64 % 64 + 128)
        let b3 := UInt8.ofNat (v % 64 + 128)
        have hb0 : b0.toNat = v / 262144 % 8 + 240 := by
          show (UInt8.ofNat _).toNat = _; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hb1 : b1.toNat = v / 4096 % 64 + 128 := by
          show (UInt8.ofNat _).toNat = _; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hb2 : b2.toNat = v / 64 % 64 + 128 := by
          show (UInt8.ofNat _).toNat = _; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hb3 : b3.toNat = v % 64 + 128 := by
          show (UInt8.ofNat _).toNat = _; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hnot1 : u64Lt b0.toUInt64 128 = false := by
          cases hc : u64Lt b0.toUInt64 128
          · rfl
          · have := (u8_u64Lt_iff b0 128 (by decide)).mp hc
            have h128 : (128 : UInt64).toNat = 128 := rfl; omega
        have hnot2 : isUtf8Seq2 b0 (b1 :: b2 :: b3 :: tail) = false := by
          unfold isUtf8Seq2 isUtf8Lead2
          cases hc : u64Lt b0.toUInt64 224
          · simp
          · have := (u8_u64Lt_iff b0 224 (by decide)).mp hc
            have h224 : (224 : UInt64).toNat = 224 := rfl; omega
        have hnot3 : isUtf8Seq3 b0 (b1 :: b2 :: b3 :: tail) = false := by
          unfold isUtf8Seq3 isUtf8Valid3
          have hne224 : u8Eq b0 224 = false := by
            rw [u8Eq_eq_decide]
            have hne : b0 ≠ 224 := u8_ne_of_toNat (by rw [show (224 : UInt8).toNat = 224 by rfl]; omega)
            simp [hne]
          have hne237 : u8Eq b0 237 = false := by
            rw [u8Eq_eq_decide]
            have hne : b0 ≠ 237 := u8_ne_of_toNat (by rw [show (237 : UInt8).toNat = 237 by rfl]; omega)
            simp [hne]
          have hnotlt240 : u64Lt b0.toUInt64 240 = false := by
            cases hc : u64Lt b0.toUInt64 240
            · rfl
            · have := (u8_u64Lt_iff b0 240 (by decide)).mp hc
              have h240 : (240 : UInt64).toNat = 240 := rfl; omega
          cases isUtf8Cont b2 <;> simp [hne224, hne237, hnotlt240]
        have hc1 : isUtf8Cont b1 = true := by
          unfold isUtf8Cont
          rw [Bool.and_eq_true, u64Lt_u8_iff 127 b1 (by decide), u8_u64Lt_iff b1 192 (by decide)]
          have h127 : (127 : UInt64).toNat = 127 := rfl
          have h192 : (192 : UInt64).toNat = 192 := rfl; omega
        have hc2 : isUtf8Cont b2 = true := by
          unfold isUtf8Cont
          rw [Bool.and_eq_true, u64Lt_u8_iff 127 b2 (by decide), u8_u64Lt_iff b2 192 (by decide)]
          have h127 : (127 : UInt64).toNat = 127 := rfl
          have h192 : (192 : UInt64).toNat = 192 := rfl; omega
        have hc3 : isUtf8Cont b3 = true := by
          unfold isUtf8Cont
          rw [Bool.and_eq_true, u64Lt_u8_iff 127 b3 (by decide), u8_u64Lt_iff b3 192 (by decide)]
          have h127 : (127 : UInt64).toNat = 127 := rfl
          have h192 : (192 : UInt64).toNat = 192 := rfl; omega
        have hval4 : isUtf8Valid4 b0 b1 b2 b3 = true := by
          unfold isUtf8Valid4
          simp only [hc2, hc3, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases h240 : u8Eq b0 240
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hne240 : b0.toNat ≠ 240 := by
              intro heq; rw [u8Eq_eq_decide] at h240
              have : b0 = 240 := UInt8.toNat_inj.mp heq; simp [this] at h240
            cases h244 : u8Eq b0 244
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
              have hne244 : b0.toNat ≠ 244 := by
                intro heq; rw [u8Eq_eq_decide] at h244
                have : b0 = 244 := UInt8.toNat_inj.mp heq; simp [this] at h244
              rw [u64Lt_u8_iff 240 b0 (by decide), u8_u64Lt_iff b0 244 (by decide)]
              have h240c : (240 : UInt64).toNat = 240 := rfl
              have h244c : (244 : UInt64).toNat = 244 := rfl
              exact ⟨⟨by omega, by omega⟩, hc1⟩
            · simp only [↓reduceIte, Bool.and_eq_true]
              have heq244 : b0.toNat = 244 := by
                rw [u8Eq_eq_decide] at h244
                have : b0 = 244 := of_decide_eq_true h244; rw [this]; rfl
              rw [u64Lt_u8_iff 127 b1 (by decide), u8_u64Lt_iff b1 144 (by decide)]
              have h127c : (127 : UInt64).toNat = 127 := rfl
              have h144c : (144 : UInt64).toNat = 144 := rfl
              omega
          · simp only [↓reduceIte, Bool.and_eq_true]
            have heq240 : b0.toNat = 240 := by
              rw [u8Eq_eq_decide] at h240
              have : b0 = 240 := of_decide_eq_true h240; rw [this]; rfl
            rw [u64Lt_u8_iff 143 b1 (by decide), u8_u64Lt_iff b1 192 (by decide)]
            have h143c : (143 : UInt64).toNat = 143 := rfl
            have h192c : (192 : UInt64).toNat = 192 := rfl
            omega
        have hseq4 : isUtf8Seq4 b0 (b1 :: b2 :: b3 :: tail) = true := hval4
        change sanitizeUtf8Rev acc (b0 :: b1 :: b2 :: b3 :: tail) =
          sanitizeUtf8Rev (b3 :: b2 :: b1 :: b0 :: acc) tail
        conv => lhs; unfold sanitizeUtf8Rev
        simp only [hnot1, hnot2, hnot3, hseq4, Bool.false_eq_true, ↓reduceIte]

private theorem sanitizeUtf8Rev_utf8Encode (acc : List UInt8) (m : List Char) :
    sanitizeUtf8Rev acc (List.flatMap String.utf8EncodeChar m) =
      (List.flatMap String.utf8EncodeChar m).reverse ++ acc := by
  induction m generalizing acc with
  | nil => simp [sanitizeUtf8Rev]
  | cons c cs ih =>
    rw [List.flatMap_cons, sanitizeUtf8Rev_utf8EncodeChar, ih, List.reverse_append, List.append_assoc]

/-- Every valid UTF-8 byte sequence (any `List Char` encoding) passes through `sanitizeUtf8`
bit-for-bit unchanged. -/
theorem sanitizeUtf8_utf8Encode (m : List Char) :
    sanitizeUtf8 (List.flatMap String.utf8EncodeChar m) = List.flatMap String.utf8EncodeChar m := by
  unfold sanitizeUtf8
  rw [sanitizeUtf8Rev_utf8Encode, revAcc_eq]
  simp

/-- Every Lean `String` (ASCII or arbitrary Unicode) roundtrips losslessly through
`bytesOfStr` / `utf8StrOfBytes`. -/
theorem utf8StrOfBytes_bytesOfStr (s : String) :
    utf8StrOfBytes (bytesOfStr s) = s := by
  rcases s.isValidUTF8 with ⟨m, hm⟩
  have hbytes : bytesOfStr s = List.flatMap String.utf8EncodeChar m := by
    unfold bytesOfStr
    rw [hm]
    simp [List.utf8Encode]
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.ext'
  change (sanitizeUtf8 (bytesOfStr s)).toArray.toList = s.toByteArray.data.toList
  rw [List.toList_toArray, hbytes, sanitizeUtf8_utf8Encode]
  exact hbytes.symm

/-- Every byte list whose bytes are all ASCII (`< 128`) passes through `sanitizeUtf8` verbatim. -/
theorem sanitizeUtf8_ascii (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat < 128) :
    sanitizeUtf8 bs = bs := by
  have hrev : ∀ acc, sanitizeUtf8Rev acc bs = bs.reverse ++ acc := by
    induction bs with
    | nil => intro acc; simp [sanitizeUtf8Rev]
    | cons b rest ih =>
      intro acc
      have hb : b.toNat < 128 := h b (List.mem_cons_self ..)
      have hlt : u64Lt b.toUInt64 128 = true := by
        rw [u8_u64Lt_iff b 128 (by decide)]; exact hb
      unfold sanitizeUtf8Rev
      simp only [hlt, ↓reduceIte]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem b hx)) (b :: acc)]
      simp [List.reverse_cons, List.append_assoc]
  unfold sanitizeUtf8
  rw [hrev [], revAcc_eq]
  simp

theorem bytesOfStr_utf8StrOfBytes_eq_sanitizeUtf8 (bs : List UInt8) :
    bytesOfStr (utf8StrOfBytes bs) = sanitizeUtf8 bs := by
  change (sanitizeUtf8 bs).toArray.toList = sanitizeUtf8 bs
  rw [List.toList_toArray]

/-! ## 3. Universal String Escape / Unescape Roundtrip & String Codec Roundtrip -/

private def escapeOneByte (b : UInt8) : List UInt8 :=
  if u8Eq b 34 then [92, 34]
  else if u8Eq b 92 then [92, 92]
  else if u8Eq b 8 then [92, 98]
  else if u8Eq b 12 then [92, 102]
  else if u8Eq b 10 then [92, 110]
  else if u8Eq b 13 then [92, 114]
  else if u8Eq b 9 then [92, 116]
  else if u64Lt b.toUInt64 32 then
    [92, 117, 48, 48, hexDigitLower (b.toUInt64 >>> 4), hexDigitLower (b.toUInt64 &&& 15)]
  else [b]

private theorem escapeJsonStrRev_step (acc : List UInt8) (b : UInt8) (rest : List UInt8) :
    escapeJsonStrRev acc (b :: rest) = escapeJsonStrRev ((escapeOneByte b).reverse ++ acc) rest := by
  conv => lhs; unfold escapeJsonStrRev
  unfold escapeOneByte
  cases u8Eq b 34
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases u8Eq b 92
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases u8Eq b 8
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases u8Eq b 12
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases u8Eq b 10
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases u8Eq b 13
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases u8Eq b 9
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases u64Lt b.toUInt64 32 <;> simp
              · simp
            · simp
          · simp
        · simp
      · simp
    · simp
  · simp

private theorem escapeJsonStrRev_eq (acc bs : List UInt8) :
    escapeJsonStrRev acc bs = (List.flatMap escapeOneByte bs).reverse ++ acc := by
  induction bs generalizing acc with
  | nil => simp [escapeJsonStrRev]
  | cons b rest ih =>
    rw [escapeJsonStrRev_step, ih, List.flatMap_cons, List.reverse_append, List.append_assoc]

private theorem escapeJsonStrBytes_eq_flatMap (bs : List UInt8) :
    escapeJsonStrBytes bs = List.flatMap escapeOneByte bs := by
  unfold escapeJsonStrBytes
  rw [escapeJsonStrRev_eq, revAcc_eq]
  simp

private theorem hexValU8_hexDigitLower (n : UInt64) (hn : n.toNat < 16) :
    hexValU8 (hexDigitLower n) = n.toUInt8 := by
  have h15 : (15 : UInt64).toNat = 15 := rfl
  have hand : (n &&& 15).toNat = n.toNat := by
    rw [UInt64.toNat_and, h15]
    have h15' : (15 : Nat) = 2 ^ 4 - 1 := rfl
    rw [h15', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]
  have heqn : (n &&& 15) = n := UInt64.toNat_inj.mp hand
  unfold hexDigitLower
  dsimp only
  rw [heqn]
  have hlt10 : u64Lt n 10 = decide (n.toNat < 10) := u64Lt_eq_decide (by omega) (by decide)
  rw [hlt10]
  have hnu8 : n.toUInt8.toNat = n.toNat := by
    rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
  by_cases h10 : n.toNat < 10
  · simp only [h10, decide_true, ↓reduceIte]
    have hsum : ((48 : UInt8) + n.toUInt8).toNat = 48 + n.toNat := by
      rw [UInt8.toNat_add, hnu8]; have : (48 : UInt8).toNat = 48 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have h64 : ((48 : UInt8) + n.toUInt8).toUInt64.toNat = 48 + n.toNat := by
      rw [UInt8.toNat_toUInt64, hsum]
    unfold hexValU8
    dsimp only
    have c1 : u64Lt 47 ((48 : UInt8) + n.toUInt8).toUInt64 = true := by
      rw [u64Lt_eq_decide (by decide) (by omega), h64]
      have : (47 : UInt64).toNat = 47 := rfl; simp [this]; omega
    have c2 : u64Lt ((48 : UInt8) + n.toUInt8).toUInt64 58 = true := by
      rw [u64Lt_eq_decide (by omega) (by decide), h64]
      have : (58 : UInt64).toNat = 58 := rfl; simp [this]; omega
    simp only [c1, c2, Bool.and_self, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_sub_of_le _ 48 (UInt64.le_iff_toNat_le.mpr (by rw [h64]; show 48 ≤ 48 + n.toNat; omega)),
      h64, hnu8]
    have : (48 : UInt64).toNat = 48 := rfl
    rw [this, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)]
  · simp only [h10, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hsum : ((87 : UInt8) + n.toUInt8).toNat = 87 + n.toNat := by
      rw [UInt8.toNat_add, hnu8]; have : (87 : UInt8).toNat = 87 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have h64 : ((87 : UInt8) + n.toUInt8).toUInt64.toNat = 87 + n.toNat := by
      rw [UInt8.toNat_toUInt64, hsum]
    unfold hexValU8
    dsimp only
    have c1 : u64Lt ((87 : UInt8) + n.toUInt8).toUInt64 58 = false := by
      rw [u64Lt_eq_decide (by omega) (by decide), h64]
      have : (58 : UInt64).toNat = 58 := rfl; simp [this]; omega
    have c2 : u64Lt ((87 : UInt8) + n.toUInt8).toUInt64 71 = false := by
      rw [u64Lt_eq_decide (by omega) (by decide), h64]
      have : (71 : UInt64).toNat = 71 := rfl; simp [this]; omega
    have c3 : u64Lt 96 ((87 : UInt8) + n.toUInt8).toUInt64 = true := by
      rw [u64Lt_eq_decide (by decide) (by omega), h64]
      have : (96 : UInt64).toNat = 96 := rfl; simp [this]; omega
    have c4 : u64Lt ((87 : UInt8) + n.toUInt8).toUInt64 103 = true := by
      rw [u64Lt_eq_decide (by omega) (by decide), h64]
      have : (103 : UInt64).toNat = 103 := rfl; simp [this]; omega
    simp only [c1, c2, c3, c4, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_sub_of_le _ 87 (UInt64.le_iff_toNat_le.mpr (by rw [h64]; show 87 ≤ 87 + n.toNat; omega)),
      h64, hnu8]
    have : (87 : UInt64).toNat = 87 := rfl
    rw [this, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)]

private theorem parseHex4_ctrl (b : UInt8) (hb : b.toNat < 32) :
    parseHex4 48 48 (hexDigitLower (b.toUInt64 >>> 4)) (hexDigitLower (b.toUInt64 &&& 15)) =
      some b.toUInt64 := by
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have hhi : (b.toUInt64 >>> 4).toNat < 16 := by
    rw [UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 by decide, hb64,
      Nat.shiftRight_eq_div_pow]
    omega
  have hlo : (b.toUInt64 &&& 15).toNat < 16 := by
    rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  unfold parseHex4
  dsimp only
  have h0 : hexValU8 48 = 0 := by decide
  rw [h0, hexValU8_hexDigitLower _ hhi, hexValU8_hexDigitLower _ hlo]
  have hne255_0 : u8Eq 0 255 = false := by decide
  have hhi_u8 : (b.toUInt64 >>> 4).toUInt8.toNat = b.toNat / 16 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 by decide,
      hb64, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  have hlo_u8 : (b.toUInt64 &&& 15).toUInt8.toNat = b.toNat % 16 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, hb64, Nat.mod_eq_of_lt (by omega)]
  have h255 : (255 : UInt8).toNat = 255 := rfl
  have hne255_hi : u8Eq (b.toUInt64 >>> 4).toUInt8 255 = false := by
    rw [u8Eq_eq_decide]
    have hne : (b.toUInt64 >>> 4).toUInt8 ≠ 255 := u8_ne_of_toNat (by omega)
    simp only [hne, decide_false]
  have hne255_lo : u8Eq (b.toUInt64 &&& 15).toUInt8 255 = false := by
    rw [u8Eq_eq_decide]
    have hne : (b.toUInt64 &&& 15).toUInt8 ≠ 255 := u8_ne_of_toNat (by omega)
    simp only [hne, decide_false]
  simp only [hne255_0, hne255_hi, hne255_lo, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, show (0 : UInt8).toUInt64.toNat = 0 by decide, Nat.zero_testBit,
    Bool.and_false, Bool.false_or, UInt8.toNat_toUInt64, hhi_u8, hlo_u8, hb64,
    show (4 : UInt64).toNat % 64 = 4 by decide]
  by_cases hi : i < 4
  · have hge : ¬ 4 ≤ i := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.and_false, Bool.false_or]
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]
    simp [hi]
  · by_cases hi64 : i < 64
    · have hge : 4 ≤ i := by omega
      have hlo0 : (b.toNat % 16).testBit i = false := by
        rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]; simp [show ¬ i < 4 by omega]
      simp only [hi64, hge, decide_true, Bool.true_and, hlo0, Bool.or_false]
      have hdiv : (b.toNat / 2 ^ 4).testBit (i - 4) = b.toNat.testBit (4 + (i - 4)) := by
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      rw [show (16 : Nat) = 2 ^ 4 by decide, hdiv, show 4 + (i - 4) = i by omega]
    · have hb0 : b.toNat.testBit i = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
        · rfl
        · have : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hlo0 : (b.toNat % 16).testBit i = false := by
        rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]; simp [show ¬ i < 4 by omega]
      simp [hi64, hlo0, hb0]

private theorem unescapeJsonStrRev_escapeOneByte (acc : List UInt8) (b : UInt8) (rest : List UInt8) :
    unescapeJsonStrRev acc (escapeOneByte b ++ rest) = unescapeJsonStrRev (b :: acc) rest := by
  unfold escapeOneByte
  cases h34 : u8Eq b 34
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h92 : u8Eq b 92
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h8 : u8Eq b 8
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h12 : u8Eq b 12
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h10 : u8Eq b 10
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases h13 : u8Eq b 13
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases h9 : u8Eq b 9
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases h32 : u64Lt b.toUInt64 32
                · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
                  conv => lhs; unfold unescapeJsonStrRev
                  simp [h32, h92]
                · simp only [↓reduceIte, List.cons_append, List.nil_append]
                  have hb32 : b.toNat < 32 := (u8_u64Lt_iff b 32 (by decide)).mp h32
                  conv => lhs; unfold unescapeJsonStrRev
                  have hlt128 : u64Lt b.toUInt64 128 = true := by
                    rw [u8_u64Lt_iff b 128 (by decide)]; exact Nat.lt_trans hb32 (by decide)
                  have hto8 : b.toUInt64.toUInt8 = b := u8_toUInt64_toUInt8 b
                  simp only [show u64Lt (92 : UInt8).toUInt64 32 = false by decide,
                    show u8Eq 92 92 = true by decide,
                    show u8Eq 117 34 = false by decide, show u8Eq 117 92 = false by decide,
                    show u8Eq 117 47 = false by decide, show u8Eq 117 98 = false by decide,
                    show u8Eq 117 102 = false by decide, show u8Eq 117 110 = false by decide,
                    show u8Eq 117 114 = false by decide, show u8Eq 117 116 = false by decide,
                    show u8Eq 117 117 = true by decide,
                    Bool.false_eq_true, ↓reduceIte,
                    parseHex4_ctrl b hb32, hlt128, hto8]
              · have hb : b = 9 := of_decide_eq_true (by rwa [u8Eq_eq_decide] at h9)
                subst hb; rfl
            · have hb : b = 13 := of_decide_eq_true (by rwa [u8Eq_eq_decide] at h13)
              subst hb; rfl
          · have hb : b = 10 := of_decide_eq_true (by rwa [u8Eq_eq_decide] at h10)
            subst hb; rfl
        · have hb : b = 12 := of_decide_eq_true (by rwa [u8Eq_eq_decide] at h12)
          subst hb; rfl
      · have hb : b = 8 := of_decide_eq_true (by rwa [u8Eq_eq_decide] at h8)
        subst hb; rfl
    · have hb : b = 92 := of_decide_eq_true (by rwa [u8Eq_eq_decide] at h92)
      subst hb; rfl
  · have hb : b = 34 := of_decide_eq_true (by rwa [u8Eq_eq_decide] at h34)
    subst hb; rfl

private theorem unescapeJsonStrRev_escapeJsonStrBytes (acc bs : List UInt8) :
    unescapeJsonStrRev acc (escapeJsonStrBytes bs) = some (acc.reverse ++ bs) := by
  rw [escapeJsonStrBytes_eq_flatMap]
  induction bs generalizing acc with
  | nil => simp [unescapeJsonStrRev, revAcc_eq]
  | cons b rest ih =>
    rw [List.flatMap_cons, unescapeJsonStrRev_escapeOneByte, ih]
    simp [List.reverse_cons, List.append_assoc]

/-- **Universal string escape/unescape roundtrip:** for EVERY byte list `bs`,
`unescapeJsonStrBytes (escapeJsonStrBytes bs) = some bs`. -/
theorem unescapeJsonStrBytes_escapeJsonStrBytes (bs : List UInt8) :
    unescapeJsonStrBytes (escapeJsonStrBytes bs) = some bs := by
  simpa [unescapeJsonStrBytes] using unescapeJsonStrRev_escapeJsonStrBytes [] bs

/-- Plain printable ASCII bytes (no `"`, `\`, or control bytes `< 0x20`) escape to themselves
and unescape back identically. -/
theorem escape_unescape_plain_ascii (bs : List UInt8)
    (h : ∀ b ∈ bs, 32 ≤ b.toNat ∧ b.toNat < 128 ∧ b ≠ 34 ∧ b ≠ 92) :
    escapeJsonStrBytes bs = bs ∧ unescapeJsonStrBytes (escapeJsonStrBytes bs) = some bs := by
  refine ⟨?_, unescapeJsonStrBytes_escapeJsonStrBytes bs⟩
  rw [escapeJsonStrBytes_eq_flatMap]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb := h b (List.mem_cons_self ..)
    have h34 : u8Eq b 34 = false := by rw [u8Eq_eq_decide]; simp [hb.2.2.1]
    have h92 : u8Eq b 92 = false := by rw [u8Eq_eq_decide]; simp [hb.2.2.2]
    have h8 : u8Eq b 8 = false := by
      rw [u8Eq_eq_decide]
      have hne : b ≠ 8 := u8_ne_of_toNat (by rw [show (8 : UInt8).toNat = 8 by rfl]; omega)
      simp [hne]
    have h12 : u8Eq b 12 = false := by
      rw [u8Eq_eq_decide]
      have hne : b ≠ 12 := u8_ne_of_toNat (by rw [show (12 : UInt8).toNat = 12 by rfl]; omega)
      simp [hne]
    have h10 : u8Eq b 10 = false := by
      rw [u8Eq_eq_decide]
      have hne : b ≠ 10 := u8_ne_of_toNat (by rw [show (10 : UInt8).toNat = 10 by rfl]; omega)
      simp [hne]
    have h13 : u8Eq b 13 = false := by
      rw [u8Eq_eq_decide]
      have hne : b ≠ 13 := u8_ne_of_toNat (by rw [show (13 : UInt8).toNat = 13 by rfl]; omega)
      simp [hne]
    have h9 : u8Eq b 9 = false := by
      rw [u8Eq_eq_decide]
      have hne : b ≠ 9 := u8_ne_of_toNat (by rw [show (9 : UInt8).toNat = 9 by rfl]; omega)
      simp [hne]
    have h32 : u64Lt b.toUInt64 32 = false := by
      cases hc : u64Lt b.toUInt64 32
      · rfl
      · have := (u8_u64Lt_iff b 32 (by decide)).mp hc
        have : (32 : UInt64).toNat = 32 := rfl; omega
    have hone : escapeOneByte b = [b] := by
      unfold escapeOneByte
      simp [h34, h92, h8, h12, h10, h13, h9, h32]
    rw [List.flatMap_cons, hone, List.singleton_append, ih (fun x hx => h x (List.mem_cons_of_mem b hx))]

private theorem scanJsonStrRaw_plain_byte (accRev : List UInt8) (x : UInt8) (rest : List UInt8)
    (h1 : u8Eq x 34 = false) (h2 : u8Eq x 92 = false) (h3 : u64Lt x.toUInt64 32 = false) :
    scanJsonStrRaw accRev (x :: rest) = scanJsonStrRaw (x :: accRev) rest := by
  conv => lhs; unfold scanJsonStrRaw
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

private theorem scanJsonStrRaw_escapeOneByte (accRev : List UInt8) (b : UInt8) (rest : List UInt8) :
    scanJsonStrRaw accRev (escapeOneByte b ++ rest) =
      scanJsonStrRaw ((escapeOneByte b).reverse ++ accRev) rest := by
  unfold escapeOneByte
  cases h34 : u8Eq b 34
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h92 : u8Eq b 92
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h8 : u8Eq b 8
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h12 : u8Eq b 12
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h10 : u8Eq b 10
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases h13 : u8Eq b 13
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases h9 : u8Eq b 9
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases h32 : u64Lt b.toUInt64 32
                · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append,
                    List.reverse_cons, List.reverse_nil, List.nil_append]
                  exact scanJsonStrRaw_plain_byte accRev b rest h34 h92 h32
                · simp only [↓reduceIte, List.cons_append, List.nil_append,
                    List.reverse_cons, List.reverse_nil]
                  have hb32 : b.toNat < 32 := (u8_u64Lt_iff b 32 (by decide)).mp h32
                  have hhi_hex : ∀ n : UInt64, n.toNat < 16 →
                      u8Eq (hexDigitLower n) 34 = false ∧
                      u8Eq (hexDigitLower n) 92 = false ∧
                      u64Lt (hexDigitLower n).toUInt64 32 = false := by
                    intro n hn
                    have h15 : (n &&& 15) = n := UInt64.toNat_inj.mp (by
                      rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 by decide,
                        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn])
                    have hnu8 : n.toUInt8.toNat = n.toNat := by
                      rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
                    have hrange : (48 ≤ (hexDigitLower n).toNat ∧ (hexDigitLower n).toNat ≤ 57) ∨
                        (97 ≤ (hexDigitLower n).toNat ∧ (hexDigitLower n).toNat ≤ 102) := by
                      unfold hexDigitLower; dsimp only; rw [h15]
                      rw [u64Lt_eq_decide (by omega) (by decide), show (10 : UInt64).toNat = 10 by rfl]
                      by_cases h10 : n.toNat < 10
                      · simp only [h10, decide_true, ↓reduceIte]
                        left; rw [UInt8.toNat_add, hnu8, show (48 : UInt8).toNat = 48 by rfl,
                          Nat.mod_eq_of_lt (by omega)]; omega
                      · simp only [h10, decide_false, Bool.false_eq_true, ↓reduceIte]
                        right; rw [UInt8.toNat_add, hnu8, show (87 : UInt8).toNat = 87 by rfl,
                          Nat.mod_eq_of_lt (by omega)]; omega
                    refine ⟨?_, ?_, ?_⟩
                    · rw [u8Eq_eq_decide]
                      exact decide_eq_false (u8_ne_of_toNat (by rw [show (34 : UInt8).toNat = 34 by rfl]; omega))
                    · rw [u8Eq_eq_decide]
                      exact decide_eq_false (u8_ne_of_toNat (by rw [show (92 : UInt8).toNat = 92 by rfl]; omega))
                    · cases hc : u64Lt (hexDigitLower n).toUInt64 32
                      · rfl
                      · have := (u8_u64Lt_iff _ 32 (by decide)).mp hc
                        have : (32 : UInt64).toNat = 32 := rfl; omega
                  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
                  have hhi : (b.toUInt64 >>> 4).toNat < 16 := by
                    rw [UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 by decide,
                      hb64, Nat.shiftRight_eq_div_pow]; omega
                  have hlo : (b.toUInt64 &&& 15).toNat < 16 := by
                    rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 by decide,
                      Nat.and_two_pow_sub_one_eq_mod]; omega
                  have p1 := hhi_hex _ hhi
                  have p2 := hhi_hex _ hlo
                  have h48_1 : u8Eq 48 34 = false := by decide
                  have h48_2 : u8Eq 48 92 = false := by decide
                  have h48_3 : u64Lt (48 : UInt8).toUInt64 32 = false := by decide
                  have hstep1 : scanJsonStrRaw accRev
                      (92 :: 117 :: 48 :: 48 :: hexDigitLower (b.toUInt64 >>> 4) ::
                        hexDigitLower (b.toUInt64 &&& 15) :: rest) =
                      scanJsonStrRaw (117 :: 92 :: accRev)
                        (48 :: 48 :: hexDigitLower (b.toUInt64 >>> 4) ::
                          hexDigitLower (b.toUInt64 &&& 15) :: rest) := rfl
                  rw [hstep1,
                    scanJsonStrRaw_plain_byte _ 48 _ h48_1 h48_2 h48_3,
                    scanJsonStrRaw_plain_byte _ 48 _ h48_1 h48_2 h48_3,
                    scanJsonStrRaw_plain_byte _ _ _ p1.1 p1.2.1 p1.2.2,
                    scanJsonStrRaw_plain_byte _ _ _ p2.1 p2.2.1 p2.2.2]
              · simp only [↓reduceIte, List.cons_append, List.nil_append, List.reverse_cons,
                  List.reverse_nil]
                rfl
            · simp only [↓reduceIte, List.cons_append, List.nil_append, List.reverse_cons,
                List.reverse_nil]
              rfl
          · simp only [↓reduceIte, List.cons_append, List.nil_append, List.reverse_cons,
              List.reverse_nil]
            rfl
        · simp only [↓reduceIte, List.cons_append, List.nil_append, List.reverse_cons,
            List.reverse_nil]
          rfl
      · simp only [↓reduceIte, List.cons_append, List.nil_append, List.reverse_cons,
          List.reverse_nil]
        rfl
    · simp only [↓reduceIte, List.cons_append, List.nil_append, List.reverse_cons,
        List.reverse_nil]
      rfl
  · simp only [↓reduceIte, List.cons_append, List.nil_append, List.reverse_cons,
      List.reverse_nil]
    rfl

private theorem scanJsonStrRaw_escapeJsonStrBytes (accRev bs tail : List UInt8) :
    scanJsonStrRaw accRev (escapeJsonStrBytes bs ++ 34 :: tail) =
      some (accRev.reverse ++ escapeJsonStrBytes bs, tail) := by
  rw [escapeJsonStrBytes_eq_flatMap]
  induction bs generalizing accRev with
  | nil =>
    rw [List.flatMap_nil, List.nil_append, List.append_nil]
    unfold scanJsonStrRaw
    simp only [show u8Eq 34 34 = true by decide, ↓reduceIte, revAcc_eq, List.append_nil]
  | cons b rest ih =>
    rw [List.flatMap_cons, List.append_assoc, scanJsonStrRaw_escapeOneByte, ih]
    simp [List.reverse_append, List.append_assoc]

private theorem sanitizeUtf8Rev_escapeOneByte_ascii (acc : List UInt8) (b : UInt8)
    (hb : b.toNat < 128) (tail : List UInt8) :
    sanitizeUtf8Rev acc (escapeOneByte b ++ tail) =
      sanitizeUtf8Rev ((escapeOneByte b).reverse ++ acc) tail := by
  have hall : ∀ x ∈ escapeOneByte b, x.toNat < 128 := by
    intro x hx
    unfold escapeOneByte at hx
    split at hx
    · simp at hx; rcases hx with rfl | rfl <;> decide
    · split at hx
      · simp at hx; rcases hx with rfl | rfl <;> decide
      · split at hx
        · simp at hx; rcases hx with rfl | rfl <;> decide
        · split at hx
          · simp at hx; rcases hx with rfl | rfl <;> decide
          · split at hx
            · simp at hx; rcases hx with rfl | rfl <;> decide
            · split at hx
              · simp at hx; rcases hx with rfl | rfl <;> decide
              · split at hx
                · simp at hx; rcases hx with rfl | rfl <;> decide
                · split at hx
                  · have hhex : ∀ n : UInt64, (hexDigitLower n).toNat < 128 := by
                      intro n; unfold hexDigitLower; dsimp only
                      have h15 : (n &&& 15).toNat < 16 := by
                        rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 by decide,
                          Nat.and_two_pow_sub_one_eq_mod]; omega
                      have hu8 : (n &&& 15).toUInt8.toNat = (n &&& 15).toNat := by
                        rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
                      split
                      · rw [UInt8.toNat_add, hu8, show (48 : UInt8).toNat = 48 by rfl,
                          Nat.mod_eq_of_lt (by omega)]; omega
                      · rw [UInt8.toNat_add, hu8, show (87 : UInt8).toNat = 87 by rfl,
                          Nat.mod_eq_of_lt (by omega)]; omega
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                    · decide
                    · decide
                    · decide
                    · decide
                    · exact hhex _
                    · exact hhex _
                  · simp at hx; subst hx; exact hb
  have hstep : ∀ (xs acc' : List UInt8), (∀ x ∈ xs, x.toNat < 128) →
      sanitizeUtf8Rev acc' (xs ++ tail) = sanitizeUtf8Rev (xs.reverse ++ acc') tail := by
    intro xs
    induction xs with
    | nil => intro acc' _; simp
    | cons y ys ih =>
      intro acc' hy
      have hy0 : y.toNat < 128 := hy y (List.mem_cons_self ..)
      have hlt : u64Lt y.toUInt64 128 = true := (u8_u64Lt_iff y 128 (by decide)).mpr hy0
      rw [List.cons_append]
      conv => lhs; unfold sanitizeUtf8Rev
      simp only [hlt, ↓reduceIte]
      rw [ih (y :: acc') (fun z hz => hy z (List.mem_cons_of_mem y hz))]
      simp [List.reverse_cons, List.append_assoc]
  exact hstep (escapeOneByte b) acc hall

private theorem escapeOneByte_high {b : UInt8} (hb : 128 ≤ b.toNat) : escapeOneByte b = [b] := by
  have h34 : u8Eq b 34 = false := by
    rw [u8Eq_eq_decide]
    have hne : b ≠ 34 := u8_ne_of_toNat (by rw [show (34 : UInt8).toNat = 34 by rfl]; omega)
    simp only [hne, decide_false]
  have h92 : u8Eq b 92 = false := by
    rw [u8Eq_eq_decide]
    have hne : b ≠ 92 := u8_ne_of_toNat (by rw [show (92 : UInt8).toNat = 92 by rfl]; omega)
    simp only [hne, decide_false]
  have h8 : u8Eq b 8 = false := by
    rw [u8Eq_eq_decide]
    have hne : b ≠ 8 := u8_ne_of_toNat (by rw [show (8 : UInt8).toNat = 8 by rfl]; omega)
    simp only [hne, decide_false]
  have h12 : u8Eq b 12 = false := by
    rw [u8Eq_eq_decide]
    have hne : b ≠ 12 := u8_ne_of_toNat (by rw [show (12 : UInt8).toNat = 12 by rfl]; omega)
    simp only [hne, decide_false]
  have h10 : u8Eq b 10 = false := by
    rw [u8Eq_eq_decide]
    have hne : b ≠ 10 := u8_ne_of_toNat (by rw [show (10 : UInt8).toNat = 10 by rfl]; omega)
    simp only [hne, decide_false]
  have h13 : u8Eq b 13 = false := by
    rw [u8Eq_eq_decide]
    have hne : b ≠ 13 := u8_ne_of_toNat (by rw [show (13 : UInt8).toNat = 13 by rfl]; omega)
    simp only [hne, decide_false]
  have h9 : u8Eq b 9 = false := by
    rw [u8Eq_eq_decide]
    have hne : b ≠ 9 := u8_ne_of_toNat (by rw [show (9 : UInt8).toNat = 9 by rfl]; omega)
    simp only [hne, decide_false]
  have h32 : u64Lt b.toUInt64 32 = false := by
    cases hc : u64Lt b.toUInt64 32
    · rfl
    · have := (u8_u64Lt_iff b 32 (by decide)).mp hc
      have : (32 : UInt64).toNat = 32 := rfl; omega
  unfold escapeOneByte
  simp [h34, h92, h8, h12, h10, h13, h9, h32]

private theorem sanitizeUtf8Rev_escape_utf8Encode (acc : List UInt8) (m : List Char) (tail : List UInt8) :
    sanitizeUtf8Rev acc (escapeJsonStrBytes (List.flatMap String.utf8EncodeChar m) ++ tail) =
      sanitizeUtf8Rev ((escapeJsonStrBytes (List.flatMap String.utf8EncodeChar m)).reverse ++ acc) tail := by
  rw [escapeJsonStrBytes_eq_flatMap]
  induction m generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.append_assoc]
    by_cases h1 : c.val.toNat ≤ 127
    · have henc : String.utf8EncodeChar c = [UInt8.ofNat c.val.toNat] := by
        unfold String.utf8EncodeChar; dsimp only; simp only [h1, ↓reduceIte]
      have hlt : (UInt8.ofNat c.val.toNat).toNat < 128 := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
      rw [henc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        sanitizeUtf8Rev_escapeOneByte_ascii acc _ hlt, ih]
      simp [List.reverse_append, List.append_assoc]
    · have hallHi : ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat := by
        intro b hb
        unfold String.utf8EncodeChar at hb
        dsimp only at hb
        simp only [h1, ↓reduceIte] at hb
        split at hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;>
          (rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
        · split at hb
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl <;>
            (rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl <;>
            (rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
      have hsame : List.flatMap escapeOneByte (String.utf8EncodeChar c) = String.utf8EncodeChar c := by
        have haux : ∀ xs : List UInt8, (∀ b ∈ xs, 128 ≤ b.toNat) → List.flatMap escapeOneByte xs = xs := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hy
            rw [List.flatMap_cons, escapeOneByte_high (hy y (List.mem_cons_self ..)),
              List.singleton_append, ihy (fun z hz => hy z (List.mem_cons_of_mem y hz))]
        exact haux _ hallHi
      rw [hsame, sanitizeUtf8Rev_utf8EncodeChar, ih]
      simp [List.reverse_append, List.append_assoc]

/-- **Universal `jStr` codec roundtrip:** EVERY Lean `String` (ASCII, quotes, backslashes,
control bytes, newlines, tabs, AND arbitrary 2-, 3-, and 4-byte UTF-8 Unicode) encodes and
parses back losslessly. -/
theorem parseJson_encodeJson_str_all (s : String) :
    parseJson (encodeJson (.jStr s)) = some (.jStr s) := by
  have hencBytes : encodeJsonBytes (.jStr s) = 34 :: (escapeJsonStrBytes (bytesOfStr s) ++ [34]) := by
    unfold encodeJsonBytes encodeJsonRev escapeJsonStrBytes
    rw [escapeJsonStrRev_eq, escapeJsonStrRev_eq, revAcc_eq, revAcc_eq]
    simp [List.reverse_cons]
  rcases s.isValidUTF8 with ⟨m, hm⟩
  have hbytes : bytesOfStr s = List.flatMap String.utf8EncodeChar m := by
    unfold bytesOfStr; rw [hm]; simp [List.utf8Encode]
  have hsan : sanitizeUtf8 (encodeJsonBytes (.jStr s)) = encodeJsonBytes (.jStr s) := by
    rw [hencBytes, hbytes]
    unfold sanitizeUtf8
    conv => lhs; arg 2; unfold sanitizeUtf8Rev
    simp only [show u64Lt (34 : UInt8).toUInt64 128 = true by decide, ↓reduceIte]
    rw [sanitizeUtf8Rev_escape_utf8Encode [34] m [34]]
    conv => lhs; arg 2; unfold sanitizeUtf8Rev
    simp only [show u64Lt (34 : UInt8).toUInt64 128 = true by decide, ↓reduceIte]
    unfold sanitizeUtf8Rev
    rw [revAcc_eq]
    simp [List.reverse_cons]
  unfold parseJson parseJsonBytes encodeJson
  rw [bytesOfStr_utf8StrOfBytes_eq_sanitizeUtf8, hsan, hencBytes]
  have hws : skipWs (34 :: (escapeJsonStrBytes (bytesOfStr s) ++ [34])) =
      34 :: (escapeJsonStrBytes (bytesOfStr s) ++ [34]) := by
    unfold skipWs; simp [show isSpaceByte 34 = false by decide]
  dsimp only
  rw [hws]
  conv => lhs; unfold parseStep
  simp only [show u8Eq 34 91 = false by decide, show u8Eq 34 123 = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  have hsc : parseScalar (34 :: (escapeJsonStrBytes (bytesOfStr s) ++ [34])) =
      some (.jStr s, []) := by
    unfold parseScalar parseJsonStrAfterQuote
    simp only [show u8Eq 34 110 = false by decide, show u8Eq 34 116 = false by decide,
      show u8Eq 34 102 = false by decide, show u8Eq 34 34 = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [scanJsonStrRaw_escapeJsonStrBytes [] (bytesOfStr s) []]
    simp only [List.reverse_nil, List.nil_append, unescapeJsonStrBytes_escapeJsonStrBytes,
      utf8StrOfBytes_bytesOfStr]
  rw [hsc]
  simp only [skipWs]
  rfl

/-- Concrete string roundtrip covering plain ASCII, quotes, backslashes, newlines, tabs,
and control characters. -/
theorem parseJson_encodeJson_str :
    parseJson (encodeJson (.jStr "hello \"world\" \\ \n\t\r")) =
      some (.jStr "hello \"world\" \\ \n\t\r") :=
  parseJson_encodeJson_str_all "hello \"world\" \\ \n\t\r"

/-- `\u0041` decodes to `"A"`. -/
theorem parseJson_unicode_escape_u0041 :
    parseJson "\"\\u0041\"" = some (.jStr "A") := by
  rfl

/-- 2-byte (`\u00e9` = `é`), 3-byte (`\u2014` = `—`), and 4-byte surrogate-pair
(`\ud83d\ude00` = `😀`) Unicode escapes decode into valid UTF-8 strings. -/
theorem parseJson_unicode_escapes_utf8 :
    parseJson "\"caf\\u00e9 \\u2014 \\ud83d\\ude00\"" = some (.jStr "café — 😀") := by
  rfl

/-! ## 4. Universal Null, Bool, and Signed `< 2^63` Integer Roundtrips -/

theorem parseJson_jNull : parseJson "null" = some .jNull := by rfl

theorem parseJson_encodeJson_null : parseJson (encodeJson .jNull) = some .jNull := by rfl

theorem parseJson_jBool (b : Bool) :
    parseJson (if b then "true" else "false") = some (.jBool b) := by
  cases b <;> rfl

theorem parseJson_encodeJson_bool (b : Bool) :
    parseJson (encodeJson (.jBool b)) = some (.jBool b) := by
  cases b <;> rfl

/-- **Universal `< 2^63` integer magnitude soundness:** `parseIntDigits` preserves the `< 2^63`
unboxed `IxCC` immediate bound across every digit step. -/
private theorem parseIntDigits_lt_2p63 (acc : UInt64) (hacc : acc.toNat < 2 ^ 63)
    (bs : List UInt8) (mag : UInt64) (rest : List UInt8)
    (h : parseIntDigits acc bs = some (mag, rest)) : mag.toNat < 2 ^ 63 := by
  induction bs generalizing acc with
  | nil =>
    simp only [parseIntDigits, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hacc
  | cons b tl ih =>
    unfold parseIntDigits at h
    cases hdig : isDigitByte b
    · simp only [hdig, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hacc
    · simp only [hdig, ↓reduceIte] at h
      unfold isDigitByte at hdig
      simp only [Bool.and_eq_true] at hdig
      have hlo := (u64Lt_u8_iff 47 b (by decide)).mp hdig.1
      have hhi := (u8_u64Lt_iff b 58 (by decide)).mp hdig.2
      have h47 : (47 : UInt64).toNat = 47 := rfl
      have h58 : (58 : UInt64).toNat = 58 := rfl
      have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
      have hd : (b.toUInt64 - 48).toNat = b.toNat - 48 := by
        have hle : (48 : UInt64) ≤ b.toUInt64 := UInt64.le_iff_toNat_le.mpr (by rw [hb64]; show 48 ≤ b.toNat; omega)
        rw [UInt64.toNat_sub_of_le b.toUInt64 48 hle, hb64]; rfl
      let maxD : UInt64 := 922337203685477580
      have hmax : maxD.toNat = 922337203685477580 := by decide
      have h3 : u64Lt maxD acc = decide (922337203685477580 < acc.toNat) := by
        rw [u64Lt_eq_decide (by omega) hacc, hmax]
      change (if u64Lt maxD acc = true then none
        else if (u64Eq acc maxD && u64Lt 7 (b.toUInt64 - 48)) = true then none
        else parseIntDigits (acc * 10 + (b.toUInt64 - 48)) tl) = some (mag, rest) at h
      rw [h3] at h
      by_cases hgt : 922337203685477580 < acc.toNat
      · simp [hgt] at h
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        have h4 : u64Lt 7 (b.toUInt64 - 48) = decide (7 < b.toNat - 48) := by
          rw [u64Lt_eq_decide (by decide) (by omega), hd]; rfl
        have heq : u64Eq acc maxD = decide (acc.toNat = 922337203685477580) := by
          rw [u64Eq_eq_decide]
          by_cases h' : acc = maxD
          · subst h'; simp [hmax]
          · have hne : acc.toNat ≠ 922337203685477580 := fun hn =>
              h' (UInt64.toNat_inj.mp (by omega))
            simp [h', hne]
        rw [heq, h4] at h
        by_cases hcap : acc.toNat = 922337203685477580 ∧ 7 < b.toNat - 48
        · simp [hcap.1, hcap.2] at h
        · have hcond : (decide (acc.toNat = 922337203685477580) && decide (7 < b.toNat - 48)) = false := by
            cases ha : decide (acc.toNat = 922337203685477580) <;>
            cases hb' : decide (7 < b.toNat - 48) <;> simp_all
          rw [hcond] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hmul : (acc * 10).toNat = acc.toNat * 10 := by
            rw [UInt64.toNat_mul, show (10 : UInt64).toNat = 10 by rfl, Nat.mod_eq_of_lt (by omega)]
          have hadd : (acc * 10 + (b.toUInt64 - 48)).toNat = acc.toNat * 10 + (b.toNat - 48) := by
            rw [UInt64.toNat_add, hmul, hd, Nat.mod_eq_of_lt (by omega)]
          exact ih (acc * 10 + (b.toUInt64 - 48)) (by omega) h

/-- **Universal `parseNum` `< 2^63` soundness:** every number accepted by `parseNum` produces a
`.jInt isNeg mag` whose magnitude strictly satisfies `mag.toNat < 2^63`. -/
theorem parseNum_mag_lt_2p63 (bs : List UInt8) (v : JsonVal) (rest : List UInt8)
    (h : parseNum bs = some (v, rest)) :
    ∃ isNeg mag, v = .jInt isNeg mag ∧ mag.toNat < 2 ^ 63 := by
  have hdigits : ∀ (isNeg : Bool) (digits : List UInt8),
      (match digits with
      | [] => none
      | d0 :: rest =>
        if u8Eq d0 48 then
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
        else none) = some (v, rest) →
      ∃ isNeg' mag, v = .jInt isNeg' mag ∧ mag.toNat < 2 ^ 63 := by
    intro isNeg digits hd
    cases digits with
    | nil => cases hd
    | cons d0 tl =>
      cases h0 : u8Eq d0 48
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hd
        cases h19 : (u64Lt 48 d0.toUInt64 && u64Lt d0.toUInt64 58)
        · simp only [h19, Bool.false_eq_true, ↓reduceIte] at hd; cases hd
        · simp only [h19, ↓reduceIte] at hd
          have h19' := (Bool.and_eq_true _ _).mp h19
          have hlo := (u64Lt_u8_iff 48 d0 (by decide)).mp h19'.1
          have hhi := (u8_u64Lt_iff d0 58 (by decide)).mp h19'.2
          have h48 : (48 : UInt64).toNat = 48 := rfl
          have h58 : (58 : UInt64).toNat = 58 := rfl
          have hd064 : d0.toUInt64.toNat = d0.toNat := UInt8.toNat_toUInt64 d0
          have hdig : (d0.toUInt64 - 48).toNat < 2 ^ 63 := by
            have hle : (48 : UInt64) ≤ d0.toUInt64 := UInt64.le_iff_toNat_le.mpr (by rw [hd064]; show 48 ≤ d0.toNat; omega)
            rw [UInt64.toNat_sub_of_le d0.toUInt64 48 hle, hd064]; omega
          cases hpi : parseIntDigits (d0.toUInt64 - 48) tl with
          | none => simp only [hpi] at hd; cases hd
          | some res =>
            rcases res with ⟨mag, afterInt⟩
            simp only [hpi] at hd
            cases hfe : skipFracExp afterInt with
            | none => simp only [hfe] at hd; cases hd
            | some rem =>
              simp only [hfe, Option.some.injEq, Prod.mk.injEq] at hd
              exact ⟨isNeg, mag, hd.1.symm, parseIntDigits_lt_2p63 _ hdig tl mag afterInt hpi⟩
      · simp only [h0, ↓reduceIte] at hd
        cases tl with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          exact ⟨isNeg, 0, hd.1.symm, by decide⟩
        | cons nxt more =>
          cases hnd : isDigitByte nxt
          · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hd
            cases hfe : skipFracExp (nxt :: more) with
            | none => simp only [hfe] at hd; cases hd
            | some rem =>
              simp only [hfe, Option.some.injEq, Prod.mk.injEq] at hd
              exact ⟨isNeg, 0, hd.1.symm, by decide⟩
          · simp only [hnd, ↓reduceIte] at hd; cases hd
  unfold parseNum at h
  cases bs with
  | nil => exact hdigits false [] h
  | cons b tl =>
    cases hm : u8Eq b 45
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      exact hdigits false (b :: tl) h
    · simp only [hm, ↓reduceIte] at h
      exact hdigits true tl h

/-- Representative unsigned and signed integer roundtrips, including `0`, small integers,
Unix timestamps, and the maximum 63-bit immediate `2^63 - 1`. -/
theorem parseJson_encodeJson_u64_sample :
    parseJson (encodeJson (.jInt false 0)) = some (.jInt false 0) ∧
    parseJson (encodeJson (.jInt false 42)) = some (.jInt false 42) ∧
    parseJson (encodeJson (.jInt true 42)) = some (.jInt true 42) ∧
    parseJson (encodeJson (.jInt false 1700000000)) = some (.jInt false 1700000000) ∧
    parseJson (encodeJson (.jInt false 9223372036854775807)) =
      some (.jInt false 9223372036854775807) := by
  with_unfolding_all
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Fail-Closed RFC 8259 Rejection Controls -/

theorem parseJson_rejects_empty : parseJson "" = none := by rfl

theorem parseJson_rejects_whitespace_only : parseJson "   \n\t\r  " = none := by rfl

theorem parseJson_rejects_trailing_garbage : parseJson "true false" = none := by rfl

theorem parseJson_rejects_unterminated_str : parseJson "\"hello" = none := by rfl

theorem parseJson_rejects_unescaped_ctrl : parseJson "\"a\nb\"" = none := by rfl

theorem parseJson_rejects_trailing_comma_arr : parseJson "[1, 2,]" = none := by rfl

theorem parseJson_rejects_trailing_comma_obj : parseJson "{\"a\": 1,}" = none := by rfl

theorem parseJson_rejects_unclosed_obj : parseJson "{\"a\": 1" = none := by rfl

/-- 40 nested `[` delimiters strictly exceed `maxJsonDepth` (`32`) and are rejected. -/
theorem parseJson_rejects_excess_depth :
    parseJson "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]" = none := by
  rfl

/-- Duplicate object keys are rejected fail-closed. -/
theorem parseJson_rejects_duplicate_key :
    parseJson "{\"a\": 1, \"a\": 2}" = none := by rfl

/-- Non-string object keys are rejected fail-closed. -/
theorem parseJson_rejects_non_string_key :
    parseJson "{1: 2}" = none := by rfl

/-- Missing colons in object members are rejected fail-closed. -/
theorem parseJson_rejects_missing_colon :
    parseJson "{\"a\" 1}" = none := by rfl

/-- Leading zeros (`01`), dangling decimals (`1.`), incomplete exponents (`1e+`),
integers `≥ 2^63` (`9223372036854775808`), and lone UTF-16 surrogates (`\ud800`) are rejected. -/
theorem parseJson_rejects_malformed_numbers_and_surrogates :
    parseJson "01" = none ∧
    parseJson "1." = none ∧
    parseJson "1e+" = none ∧
    parseJson "9223372036854775808" = none ∧
    parseJson "\"\\ud800\"" = none ∧
    parseJson "\"\\udc00\"" = none ∧
    parseJson "\"\\x\"" = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 6. Realistic OpenAI Tool-Call Response & Floating-Point Verification -/

/-- Realistic OpenAI `/v1/chat/completions` tool-call JSON response. -/
def openaiToolCallJson : String :=
  "{\"id\":\"chatcmpl-123\",\"object\":\"chat.completion\",\"created\":1700000000," ++
  "\"model\":\"gpt-4o\",\"choices\":[{\"index\":0,\"message\":{\"role\":\"assistant\"," ++
  "\"content\":null,\"tool_calls\":[{\"id\":\"call_abc\",\"type\":\"function\"," ++
  "\"function\":{\"name\":\"read_file\",\"arguments\":\"{\\\"path\\\":\\\"hello.txt\\\"}\"}}]}," ++
  "\"finish_reason\":\"tool_calls\"}]}"

set_option maxRecDepth 8192 in
/-- Parses a realistic OpenAI `/v1/chat/completions` tool-call response and verifies exact
extraction of `choices[0].message.tool_calls[0].function.{name, arguments}` (and nested
`arguments` JSON) through `getArr`, `getIdx`, `getField`, `getU64`, and `getStr`. -/
theorem parseJson_openai_tool_call_sample :
    ∃ root choices ch0 msg toolCalls tc0 fnObj argsObj,
      parseJson openaiToolCallJson = some root ∧
      root.getStr "model" = some "gpt-4o" ∧
      root.getU64 "created" = some 1700000000 ∧
      root.getArr "choices" = some choices ∧
      (root.getField "choices").bind (·.getIdx 0) = some ch0 ∧
      ch0.getField "message" = some msg ∧
      msg.getStr "role" = some "assistant" ∧
      msg.getArr "tool_calls" = some toolCalls ∧
      (msg.getField "tool_calls").bind (·.getIdx 0) = some tc0 ∧
      tc0.getField "function" = some fnObj ∧
      fnObj.getStr "name" = some "read_file" ∧
      fnObj.getStr "arguments" = some "{\"path\":\"hello.txt\"}" ∧
      parseJson "{\"path\":\"hello.txt\"}" = some argsObj ∧
      argsObj.getStr "path" = some "hello.txt" := by
  let fnVal : JsonVal := .jObj [
    ("name", .jStr "read_file"),
    ("arguments", .jStr "{\"path\":\"hello.txt\"}")
  ]
  let tc0Val : JsonVal := .jObj [
    ("id", .jStr "call_abc"),
    ("type", .jStr "function"),
    ("function", fnVal)
  ]
  let msgVal : JsonVal := .jObj [
    ("role", .jStr "assistant"),
    ("content", .jNull),
    ("tool_calls", .jArr [tc0Val])
  ]
  let ch0Val : JsonVal := .jObj [
    ("index", .jInt false 0),
    ("message", msgVal),
    ("finish_reason", .jStr "tool_calls")
  ]
  let rootVal : JsonVal := .jObj [
    ("id", .jStr "chatcmpl-123"),
    ("object", .jStr "chat.completion"),
    ("created", .jInt false 1700000000),
    ("model", .jStr "gpt-4o"),
    ("choices", .jArr [ch0Val])
  ]
  let argsVal : JsonVal := .jObj [("path", .jStr "hello.txt")]
  refine ⟨rootVal, [ch0Val], ch0Val, msgVal, [tc0Val], tc0Val, fnVal, argsVal,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Floating-point, large unsigned integer, and negative integer fields parse cleanly and
preserve signed integer magnitudes. -/
theorem parseJson_float_accepted :
    ∃ v,
      parseJson "{\"temperature\": 0.7, \"created\": 1700000000, \"neg\": -42}" = some v ∧
      v = .jObj [
        ("temperature", .jInt false 0),
        ("created", .jInt false 1700000000),
        ("neg", .jInt true 42)
      ] ∧
      v.getU64 "temperature" = some 0 ∧
      v.getU64 "created" = some 1700000000 ∧
      v.getField "neg" = some (.jInt true 42) ∧
      v.getU64 "neg" = none := by
  refine ⟨.jObj [
      ("temperature", .jInt false 0),
      ("created", .jInt false 1700000000),
      ("neg", .jInt true 42)
    ], rfl, rfl, rfl, rfl, rfl, rfl⟩

end IxOS.JsonProof

