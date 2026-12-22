module

public import IxCK.Kernel.Checker.Utf8Nat
public import IxCK.Kernel.Verify.StrLitExpr

public section

/-!
# Equivalence proofs for pure-`Nat` UTF-8 string-literal decoding

Proves exact equality between the pure-`Nat` UTF-8 byte-list decoder in
`IxCK/Kernel/Checker/Utf8Nat.lean` and Lean's `String.toList` /
`Ix.Kernel.strLitList` / `Ix.Kernel.strLitToConstructor`, using only Lean's
standard logical axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace Ix.Kernel

private theorem utf8_blt_iff_lt {a b : Nat} : Nat.blt a b = true ↔ a < b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem utf8_blt_eq_false_of_not_lt {a b : Nat} (h : ¬ a < b) :
    Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact absurd (utf8_blt_iff_lt.mp hb) h

private theorem utf8_char_toNat_lt_max (c : Char) : c.toNat < 1114112 := by
  have hv : c.val.toNat.isValidChar := c.valid
  change c.val.toNat < 1114112
  rcases hv with h1 | ⟨_, h2⟩ <;> omega

private theorem utf8_uint8_ofNat_toNat_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem utf8_byteArray_mk_eq_toByteArray (bs : List UInt8) :
    (ByteArray.mk (Array.mk bs) : ByteArray) = bs.toByteArray :=
  ByteArray.ext (by simp)

/-- Every Lean `String`'s UTF-8 byte list equals the flat-map of
`String.utf8EncodeChar` over `s.toList`. -/
theorem string_toByteArray_data_toList_eq_utf8 (s : String) :
    s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
  have h1 : s = String.ofList s.toList := String.ofList_toList.symm
  have h2 : s.toByteArray = (s.toList.flatMap String.utf8EncodeChar).toByteArray := by
    conv => lhs; rw [h1]
    rw [String.toByteArray_ofList, List.utf8Encode, ← utf8_byteArray_mk_eq_toByteArray]
  have h3 : (ByteArray.mk (Array.mk s.toByteArray.data.toList) : ByteArray) = s.toByteArray := by
    cases s.toByteArray
    simp
  have h4 : s.toByteArray.data.toList.toByteArray =
      (s.toList.flatMap String.utf8EncodeChar).toByteArray :=
    (utf8_byteArray_mk_eq_toByteArray _).symm.trans (h3.trans h2)
  exact List.toByteArray_inj.mp h4

/-- Decoding one UTF-8 encoded `Char` prefix recovers `c.toNat` and continues on `rest`
across all four UTF-8 byte widths (1-byte ASCII, 2-byte, 3-byte, and 4-byte scalars). -/
theorem utf8DecodeNatBytes_char_step (c : Char) (rest : List UInt8) :
    utf8DecodeNatBytes (String.utf8EncodeChar c ++ rest) = c.toNat :: utf8DecodeNatBytes rest := by
  have hmax : c.toNat < 1114112 := utf8_char_toNat_lt_max c
  have heq : String.utf8EncodeChar c =
      if c.toNat ≤ 127 then [UInt8.ofNat c.toNat]
      else if c.toNat ≤ 2047 then
        [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)]
      else if c.toNat ≤ 65535 then
        [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128),
         UInt8.ofNat (c.toNat % 64 + 128)]
      else
        [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
         UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] := rfl
  rw [heq]
  generalize c.toNat = n at hmax ⊢
  by_cases h1 : n ≤ 127
  · rw [if_pos h1]
    simp only [List.cons_append, List.nil_append]
    conv => lhs; unfold utf8DecodeNatBytes
    dsimp only
    rw [utf8_uint8_ofNat_toNat_lt (by omega), if_pos (utf8_blt_iff_lt.mpr (by omega))]
  · rw [if_neg h1]
    by_cases h2 : n ≤ 2047
    · rw [if_pos h2]
      simp only [List.cons_append, List.nil_append]
      conv => lhs; unfold utf8DecodeNatBytes
      dsimp only
      have hb0 : (UInt8.ofNat (n / 64 % 32 + 192)).toNat = n / 64 % 32 + 192 :=
        utf8_uint8_ofNat_toNat_lt (by omega)
      have hb1 : (UInt8.ofNat (n % 64 + 128)).toNat = n % 64 + 128 :=
        utf8_uint8_ofNat_toNat_lt (by omega)
      rw [hb0, hb1,
        if_neg (by rw [utf8_blt_eq_false_of_not_lt (by omega)]; decide),
        if_pos (utf8_blt_iff_lt.mpr (by omega))]
      have hmod : n / 64 % 32 = n / 64 := Nat.mod_eq_of_lt (by omega)
      have hcp : (n / 64 % 32 + 192 - 192) * 64 + (n % 64 + 128 - 128) = n := by
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hmod]; omega
      rw [hcp]
    · rw [if_neg h2]
      by_cases h3 : n ≤ 65535
      · rw [if_pos h3]
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold utf8DecodeNatBytes
        dsimp only
        have hb0 : (UInt8.ofNat (n / 4096 % 16 + 224)).toNat = n / 4096 % 16 + 224 :=
          utf8_uint8_ofNat_toNat_lt (by omega)
        have hb1 : (UInt8.ofNat (n / 64 % 64 + 128)).toNat = n / 64 % 64 + 128 :=
          utf8_uint8_ofNat_toNat_lt (by omega)
        have hb2 : (UInt8.ofNat (n % 64 + 128)).toNat = n % 64 + 128 :=
          utf8_uint8_ofNat_toNat_lt (by omega)
        rw [hb0, hb1, hb2,
          if_neg (by rw [utf8_blt_eq_false_of_not_lt (by omega)]; decide),
          if_neg (by rw [utf8_blt_eq_false_of_not_lt (by omega)]; decide),
          if_pos (utf8_blt_iff_lt.mpr (by omega))]
        have hmod : n / 4096 % 16 = n / 4096 := Nat.mod_eq_of_lt (by omega)
        have hd1 : n / 64 = (n / 4096) * 64 + n / 64 % 64 := by
          have h := (Nat.div_add_mod (n / 64) 64).symm
          rw [Nat.div_div_eq_div_mul] at h
          change n / 64 = 64 * (n / 4096) + n / 64 % 64 at h
          omega
        have hd0 : n = (n / 64) * 64 + n % 64 := by
          have h := (Nat.div_add_mod n 64).symm; omega
        have hcp : (n / 4096 % 16 + 224 - 224) * 4096 + (n / 64 % 64 + 128 - 128) * 64 +
            (n % 64 + 128 - 128) = n := by
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, hmod]; omega
        rw [hcp]
      · rw [if_neg h3]
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold utf8DecodeNatBytes
        dsimp only
        have hb0 : (UInt8.ofNat (n / 262144 % 8 + 240)).toNat = n / 262144 % 8 + 240 :=
          utf8_uint8_ofNat_toNat_lt (by omega)
        have hb1 : (UInt8.ofNat (n / 4096 % 64 + 128)).toNat = n / 4096 % 64 + 128 :=
          utf8_uint8_ofNat_toNat_lt (by omega)
        have hb2 : (UInt8.ofNat (n / 64 % 64 + 128)).toNat = n / 64 % 64 + 128 :=
          utf8_uint8_ofNat_toNat_lt (by omega)
        have hb3 : (UInt8.ofNat (n % 64 + 128)).toNat = n % 64 + 128 :=
          utf8_uint8_ofNat_toNat_lt (by omega)
        rw [hb0, hb1, hb2, hb3,
          if_neg (by rw [utf8_blt_eq_false_of_not_lt (by omega)]; decide),
          if_neg (by rw [utf8_blt_eq_false_of_not_lt (by omega)]; decide),
          if_neg (by rw [utf8_blt_eq_false_of_not_lt (by omega)]; decide)]
        have hmod : n / 262144 % 8 = n / 262144 := Nat.mod_eq_of_lt (by omega)
        have hd2 : n / 4096 = (n / 262144) * 64 + n / 4096 % 64 := by
          have h := (Nat.div_add_mod (n / 4096) 64).symm
          rw [Nat.div_div_eq_div_mul] at h
          change n / 4096 = 64 * (n / 262144) + n / 4096 % 64 at h
          omega
        have hd1 : n / 64 = (n / 4096) * 64 + n / 64 % 64 := by
          have h := (Nat.div_add_mod (n / 64) 64).symm
          rw [Nat.div_div_eq_div_mul] at h
          change n / 64 = 64 * (n / 4096) + n / 64 % 64 at h
          omega
        have hd0 : n = (n / 64) * 64 + n % 64 := by
          have h := (Nat.div_add_mod n 64).symm; omega
        have hcp : (n / 262144 % 8 + 240 - 240) * 262144 + (n / 4096 % 64 + 128 - 128) * 4096 +
            (n / 64 % 64 + 128 - 128) * 64 + (n % 64 + 128 - 128) = n := by
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, hmod]
          omega
        rw [hcp]

/-- Decoding the UTF-8 encoding of any `List Char` recovers its `Char.toNat` codepoints. -/
theorem utf8DecodeNatBytes_flatMap :
    ∀ cs : List Char,
      utf8DecodeNatBytes (cs.flatMap String.utf8EncodeChar) = cs.map Char.toNat
  | [] => rfl
  | c :: cs => by
    rw [List.flatMap_cons, utf8DecodeNatBytes_char_step, List.map_cons,
      utf8DecodeNatBytes_flatMap cs]

/-- **Exact equivalence with Lean's `String.toList`**: for every `s : String`,
`utf8DecodeStringNat s` equals `s.toList.map Char.toNat`. -/
@[simp] theorem utf8DecodeStringNat_eq (s : String) :
    utf8DecodeStringNat s = s.toList.map Char.toNat := by
  unfold utf8DecodeStringNat
  rw [string_toByteArray_data_toList_eq_utf8, utf8DecodeNatBytes_flatMap]

/-- The single-pass byte-to-expression decoder `strLitToConstructorBytesFO` equals
decoding to `List Nat` via `utf8DecodeNatBytes` followed by `strLitToConstructorNatListFO`,
for every byte list `bs`. -/
theorem strLitToConstructorBytesFO_eq_natList :
    ∀ bs : List UInt8,
      strLitToConstructorBytesFO (md := md) bs =
        strLitToConstructorNatListFO (utf8DecodeNatBytes bs)
  | [] => rfl
  | b0 :: rest => by
    unfold strLitToConstructorBytesFO utf8DecodeNatBytes
    dsimp only
    cases Nat.blt b0.toNat 128
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.blt b0.toNat 224
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases Nat.blt b0.toNat 240
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases rest with
          | nil => rfl
          | cons b1 rest1 =>
            dsimp only
            cases rest1 with
            | nil => rfl
            | cons b2 rest2 =>
              dsimp only
              cases rest2 with
              | nil => rfl
              | cons b3 rest3 =>
                dsimp only [strLitToConstructorNatListFO]
                rw [strLitToConstructorBytesFO_eq_natList rest3]
        · simp only [↓reduceIte]
          cases rest with
          | nil => rfl
          | cons b1 rest1 =>
            dsimp only
            cases rest1 with
            | nil => rfl
            | cons b2 rest2 =>
              dsimp only [strLitToConstructorNatListFO]
              rw [strLitToConstructorBytesFO_eq_natList rest2]
      · simp only [↓reduceIte]
        cases rest with
        | nil => rfl
        | cons b1 rest1 =>
          dsimp only [strLitToConstructorNatListFO]
          rw [strLitToConstructorBytesFO_eq_natList rest1]
    · simp only [↓reduceIte, strLitToConstructorNatListFO]
      rw [strLitToConstructorBytesFO_eq_natList rest]

/-- Mapping `strLitToConstructorNatListFO` over `cs.map Char.toNat` equals `strLitList cs`. -/
theorem strLitToConstructorNatListFO_map_toNat :
    ∀ cs : List Char,
      strLitToConstructorNatListFO (md := md) (cs.map Char.toNat) = strLitList cs
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, strLitToConstructorNatListFO, strLitConsExpr, strLitList,
      strLitToConstructorNatListFO_map_toNat cs]

/-- **Exact list-expression equivalence**: `strLitToConstructorListNatFO s` equals
`strLitList s.toList` for every `s : String`. -/
@[simp] theorem strLitToConstructorListNatFO_eq_strLitList (s : String) :
    strLitToConstructorListNatFO (md := md) s = strLitList s.toList := by
  unfold strLitToConstructorListNatFO
  rw [strLitToConstructorBytesFO_eq_natList,
    string_toByteArray_data_toList_eq_utf8, utf8DecodeNatBytes_flatMap,
    strLitToConstructorNatListFO_map_toNat]

/-- **Exact `strLitToConstructor` equivalence**: `strLitToConstructorNatFO s` equals
the kernel specification `strLitToConstructor s` for every `s : String`. -/
@[simp] theorem strLitToConstructorNatFO_eq (s : String) :
    strLitToConstructorNatFO (md := md) s = strLitToConstructor s := by
  unfold strLitToConstructorNatFO
  rw [strLitToConstructorListNatFO_eq_strLitList, ← strLitToConstructor_eq]

/-- Closedness corollaries inherited directly from `StrLitExpr`. -/
theorem strLitToConstructorNatFO_hasFvar (s : String) :
    ((strLitToConstructorNatFO (md := md)) s).hasFvar = false := by
  rw [strLitToConstructorNatFO_eq]
  exact strLitToConstructor_hasFvar s

theorem strLitToConstructorNatFO_looseBVars (s : String) (k : Nat) :
    ((strLitToConstructorNatFO (md := md)) s).looseBVarsBounded k = true := by
  rw [strLitToConstructorNatFO_eq]
  exact strLitToConstructor_looseBVars s k

theorem strLitToConstructorNatFO_WScoped (s : String) (d : Nat) :
    Expr.WScoped d (strLitToConstructorNatFO (md := md) s) := by
  rw [strLitToConstructorNatFO_eq]
  exact strLitToConstructor_WScoped s d

end Ix.Kernel
