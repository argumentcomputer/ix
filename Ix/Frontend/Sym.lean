/-
  Ix.Frontend.Sym: Monomorphic UTF-8 byte-string (`ByteList` / `Sym`),
  lightweight `FName`, and `FSourceInfo` with compile-time `s% "..."` and
  `fn% "..."` macros.

  Eliminates all Lean `String` literals (`Lit.str` / `Obj::S`), `ByteArray`,
  `Char`, `UInt8`, `UInt32`, and `Nat.bitwise` from the IxCC → Aiur circuit
  closure, matching `IxVMIO::Bytes::Stream` (`ByteList`) with zero conversion!
-/
module

public import Lean
public import Ix.Environment

@[expose] public section

set_option autoImplicit false

namespace Ix.Frontend

/-! ## Section 1: Monomorphic UTF-8 Byte List (`ByteList` / `Sym`) -/

/-- Canonical UTF-8 byte list for `Sym`. Constructor order (`cons` before `nil`)
    is intentionally distinct from `Wire.ByteList` (`nil` before `cons`) so Ixon
    assigns them different content addresses and `Sym`'s polymorphic usage never
    pollutes `Wire.ByteList` out of zero-copy `Bytes::Stream` lowering! -/
inductive ByteList where
  | cons (byte : Nat) (rest : ByteList)
  | nil
  deriving BEq, DecidableEq, Repr

instance : Inhabited ByteList := ⟨.nil⟩

/-- Monomorphic UTF-8 byte string used throughout the circuit-compiled frontend. -/
abbrev Sym := ByteList

namespace Sym

def empty : Sym := .nil

@[inline] def isEmpty : Sym → Bool
  | .nil => true
  | .cons _ _ => false

def beq : Sym → Sym → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => if Nat.beq a b then beq as bs else false
  | _, _ => false

instance (priority := 2000) : BEq ByteList where
  beq := Sym.beq

def cmp : Sym → Sym → Ordering
  | .nil, .nil => .eq
  | .nil, .cons _ _ => .lt
  | .cons _ _, .nil => .gt
  | .cons a as, .cons b bs =>
    if Nat.blt a b then .lt
    else if Nat.blt b a then .gt
    else cmp as bs

def lengthAcc : Sym → Nat → Nat
  | .nil, acc => acc
  | .cons _ rest, acc => lengthAcc rest (Nat.add acc 1)

def length (s : Sym) : Nat := lengthAcc s 0

def reverseAcc : Sym → Sym → Sym
  | .nil, acc => acc
  | .cons b rest, acc => reverseAcc rest (.cons b acc)

def reverse (s : Sym) : Sym := reverseAcc s .nil

/-- Prepend `s` in front of `tail` in O(|s|) without intermediate reversal. -/
def append : Sym → Sym → Sym
  | .nil, tail => tail
  | .cons b rest, tail => .cons b (append rest tail)

/-- Prepend reversed `rev` in front of `tail` (`rev.reverse ++ tail`) in O(|rev|). -/
def prependRev : Sym → Sym → Sym
  | .nil, tail => tail
  | .cons b rest, tail => prependRev rest (.cons b tail)

def drop : Nat → Sym → Sym
  | 0, s => s
  | _, .nil => .nil
  | n + 1, .cons _ rest => drop n rest

def dropPrefix : Sym → Sym → Option Sym
  | .nil, bs => some bs
  | .cons p ps, .cons b bs => if Nat.beq p b then dropPrefix ps bs else none
  | .cons _ _, .nil => none

def intercalate (sep : Sym) : List Sym → Sym
  | [] => .nil
  | [x] => x
  | x :: xs => append x (append sep (intercalate sep xs))

/-- Strict UTF-8 validation on `ByteList` (RFC 3629: rejects overlong encodings,
    UTF-16 surrogates U+D800..U+DFFF, and codepoints > U+10FFFF).
    Pure `Nat` comparisons (< 256), zero `Char`/`UInt32`/`Nat.bitwise`! -/
def validateUtf8 : ByteList → Bool
  | .nil => true
  | .cons b0 r1 =>
    if Nat.blt b0 128 then
      validateUtf8 r1
    else if Nat.ble 194 b0 && Nat.ble b0 223 then
      match r1 with
      | .cons b1 r2 =>
        if Nat.ble 128 b1 && Nat.ble b1 191 then validateUtf8 r2 else false
      | _ => false
    else if Nat.ble 224 b0 && Nat.ble b0 239 then
      match r1 with
      | .cons b1 (.cons b2 r3) =>
        let ok1 :=
          if Nat.beq b0 224 then Nat.ble 160 b1 && Nat.ble b1 191
          else if Nat.beq b0 237 then Nat.ble 128 b1 && Nat.ble b1 159
          else Nat.ble 128 b1 && Nat.ble b1 191
        if ok1 && Nat.ble 128 b2 && Nat.ble b2 191 then validateUtf8 r3 else false
      | _ => false
    else if Nat.ble 240 b0 && Nat.ble b0 244 then
      match r1 with
      | .cons b1 (.cons b2 (.cons b3 r4)) =>
        let ok1 :=
          if Nat.beq b0 240 then Nat.ble 144 b1 && Nat.ble b1 191
          else if Nat.beq b0 244 then Nat.ble 128 b1 && Nat.ble b1 143
          else Nat.ble 128 b1 && Nat.ble b1 191
        if ok1 && Nat.ble 128 b2 && Nat.ble b2 191 &&
           Nat.ble 128 b3 && Nat.ble b3 191 then validateUtf8 r4 else false
      | _ => false
    else
      false

/-- Count Unicode scalar characters in a valid UTF-8 `ByteList`
    (counts bytes that are NOT UTF-8 continuation bytes `0x80..0xBF`). -/
def utf8CharCountAcc : ByteList → Nat → Nat
  | .nil, acc => acc
  | .cons b rest, acc =>
    if Nat.ble 128 b && Nat.ble b 191 then
      utf8CharCountAcc rest acc
    else
      utf8CharCountAcc rest (Nat.add acc 1)

def utf8CharCount (s : Sym) : Nat := utf8CharCountAcc s 0

/-- First-order conversion from `List UInt8` to `Sym`. -/
def ofUInt8List : List UInt8 → Sym
  | [] => .nil
  | b :: rest => .cons b.toNat (ofUInt8List rest)

/-- Host-only conversion: `String → Sym` (UTF-8 bytes). -/
def ofString (s : String) : Sym :=
  ofUInt8List s.toUTF8.data.toList

/-- Host-only conversion: `Sym → ByteArray`. -/
def toByteArray (s : Sym) : ByteArray :=
  let rec go : Sym → List UInt8 → List UInt8
    | .nil, acc => acc.reverse
    | .cons b rest, acc => go rest (UInt8.ofNat b :: acc)
  ByteArray.mk (Array.mk (go s []))

private def toUInt8List : Sym → List UInt8
  | .nil => []
  | .cons b rest => UInt8.ofNat b :: toUInt8List rest

private theorem toByteArray_go_eq (s : Sym) (acc : List UInt8) :
    toByteArray.go s acc = acc.reverse ++ toUInt8List s := by
  induction s generalizing acc with
  | nil => simp [toByteArray.go, toUInt8List]
  | cons b rest ih =>
    simp [toByteArray.go, toUInt8List, ih, List.append_assoc]

private theorem toByteArray_eq_toByteArray (s : Sym) :
    toByteArray s = (toUInt8List s).toByteArray := by
  have h1 : toByteArray s = ByteArray.mk (Array.mk (toUInt8List s)) := by
    unfold toByteArray
    rw [toByteArray_go_eq]
    rfl
  rw [h1]
  cases h2 : (toUInt8List s).toByteArray with
  | mk a =>
    have ha : a = Array.mk (toUInt8List s) := by
      have := congrArg ByteArray.data h2
      simp at this
      exact this.symm
    rw [ha]

private theorem ui32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  rw [show UInt32.ofNat n = OfNat.ofNat n from rfl, UInt32.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

private theorem ite_false_eq_true {c b : Bool}
    (h : (if c = true then b else false) = true) : c = true ∧ b = true := by
  cases c <;> simp_all

private theorem validateUtf8_exists_chars :
    ∀ (s : Sym), validateUtf8 s = true →
      ∃ m : List Char, toUInt8List s = m.flatMap String.utf8EncodeChar
  | .nil, _ => ⟨[], rfl⟩
  | .cons b0 r1, h => by
    unfold validateUtf8 at h
    by_cases h1 : b0 < 128
    · have hb1 : Nat.blt b0 128 = true := Nat.blt_eq.mpr h1
      simp only [hb1, ↓reduceIte] at h
      obtain ⟨m, hm⟩ := validateUtf8_exists_chars r1 h
      have hval : (UInt32.ofNat b0).toNat = b0 := ui32_ofNat_toNat (by omega)
      let c : Char := ⟨UInt32.ofNat b0, Or.inl (by rw [hval]; omega)⟩
      refine ⟨c :: m, ?_⟩
      simp [toUInt8List, List.flatMap_cons, String.utf8EncodeChar, c, hval,
            show b0 ≤ 127 by omega, hm]
    · have hb1 : Nat.blt b0 128 = false := by
        cases hb : Nat.blt b0 128
        · rfl
        · exact False.elim (h1 (Nat.blt_eq.mp hb))
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : 194 ≤ b0 ∧ b0 ≤ 223
      · have hb2 : (Nat.ble 194 b0 && Nat.ble b0 223) = true := by
          simp [Nat.ble_eq, h2.1, h2.2]
        simp only [hb2, ↓reduceIte] at h
        match r1 with
        | .nil => cases h
        | .cons b1 r2 =>
          simp only at h
          by_cases hc1 : 128 ≤ b1 ∧ b1 ≤ 191
          · have hbc1 : (Nat.ble 128 b1 && Nat.ble b1 191) = true := by
              simp [Nat.ble_eq, hc1.1, hc1.2]
            simp only [hbc1, ↓reduceIte] at h
            obtain ⟨m, hm⟩ := validateUtf8_exists_chars r2 h
            let cp := (b0 - 192) * 64 + (b1 - 128)
            have hval : (UInt32.ofNat cp).toNat = cp := ui32_ofNat_toNat (by omega)
            let c : Char := ⟨UInt32.ofNat cp, Or.inl (by rw [hval]; omega)⟩
            refine ⟨c :: m, ?_⟩
            have hnot1 : ¬ (cp ≤ 127) := by omega
            have hle2 : cp ≤ 2047 := by omega
            have he0 : cp / 64 % 32 + 192 = b0 := by omega
            have he1 : cp % 64 + 128 = b1 := by omega
            simp [toUInt8List, List.flatMap_cons, String.utf8EncodeChar, c, hval,
                  hnot1, hle2, he0, he1, hm]
          · have hbc1 : (Nat.ble 128 b1 && Nat.ble b1 191) = false := by
              cases hb : (Nat.ble 128 b1 && Nat.ble b1 191)
              · rfl
              · simp [Nat.ble_eq] at hb; exact False.elim (hc1 hb)
            simp [hbc1] at h
      · have hb2 : (Nat.ble 194 b0 && Nat.ble b0 223) = false := by
          cases hb : (Nat.ble 194 b0 && Nat.ble b0 223)
          · rfl
          · simp [Nat.ble_eq] at hb; exact False.elim (h2 hb)
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : 224 ≤ b0 ∧ b0 ≤ 239
        · have hb3 : (Nat.ble 224 b0 && Nat.ble b0 239) = true := by
            simp [Nat.ble_eq, h3.1, h3.2]
          simp only [hb3, ↓reduceIte] at h
          match r1 with
          | .cons b1 (.cons b2 r3) =>
            simp only at h
            obtain ⟨hok, hr3⟩ := ite_false_eq_true h
            obtain ⟨m, hm⟩ := validateUtf8_exists_chars r3 hr3
            have hbounds : (b0 = 224 → 160 ≤ b1 ∧ b1 ≤ 191) ∧
                           (b0 = 237 → 128 ≤ b1 ∧ b1 ≤ 159) ∧
                           (128 ≤ b1 ∧ b1 ≤ 191) ∧ (128 ≤ b2 ∧ b2 ≤ 191) := by
              simp only [Bool.and_eq_true, Nat.ble_eq] at hok
              obtain ⟨⟨hok1, h2lo⟩, h2hi⟩ := hok
              by_cases heq224 : b0 = 224
              · subst heq224
                have hb224 : Nat.beq 224 224 = true := rfl
                simp only [hb224, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                omega
              · have hne224 : Nat.beq b0 224 = false := by
                  cases hb : Nat.beq b0 224
                  · rfl
                  · exact False.elim (heq224 (Nat.eq_of_beq_eq_true hb))
                simp only [hne224, Bool.false_eq_true, ↓reduceIte] at hok1
                by_cases heq237 : b0 = 237
                · subst heq237
                  have hb237 : Nat.beq 237 237 = true := rfl
                  simp only [hb237, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                  omega
                · have hne237 : Nat.beq b0 237 = false := by
                    cases hb : Nat.beq b0 237
                    · rfl
                    · exact False.elim (heq237 (Nat.eq_of_beq_eq_true hb))
                  simp only [hne237, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                  omega
            let cp := (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128)
            have hval : (UInt32.ofNat cp).toNat = cp := ui32_ofNat_toNat (by omega)
            have hvalid : (UInt32.ofNat cp).isValidChar := by
              unfold UInt32.isValidChar
              rw [hval]
              by_cases hlt237 : b0 ≤ 237
              · left; omega
              · right; omega
            let c : Char := ⟨UInt32.ofNat cp, hvalid⟩
            refine ⟨c :: m, ?_⟩
            have hnot1 : ¬ (cp ≤ 127) := by omega
            have hnot2 : ¬ (cp ≤ 2047) := by omega
            have hle3 : cp ≤ 65535 := by omega
            have he0 : cp / 4096 % 16 + 224 = b0 := by omega
            have he1 : cp / 64 % 64 + 128 = b1 := by omega
            have he2 : cp % 64 + 128 = b2 := by omega
            simp [toUInt8List, List.flatMap_cons, String.utf8EncodeChar, c, hval,
                  hnot1, hnot2, hle3, he0, he1, he2, hm]
          | .nil | .cons _ .nil => cases h
        · have hb3 : (Nat.ble 224 b0 && Nat.ble b0 239) = false := by
            cases hb : (Nat.ble 224 b0 && Nat.ble b0 239)
            · rfl
            · simp [Nat.ble_eq] at hb; exact False.elim (h3 hb)
          simp only [hb3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h4 : 240 ≤ b0 ∧ b0 ≤ 244
          · have hb4 : (Nat.ble 240 b0 && Nat.ble b0 244) = true := by
              simp [Nat.ble_eq, h4.1, h4.2]
            simp only [hb4, ↓reduceIte] at h
            match r1 with
            | .cons b1 (.cons b2 (.cons b3 r4)) =>
              simp only at h
              obtain ⟨hok, hr4⟩ := ite_false_eq_true h
              obtain ⟨m, hm⟩ := validateUtf8_exists_chars r4 hr4
              have hbounds : (b0 = 240 → 144 ≤ b1 ∧ b1 ≤ 191) ∧
                             (b0 = 244 → 128 ≤ b1 ∧ b1 ≤ 143) ∧
                             (128 ≤ b1 ∧ b1 ≤ 191) ∧
                             (128 ≤ b2 ∧ b2 ≤ 191) ∧ (128 ≤ b3 ∧ b3 ≤ 191) := by
                simp only [Bool.and_eq_true, Nat.ble_eq] at hok
                obtain ⟨⟨⟨⟨hok1, h2lo⟩, h2hi⟩, h3lo⟩, h3hi⟩ := hok
                by_cases heq240 : b0 = 240
                · subst heq240
                  have hb240 : Nat.beq 240 240 = true := rfl
                  simp only [hb240, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                  omega
                · have hne240 : Nat.beq b0 240 = false := by
                    cases hb : Nat.beq b0 240
                    · rfl
                    · exact False.elim (heq240 (Nat.eq_of_beq_eq_true hb))
                  simp only [hne240, Bool.false_eq_true, ↓reduceIte] at hok1
                  by_cases heq244 : b0 = 244
                  · subst heq244
                    have hb244 : Nat.beq 244 244 = true := rfl
                    simp only [hb244, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                    omega
                  · have hne244 : Nat.beq b0 244 = false := by
                      cases hb : Nat.beq b0 244
                      · rfl
                      · exact False.elim (heq244 (Nat.eq_of_beq_eq_true hb))
                    simp only [hne244, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                    omega
              let cp := (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128)
              have hval : (UInt32.ofNat cp).toNat = cp := ui32_ofNat_toNat (by omega)
              have hvalid : (UInt32.ofNat cp).isValidChar := by
                unfold UInt32.isValidChar
                rw [hval]
                right; omega
              let c : Char := ⟨UInt32.ofNat cp, hvalid⟩
              refine ⟨c :: m, ?_⟩
              have hnot1 : ¬ (cp ≤ 127) := by omega
              have hnot2 : ¬ (cp ≤ 2047) := by omega
              have hnot3 : ¬ (cp ≤ 65535) := by omega
              have he0 : cp / 262144 % 8 + 240 = b0 := by omega
              have he1 : cp / 4096 % 64 + 128 = b1 := by omega
              have he2 : cp / 64 % 64 + 128 = b2 := by omega
              have he3 : cp % 64 + 128 = b3 := by omega
              simp [toUInt8List, List.flatMap_cons, String.utf8EncodeChar, c, hval,
                    hnot1, hnot2, hnot3, he0, he1, he2, he3, hm]
            | .nil | .cons _ .nil | .cons _ (.cons _ .nil) => cases h
          · have hb4 : (Nat.ble 240 b0 && Nat.ble b0 244) = false := by
              cases hb : (Nat.ble 240 b0 && Nat.ble b0 244)
              · rfl
              · simp [Nat.ble_eq] at hb; exact False.elim (h4 hb)
            simp [hb4] at h

/-- Proof that any `Sym` passing `Sym.validateUtf8` converts to a valid UTF-8 `ByteArray`
    (erased `Prop` proof — eliminates `ByteArray.IsValidUTF8.decidable` from both
    Lean kernel reduction and `IxCCAiur` circuit closures!). -/
theorem validateUtf8_isValidUTF8 (s : Sym) (h : validateUtf8 s = true) :
    (toByteArray s).IsValidUTF8 := by
  obtain ⟨m, hm⟩ := validateUtf8_exists_chars s h
  exact ByteArray.IsValidUTF8.intro m (by rw [toByteArray_eq_toByteArray, hm, List.utf8Encode]; exact ByteArray.ext (by simp [List.data_toByteArray]))

/-- Pollack Defense 2: ban Unicode bidi overrides/isolates (Trojan Source CVE-2021-42574),
    zero-width/invisible formatters, BOM, DEL, C1 controls, and C0 controls other than
    TAB (0x09), LF (0x0A), and CR (0x0D). Pure `Nat` comparisons only. -/
def isBannedBidiOrControlCp (cp : Nat) : Bool :=
  -- C0 controls (except TAB=9, LF=10, CR=13) and DEL (127)
  Nat.blt cp 9 || Nat.beq cp 11 || Nat.beq cp 12 ||
  (Nat.ble 14 cp && Nat.ble cp 31) || Nat.beq cp 127 ||
  -- C1 controls (U+0080..U+009F) and soft hyphen (U+00AD)
  (Nat.ble 0x0080 cp && Nat.ble cp 0x009F) || Nat.beq cp 0x00AD ||
  -- Combining Grapheme Joiner (U+034F), Arabic Letter Mark (U+061C)
  Nat.beq cp 0x034F || Nat.beq cp 0x061C ||
  -- Hangul fillers (U+115F..U+1160, U+3164, U+FFA0) & Khmer inherent vowels (U+17B4..U+17B5)
  Nat.beq cp 0x115F || Nat.beq cp 0x1160 ||
  Nat.beq cp 0x17B4 || Nat.beq cp 0x17B5 ||
  Nat.beq cp 0x180E || Nat.beq cp 0x3164 || Nat.beq cp 0xFFA0 ||
  -- Zero-width / directional marks (U+200B..U+200F)
  (Nat.ble 0x200B cp && Nat.ble cp 0x200F) ||
  -- Line/paragraph separators and bidi embedding/override controls (U+2028..U+202E)
  (Nat.ble 0x2028 cp && Nat.ble cp 0x202E) ||
  -- Word joiner, invisible math ops, bidi isolates, deprecated format (U+2060..U+206F)
  (Nat.ble 0x2060 cp && Nat.ble cp 0x206F) ||
  -- BMP Variation Selectors (U+FE00..U+FE0F, P1-2.2 confusable ban)
  (Nat.ble 0xFE00 cp && Nat.ble cp 0xFE0F) ||
  -- BOM / ZWNBSP (U+FEFF) and interlinear annotation controls (U+FFF9..U+FFFB)
  Nat.beq cp 0xFEFF || (Nat.ble 0xFFF9 cp && Nat.ble cp 0xFFFB) ||
  -- Musical Symbol invisible format controls (U+1D173..U+1D17A)
  (Nat.ble 0x1D173 cp && Nat.ble cp 0x1D17A) ||
  -- Plane-14 invisible Tag characters (U+E0000..U+E007F, P1-2.2)
  (Nat.ble 0xE0000 cp && Nat.ble cp 0xE007F) ||
  -- Plane-14 Supplementary Variation Selectors (U+E0100..U+E01EF, P1-2.2)
  (Nat.ble 0xE0100 cp && Nat.ble cp 0xE01EF)

/-- Strict RFC 3629 UTF-8 validation combined with the Pollack Defense 2 ban on
    bidirectional override/isolate controls and invisible/control characters.
    (Kept separate from `Sym.validateUtf8` so `Ix.Frontend.Circuit.Wire.validateUtf8_ofString`
    holds unconditionally for arbitrary Lean `String`s.) -/
def validateUtf8NoBidiOrControl : ByteList → Bool
  | .nil => true
  | .cons b0 r1 =>
    if Nat.blt b0 128 then
      if isBannedBidiOrControlCp b0 then false
      else validateUtf8NoBidiOrControl r1
    else if Nat.ble 194 b0 && Nat.ble b0 223 then
      match r1 with
      | .cons b1 r2 =>
        if Nat.ble 128 b1 && Nat.ble b1 191 then
          let cp := (b0 - 192) * 64 + (b1 - 128)
          if isBannedBidiOrControlCp cp then false
          else validateUtf8NoBidiOrControl r2
        else false
      | _ => false
    else if Nat.ble 224 b0 && Nat.ble b0 239 then
      match r1 with
      | .cons b1 (.cons b2 r3) =>
        let ok1 :=
          if Nat.beq b0 224 then Nat.ble 160 b1 && Nat.ble b1 191
          else if Nat.beq b0 237 then Nat.ble 128 b1 && Nat.ble b1 159
          else Nat.ble 128 b1 && Nat.ble b1 191
        if ok1 && Nat.ble 128 b2 && Nat.ble b2 191 then
          let cp := (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128)
          if isBannedBidiOrControlCp cp then false
          else validateUtf8NoBidiOrControl r3
        else false
      | _ => false
    else if Nat.ble 240 b0 && Nat.ble b0 244 then
      match r1 with
      | .cons b1 (.cons b2 (.cons b3 r4)) =>
        let ok1 :=
          if Nat.beq b0 240 then Nat.ble 144 b1 && Nat.ble b1 191
          else if Nat.beq b0 244 then Nat.ble 128 b1 && Nat.ble b1 143
          else Nat.ble 128 b1 && Nat.ble b1 191
        if ok1 && Nat.ble 128 b2 && Nat.ble b2 191 &&
           Nat.ble 128 b3 && Nat.ble b3 191 then
          let cp := (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128)
          if isBannedBidiOrControlCp cp then false
          else validateUtf8NoBidiOrControl r4
        else false
      | _ => false
    else
      false

/-- Combined source-safety validator: valid RFC 3629 UTF-8 with zero bidi/invisible controls. -/
def validateUtf8SourceSafe (s : ByteList) : Bool :=
  validateUtf8 s && validateUtf8NoBidiOrControl s

theorem validateUtf8SourceSafe_isValidUTF8 (s : Sym) (h : validateUtf8SourceSafe s = true) :
    (toByteArray s).IsValidUTF8 := by
  unfold validateUtf8SourceSafe at h
  simp only [Bool.and_eq_true] at h
  exact validateUtf8_isValidUTF8 s h.1

/-- Circuit-safe and kernel-reducible conversion `Sym → String`
    (zero `ByteArray.IsValidUTF8.decidable`, zero `panicWithPosWithDecl`, zero `Lit.str`). -/
def toString (s : Sym) : String :=
  if h : validateUtf8 s = true then
    String.ofByteArray (toByteArray s) (validateUtf8_isValidUTF8 s h)
  else
    String.ofByteArray ByteArray.empty (ByteArray.IsValidUTF8.intro [] rfl)

/-- Exact decimal formatting of any `Nat` into `Sym` (pure `Nat` div/mod, no `String`, no truncation).
    For every `n : Nat`, `n + 1` strictly bounds the decimal digit count (`⌊log₁₀ n⌋ + 1 ≤ n + 1`),
    and the loop terminates as soon as `n / 10 == 0` in `O(log₁₀ n)` steps. -/
def ofNatAux : Nat → Nat → Sym → Sym
  | 0, _, acc => acc
  | k + 1, n, acc =>
    let d := Nat.add 48 (Nat.mod n 10)
    let q := Nat.div n 10
    if Nat.beq q 0 then .cons d acc
    else ofNatAux k q (.cons d acc)

def ofNat (n : Nat) : Sym :=
  ofNatAux (Nat.add n 1) n .nil

end Sym

/-! ## Section 2: Lightweight `FName` (Zero `String`, Zero `Address`) -/

/-- Monomorphic hierarchical name using `Sym` (`ByteList`) with zero `String` or `Address` fields. -/
inductive FName where
  | anon
  | str (pre : FName) (s : Sym)
  | num (pre : FName) (n : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace FName

@[inline] def isAnonymous : FName → Bool
  | .anon => true
  | _ => false

def beq : FName → FName → Bool
  | .anon, .anon => true
  | .str p1 s1, .str p2 s2 => if Sym.beq s1 s2 then beq p1 p2 else false
  | .num p1 n1, .num p2 n2 => if Nat.beq n1 n2 then beq p1 p2 else false
  | _, _ => false

instance (priority := 2000) : BEq FName where
  beq := FName.beq

def cmp : FName → FName → Ordering
  | .anon, .anon => .eq
  | .anon, _ => .lt
  | _, .anon => .gt
  | .num p1 n1, .num p2 n2 =>
    if Nat.blt n1 n2 then .lt
    else if Nat.blt n2 n1 then .gt
    else cmp p1 p2
  | .num .., .str .. => .lt
  | .str .., .num .. => .gt
  | .str p1 s1, .str p2 s2 =>
    match Sym.cmp s1 s2 with
    | .eq => cmp p1 p2
    | ord => ord

def toSym : FName → Sym
  | .anon => .nil
  | .str .anon s => s
  | .str p s => Sym.append (toSym p) (.cons 46 s)
  | .num .anon n => Sym.ofNat n
  | .num p n => Sym.append (toSym p) (.cons 46 (Sym.ofNat n))

@[inline] def simple (s : Sym) : FName := .str .anon s
@[inline] def mkStr (pre : FName) (s : Sym) : FName := .str pre s
@[inline] def mkStr2 (s1 s2 : Sym) : FName := .str (.str .anon s1) s2
@[inline] def mkNat (pre : FName) (n : Nat) : FName := .num pre n

/-- Host-only conversion: `FName → Ix.Name`. -/
def toIxName : FName → Ix.Name
  | .anon => .anonymous ⟨ByteArray.empty⟩
  | .str pre s => .str (toIxName pre) (Sym.toString s) ⟨ByteArray.empty⟩
  | .num pre n => .num (toIxName pre) n ⟨ByteArray.empty⟩

/-- Host-only conversion: `Ix.Name → FName`. -/
def ofIxName : Ix.Name → FName
  | .anonymous _ => .anon
  | .str pre s _ => .str (ofIxName pre) (Sym.ofString s)
  | .num pre n _ => .num (ofIxName pre) n

end FName

/-! ## Section 3: Lightweight `FSourceInfo` (Zero `String` / `Ix.Substring`) -/

/-- Compact source span carrying only the information the parser & elaborator read:
    whether leading trivia contained a newline (`hasLeadingNl`) and token span `[startPos, stopPos)`. -/
inductive FSourceInfo where
  | none
  | original (hasLeadingNl : Bool) (startPos stopPos : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace FSourceInfo

@[inline] def hasLeadingNewline : FSourceInfo → Bool
  | .original hasNl _ _ => hasNl
  | .none => false

@[inline] def startPos? : FSourceInfo → Option Nat
  | .original _ pos _ => Option.some pos
  | .none => Option.none

@[inline] def endPos? : FSourceInfo → Option Nat
  | .original _ _ pos => Option.some pos
  | .none => Option.none

/-- Host-only conversion to `Ix.SourceInfo`. -/
def toIxSourceInfo : FSourceInfo → Ix.SourceInfo
  | .none => .none
  | .original hasNl startPos stopPos =>
    let emptyStr := Sym.toString .nil
    let nlStr := Sym.toString (.cons 10 .nil)
    let trailing : Ix.Substring := { str := emptyStr, startPos := 0, stopPos := 0 }
    if hasNl then
      .original { str := nlStr, startPos := 0, stopPos := 1 } startPos trailing stopPos
    else
      .original { str := emptyStr, startPos := 0, stopPos := 0 } startPos trailing stopPos

/-- Host-only conversion from `Ix.SourceInfo`. -/
def ofIxSourceInfo : Ix.SourceInfo → FSourceInfo
  | .original leading pos _ endPos =>
    .original (leading.str.toList.contains '\n') pos endPos
  | _ => .none

end FSourceInfo

/-! ## Section 4: Compile-Time Macros `s% "..."` and `fn% "..."` (Zero `Lit.str`!) -/

open Lean in
meta def mkByteListTerm (bytes : List UInt8) : Term :=
  bytes.foldr
    (fun b acc => Unhygienic.run `(Ix.Frontend.ByteList.cons $(quote b.toNat) $acc))
    (Unhygienic.run `(Ix.Frontend.ByteList.nil))

open Lean in
meta def mkFNameTerm (parts : List String) : Term :=
  parts.foldl
    (fun acc p =>
      let symTerm := mkByteListTerm p.toUTF8.data.toList
      Unhygienic.run `(Ix.Frontend.FName.str $acc $symTerm))
    (Unhygienic.run `(Ix.Frontend.FName.anon))

/-- Compile-time UTF-8 `Sym` (`ByteList`) literal: `s% "def"` expands to
    `ByteList.cons 100 (ByteList.cons 101 (ByteList.cons 102 ByteList.nil))` with zero `Lit.str`! -/
syntax "s% " str : term
macro_rules
  | `(s% $lit:str) => pure (mkByteListTerm lit.getString.toUTF8.data.toList)

/-- Compile-time `FName` literal: `fn% "Ix.term.app"` expands to nested `FName.str`
    with zero `Lit.str`! -/
syntax "fn% " str : term
macro_rules
  | `(fn% $lit:str) =>
    let s := lit.getString
    let parts := if s.isEmpty then [] else s.splitOn "."
    pure (mkFNameTerm parts)

open Lean in
meta def mkUInt8ListTerm (bytes : List UInt8) : Term :=
  bytes.foldr
    (fun b acc => Unhygienic.run `(List.cons (UInt8.ofNat $(quote b.toNat)) $acc))
    (Unhygienic.run `(List.nil))

/-- Compile-time constructor-based `String` literal (`Sym.toString (s% "...")`):
    has type `String` with ZERO `Lit.str` / `Obj::S` AND zero per-callsite `(by decide)`
    `_proof_*` theorems in IxCC! -/
syntax "str% " str : term
macro_rules
  | `(str% $lit:str) =>
    let symTerm := mkByteListTerm lit.getString.toUTF8.data.toList
    `(Ix.Frontend.Sym.toString $symTerm)

end Ix.Frontend
