/-
  Ix.Frontend.Elab.CircuitEntryV2Proof: Machine-Checked Propositional Equivalences &
  End-to-End Soundness Linking `Ix.Frontend.Elab.CircuitEntryV2` (Pure First-Order
  `IxCCAiur.Mutable` Circuit Entrypoint) to `Ix.Frontend.VerifyElabV2`,
  `Ix.Frontend.ImportManifestV2`, `Ix.Frontend.Sym`, `Ix.ClaimV1`, and
  `Ix.Cert.Frontend.V2.VerifyElabV2Sound`.

  Strictly outside the `.ixe` circuit closure — never increases circuit size!
  Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
  Strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Ix.Frontend.VerifyElabV2
import Ix.Cert.Frontend.VerifyElabV2Sound
import Ix.Frontend.Elab.CircuitEntryV2

set_option autoImplicit false

namespace Ix.Frontend.Elab.CircuitEntryV2Proof

open _root_.Ix
open _root_.Ix.ClaimV1
open _root_.Ix.Frontend
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.VerifyElabV2
open _root_.Ix.Frontend.Elab.CircuitEntryV2

/-! ## Section 1: Pure `ByteArray`, `UInt8`, `List`, & `String` Helpers -/

private theorem uint8_eq_of_toNat {x y : UInt8} (h : x.toNat = y.toNat) : x = y := by
  cases x; cases y
  congr
  exact BitVec.eq_of_toNat_eq h

private theorem list_drop_eq_cons {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      xs.drop i = (xs[i]'hi) :: xs.drop (i + 1)
  | [], _, hi => by cases hi
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => list_drop_eq_cons xs i (Nat.lt_of_succ_lt_succ hi)

private theorem ba_drop_eq_cons (ba : ByteArray) (i : Nat) (hi : i < ba.size) :
    ba.data.toList.drop i = (ba.data[i]'hi) :: ba.data.toList.drop (i + 1) := by
  have hi' : i < ba.data.toList.length := by rw [Array.length_toList]; exact hi
  exact list_drop_eq_cons ba.data.toList i hi'

private theorem bytesBeq_iff_eq : ∀ (xs ys : List UInt8), bytesBeq xs ys = true ↔ xs = ys
  | [], [] => by simp [bytesBeq]
  | [], _ :: _ => by simp [bytesBeq]
  | _ :: _, [] => by simp [bytesBeq]
  | a :: as, b :: bs => by
    simp only [bytesBeq, Bool.and_eq_true, Nat.beq_eq, List.cons.injEq]
    constructor
    · rintro ⟨hab, hrest⟩
      exact ⟨uint8_eq_of_toNat hab, (bytesBeq_iff_eq as bs).mp hrest⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, (bytesBeq_iff_eq as as).mpr rfl⟩

private theorem str_beq_iff_eq (a b : String) : (a == b) = true ↔ a = b := by
  change bytesBeq a.toByteArray.data.toList b.toByteArray.data.toList = true ↔ a = b
  rw [bytesBeq_iff_eq]
  constructor
  · intro h
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.ext' h))
  · rintro rfl; rfl

private theorem if_not_eq_true {c b : Bool} (h : (if (!c) = true then false else b) = true) :
    c = true ∧ b = true := by
  cases c <;> simp at h ⊢
  exact h

private theorem str_beq_of_ne {a b : String} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd ((str_beq_iff_eq a b).mp hb) h

private theorem str_beq_self (a : String) : (a == a) = true :=
  (str_beq_iff_eq a a).mpr rfl

/-- Exact structural conversion `List Nat → Sym` (`ByteList`). -/
def listNatToSym : List Nat → Sym
  | [] => .nil
  | b :: rest => .cons b (listNatToSym rest)

/-- UTF-8 bytes of a `String` as `List Nat`. -/
def strToByteNats (s : String) : List Nat :=
  s.toUTF8.data.toList.map UInt8.toNat

private theorem listNatToSym_map_toNat : ∀ (bs : List UInt8),
    listNatToSym (bs.map UInt8.toNat) = Sym.ofUInt8List bs
  | [] => rfl
  | b :: rest => congrArg (ByteList.cons b.toNat) (listNatToSym_map_toNat rest)

theorem listNatToSym_strToByteNats (s : String) :
    listNatToSym (strToByteNats s) = Sym.ofString s :=
  listNatToSym_map_toNat s.toUTF8.data.toList

private theorem baEqAux_iff (a b : ByteArray) :
    ∀ (r i : Nat),
      baEqAux a b r i = true ↔ ∀ k, i ≤ k → k < i + r → baGetNat a k = baGetNat b k
  | 0, i => by
    constructor
    · intro _ k hk1 hk2; omega
    · intro _; rfl
  | r + 1, i => by
    unfold baEqAux
    rw [Bool.and_eq_true, Nat.beq_eq, baEqAux_iff a b r (i + 1)]
    constructor
    · rintro ⟨heq, hrest⟩ k hk1 hk2
      by_cases hki : k = i
      · subst hki; exact heq
      · exact hrest k (by omega) (by omega)
    · intro hall
      refine ⟨hall i (Nat.le_refl _) (by omega), fun k hk1 hk2 => hall k (by omega) (by omega)⟩

theorem baEq_eq_true_iff (a b : ByteArray) : baEq a b = true ↔ a = b := by
  unfold baEq
  rw [Bool.and_eq_true, Nat.beq_eq, baEqAux_iff]
  constructor
  · rintro ⟨hsz, hall⟩
    have haSz : a.size = a.data.size := rfl
    have hbSz : b.size = b.data.size := rfl
    apply ByteArray.ext
    apply Array.ext
    · rw [← haSz, ← hbSz]; exact hsz
    · intro i hi1 hi2
      have hget := hall i (Nat.zero_le _) (by omega)
      unfold baGetNat at hget
      have ha : i < a.size := by omega
      have hb : i < b.size := by omega
      simp only [ha, hb, ↓reduceDIte] at hget
      exact uint8_eq_of_toNat hget
  · rintro rfl
    exact ⟨rfl, fun _ _ _ => rfl⟩

theorem baEq_sound {a b : ByteArray} (h : baEq a b = true) : a = b :=
  (baEq_eq_true_iff a b).mp h

private theorem baAppendAux_eq_append_aux (b : ByteArray) :
    ∀ (r i : Nat) (acc : ByteArray),
      i + r = b.size →
      (baAppendAux b r i acc).data.toList = acc.data.toList ++ b.data.toList.drop i
  | 0, i, acc, h => by
    simp only [baAppendAux]
    have hge : b.data.toList.length ≤ i := by
      rw [Array.length_toList]; change b.size ≤ i; omega
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
  | r + 1, i, acc, h => by
    unfold baAppendAux
    have hi : i < b.size := by omega
    have hrec := baAppendAux_eq_append_aux b r (i + 1) (acc.push (UInt8.ofNat (baGetNat b i))) (by omega)
    rw [hrec]
    have hget : UInt8.ofNat (baGetNat b i) = b.data[i]'hi := by
      unfold baGetNat
      simp only [hi, ↓reduceDIte]
      exact UInt8.ofNat_toNat
    have hpush : (acc.push (b.data[i]'hi)).data.toList = acc.data.toList ++ [b.data[i]'hi] := by
      simp [ByteArray.push]
    rw [hget, hpush, List.append_assoc, ba_drop_eq_cons b i hi, List.singleton_append]

theorem baAppend_eq_append (a b : ByteArray) : baAppend a b = a ++ b := by
  apply ByteArray.ext
  apply Array.ext'
  unfold baAppend
  rw [baAppendAux_eq_append_aux b b.size 0 a (Nat.zero_add _)]
  simp

private theorem listNatToByteArrayAux_toList :
    ∀ (bs : List Nat) (acc : ByteArray),
      (listNatToByteArrayAux bs acc).data.toList =
        acc.data.toList ++ bs.map UInt8.ofNat
  | [], acc => by simp [listNatToByteArrayAux]
  | b :: rest, acc => by
    simp only [listNatToByteArrayAux, listNatToByteArrayAux_toList rest, List.map_cons]
    have hpush : (acc.push (UInt8.ofNat b)).data.toList = acc.data.toList ++ [UInt8.ofNat b] := by
      simp [ByteArray.push]
    rw [hpush, List.append_assoc, List.singleton_append]

theorem listNatToByteArray_toList (bs : List Nat) :
    (listNatToByteArray bs).data.toList = bs.map UInt8.ofNat := by
  unfold listNatToByteArray
  rw [listNatToByteArrayAux_toList]
  rfl

private theorem byteArrayToListNatAux_eq (ba : ByteArray) :
    ∀ (r i : Nat) (rev : List Nat),
      i + r = ba.size →
      byteArrayToListNatAux ba r i rev =
        rev.reverse ++ (ba.data.toList.drop i).map UInt8.toNat
  | 0, i, rev, h => by
    simp only [byteArrayToListNatAux]
    have hge : ba.data.toList.length ≤ i := by
      rw [Array.length_toList]; change ba.size ≤ i; omega
    rw [List.drop_eq_nil_of_le hge, List.map_nil, List.append_nil]
  | r + 1, i, rev, h => by
    unfold byteArrayToListNatAux
    have hi : i < ba.size := by omega
    rw [byteArrayToListNatAux_eq ba r (i + 1) (baGetNat ba i :: rev) (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hget : baGetNat ba i = (ba.data[i]'hi).toNat := by
      unfold baGetNat; simp [hi]
    rw [hget, ba_drop_eq_cons ba i hi, List.map_cons]

theorem byteArrayToListNat_eq (ba : ByteArray) :
    byteArrayToListNat ba = ba.data.toList.map UInt8.toNat := by
  unfold byteArrayToListNat
  rw [byteArrayToListNatAux_eq ba ba.size 0 [] (Nat.zero_add _)]
  simp

theorem listNatToSym_byteArrayToListNat (ba : ByteArray) :
    listNatToSym (byteArrayToListNat ba) = Sym.ofUInt8List ba.data.toList := by
  rw [byteArrayToListNat_eq, listNatToSym_map_toNat]

private theorem readExactBytesAux_toList (buf : ByteArray) :
    ∀ (r i : Nat) (acc : ByteArray),
      i + r ≤ buf.size →
      (readExactBytesAux buf r i acc).data.toList =
        acc.data.toList ++ (buf.data.toList.drop i).take r
  | 0, _, acc, _ => by simp [readExactBytesAux]
  | r + 1, i, acc, h => by
    unfold readExactBytesAux
    have hi : i < buf.size := by omega
    rw [readExactBytesAux_toList buf r (i + 1) _ (by omega)]
    have hget : UInt8.ofNat (baGetNat buf i) = buf.data[i]'hi := by
      unfold baGetNat; simp only [hi, ↓reduceDIte]; exact UInt8.ofNat_toNat
    have hpush : (acc.push (buf.data[i]'hi)).data.toList = acc.data.toList ++ [buf.data[i]'hi] := by
      simp [ByteArray.push]
    rw [hget, hpush, List.append_assoc, ba_drop_eq_cons buf i hi, List.take_succ_cons,
      List.singleton_append]

private theorem readExactBytesAux_size (buf : ByteArray) (r i : Nat) (acc : ByteArray) :
    (readExactBytesAux buf r i acc).size = acc.size + r := by
  induction r generalizing i acc with
  | zero => simp [readExactBytesAux]
  | succ r ih =>
    unfold readExactBytesAux
    rw [ih, ByteArray.size_push]
    omega

private theorem readExactListAux_eq (buf : ByteArray) :
    ∀ (r i : Nat) (rev : List Nat),
      i + r ≤ buf.size →
      readExactListAux buf r i rev =
        rev.reverse ++ ((buf.data.toList.drop i).take r).map UInt8.toNat
  | 0, _, rev, _ => by simp [readExactListAux]
  | r + 1, i, rev, h => by
    unfold readExactListAux
    have hi : i < buf.size := by omega
    rw [readExactListAux_eq buf r (i + 1) _ (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hget : baGetNat buf i = (buf.data[i]'hi).toNat := by
      unfold baGetNat; simp [hi]
    rw [hget, ba_drop_eq_cons buf i hi, List.take_succ_cons, List.map_cons]

/-! ## Section 2: Pollack Defense 2 Exact Equivalence (`CircuitEntryV2 ↔ Sym`) -/

/-- `CircuitEntryV2.isBannedSourceCodepoint` is definitionally identical to
    `Ix.Frontend.Sym.isBannedBidiOrControlCp`. -/
theorem isBannedSourceCodepoint_eq_sym (cp : Nat) :
    isBannedSourceCodepoint cp = Sym.isBannedBidiOrControlCp cp :=
  rfl

private theorem utf8_cont_eq (b : Nat) :
    (Nat.ble 128 b && Nat.blt b 192) = (Nat.ble 128 b && Nat.ble b 191) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  omega

private theorem utf8_3byte_cond_eq {b0 b1 b2 : Nat} (h3 : 224 ≤ b0 ∧ b0 ≤ 239) :
    ((Nat.ble 128 b1 && Nat.blt b1 192 && Nat.ble 128 b2 && Nat.blt b2 192) &&
     (Nat.ble 2048 ((b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128)) &&
      (Nat.blt ((b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128)) 55296 ||
       Nat.ble 57344 ((b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128))))) =
    ((if Nat.beq b0 224 then Nat.ble 160 b1 && Nat.ble b1 191
      else if Nat.beq b0 237 then Nat.ble 128 b1 && Nat.ble b1 159
      else Nat.ble 128 b1 && Nat.ble b1 191) &&
     Nat.ble 128 b2 && Nat.ble b2 191) := by
  apply Bool.eq_iff_iff.mpr
  by_cases h224 : b0 = 224
  · subst h224
    have hb : Nat.beq 224 224 = true := rfl
    simp only [hb, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  · have hb224 : Nat.beq b0 224 = false := by
      cases h : Nat.beq b0 224 <;> [rfl; exact False.elim (h224 (Nat.eq_of_beq_eq_true h))]
    simp only [hb224, Bool.false_eq_true, ↓reduceIte]
    by_cases h237 : b0 = 237
    · subst h237
      have hb : Nat.beq 237 237 = true := rfl
      simp only [hb, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq]
      omega
    · have hb237 : Nat.beq b0 237 = false := by
        cases h : Nat.beq b0 237 <;> [rfl; exact False.elim (h237 (Nat.eq_of_beq_eq_true h))]
      simp only [hb237, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        Nat.ble_eq, Nat.blt_eq]
      omega

private theorem utf8_4byte_cond_eq {b0 b1 b2 b3 : Nat} (h4 : 240 ≤ b0 ∧ b0 ≤ 244) :
    ((Nat.ble 128 b1 && Nat.blt b1 192 && Nat.ble 128 b2 && Nat.blt b2 192 &&
      Nat.ble 128 b3 && Nat.blt b3 192) &&
     (Nat.ble 65536 ((b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128)) &&
      Nat.ble ((b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128)) 1114111)) =
    ((if Nat.beq b0 240 then Nat.ble 144 b1 && Nat.ble b1 191
      else if Nat.beq b0 244 then Nat.ble 128 b1 && Nat.ble b1 143
      else Nat.ble 128 b1 && Nat.ble b1 191) &&
     Nat.ble 128 b2 && Nat.ble b2 191 && Nat.ble 128 b3 && Nat.ble b3 191) := by
  apply Bool.eq_iff_iff.mpr
  by_cases h240 : b0 = 240
  · subst h240
    have hb : Nat.beq 240 240 = true := rfl
    simp only [hb, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  · have hb240 : Nat.beq b0 240 = false := by
      cases h : Nat.beq b0 240 <;> [rfl; exact False.elim (h240 (Nat.eq_of_beq_eq_true h))]
    simp only [hb240, Bool.false_eq_true, ↓reduceIte]
    by_cases h244 : b0 = 244
    · subst h244
      have hb : Nat.beq 244 244 = true := rfl
      simp only [hb, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
      omega
    · have hb244 : Nat.beq b0 244 = false := by
        cases h : Nat.beq b0 244 <;> [rfl; exact False.elim (h244 (Nat.eq_of_beq_eq_true h))]
      simp only [hb244, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
      omega

private theorem if_and_eq_if (p q r s : Bool) (h : (p && q) = r) :
    (if p = true then q && s else false) = (if r = true then s else false) := by
  subst h
  cases p <;> cases q <;> simp

private theorem if_ban_eq (p ban s : Bool) :
    (if p = true then !ban && s else false) =
    (if p = true then (if ban = true then false else s) else false) := by
  cases p <;> cases ban <;> rfl

private theorem if_and_ban_eq_if (p q r ban s : Bool) (h : (p && q) = r) :
    (if p = true then q && !ban && s else false) =
    (if r = true then (if ban = true then false else s) else false) := by
  subst h
  cases p <;> cases q <;> cases ban <;> simp

/-- Exact RFC 3629 UTF-8 equivalence: `validateUtf8Bytes bs = Sym.validateUtf8 (listNatToSym bs)`. -/
theorem validateUtf8Bytes_eq_sym :
    ∀ (bs : List Nat), validateUtf8Bytes bs = Sym.validateUtf8 (listNatToSym bs)
  | [] => rfl
  | b0 :: rest => by
    unfold validateUtf8Bytes listNatToSym Sym.validateUtf8
    cases hb1 : Nat.blt b0 128 with
    | true =>
      simp only [↓reduceIte]
      exact validateUtf8Bytes_eq_sym rest
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hb2 : (Nat.ble 194 b0 && Nat.ble b0 223) with
      | true =>
        simp only [↓reduceIte]
        cases rest with
        | nil => rfl
        | cons b1 r1 =>
          simp only [listNatToSym]
          rw [utf8_cont_eq b1, validateUtf8Bytes_eq_sym r1]
          cases (Nat.ble 128 b1 && Nat.ble b1 191) <;> rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hb3 : (Nat.ble 224 b0 && Nat.ble b0 239) with
        | true =>
          simp only [↓reduceIte]
          have h3 : 224 ≤ b0 ∧ b0 ≤ 239 := by simpa [Bool.and_eq_true, Nat.ble_eq] using hb3
          cases rest with
          | nil => rfl
          | cons b1 r1 =>
            cases r1 with
            | nil => rfl
            | cons b2 r2 =>
              simp only [listNatToSym]
              rw [validateUtf8Bytes_eq_sym r2]
              exact if_and_eq_if _ _ _ _ (utf8_3byte_cond_eq h3)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hb4 : (Nat.ble 240 b0 && Nat.ble b0 244) with
          | true =>
            simp only [↓reduceIte]
            have h4 : 240 ≤ b0 ∧ b0 ≤ 244 := by simpa [Bool.and_eq_true, Nat.ble_eq] using hb4
            cases rest with
            | nil => rfl
            | cons b1 r1 =>
              cases r1 with
              | nil => rfl
              | cons b2 r2 =>
                cases r2 with
                | nil => rfl
                | cons b3 r3 =>
                  simp only [listNatToSym]
                  rw [validateUtf8Bytes_eq_sym r3]
                  exact if_and_eq_if _ _ _ _ (utf8_4byte_cond_eq h4)
          | false => rfl

/-- Exact Pollack Defense 2 equivalence: `validateUtf8SourceSafeBytes bs = Sym.validateUtf8NoBidiOrControl (listNatToSym bs)`. -/
theorem validateUtf8SourceSafeBytes_eq_noBidi :
    ∀ (bs : List Nat),
      validateUtf8SourceSafeBytes bs = Sym.validateUtf8NoBidiOrControl (listNatToSym bs)
  | [] => rfl
  | b0 :: rest => by
    unfold validateUtf8SourceSafeBytes listNatToSym Sym.validateUtf8NoBidiOrControl
    cases hb1 : Nat.blt b0 128 with
    | true =>
      simp only [↓reduceIte, isBannedSourceCodepoint_eq_sym]
      rw [validateUtf8SourceSafeBytes_eq_noBidi rest]
      generalize Sym.isBannedBidiOrControlCp b0 = ban
      cases ban <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hb2 : (Nat.ble 194 b0 && Nat.ble b0 223) with
      | true =>
        simp only [↓reduceIte]
        cases rest with
        | nil => rfl
        | cons b1 r1 =>
          simp only [listNatToSym, isBannedSourceCodepoint_eq_sym]
          rw [utf8_cont_eq b1, validateUtf8SourceSafeBytes_eq_noBidi r1]
          exact if_ban_eq _ _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hb3 : (Nat.ble 224 b0 && Nat.ble b0 239) with
        | true =>
          simp only [↓reduceIte]
          have h3 : 224 ≤ b0 ∧ b0 ≤ 239 := by simpa [Bool.and_eq_true, Nat.ble_eq] using hb3
          cases rest with
          | nil => rfl
          | cons b1 r1 =>
            cases r1 with
            | nil => rfl
            | cons b2 r2 =>
              simp only [listNatToSym, isBannedSourceCodepoint_eq_sym]
              rw [validateUtf8SourceSafeBytes_eq_noBidi r2]
              exact if_and_ban_eq_if _ _ _ _ _ (utf8_3byte_cond_eq h3)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hb4 : (Nat.ble 240 b0 && Nat.ble b0 244) with
          | true =>
            simp only [↓reduceIte]
            have h4 : 240 ≤ b0 ∧ b0 ≤ 244 := by simpa [Bool.and_eq_true, Nat.ble_eq] using hb4
            cases rest with
            | nil => rfl
            | cons b1 r1 =>
              cases r1 with
              | nil => rfl
              | cons b2 r2 =>
                cases r2 with
                | nil => rfl
                | cons b3 r3 =>
                  simp only [listNatToSym, isBannedSourceCodepoint_eq_sym]
                  rw [validateUtf8SourceSafeBytes_eq_noBidi r3]
                  exact if_and_ban_eq_if _ _ _ _ _ (utf8_4byte_cond_eq h4)
          | false => rfl

private theorem validateUtf8_of_noBidi :
    ∀ (s : Sym), Sym.validateUtf8NoBidiOrControl s = true → Sym.validateUtf8 s = true
  | .nil, _ => rfl
  | .cons b0 r1, h => by
    unfold Sym.validateUtf8NoBidiOrControl at h
    unfold Sym.validateUtf8
    cases hb1 : Nat.blt b0 128 with
    | true =>
      simp only [hb1, ↓reduceIte] at h ⊢
      cases hban : Sym.isBannedBidiOrControlCp b0 <;> simp [hban] at h
      exact validateUtf8_of_noBidi r1 h
    | false =>
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hb2 : (Nat.ble 194 b0 && Nat.ble b0 223) with
      | true =>
        simp only [hb2, ↓reduceIte] at h ⊢
        cases r1 with
        | nil => cases h
        | cons b1 r2 =>
          simp only at h ⊢
          cases hc : (Nat.ble 128 b1 && Nat.ble b1 191) with
          | false => simp [hc] at h
          | true =>
            simp only [hc, ↓reduceIte] at h ⊢
            cases hban : Sym.isBannedBidiOrControlCp ((b0 - 192) * 64 + (b1 - 128)) <;>
              simp [hban] at h
            exact validateUtf8_of_noBidi r2 h
      | false =>
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hb3 : (Nat.ble 224 b0 && Nat.ble b0 239) with
        | true =>
          simp only [hb3, ↓reduceIte] at h ⊢
          cases r1 with
          | nil => cases h
          | cons b1 r2 =>
            cases r2 with
            | nil => cases h
            | cons b2 r3 =>
              simp only at h ⊢
              cases hc : ((if Nat.beq b0 224 then Nat.ble 160 b1 && Nat.ble b1 191
                           else if Nat.beq b0 237 then Nat.ble 128 b1 && Nat.ble b1 159
                           else Nat.ble 128 b1 && Nat.ble b1 191) &&
                          Nat.ble 128 b2 && Nat.ble b2 191) with
              | false => rw [hc] at h; cases h
              | true =>
                simp only [hc, ↓reduceIte] at h ⊢
                cases hban : Sym.isBannedBidiOrControlCp ((b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128)) <;>
                  simp [hban] at h
                exact validateUtf8_of_noBidi r3 h
        | false =>
          simp only [hb3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hb4 : (Nat.ble 240 b0 && Nat.ble b0 244) with
          | false => simp [hb4] at h
          | true =>
            simp only [hb4, ↓reduceIte] at h ⊢
            cases r1 with
            | nil => cases h
            | cons b1 r2 =>
              cases r2 with
              | nil => cases h
              | cons b2 r3 =>
                cases r3 with
                | nil => cases h
                | cons b3 r4 =>
                  simp only at h ⊢
                  cases hc : ((if Nat.beq b0 240 then Nat.ble 144 b1 && Nat.ble b1 191
                               else if Nat.beq b0 244 then Nat.ble 128 b1 && Nat.ble b1 143
                               else Nat.ble 128 b1 && Nat.ble b1 191) &&
                              Nat.ble 128 b2 && Nat.ble b2 191 && Nat.ble 128 b3 && Nat.ble b3 191) with
                  | false => rw [hc] at h; cases h
                  | true =>
                    simp only [hc, ↓reduceIte] at h ⊢
                    cases hban : Sym.isBannedBidiOrControlCp ((b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128)) <;>
                      simp [hban] at h
                    exact validateUtf8_of_noBidi r4 h

/-- **Exact Pollack Defense 2 Biconditional:**
    `validateUtf8SourceSafeBytes bs = Sym.validateUtf8SourceSafe (listNatToSym bs)`. -/
theorem validateUtf8SourceSafeBytes_eq_sym (bs : List Nat) :
    validateUtf8SourceSafeBytes bs = Sym.validateUtf8SourceSafe (listNatToSym bs) := by
  rw [validateUtf8SourceSafeBytes_eq_noBidi]
  unfold Sym.validateUtf8SourceSafe
  cases hnb : Sym.validateUtf8NoBidiOrControl (listNatToSym bs) with
  | false => simp
  | true => simp [validateUtf8_of_noBidi _ hnb]

/-! ## Section 3: Safe `set_option` Allowlist & Pollack Defense 1 Equivalence -/

private theorem nat_beq_u8_toNat (x y : UInt8) : Nat.beq x.toNat y.toNat = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.beq_eq, beq_iff_eq]
  exact ⟨uint8_eq_of_toNat, fun h => by rw [h]⟩

private theorem bytesEq_map_toNat : ∀ (a b : List UInt8),
    bytesEq (a.map UInt8.toNat) (b.map UInt8.toNat) = (a == b)
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | x :: xs, y :: ys => by
    simp only [List.map_cons, bytesEq, bytesEq_map_toNat xs ys, nat_beq_u8_toNat]
    rfl

private theorem bytesHasPrefix_map_toNat : ∀ (a b : List UInt8),
    bytesHasPrefix (a.map UInt8.toNat) (b.map UInt8.toNat) = byteListHasPrefix a b
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | x :: xs, y :: ys => by
    simp only [List.map_cons, bytesHasPrefix, byteListHasPrefix,
      bytesHasPrefix_map_toNat xs ys, nat_beq_u8_toNat]

private theorem bytesHasSubstr_map_toNat : ∀ (a b : List UInt8),
    bytesHasSubstr (a.map UInt8.toNat) (b.map UInt8.toNat) = byteListHasSubstr a b
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | x :: xs, y :: ys => by
    simp only [List.map_cons, bytesHasSubstr, byteListHasSubstr]
    rw [← List.map_cons, ← List.map_cons, bytesHasPrefix_map_toNat (x :: xs) (y :: ys),
        bytesHasSubstr_map_toNat xs (y :: ys)]

private theorem string_beq_iff_utf8_beq (a b : String) :
    (a == b) = (a.toUTF8.data.toList == b.toUTF8.data.toList) := by
  apply Bool.eq_iff_iff.mpr
  rw [str_beq_iff_eq, beq_iff_eq]
  constructor
  · intro h; subst h; rfl
  · intro h
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.ext' h))

private theorem bytesEq_strToByteNats (a b : String) :
    bytesEq (strToByteNats a) (strToByteNats b) = (a == b) := by
  unfold strToByteNats
  rw [bytesEq_map_toNat, ← string_beq_iff_utf8_beq]

private theorem bytesHasPrefix_strToByteNats (a b : String) :
    bytesHasPrefix (strToByteNats a) (strToByteNats b) = strHasPrefixBytes a b := by
  unfold strToByteNats strHasPrefixBytes
  exact bytesHasPrefix_map_toNat _ _

private theorem bytesHasSubstr_strToByteNats (a b : String) :
    bytesHasSubstr (strToByteNats a) (strToByteNats b) = strHasSubstrBytes a b := by
  unfold strToByteNats strHasSubstrBytes
  exact bytesHasSubstr_map_toNat _ _

/-- Exact equivalence between circuit `isExplicitlyBannedOptionBytes` and
    `ImportManifestV2.isExplicitlyBannedOption`. -/
theorem isExplicitlyBannedOptionBytes_eq (s : String) :
    isExplicitlyBannedOptionBytes (strToByteNats s) = isExplicitlyBannedOption s := by
  unfold isExplicitlyBannedOptionBytes isExplicitlyBannedOption
  have h1 : bAutoImplicit = strToByteNats "autoImplicit" := by decide
  have h2 : bRelaxedAutoImplicit = strToByteNats "relaxedAutoImplicit" := by decide
  have h3 : bDebug = strToByteNats "debug" := by decide
  have h4 : bDebugDot = strToByteNats "debug." := by decide
  have h5 : bCompiler = strToByteNats "compiler" := by decide
  have h6 : bCompilerDot = strToByteNats "compiler." := by decide
  have h7 : bUnsafe = strToByteNats "unsafe" := by decide
  have h8 : bUnsafeDot = strToByteNats "unsafe." := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [bytesEq_strToByteNats, bytesHasPrefix_strToByteNats, bytesHasSubstr_strToByteNats]

/-- Exact equivalence between circuit `isAllowlistedSafeOptionBytes` and
    `ImportManifestV2.isAllowlistedSafeOption`. -/
theorem isAllowlistedSafeOptionBytes_eq (s : String) :
    isAllowlistedSafeOptionBytes (strToByteNats s) = isAllowlistedSafeOption s := by
  unfold isAllowlistedSafeOptionBytes isAllowlistedSafeOption
  rw [isExplicitlyBannedOptionBytes_eq]
  have h1  : bOptMaxSynth       = strToByteNats "maxSynthPendingDepth" := by decide
  have h2  : bOptMaxRec         = strToByteNats "maxRecDepth" := by decide
  have h3  : bOptMaxHb          = strToByteNats "maxHeartbeats" := by decide
  have h4  : bOptRespTrans      = strToByteNats "backward.isDefEq.respectTransparency" := by decide
  have h5  : bOptRespTransTypes = strToByteNats "backward.isDefEq.respectTransparency.types" := by decide
  have h6  : bOptRespTransSmart = strToByteNats "backward.isDefEq.respectTransparency.smartUnfolding" := by decide
  have h7  : bOptRespTransInst  = strToByteNats "backward.isDefEq.respectTransparency.instanceSearchTypes" := by decide
  have h8  : bOptDefeqAttrib    = strToByteNats "backward.defeqAttrib.useBackward" := by decide
  have h9  : bOptPrivInPub      = strToByteNats "backward.privateInPublic" := by decide
  have h10 : bOptPrivInPubWarn  = strToByteNats "backward.privateInPublic.warn" := by decide
  have h11 : bOptWrapInst       = strToByteNats "backward.inferInstanceAs.wrap.instances" := by decide
  have h12 : bOptQuotPrecheck   = strToByteNats "quotPrecheck" := by decide
  have h13 : bOptGenSizeOf      = strToByteNats "genSizeOfSpec" := by decide
  have h14 : bOptGenInj         = strToByteNats "genInjectivity" := by decide
  have h15 : bPpDot             = strToByteNats "pp." := by decide
  have h16 : bLinterDot         = strToByteNats "linter." := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  have hlen : (strToByteNats s).length = s.toUTF8.size := by
    unfold strToByteNats
    rw [List.length_map, Array.length_toList]
    rfl
  have hgt3 : Nat.blt 3 (strToByteNats s).length = decide (s.toUTF8.size > 3) := by
    rw [hlen]; apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]
  have hgt7 : Nat.blt 7 (strToByteNats s).length = decide (s.toUTF8.size > 7) := by
    rw [hlen]; apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]
  simp only [bytesEq_strToByteNats, bytesHasPrefix_strToByteNats, hgt3, hgt7]

/-- Exact fail-closed Pollack Defense 1 theorem on circuit option validation. -/
theorem validateSafeOptionBytes_rejects_banned {nm : List Nat} {val : COptionVal}
    (hb : isExplicitlyBannedOptionBytes nm = true) :
    validateSafeOptionBytes nm val = false := by
  unfold validateSafeOptionBytes
  cases validateUtf8SourceSafeBytes nm <;> simp [hb]

theorem validateSafeOptionBytes_rejects_autoImplicit (val : COptionVal) :
    validateSafeOptionBytes bAutoImplicit val = false :=
  validateSafeOptionBytes_rejects_banned (by decide)

theorem validateSafeOptionBytes_rejects_relaxedAutoImplicit (val : COptionVal) :
    validateSafeOptionBytes bRelaxedAutoImplicit val = false :=
  validateSafeOptionBytes_rejects_banned (by decide)

/-- Convert host `ImportManifestV2.OptionVal` to circuit `COptionVal`. -/
def optionValToCircuit : OptionVal → COptionVal
  | .ofBool b   => .ofBool b
  | .ofNat n    => .ofNat n
  | .ofString s => .ofBytes (strToByteNats s)

/-- Exact soundness: whenever `validateSafeOptionBytes (strToByteNats s) (optionValToCircuit v) = true`,
    `ImportManifestV2.validateSafeOptionEntry s v = .ok ()`! -/
theorem validateSafeOptionBytes_implies_entry_ok {s : String} {v : OptionVal}
    (h : validateSafeOptionBytes (strToByteNats s) (optionValToCircuit v) = true) :
    validateSafeOptionEntry s v = .ok () := by
  unfold validateSafeOptionBytes at h
  rw [validateUtf8SourceSafeBytes_eq_sym, listNatToSym_strToByteNats,
      isExplicitlyBannedOptionBytes_eq, isAllowlistedSafeOptionBytes_eq] at h
  have h1  : bOptMaxSynth       = strToByteNats "maxSynthPendingDepth" := by decide
  have h2  : bOptMaxRec         = strToByteNats "maxRecDepth" := by decide
  have h3  : bOptMaxHb          = strToByteNats "maxHeartbeats" := by decide
  have h4  : bOptRespTrans      = strToByteNats "backward.isDefEq.respectTransparency" := by decide
  have h5  : bOptRespTransTypes = strToByteNats "backward.isDefEq.respectTransparency.types" := by decide
  have h6  : bOptRespTransSmart = strToByteNats "backward.isDefEq.respectTransparency.smartUnfolding" := by decide
  have h7  : bOptRespTransInst  = strToByteNats "backward.isDefEq.respectTransparency.instanceSearchTypes" := by decide
  have h8  : bOptDefeqAttrib    = strToByteNats "backward.defeqAttrib.useBackward" := by decide
  have h9  : bOptPrivInPub      = strToByteNats "backward.privateInPublic" := by decide
  have h10 : bOptPrivInPubWarn  = strToByteNats "backward.privateInPublic.warn" := by decide
  have h11 : bOptWrapInst       = strToByteNats "backward.inferInstanceAs.wrap.instances" := by decide
  have h12 : bOptQuotPrecheck   = strToByteNats "quotPrecheck" := by decide
  have h13 : bOptGenSizeOf      = strToByteNats "genSizeOfSpec" := by decide
  have h14 : bOptGenInj         = strToByteNats "genInjectivity" := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] at h
  simp only [bytesEq_strToByteNats] at h
  cases hutf : Sym.validateUtf8SourceSafe (Sym.ofString s) with
  | false => simp [hutf] at h
  | true =>
    cases hban : isExplicitlyBannedOption s with
    | true => simp [hutf, hban] at h
    | false =>
      cases hall : isAllowlistedSafeOption s with
      | false => simp [hutf, hban, hall] at h
      | true =>
        simp only [hutf, hban, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        unfold validateSafeOptionEntry
        simp only [hutf, hban, hall, ↓reduceIte, Bool.false_eq_true, pure, Except.pure]
        by_cases hs1 : s = "maxSynthPendingDepth"
        · subst hs1
          rw [str_beq_self] at h; simp only [↓reduceIte] at h
          cases v with
          | ofNat n =>
            simp only [optionValToCircuit, Nat.ble_eq] at h
            simp [h]
          | ofBool _ | ofString _ => simp [optionValToCircuit] at h
        · rw [str_beq_of_ne hs1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          by_cases hs2 : s = "maxRecDepth"
          · subst hs2
            rw [str_beq_self] at h; simp only [↓reduceIte] at h
            cases v with
            | ofNat n =>
              simp only [optionValToCircuit, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
              simp [h.1, h.2]
            | ofBool _ | ofString _ => simp [optionValToCircuit] at h
          · rw [str_beq_of_ne hs2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_cases hs3 : s = "maxHeartbeats"
            · subst hs3
              rw [str_beq_self] at h; simp only [↓reduceIte] at h
              cases v <;> simp [optionValToCircuit] at h ⊢
            · rw [str_beq_of_ne hs3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases hs4 : s = "backward.isDefEq.respectTransparency"
              · subst hs4; rw [str_beq_self] at h; simp only [Bool.true_or, ↓reduceIte] at h
                cases v <;> simp [optionValToCircuit] at h ⊢
              · by_cases hs5 : s = "backward.isDefEq.respectTransparency.types"
                · subst hs5; rw [str_beq_self] at h; simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
                  cases v <;> simp [optionValToCircuit] at h ⊢
                · by_cases hs6 : s = "backward.isDefEq.respectTransparency.smartUnfolding"
                  · subst hs6; rw [str_beq_self] at h; simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
                    cases v <;> simp [optionValToCircuit] at h ⊢
                  · by_cases hs7 : s = "backward.isDefEq.respectTransparency.instanceSearchTypes"
                    · subst hs7; rw [str_beq_self] at h; simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
                      cases v <;> simp [optionValToCircuit] at h ⊢
                    · by_cases hs8 : s = "backward.defeqAttrib.useBackward"
                      · subst hs8; rw [str_beq_self] at h; simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
                        cases v <;> simp [optionValToCircuit] at h ⊢
                      · by_cases hs9 : s = "backward.privateInPublic"
                        · subst hs9; rw [str_beq_self] at h; simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
                          cases v <;> simp [optionValToCircuit] at h ⊢
                        · by_cases hs10 : s = "backward.privateInPublic.warn"
                          · subst hs10; rw [str_beq_self] at h; simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
                            cases v <;> simp [optionValToCircuit] at h ⊢
                          · by_cases hs11 : s = "backward.inferInstanceAs.wrap.instances"
                            · subst hs11; rw [str_beq_self] at h; simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
                              cases v <;> simp [optionValToCircuit] at h ⊢
                            · by_cases hs12 : s = "quotPrecheck"
                              · subst hs12; rw [str_beq_self] at h; simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
                                cases v <;> simp [optionValToCircuit] at h ⊢
                              · by_cases hs13 : s = "genSizeOfSpec"
                                · subst hs13; rw [str_beq_self] at h; simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
                                  cases v <;> simp [optionValToCircuit] at h ⊢
                                · by_cases hs14 : s = "genInjectivity"
                                  · subst hs14; rw [str_beq_self] at h; simp only [Bool.or_true, ↓reduceIte] at h
                                    cases v <;> simp [optionValToCircuit] at h ⊢
                                  · rw [str_beq_of_ne hs4, str_beq_of_ne hs5, str_beq_of_ne hs6,
                                        str_beq_of_ne hs7, str_beq_of_ne hs8, str_beq_of_ne hs9,
                                        str_beq_of_ne hs10, str_beq_of_ne hs11, str_beq_of_ne hs12,
                                        str_beq_of_ne hs13, str_beq_of_ne hs14] at h
                                    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
                                    cases v with
                                    | ofBool b =>
                                      split <;> first | rfl | (exfalso; simp_all)
                                    | ofNat n =>
                                      split <;> first | rfl | (exfalso; simp_all)
                                    | ofString sv =>
                                      simp only [optionValToCircuit] at h
                                      rw [validateUtf8SourceSafeBytes_eq_sym, listNatToSym_strToByteNats] at h
                                      split <;> first | (simp_all; done) | (exfalso; simp_all)

/-! ## Section 4: `ElabClaimV2` (`E8 0B 00 07 03`) Wire-Exact Decoding Soundness -/

/-- Exact fail-closed rejection of retired `FLAG_FULL_COMPILER = 0x10` in `decodeElabClaimV2Core?`. -/
theorem decodeElabClaimV2Core_rejects_retired_0x10 {bs : ByteArray}
    (h10 : ((baGetNat bs 6) / 16) % 2 ≠ 0) :
    decodeElabClaimV2Core? bs = none := by
  unfold decodeElabClaimV2Core?
  by_cases hsz : Nat.blt bs.size 7 = true
  · simp [hsz]
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · have hne : Nat.beq ((baGetNat bs 6) / 16 % 2) 0 = false := by
        cases hb : Nat.beq ((baGetNat bs 6) / 16 % 2) 0
        · rfl
        · exact False.elim (h10 (Nat.eq_of_beq_eq_true hb))
      simp [hne]

private theorem u8_flags_forbidden (fb : UInt8) :
    fb.toNat / 16 % 2 = 0 → fb.toNat / 64 % 2 = 0 → fb.toNat / 128 % 2 = 0 →
    ((fb &&& ElabClaimV2.FLAG_FORBIDDEN_MASK) != 0) = false := by
  decide +revert

private theorem u8_flag_seed (fb : UInt8) :
    ((fb &&& ElabClaimV2.FLAG_SEED_PRELUDE) != 0) = Nat.beq (fb.toNat % 2) 1 := by
  decide +revert

private theorem u8_flag_imports (fb : UInt8) :
    ((fb &&& ElabClaimV2.FLAG_HAS_IMPORTS) != 0) = Nat.beq (fb.toNat / 2 % 2) 1 := by
  decide +revert

private theorem u8_flag_syntax (fb : UInt8) :
    ((fb &&& ElabClaimV2.FLAG_HAS_SYNTAX) != 0) = Nat.beq (fb.toNat / 4 % 2) 1 := by
  decide +revert

private theorem u8_flag_exports (fb : UInt8) :
    ((fb &&& ElabClaimV2.FLAG_HAS_EXPORTS) != 0) = Nat.beq (fb.toNat / 8 % 2) 1 := by
  decide +revert

private theorem u8_flag_witness (fb : UInt8) :
    ((fb &&& ElabClaimV2.FLAG_HAS_PROOF_WITNESS) != 0) = Nat.beq (fb.toNat / 32 % 2) 1 := by
  decide +revert

private theorem readExactBytes?_eq_takeExactBytes {buf : ByteArray} {pos len : Nat}
    {out : ByteArray} {c1 : Cursor}
    (h : readExactBytes? { buf, pos } len = some (out, c1)) :
    pos + len ≤ buf.size ∧
    c1 = { buf, pos := pos + len } ∧
    out.size = len ∧
    takeExactBytes len (buf.data.toList.drop pos) =
      .ok (out.data.toList, buf.data.toList.drop (pos + len)) := by
  unfold readExactBytes? at h
  by_cases hle : Nat.ble (pos + len) buf.size = true
  · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hle' : pos + len ≤ buf.size := Nat.ble_eq.mp hle
    have htoList := readExactBytesAux_toList buf len pos ByteArray.empty hle'
    have hsz := readExactBytesAux_size buf len pos ByteArray.empty
    have hempSz : ByteArray.empty.size = 0 := rfl
    have hempList : ByteArray.empty.data.toList = [] := rfl
    rw [hempSz, Nat.zero_add] at hsz
    rw [hempList, List.nil_append] at htoList
    refine ⟨hle', rfl, hsz, ?_⟩
    have htakeLen : ((buf.data.toList.drop pos).take len).length = len := by
      rw [List.length_take, List.length_drop, Array.length_toList]
      change min len (buf.size - pos) = len
      omega
    have hsplit : buf.data.toList.drop pos =
        (buf.data.toList.drop pos).take len ++ buf.data.toList.drop (pos + len) := by
      have := List.take_append_drop len (buf.data.toList.drop pos)
      rw [List.drop_drop] at this
      exact this.symm
    have htakeEq := takeExactBytes_append ((buf.data.toList.drop pos).take len) (buf.data.toList.drop (pos + len))
    rw [htakeLen] at htakeEq
    rw [htoList, ← htakeEq]
    congr 1
  · simp [hle] at h

private theorem readOptAddr64?_eq_decodeFlagOptAddr {present : Bool} {buf : ByteArray} {pos : Nat}
    {oa : Option ByteArray} {c1 : Cursor}
    (h : readOptAddr64? present { buf, pos } = some (oa, c1)) :
    pos ≤ c1.pos ∧ c1.buf = buf ∧
    (∀ a, oa = some a → a.size = 64) ∧
    ElabClaimV2.decodeFlagOptAddr present (buf.data.toList.drop pos) =
      .ok (oa.map AddressV1.mk, buf.data.toList.drop c1.pos) := by
  cases present with
  | false =>
    unfold readOptAddr64? at h
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Nat.le_refl _, rfl, ?_, rfl⟩
    intro _ hc; cases hc
  | true =>
    unfold readOptAddr64? at h
    simp only [↓reduceIte] at h
    cases hr : readExactBytes? { buf, pos } 64 with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨a, c'⟩
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hle, rfl, hsz, htake⟩ := readExactBytes?_eq_takeExactBytes hr
      refine ⟨Nat.le_add_right pos 64, rfl, fun _ heq => by cases heq; exact hsz, ?_⟩
      unfold ElabClaimV2.decodeFlagOptAddr decodeAddr64Bytes
      simp only [↓reduceIte, bind, Except.bind, pure, Except.pure, htake, Option.map_some]

private theorem readVarNatAux_eq_decodeVarNatAux :
    ∀ (f : Nat) {buf : ByteArray} {pos n : Nat} {c1 : Cursor},
      readVarNatAux f { buf, pos } = some (n, c1) →
      pos < c1.pos ∧ c1.pos ≤ buf.size ∧ c1.buf = buf
  | 0, _, _, _, _, h => by cases h
  | f + 1, buf, pos, n, c1, h => by
    unfold readVarNatAux readByte? at h
    by_cases hlt : Nat.blt pos buf.size = true
    · simp only [hlt, ↓reduceIte] at h
      have hpos : pos < buf.size := Nat.blt_eq.mp hlt
      by_cases hb128 : Nat.blt (baGetNat buf pos) 128 = true
      · simp only [hb128, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨Nat.lt_succ_self pos, Nat.succ_le_of_lt hpos, rfl⟩
      · simp only [hb128, Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : readVarNatAux f { buf, pos := pos + 1 } with
        | none => simp [hrec] at h
        | some p =>
          rcases p with ⟨hi, c2⟩
          simp only [hrec] at h
          by_cases hhi0 : Nat.beq hi 0 = true
          · simp [hhi0] at h
          · simp only [hhi0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hlt2, hle2, hbuf2⟩ := readVarNatAux_eq_decodeVarNatAux f hrec
            exact ⟨by omega, hle2, hbuf2⟩
    · simp [hlt] at h

private theorem readVarNatAux_steps_le :
    ∀ (f : Nat) {buf : ByteArray} {pos n : Nat} {c1 : Cursor},
      readVarNatAux f { buf, pos } = some (n, c1) →
      ∀ fuel, c1.pos - pos ≤ fuel →
        decodeVarNatAux fuel (buf.data.toList.drop pos) = .ok (n, buf.data.toList.drop c1.pos)
  | 0, _, _, _, _, h => by cases h
  | f + 1, buf, pos, n, c1, h => by
    unfold readVarNatAux readByte? at h
    by_cases hlt : Nat.blt pos buf.size = true
    · simp only [hlt, ↓reduceIte] at h
      have hpos : pos < buf.size := Nat.blt_eq.mp hlt
      have hget : baGetNat buf pos = (buf.data[pos]'hpos).toNat := by
        unfold baGetNat; simp [hpos]
      have hdrop := ba_drop_eq_cons buf pos hpos
      by_cases hb128 : Nat.blt (baGetNat buf pos) 128 = true
      · simp only [hb128, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro fuel hfuel
        dsimp only at hfuel
        cases fuel with
        | zero => omega
        | succ fuel' =>
          rw [hdrop]; unfold decodeVarNatAux
          have h128' : (buf.data[pos]'hpos).toNat < 128 := by
            rw [← hget]; exact Nat.blt_eq.mp hb128
          simp [h128', hget]
      · simp only [hb128, Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : readVarNatAux f { buf, pos := pos + 1 } with
        | none => simp [hrec] at h
        | some p =>
          rcases p with ⟨hi, c2⟩
          simp only [hrec] at h
          by_cases hhi0 : Nat.beq hi 0 = true
          · simp [hhi0] at h
          · simp only [hhi0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hlt2, _, _⟩ := readVarNatAux_eq_decodeVarNatAux f hrec
            intro fuel hfuel
            cases fuel with
            | zero => omega
            | succ fuel' =>
              rw [hdrop]; unfold decodeVarNatAux
              have hge128 : ¬ (buf.data[pos]'hpos).toNat < 128 := by
                intro hlt'
                exact hb128 (by rw [hget]; exact Nat.blt_eq.mpr hlt')
              have hhiNe : (hi == 0) = false := by
                cases hq : (hi == 0)
                · rfl
                · exfalso; exact hhi0 (Nat.beq_eq.mpr (eq_of_beq hq))
              have ih := readVarNatAux_steps_le f hrec fuel' (by omega)
              simp only [hge128, ↓reduceIte, ih, hhiNe, Bool.false_eq_true, hget]
    · simp [hlt] at h

/-- Map circuit `kind : Nat` (`0..3`) to `Ixon.ElabOutputKind`. -/
def natToElabOutputKind : Nat → Ixon.ElabOutputKind
  | 0 => .parseOnly
  | 1 => .alphaEnv
  | 2 => .ixonEnv
  | _ => .singleConst

/-- Convert a decoded `ElabClaimV2Core` into `Ix.Frontend.VerifyElabV2.ElabClaimV2`. -/
def toVerifyClaim (ec : ElabClaimV2Core) : ElabClaimV2 :=
  { base := {
      kind := natToElabOutputKind ec.kind
      seedPrelude := ec.seedPrelude
      sourceAddr := ⟨ec.sourceAddr⟩
      outputAddr := ⟨ec.outputAddr⟩
      importsAddr := ec.importsAddr?.map AddressV1.mk
      syntaxAddr := ec.syntaxAddr?.map AddressV1.mk
      exportsAddr := ec.exportsAddr?.map AddressV1.mk
    }
    proofWitness? := ec.proofWitness?.map AddressV1.mk
    moduleName := Sym.toString (listNatToSym ec.moduleName) }

/-- **Bit-Exact `ElabClaimV2` Wire Decoding Equivalence:**
    Whenever `decodeElabClaimV2Core? bs = some ec`, the canonical host verifier
    `Ix.Frontend.VerifyElabV2.ElabClaimV2.decode bs` succeeds with the exact same
    `ElabClaimV2` (`toVerifyClaim ec`), with `(toVerifyClaim ec).WF`, `ec.kind < 4`,
    and retired `0x10` / reserved `0xC0` flag bits zero! -/
theorem decodeElabClaimV2Core_sound {bs : ByteArray} {ec : ElabClaimV2Core}
    (h : decodeElabClaimV2Core? bs = some ec) :
    ec.kind < 4 ∧
    ec.sourceAddr.size = 64 ∧
    ec.outputAddr.size = 64 ∧
    (∀ a, ec.importsAddr? = some a → a.size = 64) ∧
    (∀ a, ec.syntaxAddr? = some a → a.size = 64) ∧
    (∀ a, ec.exportsAddr? = some a → a.size = 64) ∧
    (∀ a, ec.proofWitness? = some a → a.size = 64) ∧
    validateUtf8Bytes ec.moduleName = true ∧
    (toVerifyClaim ec).WF ∧
    ElabClaimV2.decode bs = .ok (toVerifyClaim ec) := by
  unfold decodeElabClaimV2Core? at h
  cases hsz : Nat.blt bs.size 7 with
  | true => simp [hsz] at h
  | false =>
    simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
    have hge7 : 7 ≤ bs.size := by
      have : ¬ bs.size < 7 := fun hlt => by rw [Nat.blt_eq.mpr hlt] at hsz; cases hsz
      omega
    cases hmag : (Nat.beq (baGetNat bs 0) 0xE8 && Nat.beq (baGetNat bs 1) 0x0B &&
                  Nat.beq (baGetNat bs 2) 0x00 && Nat.beq (baGetNat bs 3) 0x07 &&
                  Nat.beq (baGetNat bs 4) 0x03) with
    | false => simp [hmag] at h
    | true =>
      simp only [hmag, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hmag
      obtain ⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩ := hmag
      cases hbad : (!Nat.blt (baGetNat bs 5) 4 ||
                    !Nat.beq (baGetNat bs 6 / 16 % 2) 0 ||
                    !Nat.beq (baGetNat bs 6 / 64 % 2) 0 ||
                    !Nat.beq (baGetNat bs 6 / 128 % 2) 0) with
      | true => simp [hbad] at h
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.blt_eq, Nat.beq_eq] at hbad
        obtain ⟨⟨⟨hkindLt, hb10⟩, hb40⟩, hb80⟩ := hbad
        cases hr1 : readExactBytes? { buf := bs, pos := 7 } 64 with
        | none => simp [hr1] at h
        | some p1 =>
          rcases p1 with ⟨srcAddr, c2⟩
          simp only [hr1] at h
          obtain ⟨_, rfl, hsrcSz, htake1⟩ := readExactBytes?_eq_takeExactBytes hr1
          cases hr2 : readExactBytes? { buf := bs, pos := 7 + 64 } 64 with
          | none => simp [hr2] at h
          | some p2 =>
            rcases p2 with ⟨outAddr, c3⟩
            simp only [hr2] at h
            obtain ⟨_, rfl, houtSz, htake2⟩ := readExactBytes?_eq_takeExactBytes hr2
            cases hr3 : readOptAddr64? (Nat.beq (baGetNat bs 6 / 2 % 2) 1) { buf := bs, pos := 7 + 64 + 64 } with
            | none => simp [hr3] at h
            | some p3 =>
              rcases p3 with ⟨impAddr?, c4⟩
              simp only [hr3] at h
              obtain ⟨_, hc4b, himpSz, hdec3⟩ := readOptAddr64?_eq_decodeFlagOptAddr hr3
              cases c4 with | mk c4buf c4pos =>
              dsimp only at hc4b hdec3
              cases hc4b
              cases hr4 : readOptAddr64? (Nat.beq (baGetNat bs 6 / 4 % 2) 1) { buf := bs, pos := c4pos } with
              | none => simp [hr4] at h
              | some p4 =>
                rcases p4 with ⟨stxAddr?, c5⟩
                simp only [hr4] at h
                obtain ⟨_, hc5b, hstxSz, hdec4⟩ := readOptAddr64?_eq_decodeFlagOptAddr hr4
                cases c5 with | mk c5buf c5pos =>
                dsimp only at hc5b hdec4
                cases hc5b
                cases hr5 : readOptAddr64? (Nat.beq (baGetNat bs 6 / 8 % 2) 1) { buf := bs, pos := c5pos } with
                | none => simp [hr5] at h
                | some p5 =>
                  rcases p5 with ⟨expAddr?, c6⟩
                  simp only [hr5] at h
                  obtain ⟨_, hc6b, hexpSz, hdec5⟩ := readOptAddr64?_eq_decodeFlagOptAddr hr5
                  cases c6 with | mk c6buf c6pos =>
                  dsimp only at hc6b hdec5
                  cases hc6b
                  cases hr6 : readOptAddr64? (Nat.beq (baGetNat bs 6 / 32 % 2) 1) { buf := bs, pos := c6pos } with
                  | none => simp [hr6] at h
                  | some p6 =>
                    rcases p6 with ⟨witAddr?, c7⟩
                    simp only [hr6] at h
                    obtain ⟨_, hc7b, hwitSz, hdec6⟩ := readOptAddr64?_eq_decodeFlagOptAddr hr6
                    cases c7 with | mk c7buf c7pos =>
                    dsimp only at hc7b hdec6
                    cases hc7b
                    cases hr7 : readVarNat? { buf := bs, pos := c7pos } with
                    | none => simp [hr7] at h
                    | some p7 =>
                      rcases p7 with ⟨modLen, c8⟩
                      simp only [hr7] at h
                      obtain ⟨hlt8, hle8, hc8b⟩ := readVarNatAux_eq_decodeVarNatAux 10 hr7
                      have hdecVar := readVarNatAux_steps_le 10 hr7
                        ((bs.data.toList.drop c7pos).length + 1) (by
                          rw [List.length_drop, Array.length_toList]
                          change c8.pos - c7pos ≤ bs.size - c7pos + 1; omega)
                      cases c8 with | mk c8buf c8pos =>
                      dsimp only at hc8b hlt8 hle8 hdecVar
                      cases hc8b
                      cases hr8 : readExactList? { buf := bs, pos := c8pos } modLen with
                      | none => simp [hr8] at h
                      | some p8 =>
                        rcases p8 with ⟨modName, c9⟩
                        simp only [hr8] at h
                        cases heof : (Nat.beq c9.pos bs.size && validateUtf8Bytes modName) with
                        | false => simp [heof] at h
                        | true =>
                          simp only [heof, ↓reduceIte, Option.some.injEq] at h
                          subst h
                          simp only [Bool.and_eq_true, Nat.beq_eq] at heof
                          obtain ⟨hc9eof, hmodUtf⟩ := heof
                          unfold readExactList? at hr8
                          cases hml : Nat.ble (c8pos + modLen) bs.size with
                          | false => simp [hml] at hr8
                          | true =>
                            simp only [hml, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr8
                            rcases hr8 with ⟨hmodEq, rfl⟩
                            have hml' : c8pos + modLen ≤ bs.size := Nat.ble_eq.mp hml
                            have hmodList := readExactListAux_eq bs modLen c8pos [] hml'
                            simp only [List.reverse_nil, List.nil_append] at hmodList
                            rw [hmodList] at hmodEq
                            dsimp only at hc9eof
                            have hbsDataSz : bs.data.size = bs.size := rfl
                            have hgetAt : ∀ (k : Nat) (hk : k < bs.size),
                                bs.data[k]'hk = UInt8.ofNat (baGetNat bs k) := by
                              intro k hk; unfold baGetNat; simp only [hk, ↓reduceDIte]
                              exact UInt8.ofNat_toNat.symm
                            have hlistDecomp : bs.data.toList =
                                (bs.data[0]'(by omega)) :: (bs.data[1]'(by omega)) ::
                                (bs.data[2]'(by omega)) :: (bs.data[3]'(by omega)) ::
                                (bs.data[4]'(by omega)) :: (bs.data[5]'(by omega)) ::
                                (bs.data[6]'(by omega)) :: bs.data.toList.drop 7 := by
                              calc bs.data.toList = bs.data.toList.drop 0 := rfl
                                _ = _ := by
                                  rw [ba_drop_eq_cons bs 0 (by omega),
                                      ba_drop_eq_cons bs 1 (by omega),
                                      ba_drop_eq_cons bs 2 (by omega),
                                      ba_drop_eq_cons bs 3 (by omega),
                                      ba_drop_eq_cons bs 4 (by omega),
                                      ba_drop_eq_cons bs 5 (by omega),
                                      ba_drop_eq_cons bs 6 (by omega)]
                            have hb0 : bs.data[0]'(by omega) = 0xE8 := by rw [hgetAt 0 (by omega), hm0]; rfl
                            have hb1 : bs.data[1]'(by omega) = 0x0B := by rw [hgetAt 1 (by omega), hm1]; rfl
                            have hb2 : bs.data[2]'(by omega) = 0x00 := by rw [hgetAt 2 (by omega), hm2]; rfl
                            have hb3 : bs.data[3]'(by omega) = 0x07 := by rw [hgetAt 3 (by omega), hm3]; rfl
                            have hb4 : bs.data[4]'(by omega) = 0x03 := by rw [hgetAt 4 (by omega), hm4]; rfl
                            let fb : UInt8 := bs.data[6]'(by omega)
                            have hfbNat : fb.toNat = baGetNat bs 6 := by
                              unfold fb baGetNat; simp [show 6 < bs.size by omega]
                            have hforbF : ((fb &&& ElabClaimV2.FLAG_FORBIDDEN_MASK) != 0) = false :=
                              u8_flags_forbidden fb (by rw [hfbNat]; exact hb10)
                                (by rw [hfbNat]; exact hb40) (by rw [hfbNat]; exact hb80)
                            have hf0 : ((fb &&& ElabClaimV2.FLAG_SEED_PRELUDE) != 0) = Nat.beq (baGetNat bs 6 % 2) 1 := by
                              rw [← hfbNat]; exact u8_flag_seed fb
                            have hf1 : ((fb &&& ElabClaimV2.FLAG_HAS_IMPORTS) != 0) = Nat.beq (baGetNat bs 6 / 2 % 2) 1 := by
                              rw [← hfbNat]; exact u8_flag_imports fb
                            have hf2 : ((fb &&& ElabClaimV2.FLAG_HAS_SYNTAX) != 0) = Nat.beq (baGetNat bs 6 / 4 % 2) 1 := by
                              rw [← hfbNat]; exact u8_flag_syntax fb
                            have hf3 : ((fb &&& ElabClaimV2.FLAG_HAS_EXPORTS) != 0) = Nat.beq (baGetNat bs 6 / 8 % 2) 1 := by
                              rw [← hfbNat]; exact u8_flag_exports fb
                            have hf5 : ((fb &&& ElabClaimV2.FLAG_HAS_PROOF_WITNESS) != 0) = Nat.beq (baGetNat bs 6 / 32 % 2) 1 := by
                              rw [← hfbNat]; exact u8_flag_witness fb
                            have hkb : Ixon.ElabOutputKind.ofU8? (bs.data[5]'(by omega)) =
                                some (natToElabOutputKind (baGetNat bs 5)) := by
                              rw [hgetAt 5 (by omega)]
                              have hk : baGetNat bs 5 = 0 ∨ baGetNat bs 5 = 1 ∨ baGetNat bs 5 = 2 ∨ baGetNat bs 5 = 3 := by omega
                              rcases hk with h0 | h0 | h0 | h0 <;>
                                simp [h0, Ixon.ElabOutputKind.ofU8?, natToElabOutputKind]
                            let rawMod : List UInt8 := (bs.data.toList.drop c8pos).take modLen
                            have hrawTake : takeExactBytes modLen (bs.data.toList.drop c8pos) =
                                .ok (rawMod, []) := by
                              have hlenR : rawMod.length = modLen := by
                                unfold rawMod
                                rw [List.length_take, List.length_drop, Array.length_toList]
                                change min modLen (bs.size - c8pos) = modLen; omega
                              have htail : bs.data.toList.drop (c8pos + modLen) = [] := by
                                apply List.drop_eq_nil_of_le
                                rw [Array.length_toList]; change bs.size ≤ c8pos + modLen; omega
                              have hsplit : bs.data.toList.drop c8pos = rawMod ++ [] := by
                                have := List.take_append_drop modLen (bs.data.toList.drop c8pos)
                                rw [List.drop_drop, htail] at this
                                exact this.symm
                              rw [hsplit, ← hlenR, takeExactBytes_append]
                            have hmodBaEq : Sym.toByteArray (listNatToSym modName) = ByteArray.mk (Array.mk rawMod) := by
                              rw [← hmodEq, listNatToSym_map_toNat]
                              apply ByteArray.ext; apply Array.ext'
                              have hgo : ∀ (xs acc : List UInt8),
                                  Sym.toByteArray.go (Sym.ofUInt8List xs) acc = acc.reverse ++ xs := by
                                intro xs
                                induction xs with
                                | nil => intro acc; simp [Sym.ofUInt8List, Sym.toByteArray.go]
                                | cons x xs ih =>
                                  intro acc
                                  simp only [Sym.ofUInt8List, Sym.toByteArray.go, UInt8.ofNat_toNat, ih,
                                    List.reverse_cons, List.append_assoc, List.singleton_append]
                              unfold Sym.toByteArray
                              rw [hgo rawMod []]
                              rfl
                            have hmodValidSym : Sym.validateUtf8 (listNatToSym modName) = true := by
                              rw [← validateUtf8Bytes_eq_sym]; exact hmodUtf
                            have hmodValidBa : (ByteArray.mk (Array.mk rawMod)).IsValidUTF8 := by
                              rw [← hmodBaEq]; exact Sym.validateUtf8_isValidUTF8 _ hmodValidSym
                            have hmodStrEq : String.fromUTF8? (ByteArray.mk (Array.mk rawMod)) =
                                some (Sym.toString (listNatToSym modName)) := by
                              unfold String.fromUTF8? Sym.toString
                              simp only [hmodValidBa, hmodValidSym, ↓reduceDIte, Option.some.injEq]
                              exact String.toByteArray_inj.mp (by
                                change ByteArray.mk (Array.mk rawMod) = Sym.toByteArray (listNatToSym modName)
                                exact hmodBaEq.symm)
                            have hdecStr : decodeStringBytes (bs.data.toList.drop c7pos) =
                                .ok (Sym.toString (listNatToSym modName), []) := by
                              unfold decodeStringBytes decodeVarNat
                              rw [hdecVar]
                              simp only [bind, Except.bind, hrawTake, hmodStrEq, pure, Except.pure]
                            have hwf : (toVerifyClaim {
                                kind := baGetNat bs 5
                                seedPrelude := Nat.beq (baGetNat bs 6 % 2) 1
                                sourceAddr := srcAddr
                                outputAddr := outAddr
                                importsAddr? := impAddr?
                                syntaxAddr? := stxAddr?
                                exportsAddr? := expAddr?
                                proofWitness? := witAddr?
                                moduleName := modName }).WF := by
                              refine ⟨⟨hsrcSz, houtSz, ?_, ?_, ?_⟩, ?_⟩
                              · intro a ha; cases himp : impAddr? with
                                | none => rw [himp] at ha; cases ha
                                | some x => rw [himp] at ha; injection ha with ha'; subst ha'; exact himpSz x himp
                              · intro a ha; cases hstx : stxAddr? with
                                | none => rw [hstx] at ha; cases ha
                                | some x => rw [hstx] at ha; injection ha with ha'; subst ha'; exact hstxSz x hstx
                              · intro a ha; cases hexp : expAddr? with
                                | none => rw [hexp] at ha; cases ha
                                | some x => rw [hexp] at ha; injection ha with ha'; subst ha'; exact hexpSz x hexp
                              · intro a ha; cases hwit : witAddr? with
                                | none => rw [hwit] at ha; cases ha
                                | some x => rw [hwit] at ha; injection ha with ha'; subst ha'; exact hwitSz x hwit
                            refine ⟨hkindLt, hsrcSz, houtSz, himpSz, hstxSz, hexpSz, hwitSz, hmodUtf, hwf, ?_⟩
                            unfold ElabClaimV2.decode ElabClaimV2.decodeBytes
                            rw [hlistDecomp, hb0, hb1, hb2, hb3, hb4]
                            simp only [pure, Except.pure, bind, Except.bind, hkb]
                            change (if (fb &&& ElabClaimV2.FLAG_FORBIDDEN_MASK) != 0 then _ else _) = _
                            simp only [hforbF, Bool.false_eq_true, ↓reduceIte]
                            have hdec1 : decodeAddr64Bytes (bs.data.toList.drop 7) =
                                .ok (⟨srcAddr⟩, bs.data.toList.drop (7 + 64)) := by
                              unfold decodeAddr64Bytes
                              simp only [htake1, bind, Except.bind, pure, Except.pure]
                            have hdec2 : decodeAddr64Bytes (bs.data.toList.drop (7 + 64)) =
                                .ok (⟨outAddr⟩, bs.data.toList.drop (7 + 64 + 64)) := by
                              unfold decodeAddr64Bytes
                              simp only [htake2, bind, Except.bind, pure, Except.pure]
                            dsimp only [fb] at hf0 hf1 hf2 hf3 hf5
                            simp only [hdec1, hdec2, hf1, hdec3, hf2, hdec4, hf3, hdec5, hf5, hdec6, hdecStr, hf0]
                            rfl

/-! ## Section 5: `ProofWitnessBundleV2` & Pollack Defense 5 Equivalence -/

/-- Convert a valid-UTF-8 `CName` to `Ix.Name`. -/
def cNameToIxName : CName → Ix.Name
  | .anon => .anonymous ⟨ByteArray.empty⟩
  | .str pre seg => .str (cNameToIxName pre) (Sym.toString (listNatToSym seg)) ⟨ByteArray.empty⟩
  | .num pre n => .num (cNameToIxName pre) n ⟨ByteArray.empty⟩

/-- Convert a `CLevel` to `Ix.Level`. -/
def cLevelToIxLevel : CLevel → Ix.Level
  | .zero => .zero ⟨ByteArray.empty⟩
  | .succ u => .succ (cLevelToIxLevel u) ⟨ByteArray.empty⟩
  | .max a b => .max (cLevelToIxLevel a) (cLevelToIxLevel b) ⟨ByteArray.empty⟩
  | .imax a b => .imax (cLevelToIxLevel a) (cLevelToIxLevel b) ⟨ByteArray.empty⟩
  | .param nm => .param (cNameToIxName nm) ⟨ByteArray.empty⟩

/-- Convert a `CExpr` to `Ix.Expr`. -/
def cExprToIxExpr : CExpr → Ix.Expr
  | .bvar idx => .bvar idx ⟨ByteArray.empty⟩
  | .fvar id => .fvar (.num (.anonymous ⟨ByteArray.empty⟩) id ⟨ByteArray.empty⟩) ⟨ByteArray.empty⟩
  | .sort u => .sort (cLevelToIxLevel u) ⟨ByteArray.empty⟩
  | .const nm us => .const (cNameToIxName nm) (Array.mk (us.map cLevelToIxLevel)) ⟨ByteArray.empty⟩
  | .app fn arg => .app (cExprToIxExpr fn) (cExprToIxExpr arg) ⟨ByteArray.empty⟩
  | .lam nm bi ty body =>
    let lbi := match bi with | 1 => .implicit | 2 => .strictImplicit | 3 => .instImplicit | _ => .default
    .lam (cNameToIxName nm) (cExprToIxExpr ty) (cExprToIxExpr body) lbi ⟨ByteArray.empty⟩
  | .forallE nm bi ty body =>
    let lbi := match bi with | 1 => .implicit | 2 => .strictImplicit | 3 => .instImplicit | _ => .default
    .forallE (cNameToIxName nm) (cExprToIxExpr ty) (cExprToIxExpr body) lbi ⟨ByteArray.empty⟩
  | .letE nm nonDep ty val body =>
    .letE (cNameToIxName nm) (cExprToIxExpr ty) (cExprToIxExpr val) (cExprToIxExpr body) nonDep ⟨ByteArray.empty⟩
  | .natLit n => .lit (.natVal n) ⟨ByteArray.empty⟩
  | .proj sNm idx s => .proj (cNameToIxName sNm) idx (cExprToIxExpr s) ⟨ByteArray.empty⟩

/-- Soundness of `validateWitnessListCore` (exact counterpart to `validateProofWitnessesList_sound`). -/
theorem validateWitnessListCore_sound :
    ∀ {ws : List TheoremProofWitnessCore} {seen : List CName},
      validateWitnessListCore ws seen = true →
      ∀ w ∈ ws,
        w.witnessDigest.size = 64 ∧
        w.witnessDigest = witnessTermDigestCore w.declName w.levelParams w.proofTerm ∧
        cHasLooseBVars w.proofTerm = false ∧
        cHasFVar w.proofTerm = false ∧
        cExprMentionsBannedAxiom w.proofTerm = false
  | [], _, _, _, hw => by cases hw
  | w :: rest, seen, h, w', hw' => by
    unfold validateWitnessListCore at h
    cases hdup : cNameInList w.declName seen with
    | true => simp [hdup] at h
    | false =>
      simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
      cases hsz : Nat.beq w.witnessDigest.size 64 with
      | false => simp [hsz] at h
      | true =>
        simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hdig : baEq w.witnessDigest (witnessTermDigestCore w.declName w.levelParams w.proofTerm) with
        | false => simp [hdig] at h
        | true =>
          simp only [hdig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hcl : (cHasLooseBVars w.proofTerm || cHasFVar w.proofTerm) with
          | true => simp [hcl] at h
          | false =>
            simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h
            cases hban : cExprMentionsBannedAxiom w.proofTerm with
            | true => simp [hban] at h
            | false =>
              simp only [hban, Bool.false_eq_true, ↓reduceIte] at h
              rcases List.mem_cons.mp hw' with rfl | hmem
              · have ⟨hlb, hfv⟩ := Bool.or_eq_false_iff.mp hcl
                exact ⟨Nat.eq_of_beq_eq_true hsz, baEq_sound hdig, hlb, hfv, hban⟩
              · exact validateWitnessListCore_sound h w' hmem

/-- Specification established by `validateProofWitnessBundleCore`. -/
def ValidatedCircuitWitnessBundleSpec (ws : List TheoremProofWitnessCore) (expectedDigest : ByteArray) : Prop :=
  ws ≠ [] ∧
  computeBundleDigestCore ws = expectedDigest ∧
  ∀ w ∈ ws,
    w.witnessDigest.size = 64 ∧
    w.witnessDigest = witnessTermDigestCore w.declName w.levelParams w.proofTerm ∧
    cHasLooseBVars w.proofTerm = false ∧
    cHasFVar w.proofTerm = false ∧
    cExprMentionsBannedAxiom w.proofTerm = false

theorem validateProofWitnessBundleCore_sound {ws : List TheoremProofWitnessCore}
    {expectedDigest : ByteArray}
    (h : validateProofWitnessBundleCore ws expectedDigest = true) :
    ValidatedCircuitWitnessBundleSpec ws expectedDigest := by
  cases ws with
  | nil => cases h
  | cons w rest =>
    unfold validateProofWitnessBundleCore at h
    rw [Bool.and_eq_true] at h
    exact ⟨List.cons_ne_nil _ _, baEq_sound h.2, validateWitnessListCore_sound h.1⟩

/-- **Fail-Closed Negative Control:** ANY witness bundle containing `sorryAx`,
    `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, or `_Ix.decideCert`
    is UNCONDITIONALLY REJECTED by `validateProofWitnessBundleCore`! -/
theorem validateProofWitnessBundleCore_rejects_banned_axiom
    {ws : List TheoremProofWitnessCore} {exp : ByteArray} {w : TheoremProofWitnessCore}
    (hw : w ∈ ws) (hban : cExprMentionsBannedAxiom w.proofTerm = true) :
    validateProofWitnessBundleCore ws exp = false := by
  cases h : validateProofWitnessBundleCore ws exp with
  | false => rfl
  | true =>
    have ⟨_, _, hall⟩ := validateProofWitnessBundleCore_sound h
    have ⟨_, _, _, _, hnotBan⟩ := hall w hw
    rw [hban] at hnotBan; cases hnotBan

theorem validateProofWitnessBundleCore_rejects_sorryAx
    {ws : List TheoremProofWitnessCore} {exp : ByteArray} {w : TheoremProofWitnessCore}
    {us : List CLevel}
    (hw : w ∈ ws) (hp : w.proofTerm = .const (mkCSimple bSorryAx) us) :
    validateProofWitnessBundleCore ws exp = false := by
  apply validateProofWitnessBundleCore_rejects_banned_axiom hw
  rw [hp]; unfold cExprMentionsBannedAxiom isBannedCAxiomName; decide

theorem validateProofWitnessBundleCore_rejects_decideCert
    {ws : List TheoremProofWitnessCore} {exp : ByteArray} {w : TheoremProofWitnessCore}
    {us : List CLevel}
    (hw : w ∈ ws) (hp : w.proofTerm = .const (mkCStr2 bIxU bDecideCert) us) :
    validateProofWitnessBundleCore ws exp = false := by
  apply validateProofWitnessBundleCore_rejects_banned_axiom hw
  rw [hp]; unfold cExprMentionsBannedAxiom isBannedCAxiomName; decide

theorem validateProofWitnessBundleCore_rejects_ofReduceBool
    {ws : List TheoremProofWitnessCore} {exp : ByteArray} {w : TheoremProofWitnessCore}
    {us : List CLevel}
    (hw : w ∈ ws) (hp : w.proofTerm = .const (mkCStr2 bLean bOfReduceBool) us) :
    validateProofWitnessBundleCore ws exp = false := by
  apply validateProofWitnessBundleCore_rejects_banned_axiom hw
  rw [hp]; unfold cExprMentionsBannedAxiom isBannedCAxiomName; decide

/-! ## Section 6: Fail-Closed Elaborator, `MetaIr` & Paired `ClaimV1` Soundness -/

/-- **Fail-Closed Negative Control:** `elabOneDecl` UNCONDITIONALLY REJECTS a Tier-1
    `proofWitness?` targeting ANY non-`Prop` declaration kind (`def`, `abbrev`, `opaque`,
    `inductive`, `structure`, `class`, `axiom`)! -/
theorem elabOneDecl_rejects_proofWitness_on_non_prop
    {cfg : CMetaConfig} {ws : List TheoremProofWitnessCore} {env : CEnv}
    {d : SDecl} {consumed : List CName} {w : TheoremProofWitnessCore}
    (hfind : findWitnessByName? (mkCSimple d.name) ws = some w)
    (hforb : sDeclKindForbidsWitness d.kind = true) :
    elabOneDecl cfg (some ws) env d consumed = none := by
  unfold elabOneDecl
  cases hbad : (d.isUnsafe || d.isPartial)
  · simp [hfind, hforb]
  · rfl

theorem elabOneDecl_rejects_proofWitness_on_def
    {cfg : CMetaConfig} {ws : List TheoremProofWitnessCore} {env : CEnv}
    {d : SDecl} {consumed : List CName} {w : TheoremProofWitnessCore}
    (hfind : findWitnessByName? (mkCSimple d.name) ws = some w)
    (hdef : d.kind = .defn) :
    elabOneDecl cfg (some ws) env d consumed = none :=
  elabOneDecl_rejects_proofWitness_on_non_prop hfind (by rw [hdef]; rfl)

/-- **Fail-Closed Negative Control (`MetaIr`):** Any unknown or impure extern opcode
    (`op = 0 ∨ op > 0x0A`, e.g. `0xF0` `IO.Process` / `IO.FS` / `LLVM` / `libm`)
    is UNCONDITIONALLY REJECTED (`none`) by `runMetaIrSteps`! -/
theorem runMetaIrSteps_rejects_impure_opcode
    {cfg : CMetaConfig} {f : Nat} {c : Cursor} {env : CEnv} {regs : Array CIrVal}
    {op : Nat} {c1 : Cursor}
    (hread : readByte? c = some (op, c1))
    (himpure : op = 0 ∨ 0x0A < op) :
    runMetaIrSteps cfg (f + 1) c env regs = none := by
  unfold runMetaIrSteps
  rw [hread]
  rcases himpure with rfl | hgt
  · rfl
  · match op with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => omega
    | _ + 11 => rfl

/-- Specification established by `validatePairedClaimV1Core` (unconditional `ClaimV1.check` /
    `ClaimV1.checkEnv` linkage with zero conditional assumptions, `bindingAssumed = false`,
    `literalClass = false`, non-zero `spec`/`binding`, exact `outputAddr` linkage). -/
def ValidatedPairedClaimV1Spec (ec : ElabClaimV2Core) (targetBytes : ByteArray) : Prop :=
  targetBytes.size = 198 ∧
  ((ec.kind = 2 ∧ baGetNat targetBytes 0 = 0xE5) ∨
   (ec.kind = 3 ∧ baGetNat targetBytes 0 = 0xE4)) ∧
  baGetNat targetBytes 1 = 0x00 ∧
  baGetNat targetBytes 2 = 0x06 ∧
  baGetNat targetBytes 3 = 0x03 ∧
  baGetNat targetBytes 132 = 0x00 ∧
  baGetNat targetBytes 197 = 0x00 ∧
  isZeroAddr64 (readExactBytesAux targetBytes 64 4 ByteArray.empty) = false ∧
  isZeroAddr64 (readExactBytesAux targetBytes 64 68 ByteArray.empty) = false ∧
  readExactBytesAux targetBytes 64 133 ByteArray.empty = ec.outputAddr

theorem validatePairedClaimV1Core_sound {ec : ElabClaimV2Core} {targetBytes : ByteArray}
    (h : validatePairedClaimV1Core ec targetBytes = true) :
    ValidatedPairedClaimV1Spec ec targetBytes := by
  unfold validatePairedClaimV1Core at h
  cases hsz : Nat.beq targetBytes.size 198 with
  | false => simp [hsz] at h
  | true =>
    simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    let tagOk : Bool :=
      if Nat.beq ec.kind 2 then Nat.beq (baGetNat targetBytes 0) 0xE5
      else if Nat.beq ec.kind 3 then Nat.beq (baGetNat targetBytes 0) 0xE4
      else false
    cases hhdr : (!tagOk || !Nat.beq (baGetNat targetBytes 1) 0x00 ||
                  !Nat.beq (baGetNat targetBytes 2) 0x06 ||
                  !Nat.beq (baGetNat targetBytes 3) 0x03) with
    | true =>
      change (if (!tagOk || !Nat.beq (baGetNat targetBytes 1) 0x00 ||
                  !Nat.beq (baGetNat targetBytes 2) 0x06 ||
                  !Nat.beq (baGetNat targetBytes 3) 0x03) = true then false else _) = true at h
      simp [hhdr] at h
    | false =>
      change (if (!tagOk || !Nat.beq (baGetNat targetBytes 1) 0x00 ||
                  !Nat.beq (baGetNat targetBytes 2) 0x06 ||
                  !Nat.beq (baGetNat targetBytes 3) 0x03) = true then false else _) = true at h
      simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hhdr
      obtain ⟨⟨⟨htagT, hm1⟩, hm2⟩, hm3⟩ := hhdr
      cases hopt : (!Nat.beq (baGetNat targetBytes 132) 0x00 ||
                    !Nat.beq (baGetNat targetBytes 197) 0x00) with
      | true => simp [hopt] at h
      | false =>
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hopt
        have hkindTag : (ec.kind = 2 ∧ baGetNat targetBytes 0 = 0xE5) ∨
                        (ec.kind = 3 ∧ baGetNat targetBytes 0 = 0xE4) := by
          unfold tagOk at htagT
          cases hk2 : Nat.beq ec.kind 2 with
          | true =>
            rw [hk2] at htagT; simp only [↓reduceIte, Nat.beq_eq] at htagT
            exact Or.inl ⟨Nat.eq_of_beq_eq_true hk2, htagT⟩
          | false =>
            rw [hk2] at htagT; simp only [Bool.false_eq_true, ↓reduceIte] at htagT
            cases hk3 : Nat.beq ec.kind 3 with
            | true =>
              rw [hk3] at htagT; simp only [↓reduceIte, Nat.beq_eq] at htagT
              exact Or.inr ⟨Nat.eq_of_beq_eq_true hk3, htagT⟩
            | false => rw [hk3] at htagT; simp at htagT
        exact ⟨Nat.eq_of_beq_eq_true hsz, hkindTag, hm1, hm2, hm3, hopt.1, hopt.2,
          h.1.1, h.1.2, baEq_sound h.2⟩

/-- **Fail-Closed Negative Control:** conditional `ClaimV1` (`optAssumptions ≠ 0` at byte 197,
    or `bindingAssumed`/`literalClass` validator byte `≠ 3` at byte 3) is UNCONDITIONALLY REJECTED! -/
theorem validatePairedClaimV1Core_rejects_conditional_or_assumed
    {ec : ElabClaimV2Core} {targetBytes : ByteArray}
    (hbad : baGetNat targetBytes 3 ≠ 0x03 ∨ baGetNat targetBytes 197 ≠ 0x00) :
    validatePairedClaimV1Core ec targetBytes = false := by
  cases h : validatePairedClaimV1Core ec targetBytes with
  | false => rfl
  | true =>
    have hs := validatePairedClaimV1Core_sound h
    rcases hbad with hv | ha
    · exact absurd hs.2.2.2.2.1 hv
    · exact absurd hs.2.2.2.2.2.2.1 ha

/-! ## Section 7: Post-Elab Defense 5 & Lean 4.37 Visibility Confinement Soundness -/

private theorem checkPostElabEnvAux_sound (env : CEnv) :
    ∀ (r i : Nat),
      checkPostElabEnvAux env r i = true →
      ∀ k (hk : k < env.consts.size), i ≤ k → k < i + r →
        let ce := env.consts[k]'hk
        isBannedCAxiomName ce.name = false ∧
        cExprMentionsBannedAxiom ce.type = false ∧
        (ce.isPrivate = false → cExprMentionsPrivate env ce.type = false) ∧
        (∀ v, ce.value? = some v → cExprMentionsBannedAxiom v = false)
  | 0, i, _, k, _, hk1, hk2 => by omega
  | r + 1, i, h, k, hk, hk1, hk2 => by
    unfold checkPostElabEnvAux at h
    by_cases hi : i < env.consts.size
    · simp only [hi, ↓reduceDIte] at h
      cases hbanNm : isBannedCAxiomName (env.consts[i]'hi).name with
      | true => simp [hbanNm] at h
      | false =>
        simp only [hbanNm, Bool.false_eq_true, ↓reduceIte] at h
        cases hbanTy : cExprMentionsBannedAxiom (env.consts[i]'hi).type with
        | true => simp [hbanTy] at h
        | false =>
          simp only [hbanTy, Bool.false_eq_true, ↓reduceIte] at h
          cases hpriv : (!(env.consts[i]'hi).isPrivate && cExprMentionsPrivate env (env.consts[i]'hi).type) with
          | true => simp [hpriv] at h
          | false =>
            simp only [hpriv, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
            rcases h with ⟨hvalOk, hrest⟩
            by_cases hki : k = i
            · subst hki
              refine ⟨hbanNm, hbanTy, ?_, ?_⟩
              · intro hnp
                simp [hnp] at hpriv
                exact hpriv
              · intro v hv
                rw [hv] at hvalOk
                simp only [Bool.not_eq_true'] at hvalOk
                exact hvalOk
            · exact checkPostElabEnvAux_sound env r (i + 1) hrest k hk (by omega) (by omega)
    · omega

theorem checkPostElabEnv_sound {env : CEnv} (h : checkPostElabEnv env = true) :
    ∀ k (hk : k < env.consts.size),
      let ce := env.consts[k]'hk
      isBannedCAxiomName ce.name = false ∧
      cExprMentionsBannedAxiom ce.type = false ∧
      (ce.isPrivate = false → cExprMentionsPrivate env ce.type = false) ∧
      (∀ v, ce.value? = some v → cExprMentionsBannedAxiom v = false) :=
  fun k hk => checkPostElabEnvAux_sound env env.consts.size 0 h k hk (Nat.zero_le _) (by omega)

/-! ## Section 8: Master End-to-End `VerifyElabV2` Circuit Entrypoint Soundness -/

/-- Complete machine-checked semantic specification guaranteed whenever
    `verifyElabV2MutableEntry d0..d15 wit = 1`. -/
def VerifyElabV2MutableSpec
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat)
    (_wit : Array Nat) : Prop :=
  ∃ (mode : Nat) (claimBytes srcBytes : ByteArray) (ec : ElabClaimV2Core)
    (wb? : Option (List TheoremProofWitnessCore)) (targetClaim? metaIr? : Option ByteArray)
    (modAst : SModule),
    -- 1. Valid envelope mode (`0 = standalone`, `1 = paired ClaimV1`, `2 = MetaIr`)
    mode < 3 ∧
    -- 2. Exact `B2M16` commitment binding `claimBytes` to the 16 public inputs `d0..d15`
    digestMatchesWords16 (AddressV1.b2m16Pure claimBytes).hash
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = true ∧
    -- 3. Bit-exact `ElabClaimV2` (`E8 0B 00 07 03`) decoding (retiring `0x10`, `0xC0`)
    decodeElabClaimV2Core? claimBytes = some ec ∧
    ElabClaimV2.decode claimBytes = .ok (toVerifyClaim ec) ∧
    (toVerifyClaim ec).WF ∧
    -- 4. Exact `B2M16` source binding + Pollack Defense 2 (`Sym.validateUtf8SourceSafe = true`)
    (AddressV1.b2m16Pure srcBytes).hash = ec.sourceAddr ∧
    Sym.validateUtf8SourceSafe (Sym.ofUInt8List srcBytes.data.toList) = true ∧
    -- 5. Tier-1 `ProofWitnessBundleV2` authenticity, closedness & Defense 5
    (ec.proofWitness? = none → wb? = none) ∧
    (∀ expWit, ec.proofWitness? = some expWit →
      ∃ ws, wb? = some ws ∧ ValidatedCircuitWitnessBundleSpec ws expWit) ∧
    -- 6. Strict surface module parse (enforcing safe `set_option` allowlist + Defenses 1–5)
    parseCircuitModule (byteArrayToListNat srcBytes) = some modAst ∧
    -- 7. Elaboration + optional pure `MetaIr` + post-elab Defense 5 + visibility confinement + output `B2M16`
    ((ec.kind = 0 ∧
      ec.seedPrelude = false ∧ ec.syntaxAddr? = none ∧ ec.exportsAddr? = none ∧
      ec.proofWitness? = none ∧ (AddressV1.b2m16Pure srcBytes).hash = ec.outputAddr) ∨
     (ec.kind ≠ 0 ∧
      ∃ (elabEnv0 finalEnv : CEnv) (consumed : List CName),
        let metaCfg : CMetaConfig := { transparency := 2, respectTransparency := modAst.respectTrans }
        let baseEnv := if ec.seedPrelude then seedCircuitPrelude {} else {}
        elabDeclList metaCfg wb? modAst.decls baseEnv [] = some (elabEnv0, consumed) ∧
        (∀ ws, wb? = some ws → allWitnessesConsumed consumed ws = true) ∧
        (match metaIr? with
          | none => finalEnv = elabEnv0
          | some irBa => mode = 2 ∧ runCircuitMetaIr metaCfg elabEnv0 irBa = some finalEnv) ∧
        (∀ k (hk : k < finalEnv.consts.size),
          let ce := finalEnv.consts[k]'hk
          isBannedCAxiomName ce.name = false ∧
          cExprMentionsBannedAxiom ce.type = false ∧
          (ce.isPrivate = false → cExprMentionsPrivate finalEnv ce.type = false) ∧
          (∀ v, ce.value? = some v → cExprMentionsBannedAxiom v = false)) ∧
        computeEnvOutputAddr finalEnv = ec.outputAddr ∧
        (mode = 1 → ∃ tBa, targetClaim? = some tBa ∧ ValidatedPairedClaimV1Spec ec tBa))) ∧
    -- 8. Proof irrelevance grounding Tier-1 `Prop`-only statement certification
    (∀ (P : Prop) (p₁ p₂ : P), p₁ = p₂)

/-- **Master Soundness Theorem (`verifyElabV2MutableEntry_sound`):**
    Whenever the pure first-order `IxCCAiur.Mutable` circuit entrypoint
    `verifyElabV2MutableEntry d0..d15 wit` returns `1`, the full `VerifyElabV2MutableSpec`
    holds with zero `sorry` and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`! -/
theorem verifyElabV2MutableEntry_sound
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    {wit : Array Nat}
    (h : verifyElabV2MutableEntry d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 wit = 1) :
    VerifyElabV2MutableSpec d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 wit := by
  have hcore : verifyElabV2Core d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 wit = true := by
    unfold verifyElabV2MutableEntry at h
    cases hc : verifyElabV2Core d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 wit <;>
      simp [hc] at h ⊢
  unfold verifyElabV2Core at hcore
  generalize hwit : sliceToByteArray wit 0 wit.size = witBa at hcore
  cases hsz : Nat.blt witBa.size 5 with
  | true => simp [hsz] at hcore
  | false =>
    simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hcore
    cases hmag : (Nat.beq (baGetNat witBa 0) 0x49 && Nat.beq (baGetNat witBa 1) 0x58 &&
                  Nat.beq (baGetNat witBa 2) 0x45 && Nat.beq (baGetNat witBa 3) 0x32) with
    | false => simp [hmag] at hcore
    | true =>
      simp only [hmag, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore
      cases hmode : Nat.blt (baGetNat witBa 4) 3 with
      | false => simp [hmode] at hcore
      | true =>
        simp only [hmode, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore
        cases hrc1 : readU32LE? { buf := witBa, pos := 5 } with
        | none => simp [hrc1] at hcore
        | some p1 =>
          rcases p1 with ⟨claimLen, c1⟩
          simp only [hrc1] at hcore
          cases hrc2 : readExactBytes? c1 claimLen with
          | none => simp [hrc2] at hcore
          | some p2 =>
            rcases p2 with ⟨claimBytes, c2⟩
            simp only [hrc2] at hcore
            cases hcdig : digestMatchesWords16 (AddressV1.b2m16Pure claimBytes).hash
                d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 with
            | false => simp [hcdig] at hcore
            | true =>
              simp only [hcdig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore
              cases hdec : decodeElabClaimV2Core? claimBytes with
              | none => simp [hdec] at hcore
              | some ec =>
                simp only [hdec] at hcore
                have hdecS := decodeElabClaimV2Core_sound hdec
                cases hrs1 : readU32LE? c2 with
                | none => simp [hrs1] at hcore
                | some ps1 =>
                  rcases ps1 with ⟨srcLen, c3⟩
                  simp only [hrs1] at hcore
                  cases hrs2 : readExactBytes? c3 srcLen with
                  | none => simp [hrs2] at hcore
                  | some ps2 =>
                    rcases ps2 with ⟨srcBytes, c4⟩
                    simp only [hrs2] at hcore
                    cases hsdig : baEq (AddressV1.b2m16Pure srcBytes).hash ec.sourceAddr with
                    | false => simp [hsdig] at hcore
                    | true =>
                      simp only [hsdig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore
                      cases hutf : validateUtf8SourceSafeBytes (byteArrayToListNat srcBytes) with
                      | false => simp [hutf] at hcore
                      | true =>
                        simp only [hutf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore
                        have hutfSym : Sym.validateUtf8SourceSafe (Sym.ofUInt8List srcBytes.data.toList) = true := by
                          rw [← listNatToSym_byteArrayToListNat, ← validateUtf8SourceSafeBytes_eq_sym]
                          exact hutf
                        cases hrwb0 : readByte? c4 with
                        | none => simp [hrwb0] at hcore
                        | some pwb0 =>
                          rcases pwb0 with ⟨hasWb, c5⟩
                          simp only [hrwb0] at hcore
                          generalize hwbResEq : (if Nat.beq hasWb 0 = true then some (none, c5)
                            else if Nat.beq hasWb 1 = true then
                              match decodeWitnessBundle? c5 with
                              | some (ws, c6) => some (some ws, c6)
                              | none => none
                            else none) = wbRes at hcore
                          cases wbRes with
                          | none => simp at hcore
                          | some pwb =>
                            rcases pwb with ⟨wb?, c6⟩
                            dsimp only at hcore
                            obtain ⟨hwbAuth, hcore⟩ := if_not_eq_true hcore
                            cases hrt0 : readByte? c6 with
                              | none => simp [hrt0] at hcore
                              | some pt0 =>
                                rcases pt0 with ⟨hasTarget, c7⟩
                                simp only [hrt0] at hcore
                                generalize htResEq : (if Nat.beq hasTarget 0 = true then some (none, c7)
                                  else if Nat.beq hasTarget 1 = true then
                                    match readU32LE? c7 with
                                    | none => none
                                    | some (tLen, c7a) =>
                                      match readExactBytes? c7a tLen with
                                      | some (tBa, c7b) => some (some tBa, c7b)
                                      | none => none
                                  else none) = targetRes at hcore
                                cases targetRes with
                                | none => simp at hcore
                                | some pt =>
                                  rcases pt with ⟨targetClaim?, c8⟩
                                  dsimp only at hcore
                                  cases hri0 : readByte? c8 with
                                  | none => simp [hri0] at hcore
                                  | some pi0 =>
                                    rcases pi0 with ⟨hasIr, c9⟩
                                    simp only [hri0] at hcore
                                    generalize hiResEq : (if Nat.beq hasIr 0 = true then some (none, c9)
                                      else if Nat.beq hasIr 1 = true then
                                        match readU32LE? c9 with
                                        | none => none
                                        | some (irLen, c9a) =>
                                          match readExactBytes? c9a irLen with
                                          | some (irBa, c9b) => some (some irBa, c9b)
                                          | none => none
                                      else none) = irRes at hcore
                                    cases irRes with
                                    | none => simp at hcore
                                    | some pi =>
                                      rcases pi with ⟨metaIr?, c10⟩
                                      dsimp only at hcore
                                      cases heof : Nat.beq c10.pos witBa.size with
                                      | false => simp [heof] at hcore
                                      | true =>
                                        simp only [heof, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore
                                        cases hm1a : (Nat.beq (baGetNat witBa 4) 1 && targetClaim?.isNone) with
                                        | true => simp [hm1a] at hcore
                                        | false =>
                                          simp only [hm1a, Bool.false_eq_true, ↓reduceIte] at hcore
                                          cases hm1b : (!Nat.beq (baGetNat witBa 4) 1 && targetClaim?.isSome) with
                                          | true => simp [hm1b] at hcore
                                          | false =>
                                            simp only [hm1b, Bool.false_eq_true, ↓reduceIte] at hcore
                                            cases hm2 : (!Nat.beq (baGetNat witBa 4) 2 && metaIr?.isSome) with
                                            | true => simp [hm2] at hcore
                                            | false =>
                                              simp only [hm2, Bool.false_eq_true, ↓reduceIte] at hcore
                                              cases hparse : parseCircuitModule (byteArrayToListNat srcBytes) with
                                              | none => simp [hparse] at hcore
                                              | some modAst =>
                                                simp only [hparse] at hcore
                                                have hwbNone : ec.proofWitness? = none → wb? = none := by
                                                  intro hn; rw [hn] at hwbAuth
                                                  cases wb? <;> simp at hwbAuth ⊢
                                                have hwbSome : ∀ expWit, ec.proofWitness? = some expWit →
                                                    ∃ ws, wb? = some ws ∧ ValidatedCircuitWitnessBundleSpec ws expWit := by
                                                  intro expWit hs; rw [hs] at hwbAuth
                                                  cases wb? with
                                                  | none => simp at hwbAuth
                                                  | some ws => exact ⟨ws, rfl, validateProofWitnessBundleCore_sound hwbAuth⟩
                                                refine ⟨baGetNat witBa 4, claimBytes, srcBytes, ec, wb?,
                                                  targetClaim?, metaIr?, modAst,
                                                  Nat.blt_eq.mp hmode, hcdig, hdec, hdecS.2.2.2.2.2.2.2.2.2,
                                                  hdecS.2.2.2.2.2.2.2.2.1, baEq_sound hsdig, hutfSym,
                                                  hwbNone, hwbSome, hparse, ?_, fun _ p₁ p₂ => proof_irrel p₁ p₂⟩
                                                cases hk0 : Nat.beq ec.kind 0 with
                                                | true =>
                                                  simp only [hk0, ↓reduceIte] at hcore
                                                  cases hpf : (ec.seedPrelude || ec.syntaxAddr?.isSome ||
                                                      ec.exportsAddr?.isSome || ec.proofWitness?.isSome) with
                                                  | true => simp [hpf] at hcore
                                                  | false =>
                                                    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hcore
                                                    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
                                                      Option.isNone_iff_eq_none] at hpf
                                                    exact Or.inl ⟨Nat.eq_of_beq_eq_true hk0, hpf.1.1.1,
                                                      hpf.1.1.2, hpf.1.2, hpf.2, baEq_sound hcore⟩
                                                | false =>
                                                  simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hcore
                                                  have hkNe : ec.kind ≠ 0 := fun h0 => by
                                                    rw [Nat.beq_eq.mpr h0] at hk0; cases hk0
                                                  clear h hwit hsz hmag hmode hrc1 hrc2 hcdig hdec hdecS
                                                    hrs1 hrs2 hsdig hutf hutfSym hrwb0 hwbResEq hwbAuth
                                                    hrt0 htResEq hri0 hiResEq heof hm1b hparse hwbNone hwbSome hk0
                                                  cases helab : elabDeclList
                                                      { transparency := 2, respectTransparency := modAst.respectTrans }
                                                      wb? modAst.decls
                                                      (if ec.seedPrelude then seedCircuitPrelude {} else {}) [] with
                                                  | none => rw [helab] at hcore; cases hcore
                                                  | some pelab =>
                                                    rcases pelab with ⟨elabEnv0, consumed⟩
                                                    rw [helab] at hcore
                                                    dsimp only at hcore
                                                    obtain ⟨hcons, hcore⟩ := if_not_eq_true hcore
                                                    cases metaIr? with
                                                    | none =>
                                                      dsimp only at hcore
                                                      obtain ⟨hpost, hcore⟩ := if_not_eq_true hcore
                                                      obtain ⟨hout, hcore⟩ := if_not_eq_true hcore
                                                      refine Or.inr ⟨hkNe, elabEnv0, elabEnv0, consumed,
                                                        helab, ?_, rfl, checkPostElabEnv_sound hpost,
                                                        baEq_sound hout, ?_⟩
                                                      · intro ws hws; rw [hws] at hcons; exact hcons
                                                      · intro hm1Eq
                                                        cases targetClaim? with
                                                        | none => simp [hm1Eq] at hm1a
                                                        | some tBa => exact ⟨tBa, rfl, validatePairedClaimV1Core_sound hcore⟩
                                                    | some irBa =>
                                                      simp only [Option.isSome_some, Bool.and_true,
                                                        Bool.not_eq_false'] at hm2
                                                      dsimp only at hcore
                                                      cases hir : runCircuitMetaIr
                                                          { transparency := 2, respectTransparency := modAst.respectTrans }
                                                          elabEnv0 irBa with
                                                      | none => rw [hir] at hcore; cases hcore
                                                      | some finalEnv =>
                                                        rw [hir] at hcore
                                                        dsimp only at hcore
                                                        obtain ⟨hpost, hcore⟩ := if_not_eq_true hcore
                                                        obtain ⟨hout, hcore⟩ := if_not_eq_true hcore
                                                        refine Or.inr ⟨hkNe, elabEnv0, finalEnv, consumed,
                                                          helab, ?_, ⟨Nat.eq_of_beq_eq_true hm2, hir⟩,
                                                          checkPostElabEnv_sound hpost, baEq_sound hout, ?_⟩
                                                        · intro ws hws; rw [hws] at hcons; exact hcons
                                                        · intro hm1Eq
                                                          cases targetClaim? with
                                                          | none => simp [hm1Eq] at hm1a
                                                          | some tBa => exact ⟨tBa, rfl, validatePairedClaimV1Core_sound hcore⟩

/-! ## Section 9: Strict `#print axioms` Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validateUtf8SourceSafeBytes_eq_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validateUtf8SourceSafeBytes_eq_sym

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.isAllowlistedSafeOptionBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isAllowlistedSafeOptionBytes_eq

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validateSafeOptionBytes_implies_entry_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validateSafeOptionBytes_implies_entry_ok

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.decodeElabClaimV2Core_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeElabClaimV2Core_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validateProofWitnessBundleCore_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validateProofWitnessBundleCore_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validatePairedClaimV1Core_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validatePairedClaimV1Core_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.verifyElabV2MutableEntry_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyElabV2MutableEntry_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabOneDecl_rejects_proofWitness_on_def' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms elabOneDecl_rejects_proofWitness_on_def

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.runMetaIrSteps_rejects_impure_opcode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runMetaIrSteps_rejects_impure_opcode

end Ix.Frontend.Elab.CircuitEntryV2Proof
