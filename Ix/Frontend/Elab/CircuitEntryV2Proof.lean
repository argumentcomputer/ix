/-
  Ix.Frontend.Elab.CircuitEntryV2Proof: Machine-Checked Propositional Equivalences &
  End-to-End Soundness Linking `Ix.Frontend.Elab.CircuitEntryV2` (Pure First-Order
  `IxCCAiur.Mutable` Circuit Entrypoint) to `Ix.Frontend.VerifyElabV2`,
  `Ix.Frontend.ImportManifest`, `Ix.Frontend.ImportManifestV2`, `Ix.Frontend.Sym`,
  `Ix.ClaimV1`, and `Ix.Cert.Frontend.V2.VerifyElabV2Sound`.

  Proved Machine-Checked Guarantees:
  - Bit-exact `ElabClaimV2` (`E8 0B 00 07 03`) decoding parity with `VerifyElabV2.ElabClaimV2.decode`.
  - Exact Pollack Defense 2 (`Sym.validateUtf8SourceSafe`) and Defense 1 safe `set_option` allowlist
    parity with `ImportManifestV2`.
  - Exact canonical `CName`/`CLevel`/`CExpr` encoding parity with `ImportManifest.encode*CanonV1`,
    fail-closed fuel exhaustion (zero `0xFF` truncation collisions), bidi/control-safe `CName` decoding,
    exact `witnessTermDigest` / `ProofWitnessBundleV2.computeDigest` parity, `Nodup` witness names,
    and direct linkage to `Ix.Cert.Frontend.V2.ValidatedProofWitnessBundleSpec`.
  - Constructor-level fail-closed typing inversion for `cInferTypeV2` (`.const`, `.app`, `.lam`,
    `.letE`, `.proj`), Tier-1 proof-witness kernel typechecking (`elabWitnessedDecl_sound`),
    unconditional rejection of unchecked user `axiom`s and duplicate/shadowing declarations,
    and `MetaIr` opcode `0x08` typing/sort/non-shadowing soundness.
  - Exact `Ix.ClaimV1.de` wire parity + pinned `spec` (`B2M16(Ix.SpecDigest.specBytes)`, distinct
    from 32B BLAKE3 `SpecDigest.specDigest`, cross-checked via compile-time `#guard`) and `binding`
    (`B2M16(RoleTableV6.encode empty)`, proved in `pinnedPairedBindingDigest_eq_empty_roleTableV6`)
    envelope-binding verification in Mode 1.
  - P0-1 (`cProjFieldType_blocks_prop_large_elim` fail-closed sort check, `cInferTypeV2_proj_sound`,
    `elabStructFieldsAux_prop_requires_prop_fields`, `elabStructFieldsAux_no_self_ref`) and P0-2
    (`cInferTypeV2_natLit_requires_canonical_nat`, `cInferTypeV2_natLit_rejects_prop_nat`)
    executable fail-closed structural & typing-checker guarantees.
  - Direct instantiation of `Ix.Cert.Frontend.V2.ValidatedProofWitnessBundleSpec` inside
    `verifyElabV2MutableEntry_sound` via `decodeWitnessBundle?_valid` +
    `validateProofWitnessBundleCore_implies_v2_spec`.
  - Post-elaboration banned-axiom, strict prelude-axiom allowlist, name-uniqueness, and
    private-value / struct-field visibility confinement (`checkPostElabEnv_sound`).
  - Scope note: this file proves executable checker, wire/codec, bundle-authenticity, Pollack
    defense, and fail-closed structural-safety soundness; full declarative CIC typing soundness
    for `elabDeclList`/`runCircuitMetaIr` and `IxonLiteV6` cutover are tracked for Phase 5.

  Strictly outside the `.ixe` circuit closure — never increases circuit size!
  Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
  Strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Ix.Frontend.VerifyElabV2
import Ix.Cert.Frontend.VerifyElabV2Sound
import Ix.SpecDigest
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

/-! ## Section 5: Canonical Codec Parity, Fuel Exhaustion, `ProofWitnessBundleV2` & `VerifyElabV2Sound` Linkage -/

/-- Structural UTF-8 validity predicate on `CName` segments. -/
def cNameValidUtf8 : CName → Bool
  | .anon => true
  | .str pre seg => validateUtf8Bytes seg && cNameValidUtf8 pre
  | .num pre _ => cNameValidUtf8 pre

/-- Structural Pollack Defense 2 validity predicate on `CName` segments (no bidi/invisible/control). -/
def cNameSourceSafe : CName → Bool
  | .anon => true
  | .str pre seg => validateUtf8SourceSafeBytes seg && cNameSourceSafe pre
  | .num pre _ => cNameSourceSafe pre

def cLevelValidUtf8 : CLevel → Bool
  | .zero => true
  | .succ u => cLevelValidUtf8 u
  | .max a b | .imax a b => cLevelValidUtf8 a && cLevelValidUtf8 b
  | .param nm => cNameValidUtf8 nm

def cExprValidCanon : CExpr → Bool
  | .bvar _ | .fvar _ | .natLit _ => true
  | .sort u => cLevelValidUtf8 u
  | .const nm us => cNameValidUtf8 nm && us.all cLevelValidUtf8
  | .app f a => cExprValidCanon f && cExprValidCanon a
  | .lam nm bi t b | .forallE nm bi t b =>
    cNameValidUtf8 nm && Nat.blt bi 4 && cExprValidCanon t && cExprValidCanon b
  | .letE nm _ t v b =>
    cNameValidUtf8 nm && cExprValidCanon t && cExprValidCanon v && cExprValidCanon b
  | .proj sNm _ s => cNameValidUtf8 sNm && cExprValidCanon s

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

def natToBinderInfo : Nat → Lean.BinderInfo
  | 1 => .implicit
  | 2 => .strictImplicit
  | 3 => .instImplicit
  | _ => .default

/-- Convert a `CExpr` to `Ix.Expr`. -/
def cExprToIxExpr : CExpr → Ix.Expr
  | .bvar idx => .bvar idx ⟨ByteArray.empty⟩
  | .fvar id => .fvar (.num (.anonymous ⟨ByteArray.empty⟩) id ⟨ByteArray.empty⟩) ⟨ByteArray.empty⟩
  | .sort u => .sort (cLevelToIxLevel u) ⟨ByteArray.empty⟩
  | .const nm us => .const (cNameToIxName nm) (Array.mk (us.map cLevelToIxLevel)) ⟨ByteArray.empty⟩
  | .app fn arg => .app (cExprToIxExpr fn) (cExprToIxExpr arg) ⟨ByteArray.empty⟩
  | .lam nm bi ty body =>
    .lam (cNameToIxName nm) (cExprToIxExpr ty) (cExprToIxExpr body) (natToBinderInfo bi) ⟨ByteArray.empty⟩
  | .forallE nm bi ty body =>
    .forallE (cNameToIxName nm) (cExprToIxExpr ty) (cExprToIxExpr body) (natToBinderInfo bi) ⟨ByteArray.empty⟩
  | .letE nm nonDep ty val body =>
    .letE (cNameToIxName nm) (cExprToIxExpr ty) (cExprToIxExpr val) (cExprToIxExpr body) nonDep ⟨ByteArray.empty⟩
  | .natLit n => .lit (.natVal n) ⟨ByteArray.empty⟩
  | .proj sNm idx s => .proj (cNameToIxName sNm) idx (cExprToIxExpr s) ⟨ByteArray.empty⟩

/-- Convert a circuit `TheoremProofWitnessCore` to `VerifyElabV2.TheoremProofWitnessV2`. -/
def toVerifyWitness (w : TheoremProofWitnessCore) : TheoremProofWitnessV2 :=
  { declName := cNameToIxName w.declName
    levelParams := Array.mk (w.levelParams.map cNameToIxName)
    proofTerm := cExprToIxExpr w.proofTerm
    witnessDigest := ⟨w.witnessDigest⟩ }

/-- Convert a circuit witness list to `VerifyElabV2.ProofWitnessBundleV2`. -/
def toVerifyWitnessBundle (ws : List TheoremProofWitnessCore) : ProofWitnessBundleV2 :=
  { witnesses := Array.mk (ws.map toVerifyWitness) }

/-- Fail-closed fuel exhaustion: `encodeCExprCanonAux 0` ALWAYS returns `none` (ZERO `0xFF` sentinel!). -/
theorem encodeCExprCanonAux_zero_none (e : CExpr) :
    encodeCExprCanonAux 0 e = none := rfl

private theorem baAppend_left_inj {p a b : ByteArray}
    (h : baAppend p a = baAppend p b) : a = b := by
  have ha := baAppendAux_eq_append_aux a a.size 0 p (Nat.zero_add _)
  have hb := baAppendAux_eq_append_aux b b.size 0 p (Nat.zero_add _)
  have hl : p.data.toList ++ a.data.toList = p.data.toList ++ b.data.toList := by
    change (baAppend p a).data.toList = p.data.toList ++ a.data.toList at ha
    change (baAppend p b).data.toList = p.data.toList ++ b.data.toList at hb
    rw [← ha, ← hb, h]
  apply ByteArray.ext; apply Array.ext'
  exact List.append_cancel_left hl

private theorem encodeCExprCanonAux_mkDeepLamExpr_none :
    ∀ (k m : Nat) (e : CExpr), k ≤ m → encodeCExprCanonAux k (mkDeepLamExpr m e) = none
  | 0, _, _, _ => rfl
  | k + 1, 0, _, h => by omega
  | k + 1, m + 1, e, h => by
    cases k with
    | zero => rfl
    | succ k' =>
      have ih := encodeCExprCanonAux_mkDeepLamExpr_none (k' + 1) m e (by omega)
      change (match encodeCExprCanonAux (k' + 1) (.sort .zero),
                    encodeCExprCanonAux (k' + 1) (mkDeepLamExpr m e) with
        | some bt, some bb => _
        | _, _ => none) = none
      rw [ih]
      cases encodeCExprCanonAux (k' + 1) (.sort .zero) <;> rfl

private theorem encodeCExprCanonAux_mkDeepLamExpr_inj :
    ∀ (k f : Nat) (e1 e2 : CExpr), k < f →
      encodeCExprCanonAux f (mkDeepLamExpr k e1) = encodeCExprCanonAux f (mkDeepLamExpr k e2) →
      encodeCExprCanonAux (f - k) e1 = encodeCExprCanonAux (f - k) e2
  | 0, _, _, _, _, h => h
  | k + 1, 0, _, _, hlt, _ => by omega
  | k + 1, f + 1, e1, e2, hlt, h => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    let pfx := baAppend ((baAppend (ByteArray.empty.push 6) (encodeCNameCanon .anon)).push (UInt8.ofNat 0))
      (baAppend (ByteArray.empty.push 3) (encodeCLevelCanon .zero))
    have hstep : ∀ (x : CExpr),
        encodeCExprCanonAux (f' + 2) (mkDeepLamExpr (k + 1) x) =
          match encodeCExprCanonAux (f' + 1) (mkDeepLamExpr k x) with
          | some bb => some (baAppend pfx bb)
          | none => none := by
      intro x
      change (match some (baAppend (ByteArray.empty.push 3) (encodeCLevelCanon .zero)),
                    encodeCExprCanonAux (f' + 1) (mkDeepLamExpr k x) with
        | some bt, some bb =>
          some (baAppend (baAppend ((baAppend (ByteArray.empty.push 6) (encodeCNameCanon .anon)).push (UInt8.ofNat 0)) bt) bb)
        | _, _ => none) = _
      cases encodeCExprCanonAux (f' + 1) (mkDeepLamExpr k x) <;> rfl
    rw [hstep e1, hstep e2] at h
    cases h1 : encodeCExprCanonAux (f' + 1) (mkDeepLamExpr k e1) with
    | none =>
      rw [h1] at h
      cases h2 : encodeCExprCanonAux (f' + 1) (mkDeepLamExpr k e2) with
      | none =>
        have hsub : f' + 1 + 1 - (k + 1) = (f' + 1) - k := by omega
        rw [hsub]
        exact encodeCExprCanonAux_mkDeepLamExpr_inj k (f' + 1) e1 e2 (by omega) (h1.trans h2.symm)
      | some _ => rw [h2] at h; cases h
    | some b1 =>
      rw [h1] at h
      cases h2 : encodeCExprCanonAux (f' + 1) (mkDeepLamExpr k e2) with
      | none => rw [h2] at h; cases h
      | some b2 =>
        rw [h2] at h
        injection h with hba
        have hbEq := baAppend_left_inj hba
        have hsub : f' + 1 + 1 - (k + 1) = (f' + 1) - k := by omega
        rw [hsub]
        exact encodeCExprCanonAux_mkDeepLamExpr_inj k (f' + 1) e1 e2 (by omega)
          (h1.trans (congrArg some hbEq |>.trans h2.symm))

/-- Depth-257 non-collision & fuel-256 fail-closed exhaustion (`P1-3`):
    two depth-257 expressions differing only at depth 257 produce DISTINCT `encodeCExprCanon?`
    encodings (never colliding at `0xFF`), while fuel `256` fails closed with `none`. -/
theorem encodeCExprCanon?_depth257_distinct :
    encodeCExprCanon? (mkDeepLamExpr 257 (.natLit 0)) ≠
      encodeCExprCanon? (mkDeepLamExpr 257 (.natLit 1)) ∧
    encodeCExprCanonAux 256 (mkDeepLamExpr 257 (.natLit 0)) = none := by
  constructor
  · intro h
    have hleaf := encodeCExprCanonAux_mkDeepLamExpr_inj 257 4096 (.natLit 0) (.natLit 1) (by omega) h
    have hne : encodeCExprCanonAux 3839 (.natLit 0) ≠ encodeCExprCanonAux 3839 (.natLit 1) := by
      intro heq
      have h0 : encodeCExprCanonAux 3839 (.natLit 0) = some (pushU64LEBytes (ByteArray.empty.push 9) 0) := rfl
      have h1 : encodeCExprCanonAux 3839 (.natLit 1) = some (pushU64LEBytes (ByteArray.empty.push 9) 1) := rfl
      rw [h0, h1] at heq
      injection heq with hba
      have hb1 := congrArg (fun x => baGetNat x 1) hba
      simp [pushU64LEBytes, baGetNat] at hb1
    exact hne hleaf
  · exact encodeCExprCanonAux_mkDeepLamExpr_none 256 257 (.natLit 0) (by omega)

/-- Every `CName` decoded by `decodeCNameWireAux` is Pollack-Defense-2 source-safe (zero bidi/control!). -/
theorem decodeCNameWireAux_sourceSafe :
    ∀ (f : Nat) {c c1 : Cursor} {nm : CName},
      decodeCNameWireAux f c = some (nm, c1) → cNameSourceSafe nm = true
  | 0, _, _, _, h => by cases h
  | f + 1, c, c1, nm, h => by
    unfold decodeCNameWireAux at h
    cases hr : readByte? c with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨tag, c'⟩
      simp only [hr] at h
      match tag with
      | 0 =>
        injection h with h1; injection h1 with hnm _; subst hnm; rfl
      | 1 =>
        cases hlen : readU64LE? c' with
        | none => simp [hlen] at h
        | some pl =>
          rcases pl with ⟨len, c2⟩; simp only [hlen] at h
          cases hseg : readExactList? c2 len with
          | none => simp [hseg] at h
          | some ps =>
            rcases ps with ⟨seg, c3⟩; simp only [hseg] at h
            cases hsafe : validateUtf8SourceSafeBytes seg with
            | false => simp [hsafe] at h
            | true =>
              simp only [hsafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hpre : decodeCNameWireAux f c3 with
              | none => simp [hpre] at h
              | some pp =>
                rcases pp with ⟨pre, c4⟩
                simp only [hpre, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp [cNameSourceSafe, hsafe, decodeCNameWireAux_sourceSafe f hpre]
      | 2 =>
        cases hn : readU64LE? c' with
        | none => simp [hn] at h
        | some pn =>
          rcases pn with ⟨n, c2⟩; simp only [hn] at h
          cases hpre : decodeCNameWireAux f c2 with
          | none => simp [hpre] at h
          | some pp =>
            rcases pp with ⟨pre, c3⟩
            simp only [hpre, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simpa [cNameSourceSafe] using decodeCNameWireAux_sourceSafe f hpre
      | _ + 3 => cases h

/-- Pollack-Defense-2 source-safe UTF-8 strictly implies valid UTF-8. -/
theorem validateUtf8SourceSafeBytes_implies_utf8
    (bs : List Nat) (h : validateUtf8SourceSafeBytes bs = true) :
    validateUtf8Bytes bs = true := by
  rw [validateUtf8Bytes_eq_sym]
  rw [validateUtf8SourceSafeBytes_eq_noBidi] at h
  exact validateUtf8_of_noBidi (listNatToSym bs) h

theorem cNameSourceSafe_implies_validUtf8 :
    ∀ {nm : CName}, cNameSourceSafe nm = true → cNameValidUtf8 nm = true
  | .anon, _ => rfl
  | .str pre seg, h => by
    simp only [cNameSourceSafe, Bool.and_eq_true] at h
    simp only [cNameValidUtf8, Bool.and_eq_true]
    exact ⟨validateUtf8SourceSafeBytes_implies_utf8 seg h.1, cNameSourceSafe_implies_validUtf8 h.2⟩
  | .num pre _, h => cNameSourceSafe_implies_validUtf8 (nm := pre) h

theorem decodeCNameWireAux_validUtf8 (f : Nat) {c c1 : Cursor} {nm : CName}
    (h : decodeCNameWireAux f c = some (nm, c1)) : cNameValidUtf8 nm = true :=
  cNameSourceSafe_implies_validUtf8 (decodeCNameWireAux_sourceSafe f h)

theorem decodeCNameListWireAux_validUtf8 :
    ∀ (k : Nat) {c c1 : Cursor} {acc res : List CName},
      (∀ x ∈ acc, cNameValidUtf8 x = true) →
      decodeCNameListWireAux k c acc = some (res, c1) →
      ∀ x ∈ res, cNameValidUtf8 x = true
  | 0, _, _, acc, res, hacc, h => by
    simp only [decodeCNameListWireAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx; exact hacc x (List.mem_reverse.mp hx)
  | k + 1, c, c1, acc, res, hacc, h => by
    unfold decodeCNameListWireAux at h
    cases hnm : decodeCNameWireAux 64 c with
    | none => simp [hnm] at h
    | some p =>
      rcases p with ⟨nm, c'⟩; simp only [hnm] at h
      refine decodeCNameListWireAux_validUtf8 k ?_ h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact decodeCNameWireAux_validUtf8 64 hnm
      · exact hacc x hx'

theorem decodeCLevelWireAux_validUtf8 :
    ∀ (f : Nat) {c c1 : Cursor} {u : CLevel},
      decodeCLevelWireAux f c = some (u, c1) → cLevelValidUtf8 u = true
  | 0, _, _, _, h => by cases h
  | f + 1, c, c1, u, h => by
    unfold decodeCLevelWireAux at h
    cases hr : readByte? c with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨tag, c'⟩; simp only [hr] at h
      match tag with
      | 0 =>
        injection h with h1; injection h1 with hu _; subst hu; rfl
      | 1 =>
        cases hu : decodeCLevelWireAux f c' with
        | none => simp [hu] at h
        | some p1 =>
          rcases p1 with ⟨u1, c2⟩
          simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simpa [cLevelValidUtf8] using decodeCLevelWireAux_validUtf8 f hu
      | 2 =>
        cases ha : decodeCLevelWireAux f c' with
        | none => simp [ha] at h
        | some p1 =>
          rcases p1 with ⟨a, c2⟩; simp only [ha] at h
          cases hb : decodeCLevelWireAux f c2 with
          | none => simp [hb] at h
          | some p2 =>
            rcases p2 with ⟨b, c3⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [cLevelValidUtf8, decodeCLevelWireAux_validUtf8 f ha, decodeCLevelWireAux_validUtf8 f hb]
      | 3 =>
        cases ha : decodeCLevelWireAux f c' with
        | none => simp [ha] at h
        | some p1 =>
          rcases p1 with ⟨a, c2⟩; simp only [ha] at h
          cases hb : decodeCLevelWireAux f c2 with
          | none => simp [hb] at h
          | some p2 =>
            rcases p2 with ⟨b, c3⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [cLevelValidUtf8, decodeCLevelWireAux_validUtf8 f ha, decodeCLevelWireAux_validUtf8 f hb]
      | 4 =>
        cases hnm : decodeCNameWireAux 64 c' with
        | none => simp [hnm] at h
        | some p1 =>
          rcases p1 with ⟨nm, c2⟩
          simp only [hnm, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact decodeCNameWireAux_validUtf8 64 hnm
      | _ + 5 => cases h

theorem decodeCLevelListWireAux_validUtf8 :
    ∀ (k : Nat) {c c1 : Cursor} {acc res : List CLevel},
      (∀ x ∈ acc, cLevelValidUtf8 x = true) →
      decodeCLevelListWireAux k c acc = some (res, c1) →
      ∀ x ∈ res, cLevelValidUtf8 x = true
  | 0, _, _, acc, res, hacc, h => by
    simp only [decodeCLevelListWireAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx; exact hacc x (List.mem_reverse.mp hx)
  | k + 1, c, c1, acc, res, hacc, h => by
    unfold decodeCLevelListWireAux at h
    cases hu : decodeCLevelWireAux 64 c with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨u, c'⟩; simp only [hu] at h
      refine decodeCLevelListWireAux_validUtf8 k ?_ h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact decodeCLevelWireAux_validUtf8 64 hu
      · exact hacc x hx'

/-- **P1-2 Soundness (`decodeCExprWireAux_validCanon`):** every `CExpr` decoded from wire format
    satisfies `cExprValidCanon e = true` (valid UTF-8 names & `bi < 4` on every binder!). -/
theorem decodeCExprWireAux_validCanon :
    ∀ (f : Nat) {c c1 : Cursor} {e : CExpr},
      decodeCExprWireAux f c = some (e, c1) → cExprValidCanon e = true
  | 0, _, _, _, h => by cases h
  | f + 1, c, c1, e, h => by
    unfold decodeCExprWireAux at h
    cases hr : readByte? c with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨tag, c'⟩; simp only [hr] at h
      match tag with
      | 0 =>
        cases hn : readU64LE? c' with
        | none => simp [hn] at h
        | some p1 =>
          rcases p1 with ⟨idx, c2⟩
          simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
      | 3 =>
        cases hu : decodeCLevelWireAux 64 c' with
        | none => simp [hu] at h
        | some p1 =>
          rcases p1 with ⟨u, c2⟩
          simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact decodeCLevelWireAux_validUtf8 64 hu
      | 4 =>
        cases hnm : decodeCNameWireAux 64 c' with
        | none => simp [hnm] at h
        | some p1 =>
          rcases p1 with ⟨nm, c2⟩; simp only [hnm] at h
          cases hnl : readU64LE? c2 with
          | none => simp [hnl] at h
          | some p2 =>
            rcases p2 with ⟨nLvls, c3⟩; simp only [hnl] at h
            cases hcap : Nat.blt 32 nLvls with
            | true => simp [hcap] at h
            | false =>
              simp only [hcap, Bool.false_eq_true, ↓reduceIte] at h
              cases hus : decodeCLevelListWireAux nLvls c3 [] with
              | none => simp [hus] at h
              | some p3 =>
                rcases p3 with ⟨us, c4⟩
                simp only [hus, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp only [cExprValidCanon, Bool.and_eq_true, List.all_eq_true]
                exact ⟨decodeCNameWireAux_validUtf8 64 hnm,
                       decodeCLevelListWireAux_validUtf8 nLvls (fun _ hx => by cases hx) hus⟩
      | 5 =>
        cases hfn : decodeCExprWireAux f c' with
        | none => simp [hfn] at h
        | some p1 =>
          rcases p1 with ⟨fn, c2⟩; simp only [hfn] at h
          cases harg : decodeCExprWireAux f c2 with
          | none => simp [harg] at h
          | some p2 =>
            rcases p2 with ⟨arg, c3⟩
            simp only [harg, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [cExprValidCanon, decodeCExprWireAux_validCanon f hfn,
                  decodeCExprWireAux_validCanon f harg]
      | 6 =>
        cases hnm : decodeCNameWireAux 64 c' with
        | none => simp [hnm] at h
        | some p1 =>
          rcases p1 with ⟨nm, c2⟩; simp only [hnm] at h
          cases hbi : readByte? c2 with
          | none => simp [hbi] at h
          | some p2 =>
            rcases p2 with ⟨bi, c3⟩; simp only [hbi] at h
            cases hbiOk : Nat.blt bi 4 with
            | false => simp [hbiOk] at h
            | true =>
              simp only [hbiOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hty : decodeCExprWireAux f c3 with
              | none => simp [hty] at h
              | some p3 =>
                rcases p3 with ⟨ty, c4⟩; simp only [hty] at h
                cases hbd : decodeCExprWireAux f c4 with
                | none => simp [hbd] at h
                | some p4 =>
                  rcases p4 with ⟨body, c5⟩
                  simp only [hbd, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  simp [cExprValidCanon, decodeCNameWireAux_validUtf8 64 hnm, hbiOk,
                        decodeCExprWireAux_validCanon f hty, decodeCExprWireAux_validCanon f hbd]
      | 7 =>
        cases hnm : decodeCNameWireAux 64 c' with
        | none => simp [hnm] at h
        | some p1 =>
          rcases p1 with ⟨nm, c2⟩; simp only [hnm] at h
          cases hbi : readByte? c2 with
          | none => simp [hbi] at h
          | some p2 =>
            rcases p2 with ⟨bi, c3⟩; simp only [hbi] at h
            cases hbiOk : Nat.blt bi 4 with
            | false => simp [hbiOk] at h
            | true =>
              simp only [hbiOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hty : decodeCExprWireAux f c3 with
              | none => simp [hty] at h
              | some p3 =>
                rcases p3 with ⟨ty, c4⟩; simp only [hty] at h
                cases hbd : decodeCExprWireAux f c4 with
                | none => simp [hbd] at h
                | some p4 =>
                  rcases p4 with ⟨body, c5⟩
                  simp only [hbd, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  simp [cExprValidCanon, decodeCNameWireAux_validUtf8 64 hnm, hbiOk,
                        decodeCExprWireAux_validCanon f hty, decodeCExprWireAux_validCanon f hbd]
      | 8 =>
        cases hnm : decodeCNameWireAux 64 c' with
        | none => simp [hnm] at h
        | some p1 =>
          rcases p1 with ⟨nm, c2⟩; simp only [hnm] at h
          cases hnd : readByte? c2 with
          | none => simp [hnd] at h
          | some p2 =>
            rcases p2 with ⟨nd, c3⟩; simp only [hnd] at h
            cases hndOk : Nat.blt nd 2 with
            | false => simp [hndOk] at h
            | true =>
              simp only [hndOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hty : decodeCExprWireAux f c3 with
              | none => simp [hty] at h
              | some p3 =>
                rcases p3 with ⟨ty, c4⟩; simp only [hty] at h
                cases hv : decodeCExprWireAux f c4 with
                | none => simp [hv] at h
                | some p4 =>
                  rcases p4 with ⟨val, c5⟩; simp only [hv] at h
                  cases hbd : decodeCExprWireAux f c5 with
                  | none => simp [hbd] at h
                  | some p5 =>
                    rcases p5 with ⟨body, c6⟩
                    simp only [hbd, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    simp [cExprValidCanon, decodeCNameWireAux_validUtf8 64 hnm,
                          decodeCExprWireAux_validCanon f hty,
                          decodeCExprWireAux_validCanon f hv,
                          decodeCExprWireAux_validCanon f hbd]
      | 9 =>
        cases hn : readU64LE? c' with
        | none => simp [hn] at h
        | some p1 =>
          rcases p1 with ⟨n, c2⟩
          simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
      | 12 =>
        cases hnm : decodeCNameWireAux 64 c' with
        | none => simp [hnm] at h
        | some p1 =>
          rcases p1 with ⟨sNm, c2⟩; simp only [hnm] at h
          cases hidx : readU64LE? c2 with
          | none => simp [hidx] at h
          | some p2 =>
            rcases p2 with ⟨idx, c3⟩; simp only [hidx] at h
            cases hs : decodeCExprWireAux f c3 with
            | none => simp [hs] at h
            | some p3 =>
              rcases p3 with ⟨s, c4⟩
              simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp [cExprValidCanon, decodeCNameWireAux_validUtf8 64 hnm,
                    decodeCExprWireAux_validCanon f hs]
      | 1 | 2 | 10 | 11 | _ + 13 => cases h

theorem decodeWitnessEntry?_valid {c c1 : Cursor} {w : TheoremProofWitnessCore}
    (h : decodeWitnessEntry? c = some (w, c1)) :
    cNameValidUtf8 w.declName = true ∧
    (∀ l ∈ w.levelParams, cNameValidUtf8 l = true) ∧
    cExprValidCanon w.proofTerm = true := by
  unfold decodeWitnessEntry? at h
  cases hnm : decodeCNameWireAux 64 c with
  | none => simp [hnm] at h
  | some p1 =>
    rcases p1 with ⟨declName, c1'⟩; simp only [hnm] at h
    cases hnl : readU64LE? c1' with
    | none => simp [hnl] at h
    | some p2 =>
      rcases p2 with ⟨nLvls, c2⟩; simp only [hnl] at h
      cases hcap : Nat.blt 32 nLvls with
      | true => simp [hcap] at h
      | false =>
        simp only [hcap, Bool.false_eq_true, ↓reduceIte] at h
        cases hls : decodeCNameListWireAux nLvls c2 [] with
        | none => simp [hls] at h
        | some p3 =>
          rcases p3 with ⟨levelParams, c3⟩; simp only [hls] at h
          cases hdig : readExactBytes? c3 64 with
          | none => simp [hdig] at h
          | some p4 =>
            rcases p4 with ⟨witnessDigest, c4⟩; simp only [hdig] at h
            cases hpt : decodeCExprWireAux 512 c4 with
            | none => simp [hpt] at h
            | some p5 =>
              rcases p5 with ⟨proofTerm, c5⟩
              simp only [hpt, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨decodeCNameWireAux_validUtf8 64 hnm,
                     decodeCNameListWireAux_validUtf8 nLvls (fun _ hx => by cases hx) hls,
                     decodeCExprWireAux_validCanon 512 hpt⟩

theorem decodeWitnessListAux_valid :
    ∀ (k : Nat) {c c1 : Cursor} {acc res : List TheoremProofWitnessCore},
      (∀ w ∈ acc, cNameValidUtf8 w.declName = true ∧
        (∀ l ∈ w.levelParams, cNameValidUtf8 l = true) ∧
        cExprValidCanon w.proofTerm = true) →
      decodeWitnessListAux k c acc = some (res, c1) →
      ∀ w ∈ res, cNameValidUtf8 w.declName = true ∧
        (∀ l ∈ w.levelParams, cNameValidUtf8 l = true) ∧
        cExprValidCanon w.proofTerm = true
  | 0, _, _, acc, res, hacc, h => by
    simp only [decodeWitnessListAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro w hw; exact hacc w (List.mem_reverse.mp hw)
  | k + 1, c, c1, acc, res, hacc, h => by
    unfold decodeWitnessListAux at h
    cases hw : decodeWitnessEntry? c with
    | none => simp [hw] at h
    | some p =>
      rcases p with ⟨w, c'⟩; simp only [hw] at h
      refine decodeWitnessListAux_valid k ?_ h
      intro w' hw'
      rcases List.mem_cons.mp hw' with rfl | hw''
      · exact decodeWitnessEntry?_valid hw
      · exact hacc w' hw''

/-- **P1-2 Witness Bundle Decode Validity (`decodeWitnessBundle?_valid`):**
    every witness entry decoded by `decodeWitnessBundle?` has valid UTF-8 names & level params
    and a canonical `cExprValidCanon` proof term, enabling direct instantiation of
    `validateProofWitnessBundleCore_implies_v2_spec` inside `verifyElabV2MutableEntry_sound`! -/
theorem decodeWitnessBundle?_valid {c c1 : Cursor} {ws : List TheoremProofWitnessCore}
    (h : decodeWitnessBundle? c = some (ws, c1)) :
    ∀ w ∈ ws, cNameValidUtf8 w.declName = true ∧
      (∀ l ∈ w.levelParams, cNameValidUtf8 l = true) ∧
      cExprValidCanon w.proofTerm = true := by
  unfold decodeWitnessBundle? at h
  cases hcnt : readU32LE? c with
  | none => simp [hcnt] at h
  | some p =>
    rcases p with ⟨cnt, c'⟩; simp only [hcnt] at h
    cases hcap : Nat.blt 64 cnt with
    | true => simp [hcap] at h
    | false =>
      simp only [hcap, Bool.false_eq_true, ↓reduceIte] at h
      exact decodeWitnessListAux_valid cnt (fun _ hx => by cases hx) h

private theorem cNameEq_iff_eq : ∀ (a b : CName), cNameEq a b = true ↔ a = b
  | .anon, .anon => by simp [cNameEq]
  | .str p1 s1, .str p2 s2 => by
    simp only [cNameEq, Bool.and_eq_true, CName.str.injEq]
    have hbytes : ∀ (xs ys : List Nat), bytesEq xs ys = true ↔ xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys; cases ys <;> simp [bytesEq]
      | cons x xs ih =>
        intro ys; cases ys with
        | nil => simp [bytesEq]
        | cons y ys =>
          simp only [bytesEq, Bool.and_eq_true, Nat.beq_eq, List.cons.injEq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (ih ys).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (ih ys).mpr h2⟩⟩
    exact ⟨fun ⟨hs, hp⟩ => ⟨(cNameEq_iff_eq p1 p2).mp hp, (hbytes s1 s2).mp hs⟩,
           fun ⟨hp, hs⟩ => ⟨(hbytes s1 s2).mpr hs, (cNameEq_iff_eq p1 p2).mpr hp⟩⟩
  | .num p1 n1, .num p2 n2 => by
    simp only [cNameEq, Bool.and_eq_true, Nat.beq_eq, CName.num.injEq]
    exact ⟨fun ⟨hn, hp⟩ => ⟨(cNameEq_iff_eq p1 p2).mp hp, hn⟩,
           fun ⟨hp, hn⟩ => ⟨hn, (cNameEq_iff_eq p1 p2).mpr hp⟩⟩
  | .anon, .str .. | .anon, .num .. | .str .., .anon | .str .., .num ..
  | .num .., .anon | .num .., .str .. => by simp [cNameEq]

private theorem cNameInList_iff_mem (nm : CName) :
    ∀ (xs : List CName), cNameInList nm xs = true ↔ nm ∈ xs
  | [] => by simp [cNameInList]
  | x :: xs => by
    simp only [cNameInList, Bool.or_eq_true, cNameEq_iff_eq, cNameInList_iff_mem nm xs, List.mem_cons]

private theorem u64_shift_toUInt8_eq (n : Nat) (k : Nat) (hk : k ≤ 56) :
    ((n.toUInt64 >>> k.toUInt64).toUInt8) = UInt8.ofNat ((n / 2 ^ k) % 256) := by
  apply uint8_eq_of_toNat
  have hlt64 : k < 64 := by omega
  have hdiv : 2 ^ 64 = 2 ^ k * (256 * 2 ^ (56 - k)) := by
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have h1 : n / 2 ^ k = (n / 2 ^ 64) * (256 * 2 ^ (56 - k)) + (n % 2 ^ 64) / 2 ^ k := by
    have hq : n = 2 ^ k * ((n / 2 ^ 64) * (256 * 2 ^ (56 - k))) + n % 2 ^ 64 := by
      have hdm := (Nat.div_add_mod n (2 ^ 64)).symm
      calc n = 2 ^ 64 * (n / 2 ^ 64) + n % 2 ^ 64 := hdm
        _ = 2 ^ k * (256 * 2 ^ (56 - k)) * (n / 2 ^ 64) + n % 2 ^ 64 := by rw [hdiv]
        _ = 2 ^ k * ((n / 2 ^ 64) * (256 * 2 ^ (56 - k))) + n % 2 ^ 64 := by
          rw [Nat.mul_assoc, Nat.mul_comm (256 * 2 ^ (56 - k)) (n / 2 ^ 64)]
    calc n / 2 ^ k = (2 ^ k * ((n / 2 ^ 64) * (256 * 2 ^ (56 - k))) + n % 2 ^ 64) / 2 ^ k :=
          congrArg (· / 2 ^ k) hq
      _ = (n / 2 ^ 64) * (256 * 2 ^ (56 - k)) + (n % 2 ^ 64) / 2 ^ k :=
          Nat.mul_add_div (Nat.two_pow_pos k) _ _
  have hmod : (n % 2 ^ 64) / 2 ^ k % 256 = (n / 2 ^ k) % 256 := by
    rw [h1]
    have hmul : (n / 2 ^ 64) * (256 * 2 ^ (56 - k)) = 256 * ((n / 2 ^ 64) * 2 ^ (56 - k)) := by
      rw [Nat.mul_left_comm]
    rw [hmul, Nat.mul_add_mod]
  have hpow : k % 2 ^ 64 % 64 = k := by
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hlt64]
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64,
    UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat', Nat.mod_mod]
  rw [hpow]
  exact hmod

theorem pushU64LEBytes_eq_pushU64LE (bs : ByteArray) (n : Nat) :
    pushU64LEBytes bs n = ImportManifest.pushU64LE bs n.toUInt64 := by
  unfold pushU64LEBytes ImportManifest.pushU64LE
  have h0 : n.toUInt64.toUInt8 = UInt8.ofNat (n % 256) := by
    simpa using u64_shift_toUInt8_eq n 0 (by omega)
  have h8 : (n.toUInt64 >>> 8).toUInt8 = UInt8.ofNat ((n / 256) % 256) := by
    simpa using u64_shift_toUInt8_eq n 8 (by omega)
  have h16 : (n.toUInt64 >>> 16).toUInt8 = UInt8.ofNat ((n / 65536) % 256) := by
    simpa using u64_shift_toUInt8_eq n 16 (by omega)
  have h24 : (n.toUInt64 >>> 24).toUInt8 = UInt8.ofNat ((n / 16777216) % 256) := by
    simpa using u64_shift_toUInt8_eq n 24 (by omega)
  have h32 : (n.toUInt64 >>> 32).toUInt8 = UInt8.ofNat ((n / 4294967296) % 256) := by
    simpa using u64_shift_toUInt8_eq n 32 (by omega)
  have h40 : (n.toUInt64 >>> 40).toUInt8 = UInt8.ofNat ((n / 1099511627776) % 256) := by
    simpa using u64_shift_toUInt8_eq n 40 (by omega)
  have h48 : (n.toUInt64 >>> 48).toUInt8 = UInt8.ofNat ((n / 281474976710656) % 256) := by
    simpa using u64_shift_toUInt8_eq n 48 (by omega)
  have h56 : (n.toUInt64 >>> 56).toUInt8 = UInt8.ofNat ((n / 72057594037927936) % 256) := by
    simpa using u64_shift_toUInt8_eq n 56 (by omega)
  rw [h0, h8, h16, h24, h32, h40, h48, h56]

theorem pushLenBytesLE_eq_pushLenBytes (bs data : ByteArray) :
    pushLenBytesLE bs data = ImportManifest.pushLenBytes bs data := by
  unfold pushLenBytesLE ImportManifest.pushLenBytes
  rw [baAppend_eq_append, pushU64LEBytes_eq_pushU64LE]

private theorem listNatToByteArray_eq_symToByteArray :
    ∀ (seg : List Nat),
      Sym.toByteArray (listNatToSym seg) = listNatToByteArray seg := by
  intro seg
  have hgo : ∀ (xs : List Nat) (acc : List UInt8),
      Sym.toByteArray.go (listNatToSym xs) acc = acc.reverse ++ xs.map UInt8.ofNat := by
    intro xs
    induction xs with
    | nil => intro acc; simp [listNatToSym, Sym.toByteArray.go]
    | cons x xs ih =>
      intro acc
      simp only [listNatToSym, Sym.toByteArray.go, ih, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.map_cons]
  apply ByteArray.ext
  apply Array.ext'
  rw [listNatToByteArray_toList]
  unfold Sym.toByteArray
  rw [hgo seg []]
  rfl

private theorem symToString_toUTF8_eq_listNatToByteArray {seg : List Nat}
    (hutf : validateUtf8Bytes seg = true) :
    (Sym.toString (listNatToSym seg)).toUTF8 = listNatToByteArray seg := by
  have hsym : Sym.validateUtf8 (listNatToSym seg) = true := by
    rw [← validateUtf8Bytes_eq_sym]; exact hutf
  unfold Sym.toString
  simp only [hsym, ↓reduceDIte]
  exact listNatToByteArray_eq_symToByteArray seg

theorem hashDomainBytes_eq_hashDomain (dom : String) (payload : ByteArray) :
    hashDomainBytes (strToByteNats dom) payload = (ImportManifest.hashDomain dom payload).hash := by
  unfold hashDomainBytes ImportManifest.hashDomain ImportManifest.pushLenStr
  dsimp only
  rw [baAppend_eq_append, pushLenBytesLE_eq_pushLenBytes]
  have hdom : listNatToByteArray (strToByteNats dom) = dom.toUTF8 := by
    apply ByteArray.ext; apply Array.ext'
    rw [listNatToByteArray_toList]
    unfold strToByteNats
    rw [List.map_map]
    have hid : (UInt8.ofNat ∘ UInt8.toNat) = id := by
      funext x; exact UInt8.ofNat_toNat
    rw [hid, List.map_id]
  rw [hdom]

/-- Bit-exact `encodeCNameCanon` parity with `ImportManifest.encodeNameCanonV1`. -/
theorem encodeCNameCanon_eq_v1 : ∀ {nm : CName},
    cNameValidUtf8 nm = true →
    encodeCNameCanon nm = ImportManifest.encodeNameCanonV1 (cNameToIxName nm)
  | .anon, _ => rfl
  | .str pre seg, h => by
    simp only [cNameValidUtf8, Bool.and_eq_true] at h
    unfold encodeCNameCanon cNameToIxName ImportManifest.encodeNameCanonV1 ImportManifest.pushLenStr
    rw [pushLenBytesLE_eq_pushLenBytes, encodeCNameCanon_eq_v1 h.2,
        symToString_toUTF8_eq_listNatToByteArray h.1]
  | .num pre n, h => by
    unfold encodeCNameCanon cNameToIxName ImportManifest.encodeNameCanonV1
    rw [pushU64LEBytes_eq_pushU64LE, encodeCNameCanon_eq_v1 (nm := pre) h]

private theorem encodeCNameListCanonAux_eq_foldl :
    ∀ (ns : List CName) (acc : ByteArray),
      (∀ n ∈ ns, cNameValidUtf8 n = true) →
      encodeCNameListCanonAux ns acc =
        ns.foldl (fun a n => a ++ ImportManifest.encodeNameCanonV1 (cNameToIxName n)) acc
  | [], acc, _ => rfl
  | n :: rest, acc, h => by
    unfold encodeCNameListCanonAux
    rw [baAppend_eq_append, encodeCNameCanon_eq_v1 (h n List.mem_cons_self)]
    exact encodeCNameListCanonAux_eq_foldl rest _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem encodeCNameListCanon_eq_v1 {ns : List CName}
    (h : ∀ n ∈ ns, cNameValidUtf8 n = true) :
    encodeCNameListCanon ns =
      ImportManifest.encodeNameArrayCanonV1 (Array.mk (ns.map cNameToIxName)) := by
  unfold encodeCNameListCanon ImportManifest.encodeNameArrayCanonV1
  rw [pushU64LEBytes_eq_pushU64LE, encodeCNameListCanonAux_eq_foldl ns _ h]
  rw [← Array.foldl_toList, List.foldl_map]
  simp only [Array.size, List.length_map]

/-- Bit-exact `encodeCLevelCanon` parity with `ImportManifest.encodeLevelCanonV1`. -/
theorem encodeCLevelCanon_eq_v1 : ∀ {l : CLevel},
    cLevelValidUtf8 l = true →
    encodeCLevelCanon l = ImportManifest.encodeLevelCanonV1 (cLevelToIxLevel l)
  | .zero, _ => rfl
  | .succ x, h => by
    unfold encodeCLevelCanon cLevelToIxLevel ImportManifest.encodeLevelCanonV1
    rw [baAppend_eq_append, encodeCLevelCanon_eq_v1 (l := x) h]
  | .max x y, h => by
    simp only [cLevelValidUtf8, Bool.and_eq_true] at h
    unfold encodeCLevelCanon cLevelToIxLevel ImportManifest.encodeLevelCanonV1
    rw [baAppend_eq_append, baAppend_eq_append, encodeCLevelCanon_eq_v1 h.1, encodeCLevelCanon_eq_v1 h.2]
  | .imax x y, h => by
    simp only [cLevelValidUtf8, Bool.and_eq_true] at h
    unfold encodeCLevelCanon cLevelToIxLevel ImportManifest.encodeLevelCanonV1
    rw [baAppend_eq_append, baAppend_eq_append, encodeCLevelCanon_eq_v1 h.1, encodeCLevelCanon_eq_v1 h.2]
  | .param nm, h => by
    unfold encodeCLevelCanon cLevelToIxLevel ImportManifest.encodeLevelCanonV1
    rw [baAppend_eq_append, encodeCNameCanon_eq_v1 h]

private theorem encodeCLevelListCanonAux_eq_foldl :
    ∀ (ls : List CLevel) (acc : ByteArray),
      (∀ l ∈ ls, cLevelValidUtf8 l = true) →
      encodeCLevelListCanonAux ls acc =
        ls.foldl (fun a l => a ++ ImportManifest.encodeLevelCanonV1 (cLevelToIxLevel l)) acc
  | [], acc, _ => rfl
  | l :: rest, acc, h => by
    unfold encodeCLevelListCanonAux
    rw [baAppend_eq_append, encodeCLevelCanon_eq_v1 (h l List.mem_cons_self)]
    exact encodeCLevelListCanonAux_eq_foldl rest _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem encodeBinderInfoV1_ofNat {bi : Nat} (h : Nat.blt bi 4 = true) :
    UInt8.ofNat bi = ImportManifest.encodeBinderInfoV1 (natToBinderInfo bi) := by
  have hlt : bi < 4 := Nat.blt_eq.mp h
  match bi with
  | 0 | 1 | 2 | 3 => rfl
  | _ + 4 => omega

/-- Bit-exact `encodeCExprCanonAux` parity with `ImportManifest.encodeExprCanonV1Aux`
    (whenever `encodeCExprCanonAux f e = some bs`, ZERO `0xFF` truncation occurred!). -/
theorem encodeCExprCanonAux_eq_v1 :
    ∀ (f : Nat) {e : CExpr} {bs : ByteArray},
      cExprValidCanon e = true →
      encodeCExprCanonAux f e = some bs →
      bs = ImportManifest.encodeExprCanonV1Aux f (cExprToIxExpr e)
  | 0, _, _, _, h => by cases h
  | f + 1, e, bs, hv, h => by
    cases e with
    | bvar idx =>
      simp only [encodeCExprCanonAux, Option.some.injEq] at h; subst h
      unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux
      exact pushU64LEBytes_eq_pushU64LE _ _
    | fvar id =>
      simp only [encodeCExprCanonAux, Option.some.injEq] at h; subst h
      unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux
      rw [baAppend_eq_append, encodeCNameCanon_eq_v1 (nm := .num .anon id) rfl]
      rfl
    | sort u =>
      simp only [encodeCExprCanonAux, Option.some.injEq] at h; subst h
      unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux
      rw [baAppend_eq_append, encodeCLevelCanon_eq_v1 hv]
    | const nm us =>
      simp only [cExprValidCanon, Bool.and_eq_true, List.all_eq_true] at hv
      simp only [encodeCExprCanonAux, Option.some.injEq] at h; subst h
      unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux
      dsimp only
      rw [baAppend_eq_append, encodeCNameCanon_eq_v1 hv.1, pushU64LEBytes_eq_pushU64LE,
          encodeCLevelListCanonAux_eq_foldl us _ hv.2]
      rw [← Array.foldl_toList, List.foldl_map]
      simp only [Array.size, List.length_map]
    | app fn arg =>
      simp only [cExprValidCanon, Bool.and_eq_true] at hv
      unfold encodeCExprCanonAux at h
      cases hf : encodeCExprCanonAux f fn with
      | none => simp [hf] at h
      | some bf =>
        cases ha : encodeCExprCanonAux f arg with
        | none => simp [hf, ha] at h
        | some ba =>
          simp only [hf, ha, Option.some.injEq] at h; subst h
          unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux
          rw [baAppend_eq_append, baAppend_eq_append,
              encodeCExprCanonAux_eq_v1 f hv.1 hf, encodeCExprCanonAux_eq_v1 f hv.2 ha]
    | lam nm bi ty body =>
      simp only [cExprValidCanon, Bool.and_eq_true] at hv
      unfold encodeCExprCanonAux at h
      cases ht : encodeCExprCanonAux f ty with
      | none => simp [ht] at h
      | some bt =>
        cases hb : encodeCExprCanonAux f body with
        | none => simp [ht, hb] at h
        | some bb =>
          simp only [ht, hb, Option.some.injEq] at h; subst h
          unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux
          rw [baAppend_eq_append, baAppend_eq_append, baAppend_eq_append,
              encodeCNameCanon_eq_v1 hv.1.1.1, encodeBinderInfoV1_ofNat hv.1.1.2,
              encodeCExprCanonAux_eq_v1 f hv.1.2 ht, encodeCExprCanonAux_eq_v1 f hv.2 hb]
    | forallE nm bi ty body =>
      simp only [cExprValidCanon, Bool.and_eq_true] at hv
      unfold encodeCExprCanonAux at h
      cases ht : encodeCExprCanonAux f ty with
      | none => simp [ht] at h
      | some bt =>
        cases hb : encodeCExprCanonAux f body with
        | none => simp [ht, hb] at h
        | some bb =>
          simp only [ht, hb, Option.some.injEq] at h; subst h
          unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux
          rw [baAppend_eq_append, baAppend_eq_append, baAppend_eq_append,
              encodeCNameCanon_eq_v1 hv.1.1.1, encodeBinderInfoV1_ofNat hv.1.1.2,
              encodeCExprCanonAux_eq_v1 f hv.1.2 ht, encodeCExprCanonAux_eq_v1 f hv.2 hb]
    | letE nm nonDep ty val body =>
      simp only [cExprValidCanon, Bool.and_eq_true] at hv
      unfold encodeCExprCanonAux at h
      cases ht : encodeCExprCanonAux f ty with
      | none => simp [ht] at h
      | some bt =>
        cases hv0 : encodeCExprCanonAux f val with
        | none => simp [ht, hv0] at h
        | some bv =>
          cases hb : encodeCExprCanonAux f body with
          | none => simp [ht, hv0, hb] at h
          | some bb =>
            simp only [ht, hv0, hb, Option.some.injEq] at h; subst h
            unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux ImportManifest.pushBoolByte
            rw [baAppend_eq_append, baAppend_eq_append, baAppend_eq_append, baAppend_eq_append,
                encodeCNameCanon_eq_v1 hv.1.1.1,
                encodeCExprCanonAux_eq_v1 f hv.1.1.2 ht,
                encodeCExprCanonAux_eq_v1 f hv.1.2 hv0,
                encodeCExprCanonAux_eq_v1 f hv.2 hb]
    | natLit n =>
      simp only [encodeCExprCanonAux, Option.some.injEq] at h; subst h
      unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux
      exact pushU64LEBytes_eq_pushU64LE _ _
    | proj sNm idx s =>
      simp only [cExprValidCanon, Bool.and_eq_true] at hv
      unfold encodeCExprCanonAux at h
      cases hs : encodeCExprCanonAux f s with
      | none => simp [hs] at h
      | some bs0 =>
        simp only [hs, Option.some.injEq] at h; subst h
        unfold cExprToIxExpr ImportManifest.encodeExprCanonV1Aux
        rw [baAppend_eq_append, pushU64LEBytes_eq_pushU64LE, baAppend_eq_append,
            encodeCNameCanon_eq_v1 hv.1, encodeCExprCanonAux_eq_v1 f hv.2 hs]

/-- **Bit-Exact `witnessTermDigest` Parity (`P1-3`):**
    `witnessTermDigestCore?` matches `Ix.Frontend.VerifyElabV2.witnessTermDigest` bit-for-bit! -/
theorem witnessTermDigestCore?_eq_v2 {nm : CName} {ls : List CName} {pt : CExpr} {d : ByteArray}
    (hnm : cNameValidUtf8 nm = true)
    (hls : ∀ l ∈ ls, cNameValidUtf8 l = true)
    (hpt : cExprValidCanon pt = true)
    (h : witnessTermDigestCore? nm ls pt = some d) :
    AddressV1.mk d =
      VerifyElabV2.witnessTermDigest (cNameToIxName nm) (Array.mk (ls.map cNameToIxName)) (cExprToIxExpr pt) := by
  unfold witnessTermDigestCore? at h
  cases he : encodeCExprCanon? pt with
  | none => simp [he] at h
  | some encPt =>
    simp only [he, Option.some.injEq] at h; subst h
    have hdom : domWitV2 = strToByteNats "ix/elab/wit/v2\x00\x00" := by decide
    have hptEq := encodeCExprCanonAux_eq_v1 4096 hpt he
    apply congrArg AddressV1.mk
    rw [hdom, hashDomainBytes_eq_hashDomain, baAppend_eq_append, baAppend_eq_append,
        encodeCNameCanon_eq_v1 hnm, encodeCNameListCanon_eq_v1 hls, hptEq]
    rfl

private theorem computeBundlePayloadAux?_eq_foldl :
    ∀ (ws : List TheoremProofWitnessCore) (acc out : ByteArray),
      (∀ w ∈ ws, cNameValidUtf8 w.declName = true ∧
        (∀ l ∈ w.levelParams, cNameValidUtf8 l = true) ∧
        cExprValidCanon w.proofTerm = true) →
      computeBundlePayloadAux? ws acc = some out →
      out = ws.foldl (fun a w =>
        a ++ ImportManifest.encodeNameCanonV1 (cNameToIxName w.declName) ++
          ImportManifest.encodeNameArrayCanonV1 (Array.mk (w.levelParams.map cNameToIxName)) ++
          w.witnessDigest ++
          ImportManifest.encodeExprCanonV1 (cExprToIxExpr w.proofTerm)) acc
  | [], acc, out, _, h => by
    simp only [computeBundlePayloadAux?, Option.some.injEq] at h; exact h.symm
  | w :: rest, acc, out, hv, h => by
    unfold computeBundlePayloadAux? at h
    cases he : encodeCExprCanon? w.proofTerm with
    | none => simp [he] at h
    | some encPt =>
      simp only [he] at h
      have hwv := hv w List.mem_cons_self
      have hrec := computeBundlePayloadAux?_eq_foldl rest _ out
        (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h
      rw [hrec]
      simp only [List.foldl_cons]
      rw [baAppend_eq_append, baAppend_eq_append, baAppend_eq_append, baAppend_eq_append,
          encodeCNameCanon_eq_v1 hwv.1, encodeCNameListCanon_eq_v1 hwv.2.1,
          encodeCExprCanonAux_eq_v1 4096 hwv.2.2 he]
      rfl

/-- **Bit-Exact `ProofWitnessBundleV2.computeDigest` Parity (`P1-3`):**
    `computeBundleDigestCore?` matches `(toVerifyWitnessBundle ws).computeDigest` bit-for-bit! -/
theorem computeBundleDigestCore?_eq_v2 {ws : List TheoremProofWitnessCore} {d : ByteArray}
    (hv : ∀ w ∈ ws, cNameValidUtf8 w.declName = true ∧
      (∀ l ∈ w.levelParams, cNameValidUtf8 l = true) ∧
      cExprValidCanon w.proofTerm = true)
    (h : computeBundleDigestCore? ws = some d) :
    AddressV1.mk d = (toVerifyWitnessBundle ws).computeDigest := by
  unfold computeBundleDigestCore? at h
  cases hp : computeBundlePayloadAux? ws (pushU64LEBytes ByteArray.empty ws.length) with
  | none => simp [hp] at h
  | some payload =>
    simp only [hp, Option.some.injEq] at h; subst h
    have hdom : domWitBundleV2 = strToByteNats "ix/elab/witb/v2\x00" := by decide
    have hpay := computeBundlePayloadAux?_eq_foldl ws _ payload hv hp
    unfold ProofWitnessBundleV2.computeDigest toVerifyWitnessBundle toVerifyWitness
    apply congrArg AddressV1.mk
    rw [hdom, hashDomainBytes_eq_hashDomain, hpay, pushU64LEBytes_eq_pushU64LE]
    rw [← Array.foldl_toList, List.foldl_map]
    simp only [Array.size, List.length_map]
    rfl

/-- Soundness of `validateWitnessListCore` including **`(ws.map (·.declName)).Nodup`** (`P1-3`). -/
theorem validateWitnessListCore_sound :
    ∀ {ws : List TheoremProofWitnessCore} {seen : List CName},
      validateWitnessListCore ws seen = true →
      (ws.map (·.declName)).Nodup ∧
      (∀ w ∈ ws, w.declName ∉ seen) ∧
      ∀ w ∈ ws,
        w.witnessDigest.size = 64 ∧
        witnessTermDigestCore? w.declName w.levelParams w.proofTerm = some w.witnessDigest ∧
        cHasLooseBVars w.proofTerm = false ∧
        cHasFVar w.proofTerm = false ∧
        cExprMentionsBannedAxiom w.proofTerm = false
  | [], _, _ => ⟨List.nodup_nil, (fun _ hw => by cases hw), (fun _ hw => by cases hw)⟩
  | w :: rest, seen, h => by
    unfold validateWitnessListCore at h
    cases hdup : cNameInList w.declName seen with
    | true => simp [hdup] at h
    | false =>
      simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
      cases hsz : Nat.beq w.witnessDigest.size 64 with
      | false => simp [hsz] at h
      | true =>
        simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hdig? : witnessTermDigestCore? w.declName w.levelParams w.proofTerm with
        | none => simp [hdig?] at h
        | some expW =>
          simp only [hdig?] at h
          cases hdig : baEq w.witnessDigest expW with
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
                have ⟨hnodupRest, hnotSeenRest, hallRest⟩ := validateWitnessListCore_sound h
                have hnotSeenW : w.declName ∉ seen := by
                  intro hmem
                  have := (cNameInList_iff_mem w.declName seen).mpr hmem
                  rw [hdup] at this; cases this
                have hnotInRest : w.declName ∉ rest.map (·.declName) := by
                  intro hmem
                  obtain ⟨w', hw'Mem, hw'Eq⟩ := List.mem_map.mp hmem
                  have hns := hnotSeenRest w' hw'Mem
                  exact hns (by rw [hw'Eq]; exact List.mem_cons_self)
                refine ⟨List.nodup_cons.mpr ⟨hnotInRest, hnodupRest⟩, ?_, ?_⟩
                · intro w' hw'
                  rcases List.mem_cons.mp hw' with rfl | hmem
                  · exact hnotSeenW
                  · exact fun hs => hnotSeenRest w' hmem (List.mem_cons_of_mem _ hs)
                · intro w' hw'
                  rcases List.mem_cons.mp hw' with rfl | hmem
                  · have ⟨hlb, hfv⟩ := Bool.or_eq_false_iff.mp hcl
                    have hweq := baEq_sound hdig
                    rw [← hweq] at hdig?
                    exact ⟨Nat.eq_of_beq_eq_true hsz, hdig?, hlb, hfv, hban⟩
                  · exact hallRest w' hmem

/-- Specification established by `validateProofWitnessBundleCore` (including `Nodup`!). -/
def ValidatedCircuitWitnessBundleSpec (ws : List TheoremProofWitnessCore) (expectedDigest : ByteArray) : Prop :=
  ws ≠ [] ∧
  (ws.map (·.declName)).Nodup ∧
  computeBundleDigestCore? ws = some expectedDigest ∧
  ∀ w ∈ ws,
    w.witnessDigest.size = 64 ∧
    witnessTermDigestCore? w.declName w.levelParams w.proofTerm = some w.witnessDigest ∧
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
    cases hlist : validateWitnessListCore (w :: rest) [] with
    | false => simp [hlist] at h
    | true =>
      simp only [hlist, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hdig? : computeBundleDigestCore? (w :: rest) with
      | none => simp [hdig?] at h
      | some actual =>
        simp only [hdig?] at h
        have hEq := baEq_sound h
        rw [hEq] at hdig?
        have ⟨hnodup, _, hall⟩ := validateWitnessListCore_sound hlist
        exact ⟨List.cons_ne_nil _ _, hnodup, hdig?, hall⟩

private theorem cExprToIxExpr_no_mvars : ∀ (e : CExpr),
    hasExprMVar (cExprToIxExpr e) = false ∧ hasExprLevelMVar (cExprToIxExpr e) = false := by
  have hlvl : ∀ (l : CLevel), hasLevelMVar (cLevelToIxLevel l) = false := by
    intro l
    induction l with
    | zero | param _ => rfl
    | succ _ ih => exact ih
    | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [cLevelToIxLevel, hasLevelMVar, ih1, ih2]
  intro e
  induction e with
  | bvar _ | fvar _ | natLit _ => exact ⟨rfl, rfl⟩
  | sort u => exact ⟨rfl, hlvl u⟩
  | const nm us =>
    refine ⟨rfl, ?_⟩
    simp only [cExprToIxExpr, hasExprLevelMVar]
    induction us with
    | nil => rfl
    | cons u rest ih => simp [listAnyLevelMVar, hlvl u, ih]
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp [cExprToIxExpr, hasExprMVar, hasExprLevelMVar, ih1.1, ih1.2, ih2.1, ih2.2]
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    simp [cExprToIxExpr, hasExprMVar, hasExprLevelMVar,
      ih1.1, ih1.2, ih2.1, ih2.2, ih3.1, ih3.2]
  | proj _ _ _ ih => exact ih

private theorem cExprToIxExpr_hasLooseBVars : ∀ (e : CExpr) (c : Nat),
    hasLooseBVarsAt (cExprToIxExpr e) c = cHasLooseBVarsAt e c
  | .bvar i, c => by
    unfold cExprToIxExpr hasLooseBVarsAt cHasLooseBVarsAt
    apply Bool.eq_iff_iff.mpr
    simp [Nat.ble_eq]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ => rfl
  | .app f a, c => by
    simp [cExprToIxExpr, hasLooseBVarsAt, cHasLooseBVarsAt,
      cExprToIxExpr_hasLooseBVars f c, cExprToIxExpr_hasLooseBVars a c]
  | .lam _ _ t b, c | .forallE _ _ t b, c => by
    simp [cExprToIxExpr, hasLooseBVarsAt, cHasLooseBVarsAt,
      cExprToIxExpr_hasLooseBVars t c, cExprToIxExpr_hasLooseBVars b (c + 1)]
  | .letE _ _ t v b, c => by
    simp [cExprToIxExpr, hasLooseBVarsAt, cHasLooseBVarsAt,
      cExprToIxExpr_hasLooseBVars t c, cExprToIxExpr_hasLooseBVars v c,
      cExprToIxExpr_hasLooseBVars b (c + 1)]
  | .proj _ _ s, c => cExprToIxExpr_hasLooseBVars s c

private theorem validateUtf8Bytes_lt256 :
    ∀ (xs : List Nat), validateUtf8Bytes xs = true → ∀ b ∈ xs, b < 256
  | [], _, _, hb => by cases hb
  | b0 :: rest, h, b, hb => by
    unfold validateUtf8Bytes at h
    by_cases c1 : Nat.blt b0 128 = true
    · simp only [c1, ↓reduceIte] at h
      rcases List.mem_cons.mp hb with rfl | hr
      · have := Nat.blt_eq.mp c1; omega
      · exact validateUtf8Bytes_lt256 rest h b hr
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : (Nat.ble 194 b0 && Nat.ble b0 223) = true
      · simp only [c2, ↓reduceIte] at h
        cases rest with
        | nil => cases h
        | cons b1 r1 =>
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at c2 h
          rcases List.mem_cons.mp hb with rfl | hr
          · omega
          · rcases List.mem_cons.mp hr with rfl | hr1
            · omega
            · exact validateUtf8Bytes_lt256 r1 h.2 b hr1
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases c3 : (Nat.ble 224 b0 && Nat.ble b0 239) = true
        · simp only [c3, ↓reduceIte] at h
          cases rest with
          | nil => cases h
          | cons b1 r1 =>
            cases r1 with
            | nil => cases h
            | cons b2 r2 =>
              simp only [Bool.and_eq_true, Nat.ble_eq] at c3
              cases hcont : (Nat.ble 128 b1 && Nat.blt b1 192 && Nat.ble 128 b2 && Nat.blt b2 192) with
              | false => simp [hcont] at h
              | true =>
                simp only [hcont, ↓reduceIte, Bool.and_eq_true] at h
                simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcont
                rcases List.mem_cons.mp hb with rfl | hr
                · omega
                · rcases List.mem_cons.mp hr with rfl | hr1
                  · omega
                  · rcases List.mem_cons.mp hr1 with rfl | hr2
                    · omega
                    · exact validateUtf8Bytes_lt256 r2 h.2 b hr2
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases c4 : (Nat.ble 240 b0 && Nat.ble b0 244) = true
          · simp only [c4, ↓reduceIte] at h
            cases rest with
            | nil => cases h
            | cons b1 r1 =>
              cases r1 with
              | nil => cases h
              | cons b2 r2 =>
                cases r2 with
                | nil => cases h
                | cons b3 r3 =>
                  simp only [Bool.and_eq_true, Nat.ble_eq] at c4
                  cases hcont : (Nat.ble 128 b1 && Nat.blt b1 192 && Nat.ble 128 b2 && Nat.blt b2 192 &&
                                 Nat.ble 128 b3 && Nat.blt b3 192) with
                  | false => simp [hcont] at h
                  | true =>
                    simp only [hcont, ↓reduceIte, Bool.and_eq_true] at h
                    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcont
                    rcases List.mem_cons.mp hb with rfl | hr
                    · omega
                    · rcases List.mem_cons.mp hr with rfl | hr1
                      · omega
                      · rcases List.mem_cons.mp hr1 with rfl | hr2
                        · omega
                        · rcases List.mem_cons.mp hr2 with rfl | hr3
                          · omega
                          · exact validateUtf8Bytes_lt256 r3 h.2 b hr3
          · simp [c4] at h

private theorem symStr_beq_iff_bytesEq {seg : List Nat} {s : String}
    (hutf : validateUtf8Bytes seg = true) :
    (Sym.toString (listNatToSym seg) == s) = bytesEq seg (strToByteNats s) := by
  rw [string_beq_iff_utf8_beq, symToString_toUTF8_eq_listNatToByteArray hutf]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  have hbytes : ∀ (xs ys : List Nat), bytesEq xs ys = true ↔ xs = ys := by
    intro xs; induction xs with
    | nil => intro ys; cases ys <;> simp [bytesEq]
    | cons x xs ih =>
      intro ys; cases ys with
      | nil => simp [bytesEq]
      | cons y ys =>
        simp only [bytesEq, Bool.and_eq_true, Nat.beq_eq, List.cons.injEq]
        exact ⟨fun ⟨a, b⟩ => ⟨a, (ih ys).mp b⟩, fun ⟨a, b⟩ => ⟨a, (ih ys).mpr b⟩⟩
  rw [hbytes]
  have hlt := validateUtf8Bytes_lt256 seg hutf
  constructor
  · intro hlist
    rw [listNatToByteArray_toList] at hlist
    have hmap := congrArg (List.map UInt8.toNat) hlist
    rw [List.map_map] at hmap
    have hsegEq : ∀ (xs : List Nat), (∀ b ∈ xs, b < 256) →
        xs.map (UInt8.toNat ∘ UInt8.ofNat) = xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons b r ih =>
        intro h
        simp only [List.map_cons, Function.comp_apply, UInt8.toNat_ofNat',
          Nat.mod_eq_of_lt (h b List.mem_cons_self),
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rw [hsegEq seg hlt] at hmap
    exact hmap
  · intro hseg; subst hseg
    rw [listNatToByteArray_toList]
    unfold strToByteNats
    rw [List.map_map]
    have hid : (UInt8.ofNat ∘ UInt8.toNat) = id := by funext x; exact UInt8.ofNat_toNat
    rw [hid, List.map_id]

private theorem cNameToIxName_eq_mkSimple_iff {nm : CName} {s : String}
    (hnm : cNameValidUtf8 nm = true) :
    (cNameToIxName nm == Name.mkStr Name.mkAnon s) = cNameEq nm (mkCSimple (strToByteNats s)) := by
  cases nm with
  | anon => rfl
  | num _ _ => rfl
  | str pre seg =>
    cases pre with
    | anon =>
      simp only [cNameValidUtf8, Bool.and_eq_true] at hnm
      unfold cNameToIxName mkCSimple cNameEq
      change (Name.beqStruct (.str (.anonymous _) (Sym.toString (listNatToSym seg)) _)
        (.str (.anonymous _) s _)) = (bytesEq seg (strToByteNats s) && true)
      simp only [Name.beqStruct, Bool.and_true]
      have hstr : strBeqPure (Sym.toString (listNatToSym seg)) s = (Sym.toString (listNatToSym seg) == s) := rfl
      rw [hstr]
      exact symStr_beq_iff_bytesEq hnm.1
    | str _ _ =>
      change (Name.beqStruct (.str (.str _ _ _) _ _) (.str (.anonymous _) _ _)) =
        (bytesEq seg (strToByteNats s) && false)
      simp [Name.beqStruct]
    | num _ _ =>
      change (Name.beqStruct (.str (.num _ _ _) _ _) (.str (.anonymous _) _ _)) =
        (bytesEq seg (strToByteNats s) && false)
      simp [Name.beqStruct]

private theorem cNameToIxName_eq_mkStr2_iff {nm : CName} {s1 s2 : String}
    (hnm : cNameValidUtf8 nm = true) :
    (cNameToIxName nm == Name.mkStr2 s1 s2) =
      cNameEq nm (mkCStr2 (strToByteNats s1) (strToByteNats s2)) := by
  cases nm with
  | anon => rfl
  | num _ _ => rfl
  | str pre seg =>
    simp only [cNameValidUtf8, Bool.and_eq_true] at hnm
    have hpre := cNameToIxName_eq_mkSimple_iff (nm := pre) (s := s1) hnm.2
    have hseg := symStr_beq_iff_bytesEq (seg := seg) (s := s2) hnm.1
    change (Name.beqStruct (.str (cNameToIxName pre) (Sym.toString (listNatToSym seg)) _)
      (.str (.str (.anonymous _) s1 _) s2 _)) =
      (bytesEq seg (strToByteNats s2) && cNameEq pre (mkCSimple (strToByteNats s1)))
    simp only [Name.beqStruct]
    have hstr : strBeqPure (Sym.toString (listNatToSym seg)) s2 = (Sym.toString (listNatToSym seg) == s2) := rfl
    have hpre' : Name.beqStruct (cNameToIxName pre) (Name.mkStr Name.mkAnon s1) =
        cNameEq pre (mkCSimple (strToByteNats s1)) := hpre
    rw [hstr, hseg]
    exact congrArg (bytesEq seg (strToByteNats s2) && ·) hpre'

private theorem exprMentionsBannedAxiom_eq_circuit : ∀ {e : CExpr},
    cExprValidCanon e = true →
    exprMentionsBannedAxiom (cExprToIxExpr e) = cExprMentionsBannedAxiom e
  | .bvar _, _ | .fvar _, _ | .sort _, _ | .natLit _, _ => rfl
  | .const nm _, hv => by
    simp only [cExprValidCanon, Bool.and_eq_true] at hv
    unfold cExprToIxExpr exprMentionsBannedAxiom isBannedAxiomName
      cExprMentionsBannedAxiom isBannedCAxiomName Name.simple
    have h1 : bSorryAx = strToByteNats "sorryAx" := by decide
    have h2 : bLean = strToByteNats "Lean" := by decide
    have h3 : bTrustCompiler = strToByteNats "trustCompiler" := by decide
    have h4 : bOfReduceBool = strToByteNats "ofReduceBool" := by decide
    have h5 : bOfReduceNat = strToByteNats "ofReduceNat" := by decide
    have h6 : bIxU = strToByteNats "_Ix" := by decide
    have h7 : bDecideCert = strToByteNats "decideCert" := by decide
    rw [h1, h2, h3, h4, h5, h6, h7]
    rw [cNameToIxName_eq_mkSimple_iff hv.1,
        cNameToIxName_eq_mkStr2_iff hv.1,
        cNameToIxName_eq_mkStr2_iff hv.1,
        cNameToIxName_eq_mkStr2_iff hv.1,
        cNameToIxName_eq_mkStr2_iff hv.1]
  | .app f a, hv => by
    simp only [cExprValidCanon, Bool.and_eq_true] at hv
    simp [cExprToIxExpr, exprMentionsBannedAxiom, cExprMentionsBannedAxiom,
      exprMentionsBannedAxiom_eq_circuit hv.1, exprMentionsBannedAxiom_eq_circuit hv.2]
  | .lam _ _ t b, hv | .forallE _ _ t b, hv => by
    simp only [cExprValidCanon, Bool.and_eq_true] at hv
    simp [cExprToIxExpr, exprMentionsBannedAxiom, cExprMentionsBannedAxiom,
      exprMentionsBannedAxiom_eq_circuit hv.1.2, exprMentionsBannedAxiom_eq_circuit hv.2]
  | .letE _ _ t v b, hv => by
    simp only [cExprValidCanon, Bool.and_eq_true] at hv
    simp [cExprToIxExpr, exprMentionsBannedAxiom, cExprMentionsBannedAxiom,
      exprMentionsBannedAxiom_eq_circuit hv.1.1.2, exprMentionsBannedAxiom_eq_circuit hv.1.2,
      exprMentionsBannedAxiom_eq_circuit hv.2]
  | .proj _ _ s, hv => by
    simp only [cExprValidCanon, Bool.and_eq_true] at hv
    unfold cExprToIxExpr exprMentionsBannedAxiom cExprMentionsBannedAxiom
    exact exprMentionsBannedAxiom_eq_circuit hv.2

/-- **Direct Linkage to `Ix.Cert.Frontend.V2.ValidatedProofWitnessBundleSpec` (`P0-5`, `P1-3`):**
    Any valid-UTF-8/canonical `ProofWitnessBundleV2` accepted by `validateProofWitnessBundleCore`
    directly satisfies `Ix.Cert.Frontend.V2.ValidatedProofWitnessBundleSpec` from
    `Ix.Cert.Frontend.VerifyElabV2Sound`! -/
theorem validateProofWitnessBundleCore_implies_v2_spec
    {ws : List TheoremProofWitnessCore} {expectedDigest : ByteArray}
    (hv : ∀ w ∈ ws, cNameValidUtf8 w.declName = true ∧
      (∀ l ∈ w.levelParams, cNameValidUtf8 l = true) ∧
      cExprValidCanon w.proofTerm = true)
    (h : validateProofWitnessBundleCore ws expectedDigest = true) :
    Ix.Cert.Frontend.V2.ValidatedProofWitnessBundleSpec (toVerifyWitnessBundle ws) ⟨expectedDigest⟩ := by
  have ⟨hne, _, hbdig, hall⟩ := validateProofWitnessBundleCore_sound h
  have hcompEq := computeBundleDigestCore?_eq_v2 hv hbdig
  refine ⟨?_, hcompEq.symm, ?_⟩
  · cases ws with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  · intro w' hw'
    simp only [toVerifyWitnessBundle, List.mem_map] at hw'
    obtain ⟨w, hwMem, rfl⟩ := hw'
    have ⟨hsz, hwdig, hlb, _, hban⟩ := hall w hwMem
    have hwv := hv w hwMem
    have hwdEq := witnessTermDigestCore?_eq_v2 hwv.1 hwv.2.1 hwv.2.2 hwdig
    have hmv := cExprToIxExpr_no_mvars w.proofTerm
    unfold toVerifyWitness
    refine ⟨hsz, hwdEq, ?_, hmv.1, hmv.2, ?_⟩
    · unfold hasLooseBVars
      rw [cExprToIxExpr_hasLooseBVars]
      exact hlb
    · rw [exprMentionsBannedAxiom_eq_circuit hwv.2.2]
      exact hban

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
    have ⟨_, _, _, hall⟩ := validateProofWitnessBundleCore_sound h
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

/-! ## Section 6: Fail-Closed `MetaCore` v2 Typing, Elaborator, `MetaIr` & Paired `ClaimV1.de` Parity -/

/-- **P0-1 Typing Soundness (`.const`):** verifies exact level-parameter arity match! -/
theorem cInferTypeV2_const_sound {env : CEnv} {lctx : List CLocalDecl} {cfg : CMetaConfig}
    {nextFv f : Nat} {nm : CName} {us : List CLevel} {ty : CExpr}
    (h : cInferTypeV2 env lctx cfg nextFv (f + 1) (.const nm us) = some ty) :
    ∃ ce, cEnvFind? env nm = some ce ∧
      us.length = ce.levelParams.length ∧
      ty = cSubstLevelExpr ce.levelParams us ce.type := by
  unfold cInferTypeV2 at h
  cases hf : cEnvFind? env nm with
  | none => simp [hf] at h
  | some ce =>
    simp only [hf] at h
    cases hl : Nat.beq us.length ce.levelParams.length with
    | false => simp [hl] at h
    | true =>
      simp only [hl, ↓reduceIte, Option.some.injEq] at h
      exact ⟨ce, rfl, Nat.eq_of_beq_eq_true hl, h.symm⟩

/-- **P0-1 Typing Soundness (`.app`):** verifies BOTH function domain AND argument type `argTy =?= dom`! -/
theorem cInferTypeV2_app_sound {env : CEnv} {lctx : List CLocalDecl} {cfg : CMetaConfig}
    {nextFv f : Nat} {fn arg ty : CExpr}
    (h : cInferTypeV2 env lctx cfg nextFv (f + 1) (.app fn arg) = some ty) :
    ∃ fnTy nm bi dom body argTy,
      cInferTypeV2 env lctx cfg nextFv f fn = some fnTy ∧
      cWhnfV2 env lctx cfg f fnTy = .forallE nm bi dom body ∧
      cInferTypeV2 env lctx cfg nextFv f arg = some argTy ∧
      cIsDefEqV2 env lctx cfg nextFv f argTy dom = true ∧
      ty = cInstantiate1 body arg := by
  unfold cInferTypeV2 at h
  cases hf : cInferTypeV2 env lctx cfg nextFv f fn with
  | none => simp [hf] at h
  | some fnTy =>
    simp only [hf] at h
    cases hw : cWhnfV2 env lctx cfg f fnTy with
    | forallE nm bi dom body =>
      simp only [hw] at h
      cases ha : cInferTypeV2 env lctx cfg nextFv f arg with
      | none => simp [ha] at h
      | some argTy =>
        simp only [ha] at h
        cases hde : cIsDefEqV2 env lctx cfg nextFv f argTy dom with
        | false => simp [hde] at h
        | true =>
          simp only [hde, ↓reduceIte, Option.some.injEq] at h
          exact ⟨fnTy, nm, bi, dom, body, argTy, rfl, hw, rfl, hde, h.symm⟩
    | _ => simp [hw] at h

/-- **P0-1 Typing Soundness (`.lam`):** verifies domain type `ty : Sort u`! -/
theorem cInferTypeV2_lam_sound {env : CEnv} {lctx : List CLocalDecl} {cfg : CMetaConfig}
    {nextFv f bi : Nat} {nm : CName} {ty body resTy : CExpr}
    (h : cInferTypeV2 env lctx cfg nextFv (f + 1) (.lam nm bi ty body) = some resTy) :
    ∃ tySort u bodyTy,
      cInferTypeV2 env lctx cfg nextFv f ty = some tySort ∧
      cWhnfV2 env lctx cfg f tySort = .sort u ∧
      cInferTypeV2 env ({ fvarId := nextFv, name := [], type := ty } :: lctx) cfg (nextFv + 1) f
        (cInstantiate1 body (.fvar nextFv)) = some bodyTy ∧
      resTy = .forallE nm bi ty (cAbstractFVar nextFv bodyTy) := by
  unfold cInferTypeV2 at h
  cases ht : cInferTypeV2 env lctx cfg nextFv f ty with
  | none => simp [ht] at h
  | some tySort =>
    simp only [ht] at h
    cases hw : cWhnfV2 env lctx cfg f tySort with
    | sort u =>
      simp only [hw] at h
      cases hb : cInferTypeV2 env ({ fvarId := nextFv, name := [], type := ty } :: lctx) cfg (nextFv + 1) f
          (cInstantiate1 body (.fvar nextFv)) with
      | none => simp [hb] at h
      | some bodyTy =>
        simp only [hb, Option.some.injEq] at h
        exact ⟨tySort, u, bodyTy, rfl, hw, rfl, h.symm⟩
    | _ => simp [hw] at h

/-- **P0-1 Typing Soundness (`.letE`):** verifies `ty : Sort u` AND `valTy =?= ty`! -/
theorem cInferTypeV2_letE_sound {env : CEnv} {lctx : List CLocalDecl} {cfg : CMetaConfig}
    {nextFv f : Nat} {nm : CName} {nd : Bool} {ty val body resTy : CExpr}
    (h : cInferTypeV2 env lctx cfg nextFv (f + 1) (.letE nm nd ty val body) = some resTy) :
    ∃ tySort u valTy bodyTy,
      cInferTypeV2 env lctx cfg nextFv f ty = some tySort ∧
      cWhnfV2 env lctx cfg f tySort = .sort u ∧
      cInferTypeV2 env lctx cfg nextFv f val = some valTy ∧
      cIsDefEqV2 env lctx cfg nextFv f valTy ty = true ∧
      cInferTypeV2 env ({ fvarId := nextFv, name := [], type := ty, val? := some val } :: lctx)
        cfg (nextFv + 1) f (cInstantiate1 body (.fvar nextFv)) = some bodyTy ∧
      resTy = cInstantiate1 (cAbstractFVar nextFv bodyTy) val := by
  unfold cInferTypeV2 at h
  cases ht : cInferTypeV2 env lctx cfg nextFv f ty with
  | none => simp [ht] at h
  | some tySort =>
    simp only [ht] at h
    cases hw : cWhnfV2 env lctx cfg f tySort with
    | sort u =>
      simp only [hw] at h
      cases hv : cInferTypeV2 env lctx cfg nextFv f val with
      | none => simp [hv] at h
      | some valTy =>
        simp only [hv] at h
        cases hde : cIsDefEqV2 env lctx cfg nextFv f valTy ty with
        | false => simp [hde] at h
        | true =>
          simp only [hde, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hb : cInferTypeV2 env
              ({ fvarId := nextFv, name := [], type := ty, val? := some val } :: lctx)
              cfg (nextFv + 1) f (cInstantiate1 body (.fvar nextFv)) with
          | none => simp [hb] at h
          | some bodyTy =>
            simp only [hb, Option.some.injEq] at h
            exact ⟨tySort, u, valTy, bodyTy, rfl, hw, rfl, hde, rfl, h.symm⟩
    | _ => simp [hw] at h

/-- **Re-audit P0-1 & P2-1 Fail-Closed Soundness (`cProjFieldType_blocks_prop_large_elim`):**
    `cProjFieldType` explicitly infers the sorts of BOTH `sTy` and `resTy` (failing closed on fuel
    exhaustion!) and UNCONDITIONALLY rejects projecting a non-`Prop` field type out of any
    `Prop`-sorted scrutinee (closing the `PNat : Prop where n : Nat` ⇒ `0 = 1` large-elimination exploit!). -/
theorem cProjFieldType_blocks_prop_large_elim {env : CEnv} {lctx : List CLocalDecl}
    {cfg : CMetaConfig} {nextFv f idx : Nat} {sNm : CName} {s sTy resTy : CExpr}
    (h : cProjFieldType env lctx cfg nextFv (f + 1) sNm idx s sTy = some resTy) :
    ∃ sSortTy su fSortTy fu,
      cInferTypeV2 env lctx cfg nextFv f sTy = some sSortTy ∧
      cWhnfV2 env lctx cfg f sSortTy = .sort su ∧
      cInferTypeV2 env lctx cfg nextFv f resTy = some fSortTy ∧
      cWhnfV2 env lctx cfg f fSortTy = .sort fu ∧
      (isPropSort (cLevelNorm 16 su) = true → isPropSort (cLevelNorm 16 fu) = true) := by
  unfold cProjFieldType at h
  cases hsm : cEnvFindStruct? env sNm with
  | none => simp [hsm] at h
  | some sm =>
    simp only [hsm] at h
    cases hfld : listGetOpt sm.fields idx with
    | none => simp [hfld] at h
    | some p =>
      rcases p with ⟨fn, fieldTy⟩; simp only [hfld] at h
      cases hsp : cAppSpine (cWhnfV2 env lctx cfg f sTy) with
      | mk hd args =>
        simp only [hsp] at h
        cases hd with
        | const hdNm us =>
          simp only at h
          cases hbad : (!cNameEq hdNm sm.structNm || !Nat.beq args.length sm.numParams) with
          | true => simp [hbad] at h
          | false =>
            simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
            cases hind : cEnvFind? env sm.structNm with
            | none => simp [hind] at h
            | some indCe =>
              simp only [hind] at h
              cases hlu : Nat.beq us.length indCe.levelParams.length with
              | false => simp [hlu] at h
              | true =>
                simp only [hlu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                generalize hinst : cInstantiateRevList (mkPriorProjsRevAux sNm s idx 0 [] ++ args.reverse)
                    (cSubstLevelExpr indCe.levelParams us fieldTy) = instTy at h
                cases hlb : cHasLooseBVars instTy with
                | true => simp [hlb] at h
                | false =>
                  simp only [hlb, Bool.false_eq_true, ↓reduceIte] at h
                  cases hsSort : cInferTypeV2 env lctx cfg nextFv f sTy with
                  | none => simp [hsSort] at h
                  | some sSortTy =>
                    simp only [hsSort] at h
                    cases hsw : cWhnfV2 env lctx cfg f sSortTy with
                    | sort su =>
                      simp only [hsw] at h
                      cases hfSort : cInferTypeV2 env lctx cfg nextFv f instTy with
                      | none => simp [hfSort] at h
                      | some fSortTy =>
                        simp only [hfSort] at h
                        cases hfw : cWhnfV2 env lctx cfg f fSortTy with
                        | sort fu =>
                          simp only [hfw] at h
                          cases hok : (!isPropSort (cLevelNorm 16 su) || isPropSort (cLevelNorm 16 fu)) with
                          | false => simp [hok] at h
                          | true =>
                            simp only [hok, ↓reduceIte, Option.some.injEq] at h
                            subst h
                            refine ⟨sSortTy, su, fSortTy, fu, rfl, hsw, hfSort, hfw, ?_⟩
                            intro hsProp
                            rw [hsProp, Bool.not_true, Bool.false_or] at hok
                            exact hok
                        | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _
                        | forallE _ _ _ _ | letE _ _ _ _ _ | natLit _ | proj _ _ _ => simp [hfw] at h
                    | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _
                    | forallE _ _ _ _ | letE _ _ _ _ _ | natLit _ | proj _ _ _ => simp [hsw] at h
        | bvar _ | fvar _ | sort _ | app _ _ | lam _ _ _ _
        | forallE _ _ _ _ | letE _ _ _ _ _ | natLit _ | proj _ _ _ => simp at h

/-- **P0-1 Typing Soundness (`.proj`):** verifies scrutinee `s` has struct type `sNm` with exact
    parameter count & level arity, valid field index, AND enforces the fail-closed `Prop`
    large-elimination guard! -/
theorem cInferTypeV2_proj_sound {env : CEnv} {lctx : List CLocalDecl} {cfg : CMetaConfig}
    {nextFv f idx : Nat} {sNm : CName} {s resTy : CExpr}
    (h : cInferTypeV2 env lctx cfg nextFv (f + 2) (.proj sNm idx s) = some resTy) :
    ∃ sTy sm fn fieldTy hdNm us args indCe,
      cInferTypeV2 env lctx cfg nextFv (f + 1) s = some sTy ∧
      cEnvFindStruct? env sNm = some sm ∧
      listGetOpt sm.fields idx = some (fn, fieldTy) ∧
      cAppSpine (cWhnfV2 env lctx cfg f sTy) = (.const hdNm us, args) ∧
      hdNm = sm.structNm ∧
      args.length = sm.numParams ∧
      cEnvFind? env sm.structNm = some indCe ∧
      us.length = indCe.levelParams.length ∧
      (∃ sSortTy su fSortTy fu,
        cInferTypeV2 env lctx cfg nextFv f sTy = some sSortTy ∧
        cWhnfV2 env lctx cfg f sSortTy = .sort su ∧
        cInferTypeV2 env lctx cfg nextFv f resTy = some fSortTy ∧
        cWhnfV2 env lctx cfg f fSortTy = .sort fu ∧
        (isPropSort (cLevelNorm 16 su) = true → isPropSort (cLevelNorm 16 fu) = true)) := by
  unfold cInferTypeV2 at h
  cases hs : cInferTypeV2 env lctx cfg nextFv (f + 1) s with
  | none => simp [hs] at h
  | some sTy =>
    simp only [hs] at h
    have hpropGuard := cProjFieldType_blocks_prop_large_elim h
    unfold cProjFieldType at h
    cases hsm : cEnvFindStruct? env sNm with
    | none => simp [hsm] at h
    | some sm =>
      simp only [hsm] at h
      cases hfld : listGetOpt sm.fields idx with
      | none => simp [hfld] at h
      | some p =>
        rcases p with ⟨fn, fieldTy⟩
        simp only [hfld] at h
        cases hsp : cAppSpine (cWhnfV2 env lctx cfg f sTy) with
        | mk hd args =>
          simp only [hsp] at h
          cases hd with
          | const hdNm us =>
            simp only at h
            cases hbad : (!cNameEq hdNm sm.structNm || !Nat.beq args.length sm.numParams) with
            | true => simp [hbad] at h
            | false =>
              simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false', cNameEq_iff_eq, Nat.beq_eq] at hbad
              cases hind : cEnvFind? env sm.structNm with
              | none => simp [hind] at h
              | some indCe =>
                simp only [hind] at h
                cases hlu : Nat.beq us.length indCe.levelParams.length with
                | false => simp [hlu] at h
                | true =>
                  exact ⟨sTy, sm, fn, fieldTy, hdNm, us, args, indCe,
                    rfl, rfl, hfld, hsp, hbad.1, hbad.2, hind, Nat.eq_of_beq_eq_true hlu, hpropGuard⟩
          | bvar _ | fvar _ | sort _ | app _ _ | lam _ _ _ _
          | forallE _ _ _ _ | letE _ _ _ _ _ | natLit _ | proj _ _ _ => simp at h

/-- **Re-audit P0-1 Struct Elaborator Soundness (`elabStructFieldsAux_prop_requires_prop_fields`):**
    every field elaborated into a `Prop`-sorted structure MUST have a `Prop` sort! -/
theorem elabStructFieldsAux_prop_requires_prop_fields {cfg : CMetaConfig} {fullNm : CName}
    {indSort : CLevel} {curEnv : CEnv} {fd : SFieldDecl} {rest : List SFieldDecl}
    {lctx : List CLocalDecl} {nextFv : Nat} {revFvs : List Nat}
    {revSm : List (List Nat × CExpr)} {revB : List (CName × Nat × Nat × CExpr)}
    {res : List (List Nat × CExpr) × List (CName × Nat × Nat × CExpr)}
    (hProp : isPropSort indSort = true)
    (h : elabStructFieldsAux cfg fullNm indSort curEnv (fd :: rest) lctx nextFv revFvs revSm revB = some res) :
    ∃ fTy fLvl,
      elabSTerm curEnv lctx cfg nextFv 64 fd.ty none = some fTy ∧
      inferSortLvl? curEnv lctx cfg nextFv fTy = some fLvl ∧
      isPropSort fLvl = true := by
  unfold elabStructFieldsAux at h
  cases he : elabSTerm curEnv lctx cfg nextFv 64 fd.ty none with
  | none => simp [he] at h
  | some fTy =>
    simp only [he] at h
    cases hban : (cExprMentionsBannedAxiom fTy || cExprMentionsConst fullNm fTy) with
    | true => simp [hban] at h
    | false =>
      simp only [hban, Bool.false_eq_true, ↓reduceIte] at h
      cases hlvl : inferSortLvl? curEnv lctx cfg nextFv fTy with
      | none => simp [hlvl] at h
      | some fLvl =>
        simp only [hlvl, hProp, Bool.true_and] at h
        cases hfp : isPropSort fLvl with
        | false => simp [hfp] at h
        | true => exact ⟨fTy, fLvl, rfl, hlvl, hfp⟩

/-- **v3 Re-audit P0-1 Non-Self-Reference Soundness (`elabStructFieldsAux_no_self_ref`):**
    structures CANNOT be recursive — every elaborated structure field satisfies
    `cExprMentionsConst fullNm fTy = false`, closing negative-recursive
    `structure Bad : Prop/Type where h : Bad -> 0 = 1`! -/
theorem elabStructFieldsAux_no_self_ref {cfg : CMetaConfig} {fullNm : CName}
    {indSort : CLevel} {curEnv : CEnv} {fd : SFieldDecl} {rest : List SFieldDecl}
    {lctx : List CLocalDecl} {nextFv : Nat} {revFvs : List Nat}
    {revSm : List (List Nat × CExpr)} {revB : List (CName × Nat × Nat × CExpr)}
    {res : List (List Nat × CExpr) × List (CName × Nat × Nat × CExpr)}
    (h : elabStructFieldsAux cfg fullNm indSort curEnv (fd :: rest) lctx nextFv revFvs revSm revB = some res) :
    ∃ fTy,
      elabSTerm curEnv lctx cfg nextFv 64 fd.ty none = some fTy ∧
      cExprMentionsBannedAxiom fTy = false ∧
      cExprMentionsConst fullNm fTy = false := by
  unfold elabStructFieldsAux at h
  cases he : elabSTerm curEnv lctx cfg nextFv 64 fd.ty none with
  | none => simp [he] at h
  | some fTy =>
    simp only [he] at h
    cases hban : (cExprMentionsBannedAxiom fTy || cExprMentionsConst fullNm fTy) with
    | true => simp [hban] at h
    | false =>
      simp only [Bool.or_eq_false_iff] at hban
      exact ⟨fTy, rfl, hban.1, hban.2⟩

/-- **Re-audit P0-2 Soundness (`cInferTypeV2_natLit_requires_canonical_nat`):**
    `.natLit n` typechecks ONLY when `env` defines the exact canonical prelude
    `Nat : Type 0` (`.induct 0 [Nat.zero, Nat.succ]`), `Nat.zero`, and `Nat.succ`! -/
theorem cInferTypeV2_natLit_requires_canonical_nat {env : CEnv} {lctx : List CLocalDecl}
    {cfg : CMetaConfig} {nextFv f n : Nat} {ty : CExpr}
    (h : cInferTypeV2 env lctx cfg nextFv (f + 1) (.natLit n) = some ty) :
    hasCanonicalNatCtors env = true ∧
    (∃ ce, cEnvFind? env (mkCSimple bNat) = some ce ∧
      isExactConstEntryMatch ce preludeNatEntry = true) ∧
    ty = .const (mkCSimple bNat) [] := by
  unfold cInferTypeV2 at h
  cases hcan : hasCanonicalNatCtors env with
  | false => simp [hcan] at h
  | true =>
    simp only [hcan, ↓reduceIte, Option.some.injEq] at h
    have hnat : hasCanonicalNatType env = true := by
      unfold hasCanonicalNatCtors at hcan
      simp only [Bool.and_eq_true] at hcan
      exact hcan.1.1
    unfold hasCanonicalNatType at hnat
    cases hfind : cEnvFind? env (mkCSimple bNat) with
    | none => simp [hfind] at hnat
    | some ce =>
      simp only [hfind] at hnat
      exact ⟨rfl, ⟨ce, rfl, hnat⟩, h.symm⟩

/-- **Re-audit P0-2 Negative Control (`cInferTypeV2_natLit_rejects_prop_nat`):**
    if a user defines `inductive Nat : Prop where` (with `seedPrelude = false`), `.natLit n`
    is UNCONDITIONALLY rejected (`none`)! -/
theorem cInferTypeV2_natLit_rejects_prop_nat {env : CEnv} {lctx : List CLocalDecl}
    {cfg : CMetaConfig} {nextFv f n : Nat} {ce : CConstEntry}
    (hfind : cEnvFind? env (mkCSimple bNat) = some ce)
    (hprop : ce.type = .sort .zero) :
    cInferTypeV2 env lctx cfg nextFv (f + 1) (.natLit n) = none := by
  cases h : cInferTypeV2 env lctx cfg nextFv (f + 1) (.natLit n) with
  | none => rfl
  | some ty =>
    have ⟨_, ⟨ce', hfind', hmatch⟩, _⟩ := cInferTypeV2_natLit_requires_canonical_nat h
    rw [hfind, Option.some.injEq] at hfind'; subst hfind'
    unfold isExactConstEntryMatch preludeNatEntry at hmatch
    rw [hprop] at hmatch
    simp only [cExprEq, Bool.and_eq_true] at hmatch
    have hbad : cLevelEq (cLevelNorm 16 .zero) (cLevelNorm 16 (.succ .zero)) = false := by decide
    rw [hbad] at hmatch
    cases hmatch.1.2

/-- **Re-audit P1-4 Predicativity Check:** `Sort 2` (`Type 1`) is NOT `≤ Sort 1` (`Type 0`),
    blocking `inductive Bad : Type where | mk : Type -> Bad`! -/
theorem cLevelLe_impredicative_type_false :
    cLevelLe (.succ (.succ .zero)) (.succ .zero) = false := by decide

/-- **Re-audit P1-1 Real Binding Pin:** `pinnedPairedBindingDigest` equals the exact `B2M16`
    digest of canonical empty `Ix.IxonV6.RoleTableV6` (`{ bound := #[], evidence := #[] }`). -/
theorem pinnedPairedBindingDigest_eq_empty_roleTableV6 :
    ∃ rtBytes : ByteArray,
      Ix.IxonV6.RoleTableV6.RoleTableV6.encode
        { version := Ix.IxonV6.RoleTableV6.wireVersion, bound := #[], evidence := #[] } = .ok rtBytes ∧
      pinnedPairedBindingDigest = (AddressV1.b2m16Pure rtBytes).hash := by
  refine ⟨listNatToByteArray emptyRoleTableV6Bytes, ?_, rfl⟩
  unfold Ix.IxonV6.RoleTableV6.RoleTableV6.encode Ix.IxonV6.RoleTableV6.RoleTableV6.wireWF
  simp [Ix.IxonV6.RoleTableV6.RoleTableV6.idxStrictlyAscending,
    Ix.IxonV6.RoleTableV6.wireVersion, Ix.IxVersion.validateProduction,
    Ix.IxVersion.current, Ix.IxVersion.MAJOR_DEV, Ix.IxVersion.MAJOR_CURRENT,
    Ix.IxVersion.MINOR_CURRENT, Ix.IxonV6.RoleTableV6.TAG_BYTE_0, Ix.IxonV6.RoleTableV6.TAG_BYTE_1,
    Ixon.runPut, Ixon.putU8, Ixon.putTagN0, Ixon.putTagNAt,
    Ixon.tagNEndAt1, Ixon.tagNHeaderAt,
    listNatToByteArray, listNatToByteArrayAux, emptyRoleTableV6Bytes,
    StateT.bind, StateT.pure, StateT.run, Bind.bind, Pure.pure, Except.pure, Except.isOk]
  rfl

-- Re-audit P1-1: compile-time cross-check confirming `pinnedSpecBytesB2M16` equals the exact
-- 64-byte `B2M16(Ix.SpecDigest.specBytes)` (18,338 B; distinct from 32-byte BLAKE3
-- `Ix.SpecDigest.specDigest`). Fails build if `Ix.SpecDigest.specBytes` drifts!
#guard match Ix.SpecDigest.specBytes with
  | .ok ba => ba.size == 18338 &&
      pinnedSpecBytesB2M16 == (AddressV1.b2m16Pure ba).hash.data.toList.map UInt8.toNat
  | .error _ => false

/-- **P0-2 & P0-3 Tier-1 Witness Soundness (`elabWitnessedDecl_sound`):**
    Whenever `elabWitnessedDecl` accepts a Tier-1 witnessed theorem, it guarantees:
    1. `sDeclKindForbidsWitness d.kind = false`, anti-smuggling passed, `finalType : Prop`,
    2. **Kernel typecheck of `w.proofTerm`:** `∃ witTy, cInferTypeV2 env [] declCfg 1 64 w.proofTerm = some witTy ∧ cIsDefEqV2 env [] declCfg 1 48 witTy finalType = true`,
    3. **Non-shadowing:** `cEnvFind? env (mkCSimple d.name) = none`! -/
theorem elabWitnessedDecl_sound {declCfg : CMetaConfig} {env env1 : CEnv} {d : SDecl}
    {w : TheoremProofWitnessCore} {consumed consumed1 : List CName}
    (h : elabWitnessedDecl declCfg env d w consumed = some (env1, consumed1)) :
    sDeclKindForbidsWitness d.kind = false ∧
    cEnvFind? env (mkCSimple d.name) = none ∧
    ∃ retTyS bodyS lctx nextFv bInfo retTyE witTy,
      d.retType? = some retTyS ∧
      d.body? = some bodyS ∧
      checkSTermNoSmuggling bodyS = true ∧
      checkToksNoSmuggling d.whereToks = true ∧
      elabBindersAux env declCfg d.binders [] 1 [] = some (lctx, nextFv, bInfo) ∧
      elabSTerm env lctx declCfg nextFv 64 retTyS none = some retTyE ∧
      let finalType := wrapForalls bInfo retTyE
      cIsPropTypeV2 env [] declCfg 1 48 finalType = true ∧
      cInferTypeV2 env [] declCfg 1 64 w.proofTerm = some witTy ∧
      cIsDefEqV2 env [] declCfg 1 48 witTy finalType = true := by
  unfold elabWitnessedDecl at h
  cases hforb : sDeclKindForbidsWitness d.kind with
  | true => simp [hforb] at h
  | false =>
    simp only [hforb, Bool.false_eq_true, ↓reduceIte] at h
    cases hret : d.retType? with
    | none => simp [hret] at h
    | some retTyS =>
      cases hbod : d.body? with
      | none => simp [hret, hbod] at h
      | some bodyS =>
        simp only [hret, hbod] at h
        cases hsmug : (!checkSTermNoSmuggling bodyS || !checkToksNoSmuggling d.whereToks) with
        | true => simp [hsmug] at h
        | false =>
          simp only [hsmug, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hsmug
          cases hbin : elabBindersAux env declCfg d.binders [] 1 [] with
          | none => simp [hbin] at h
          | some pb =>
            rcases pb with ⟨lctx, nextFv, bInfo⟩
            simp only [hbin] at h
            cases hrt : elabSTerm env lctx declCfg nextFv 64 retTyS none with
            | none => simp [hrt] at h
            | some retTyE =>
              simp only [hrt] at h
              let finalType := wrapForalls bInfo retTyE
              cases hcl : (cHasLooseBVars finalType || cHasFVar finalType) with
              | true => simp [hcl, finalType] at h
              | false =>
                simp only [hcl, Bool.false_eq_true, ↓reduceIte, finalType] at h
                cases hprop : cIsPropTypeV2 env [] declCfg 1 48 finalType with
                | false => simp [hprop, finalType] at h
                | true =>
                  simp only [hprop, Bool.not_true, Bool.false_eq_true, ↓reduceIte, finalType] at h
                  cases hlp : w.levelParams.isEmpty with
                  | false => simp [hlp] at h
                  | true =>
                    simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    cases hban : (cExprMentionsBannedAxiom finalType || cExprMentionsBannedAxiom w.proofTerm) with
                    | true => simp [hban, finalType] at h
                    | false =>
                      simp only [hban, Bool.false_eq_true, ↓reduceIte, finalType] at h
                      cases hinf : cInferTypeV2 env [] declCfg 1 64 w.proofTerm with
                      | none => simp [hinf] at h
                      | some witTy =>
                        simp only [hinf] at h
                        cases hde : cIsDefEqV2 env [] declCfg 1 48 witTy finalType with
                        | false => simp [hde, finalType] at h
                        | true =>
                          simp only [hde, Bool.not_true, Bool.false_eq_true, ↓reduceIte, finalType] at h
                          unfold cEnvAdd? at h
                          cases hfind : cEnvFind? env (mkCSimple d.name) with
                          | some _ => simp [hfind] at h
                          | none =>
                            exact ⟨rfl, rfl, retTyS, bodyS, lctx, nextFv, bInfo, retTyE, witTy,
                              rfl, rfl, hsmug.1, hsmug.2, rfl, hrt, hprop, rfl, hde⟩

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
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases cEnvFind? env (mkCSimple d.name)
    · simp [hfind, elabWitnessedDecl, hforb]
    · rfl
  · rfl

theorem elabOneDecl_rejects_proofWitness_on_def
    {cfg : CMetaConfig} {ws : List TheoremProofWitnessCore} {env : CEnv}
    {d : SDecl} {consumed : List CName} {w : TheoremProofWitnessCore}
    (hfind : findWitnessByName? (mkCSimple d.name) ws = some w)
    (hdef : d.kind = .defn) :
    elabOneDecl cfg (some ws) env d consumed = none :=
  elabOneDecl_rejects_proofWitness_on_non_prop hfind (by rw [hdef]; rfl)

/-- **P0-3 Fail-Closed Negative Control:** ALL user `axiom` declarations (`axiom myFalse : False`)
    are UNCONDITIONALLY REJECTED by `elabOneDecl`! -/
theorem elabOneDecl_rejects_axiom
    {cfg : CMetaConfig} {wb? : Option (List TheoremProofWitnessCore)} {env : CEnv}
    {d : SDecl} {consumed : List CName}
    (hax : d.kind = .axio) :
    elabOneDecl cfg wb? env d consumed = none := by
  unfold elabOneDecl
  cases (d.isUnsafe || d.isPartial)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases cEnvFind? env (mkCSimple d.name)
    · cases wb? with
      | none => simp [hax]
      | some ws =>
        cases hfw : findWitnessByName? (mkCSimple d.name) ws with
        | none => simp [hfw, hax]
        | some w => simp [hfw, elabWitnessedDecl, sDeclKindForbidsWitness, hax]
    · rfl
  · rfl

/-- **P0-3 Fail-Closed Negative Control:** Duplicate / shadowing declaration names
    (e.g., `def True : Prop := False`) are UNCONDITIONALLY REJECTED by `elabOneDecl`! -/
theorem elabOneDecl_rejects_duplicate_name
    {cfg : CMetaConfig} {wb? : Option (List TheoremProofWitnessCore)} {env : CEnv}
    {d : SDecl} {consumed : List CName} {prev : CConstEntry}
    (hdup : cEnvFind? env (mkCSimple d.name) = some prev) :
    elabOneDecl cfg wb? env d consumed = none := by
  unfold elabOneDecl
  cases (d.isUnsafe || d.isPartial) <;> simp [hdup]

/-- **P0-3 & P1-4 `MetaIr` `0x08` Soundness (`metaIrAddDecl_sound`):**
    Any declaration installed by `MetaIr` `0x08` MUST have boolean `isThmByte ∈ {0, 1}`,
    no shadowing (`cEnvFind? env nm = none`), `tyE : Sort tyLvl` (with `tyLvl = .zero` for theorems),
    and verified `valE : tyE`! -/
theorem metaIrAddDecl_sound {cfg : CMetaConfig} {env env1 : CEnv}
    {isThmByte : Nat} {nm : CName} {tyE valE : CExpr}
    (h : metaIrAddDecl cfg env isThmByte nm tyE valE = some env1) :
    (isThmByte = 0 ∨ isThmByte = 1) ∧
    cEnvFind? env nm = none ∧
    ∃ tyLvl vTy,
      inferSortLvl? env [] cfg 1 tyE = some tyLvl ∧
      (isThmByte = 1 → tyLvl = .zero) ∧
      cInferTypeV2 env [] cfg 1 64 valE = some vTy ∧
      cIsDefEqV2 env [] cfg 1 48 vTy tyE = true := by
  unfold metaIrAddDecl at h
  cases hbool : (Nat.beq isThmByte 0 || Nat.beq isThmByte 1) with
  | false => simp [hbool] at h
  | true =>
    simp only [hbool, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have h01 : isThmByte = 0 ∨ isThmByte = 1 := by
      simpa [Bool.or_eq_true, Nat.beq_eq] using hbool
    cases hbad : (isBannedCAxiomName nm || cExprMentionsBannedAxiom tyE ||
                  cExprMentionsBannedAxiom valE || cHasLooseBVars tyE ||
                  cHasLooseBVars valE || cHasFVar tyE || cHasFVar valE) with
    | true => simp [hbad] at h
    | false =>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      cases hsort : inferSortLvl? env [] cfg 1 tyE with
      | none => simp [hsort] at h
      | some tyLvl =>
        simp only [hsort] at h
        rcases h01 with rfl | rfl
        · simp only [show Nat.beq 0 1 = false from rfl, Bool.false_eq_true, ↓reduceIte,
            Bool.not_true] at h
          cases hinf : cInferTypeV2 env [] cfg 1 64 valE with
          | none => simp [hinf] at h
          | some vTy =>
            simp only [hinf] at h
            cases hde : cIsDefEqV2 env [] cfg 1 48 vTy tyE with
            | false => simp [hde] at h
            | true =>
              simp only [hde, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              unfold cEnvAdd? at h
              cases hfind : cEnvFind? env nm with
              | some _ => simp [hfind] at h
              | none =>
                exact ⟨Or.inl rfl, rfl, tyLvl, vTy, rfl, (fun h1 => by omega), rfl, hde⟩
        · cases tyLvl with
          | succ _ | max _ _ | imax _ _ | param _ => simp at h
          | zero =>
            simp only [show Nat.beq 1 1 = true from rfl, ↓reduceIte, Bool.not_true,
              Bool.false_eq_true] at h
            cases hinf : cInferTypeV2 env [] cfg 1 64 valE with
            | none => simp [hinf] at h
            | some vTy =>
              simp only [hinf] at h
              cases hde : cIsDefEqV2 env [] cfg 1 48 vTy tyE with
              | false => simp [hde] at h
              | true =>
                simp only [hde, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                unfold cEnvAdd? at h
                cases hfind : cEnvFind? env nm with
                | some _ => simp [hfind] at h
                | none =>
                  exact ⟨Or.inr rfl, rfl, .zero, vTy, rfl, (fun _ => rfl), rfl, hde⟩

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

private theorem readExactBytesAux_eq_extract (buf : ByteArray) (r i : Nat) (h : i + r ≤ buf.size) :
    readExactBytesAux buf r i ByteArray.empty = buf.extract i (i + r) := by
  apply ByteArray.ext
  apply Array.ext'
  have h1 := readExactBytesAux_toList buf r i ByteArray.empty h
  have hemp : ByteArray.empty.data.toList = [] := rfl
  rw [hemp, List.nil_append] at h1
  rw [h1]
  have hexSz : (buf.extract i (i + r)).size = r := by
    rw [ByteArray.size_extract]; omega
  have h2 : (buf.extract i (i + r)).data.toList = (buf.data.toList.drop i).take r := by
    have hsz : (buf.extract i (i + r)).data.toList.length = ((buf.data.toList.drop i).take r).length := by
      rw [Array.length_toList, List.length_take, List.length_drop, Array.length_toList]
      change (buf.extract i (i + r)).size = min r (buf.size - i)
      rw [hexSz]; omega
    apply List.ext_getElem hsz
    intro k hk1 hk2
    have hkLt : k < r := by
      have : (buf.extract i (i + r)).data.toList.length = r := by
        rw [Array.length_toList]; exact hexSz
      omega
    have hkExt : k < (buf.extract i (i + r)).size := by omega
    rw [List.getElem_take, List.getElem_drop]
    change (buf.extract i (i + r))[k]'hkExt = buf[i + k]'(by omega)
    rw [ByteArray.getElem_extract]
  exact h2.symm

private theorem getM_bind_ok {α β : Type} {m : Ixon.GetM α} {f : α → Ixon.GetM β}
    {s s1 : Ixon.GetState} {a : α}
    (h : m s = EStateM.Result.ok a s1) :
    (m >>= f) s = f a s1 := by
  simp only [Bind.bind, EStateM.bind, h]

private theorem getM_bind_trans {α β : Type} {m : Ixon.GetM α} {f : α → Ixon.GetM β}
    {s s1 : Ixon.GetState} {a : α} {r : EStateM.Result String Ixon.GetState β}
    (hm : m s = EStateM.Result.ok a s1) (hf : f a s1 = r) :
    (m >>= f) s = r := by
  rw [getM_bind_ok hm]; exact hf

private theorem getU8_step (bytes : ByteArray) (idx : Nat) (h : idx < bytes.size) :
    Ixon.getU8 ({ bytes, idx } : Ixon.GetState) =
      EStateM.Result.ok (bytes[idx]!) ({ bytes, idx := idx + 1 } : Ixon.GetState) := by
  unfold Ixon.getU8
  refine getM_bind_trans (show (MonadState.get : Ixon.GetM Ixon.GetState) { bytes, idx } =
    EStateM.Result.ok { bytes, idx } { bytes, idx } from rfl) ?_
  simp only [h, ↓reduceIte]
  rfl

private theorem getBytes_step (bytes : ByteArray) (idx n : Nat) (h : idx + n ≤ bytes.size) :
    Ixon.getBytes n ({ bytes, idx } : Ixon.GetState) =
      EStateM.Result.ok (bytes.extract idx (idx + n)) ({ bytes, idx := idx + n } : Ixon.GetState) := by
  unfold Ixon.getBytes
  refine getM_bind_trans (show (MonadState.get : Ixon.GetM Ixon.GetState) { bytes, idx } =
    EStateM.Result.ok { bytes, idx } { bytes, idx } from rfl) ?_
  simp only [h, ↓reduceIte]
  rfl

private theorem getTagN_small_step (bytes : ByteArray) (idx flagBits : Nat) (b : UInt8)
    (h : idx < bytes.size) (hb : bytes[idx]! = b)
    (hsmall : b.toNat % 2 ^ (8 - flagBits) < 2 ^ (8 - flagBits - 1)) :
    Ixon.getTagN flagBits ({ bytes, idx } : Ixon.GetState) =
      EStateM.Result.ok
        (Ixon.TagN.mk (b.toNat / 2 ^ (8 - flagBits)).toUInt8 (b.toNat % 2 ^ (8 - flagBits)).toUInt64)
        ({ bytes, idx := idx + 1 } : Ixon.GetState) := by
  unfold Ixon.getTagN
  refine getM_bind_trans (getU8_step bytes idx h) ?_
  rw [hb]
  simp only [hsmall, ↓reduceIte]
  rfl

private theorem claimV1_de_paired_ok {targetBytes expSpec expBind outAddr : ByteArray} {kind : Nat}
    (hsz : targetBytes.size = 198)
    (hkind : (kind = 2 ∧ baGetNat targetBytes 0 = 0xE5) ∨
             (kind = 3 ∧ baGetNat targetBytes 0 = 0xE4))
    (hmaj : baGetNat targetBytes 1 = 0x00)
    (hmin : baGetNat targetBytes 2 = 0x06)
    (hval : baGetNat targetBytes 3 = 0x03)
    (hax : baGetNat targetBytes 132 = 0x00)
    (hasm : baGetNat targetBytes 197 = 0x00)
    (hspec : readExactBytesAux targetBytes 64 4 ByteArray.empty = expSpec)
    (hbind : readExactBytesAux targetBytes 64 68 ByteArray.empty = expBind)
    (hlink : readExactBytesAux targetBytes 64 133 ByteArray.empty = outAddr) :
    let ctx : ClaimContextV1 := {
      spec := ⟨expSpec⟩, binding := ⟨expBind⟩, axioms := none,
      bindingAssumed := false, literalClass := false }
    Ix.ClaimV1.de targetBytes none =
      .ok (if kind = 2 then .checkEnv ctx ⟨outAddr⟩ none else .check ctx ⟨outAddr⟩ none) := by
  intro ctx
  have hget : ∀ k (hk : k < targetBytes.size),
      targetBytes[k]! = UInt8.ofNat (baGetNat targetBytes k) := by
    intro k hk
    have hpos : targetBytes[k]! = targetBytes[k]'hk := getElem!_pos targetBytes k hk
    rw [hpos]; unfold baGetNat; simp only [hk, ↓reduceDIte]
    exact UInt8.ofNat_toNat.symm
  have hb1 : targetBytes[1]! = 0x00 := by rw [hget 1 (by omega), hmaj]; rfl
  have hb2 : targetBytes[2]! = 0x06 := by rw [hget 2 (by omega), hmin]; rfl
  have hb3 : targetBytes[3]! = 0x03 := by rw [hget 3 (by omega), hval]; rfl
  have hb132 : targetBytes[132]! = 0x00 := by rw [hget 132 (by omega), hax]; rfl
  have hb197 : targetBytes[197]! = 0x00 := by rw [hget 197 (by omega), hasm]; rfl
  have hver : targetBytes.extract 1 3 = ByteArray.mk #[0x00, 0x06] := by
    have hexSz : (targetBytes.extract 1 3).size = 2 := by rw [ByteArray.size_extract]; omega
    apply ByteArray.ext; apply Array.ext
    · exact hexSz
    · intro i hi1 hi2
      have hiExt : i < (targetBytes.extract 1 3).size := hi1
      have hi : i = 0 ∨ i = 1 := by simp at hi2; omega
      rcases hi with rfl | rfl
      · change (targetBytes.extract 1 3)[0]'hiExt = 0x00
        rw [ByteArray.getElem_extract]
        have h1 : targetBytes[1]'(by omega) = targetBytes[1]! := (getElem!_pos targetBytes 1 (by omega)).symm
        rw [h1, hb1]
      · change (targetBytes.extract 1 3)[1]'hiExt = 0x06
        rw [ByteArray.getElem_extract]
        have h2 : targetBytes[2]'(by omega) = targetBytes[2]! := (getElem!_pos targetBytes 2 (by omega)).symm
        rw [h2, hb2]
  have he4 : targetBytes.extract 4 68 = expSpec := by
    rw [← hspec]; exact (readExactBytesAux_eq_extract targetBytes 64 4 (by omega)).symm
  have he68 : targetBytes.extract 68 132 = expBind := by
    rw [← hbind]; exact (readExactBytesAux_eq_extract targetBytes 64 68 (by omega)).symm
  have he133 : targetBytes.extract 133 197 = outAddr := by
    rw [← hlink]; exact (readExactBytesAux_eq_extract targetBytes 64 133 (by omega)).symm
  have hscope : ∀ (v : UInt64), (v = 5 ∨ v = 4) →
      Ix.ClaimV1.getScopeV1 v none ({ bytes := targetBytes, idx := 1 } : Ixon.GetState) =
        EStateM.Result.ok (⟨0x00, 0x06⟩, 0x03) ({ bytes := targetBytes, idx := 4 } : Ixon.GetState) := by
    intro v hv
    have hg2 := getBytes_step targetBytes 1 2 (by omega)
    rw [hver] at hg2
    have hg3 := getTagN_small_step targetBytes 3 0 0x03 (by omega) hb3 (by decide)
    have htag0 : (Ixon.getTagN 0 >>= fun t => pure t.value) ({ bytes := targetBytes, idx := 3 } : Ixon.GetState) =
        EStateM.Result.ok (3 : UInt64) ({ bytes := targetBytes, idx := 4 } : Ixon.GetState) := by
      refine getM_bind_trans hg3 rfl
    unfold Ix.ClaimV1.getScopeV1
    refine getM_bind_trans hg2 ?_
    dsimp only
    have hof : Ix.IxVersion.ofBytesAt? (ByteArray.mk #[0x00, 0x06]) 0 = .ok ⟨0x00, 0x06⟩ := rfl
    have hvp : Ix.IxVersion.validateProduction ⟨0x00, 0x06⟩ = .ok ⟨0x00, 0x06⟩ := rfl
    rw [hof]; dsimp only
    refine getM_bind_trans (show (pure ⟨0x00, 0x06⟩ : Ixon.GetM Ix.IxVersion) { bytes := targetBytes, idx := 3 } =
      EStateM.Result.ok ⟨0x00, 0x06⟩ { bytes := targetBytes, idx := 3 } from rfl) ?_
    rw [hvp]; dsimp only
    refine getM_bind_trans (show (pure ⟨0x00, 0x06⟩ : Ixon.GetM Ix.IxVersion) { bytes := targetBytes, idx := 3 } =
      EStateM.Result.ok ⟨0x00, 0x06⟩ { bytes := targetBytes, idx := 3 } from rfl) ?_
    refine getM_bind_trans htag0 ?_
    rcases hv with rfl | rfl <;> rfl
  have hctx : Ix.ClaimV1.getContextV1 ({ bytes := targetBytes, idx := 4 } : Ixon.GetState) =
      EStateM.Result.ok { spec := ⟨expSpec⟩, binding := ⟨expBind⟩, axioms := none }
        ({ bytes := targetBytes, idx := 133 } : Ixon.GetState) := by
    have hg4 := getBytes_step targetBytes 4 64 (by omega)
    rw [he4] at hg4
    have hg68 := getBytes_step targetBytes 68 64 (by omega)
    rw [he68] at hg68
    have hg132 := getU8_step targetBytes 132 (by omega)
    rw [hb132] at hg132
    have ha4 : (Ixon.getBytes 64 >>= fun bs => pure (AddressV1.mk bs)) ({ bytes := targetBytes, idx := 4 } : Ixon.GetState) =
        EStateM.Result.ok (AddressV1.mk expSpec) ({ bytes := targetBytes, idx := 68 } : Ixon.GetState) :=
      getM_bind_trans hg4 rfl
    have ha68 : (Ixon.getBytes 64 >>= fun bs => pure (AddressV1.mk bs)) ({ bytes := targetBytes, idx := 68 } : Ixon.GetState) =
        EStateM.Result.ok (AddressV1.mk expBind) ({ bytes := targetBytes, idx := 132 } : Ixon.GetState) :=
      getM_bind_trans hg68 rfl
    unfold Ix.ClaimV1.getContextV1
    refine getM_bind_trans ha4 ?_
    refine getM_bind_trans ha68 ?_
    refine getM_bind_trans (a := (none : Option AddressV1)) (s1 := { bytes := targetBytes, idx := 133 }) ?_ rfl
    exact getM_bind_trans hg132 rfl
  have hg133 := getBytes_step targetBytes 133 64 (by omega)
  rw [he133] at hg133
  have ha133 : (Ixon.getBytes 64 >>= fun bs => pure (AddressV1.mk bs)) ({ bytes := targetBytes, idx := 133 } : Ixon.GetState) =
      EStateM.Result.ok (AddressV1.mk outAddr) ({ bytes := targetBytes, idx := 197 } : Ixon.GetState) :=
    getM_bind_trans hg133 rfl
  have hg197 := getU8_step targetBytes 197 (by omega)
  rw [hb197] at hg197
  rcases hkind with ⟨rfl, hb0n⟩ | ⟨rfl, hb0n⟩
  · have hb0 : targetBytes[0]! = 0xE5 := by rw [hget 0 (by omega), hb0n]; rfl
    have hg0 := getTagN_small_step targetBytes 0 4 0xE5 (by omega) hb0 (by decide)
    have hgetClaim : Ix.ClaimV1.get none ({ bytes := targetBytes, idx := 0 } : Ixon.GetState) =
        EStateM.Result.ok (.checkEnv ctx ⟨outAddr⟩ none)
          ({ bytes := targetBytes, idx := 198 } : Ixon.GetState) := by
      unfold Ix.ClaimV1.get
      refine getM_bind_trans hg0 ?_
      dsimp only
      refine getM_bind_trans (hscope 5 (Or.inl rfl)) ?_
      dsimp only
      refine getM_bind_trans hctx ?_
      refine getM_bind_trans ha133 ?_
      refine getM_bind_trans (a := (none : Option AddressV1)) (s1 := { bytes := targetBytes, idx := 198 }) ?_ rfl
      exact getM_bind_trans hg197 rfl
    unfold Ix.ClaimV1.de Ixon.runGetExact
    simp only [↓reduceIte, EStateM.run, hgetClaim, hsz]
  · have hb0 : targetBytes[0]! = 0xE4 := by rw [hget 0 (by omega), hb0n]; rfl
    have hg0 := getTagN_small_step targetBytes 0 4 0xE4 (by omega) hb0 (by decide)
    have hgetClaim : Ix.ClaimV1.get none ({ bytes := targetBytes, idx := 0 } : Ixon.GetState) =
        EStateM.Result.ok (.check ctx ⟨outAddr⟩ none)
          ({ bytes := targetBytes, idx := 198 } : Ixon.GetState) := by
      unfold Ix.ClaimV1.get
      refine getM_bind_trans hg0 ?_
      dsimp only
      refine getM_bind_trans (hscope 4 (Or.inr rfl)) ?_
      dsimp only
      refine getM_bind_trans hctx ?_
      refine getM_bind_trans ha133 ?_
      refine getM_bind_trans (a := (none : Option AddressV1)) (s1 := { bytes := targetBytes, idx := 198 }) ?_ rfl
      exact getM_bind_trans hg197 rfl
    unfold Ix.ClaimV1.de Ixon.runGetExact
    simp only [show (3 = 2) = False by decide, ↓reduceIte, EStateM.run, hgetClaim, hsz]

/-- Specification established by `validatePairedClaimV1Core` — including **EXACT `Ix.ClaimV1.de`
    wire decoding parity** (`P1-3`) AND exact `expectedSpec` / `expectedBinding` pinning (`P0-4`)! -/
def ValidatedPairedClaimV1Spec (ec : ElabClaimV2Core)
    (expectedSpec expectedBinding targetBytes : ByteArray) : Prop :=
  let ctx : ClaimContextV1 := {
    spec := ⟨expectedSpec⟩, binding := ⟨expectedBinding⟩, axioms := none,
    bindingAssumed := false, literalClass := false }
  targetBytes.size = 198 ∧
  expectedSpec.size = 64 ∧ isZeroAddr64 expectedSpec = false ∧
  expectedBinding.size = 64 ∧ isZeroAddr64 expectedBinding = false ∧
  ((ec.kind = 2 ∧ baGetNat targetBytes 0 = 0xE5) ∨
   (ec.kind = 3 ∧ baGetNat targetBytes 0 = 0xE4)) ∧
  baGetNat targetBytes 1 = 0x00 ∧
  baGetNat targetBytes 2 = 0x06 ∧
  baGetNat targetBytes 3 = 0x03 ∧
  baGetNat targetBytes 132 = 0x00 ∧
  baGetNat targetBytes 197 = 0x00 ∧
  readExactBytesAux targetBytes 64 4 ByteArray.empty = expectedSpec ∧
  readExactBytesAux targetBytes 64 68 ByteArray.empty = expectedBinding ∧
  readExactBytesAux targetBytes 64 133 ByteArray.empty = ec.outputAddr ∧
  Ix.ClaimV1.de targetBytes none =
    .ok (if ec.kind = 2 then .checkEnv ctx ⟨ec.outputAddr⟩ none else .check ctx ⟨ec.outputAddr⟩ none)

theorem validatePairedClaimV1Core_sound {ec : ElabClaimV2Core}
    {expectedSpec expectedBinding targetBytes : ByteArray}
    (h : validatePairedClaimV1Core ec expectedSpec expectedBinding targetBytes = true) :
    ValidatedPairedClaimV1Spec ec expectedSpec expectedBinding targetBytes := by
  unfold validatePairedClaimV1Core at h
  cases hsz : Nat.beq targetBytes.size 198 with
  | false => simp [hsz] at h
  | true =>
    simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hsp : (!Nat.beq expectedSpec.size 64 || isZeroAddr64 expectedSpec) with
    | true => simp [hsp] at h
    | false =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hsp
      cases hbd : (!Nat.beq expectedBinding.size 64 || isZeroAddr64 expectedBinding) with
      | true => simp [hbd] at h
      | false =>
        simp only [hbd, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hbd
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
            simp only [hopt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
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
            have hszEq := Nat.eq_of_beq_eq_true hsz
            have hspEq := baEq_sound h.1.1
            have hbdEq := baEq_sound h.1.2
            have hlkEq := baEq_sound h.2
            have hde := claimV1_de_paired_ok hszEq hkindTag hm1 hm2 hm3 hopt.1 hopt.2 hspEq hbdEq hlkEq
            exact ⟨hszEq, hsp.1, hsp.2, hbd.1, hbd.2, hkindTag, hm1, hm2, hm3,
              hopt.1, hopt.2, hspEq, hbdEq, hlkEq, hde⟩

/-- **Fail-Closed Negative Control:** conditional `ClaimV1` (`optAssumptions ≠ 0` at byte 197,
    or `bindingAssumed`/`literalClass` validator byte `≠ 3` at byte 3) is UNCONDITIONALLY REJECTED! -/
theorem validatePairedClaimV1Core_rejects_conditional_or_assumed
    {ec : ElabClaimV2Core} {expectedSpec expectedBinding targetBytes : ByteArray}
    (hbad : baGetNat targetBytes 3 ≠ 0x03 ∨ baGetNat targetBytes 197 ≠ 0x00) :
    validatePairedClaimV1Core ec expectedSpec expectedBinding targetBytes = false := by
  cases h : validatePairedClaimV1Core ec expectedSpec expectedBinding targetBytes with
  | false => rfl
  | true =>
    have hs := validatePairedClaimV1Core_sound h
    rcases hbad with hv | ha
    · exact absurd hs.2.2.2.2.2.2.2.2.1 hv
    · exact absurd hs.2.2.2.2.2.2.2.2.2.2.1 ha

/-- **P0-4 Fail-Closed Negative Control:** forged `spec` or `binding` digest in paired `ClaimV1`
    is UNCONDITIONALLY REJECTED! -/
theorem validatePairedClaimV1Core_rejects_forged_spec_or_binding
    {ec : ElabClaimV2Core} {expectedSpec expectedBinding targetBytes : ByteArray}
    (hbad : readExactBytesAux targetBytes 64 4 ByteArray.empty ≠ expectedSpec ∨
            readExactBytesAux targetBytes 64 68 ByteArray.empty ≠ expectedBinding) :
    validatePairedClaimV1Core ec expectedSpec expectedBinding targetBytes = false := by
  cases h : validatePairedClaimV1Core ec expectedSpec expectedBinding targetBytes with
  | false => rfl
  | true =>
    have hs := validatePairedClaimV1Core_sound h
    rcases hbad with hsNe | hbNe
    · exact absurd hs.2.2.2.2.2.2.2.2.2.2.2.1 hsNe
    · exact absurd hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hbNe

/-! ## Section 7: Post-Elab Defense 5, Strict Axiom Allowlist, Uniqueness & Private-Value/Struct Confinement -/

private theorem checkNoPriorConstName_sound (cs : Array CConstEntry) (nm : CName) :
    ∀ (k : Nat), k ≤ cs.size → checkNoPriorConstName cs nm k = true →
      ∀ j (hj : j < cs.size), j < k → (cs[j]'hj).name ≠ nm
  | 0, _, _, _, _, hlt => by omega
  | k + 1, hkLe, h, j, hj, hlt => by
    unfold checkNoPriorConstName at h
    have hk : k < cs.size := by omega
    simp only [hk, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases hjk : j = k
    · subst hjk
      intro heq
      have := (cNameEq_iff_eq _ _).mpr heq
      rw [h.1] at this; cases this
    · exact checkNoPriorConstName_sound cs nm k (by omega) h.2 j hj (by omega)

private theorem checkNoPriorStructName_sound (ss : Array CStructMeta) (nm : CName) :
    ∀ (k : Nat), k ≤ ss.size → checkNoPriorStructName ss nm k = true →
      ∀ j (hj : j < ss.size), j < k → (ss[j]'hj).structNm ≠ nm
  | 0, _, _, _, _, hlt => by omega
  | k + 1, hkLe, h, j, hj, hlt => by
    unfold checkNoPriorStructName at h
    have hk : k < ss.size := by omega
    simp only [hk, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases hjk : j = k
    · subst hjk
      intro heq
      have := (cNameEq_iff_eq _ _).mpr heq
      rw [h.1] at this; cases this
    · exact checkNoPriorStructName_sound ss nm k (by omega) h.2 j hj (by omega)

private theorem checkStructFieldsPost_sound (env : CEnv) (isPub : Bool) :
    ∀ (fs : List (List Nat × CExpr)),
      checkStructFieldsPost env isPub fs = true →
      ∀ f ∈ fs, cExprMentionsBannedAxiom f.2 = false ∧
        (isPub = true → cExprMentionsPrivate env f.2 = false)
  | [], _, _, hf => by cases hf
  | (_, fTy) :: rest, h, f, hf => by
    simp only [checkStructFieldsPost, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hf with rfl | hmem
    · refine ⟨h.1.1, ?_⟩
      intro hpub
      rcases h.1.2 with hnp | hpriv
      · rw [hpub] at hnp; cases hnp
      · exact hpriv
    · exact checkStructFieldsPost_sound env isPub rest h.2 f hmem

/-- Complete post-elaboration environment confinement specification (`P0-3`, `P0-4`). -/
def PostElabEnvSpec (env : CEnv) : Prop :=
  (∀ k (hk : k < env.consts.size),
    let ce := env.consts[k]'hk
    isBannedCAxiomName ce.name = false ∧
    (∀ j (hj : j < env.consts.size), j < k → (env.consts[j]'hj).name ≠ ce.name) ∧
    (ce.kind = .axio → isPreludeAxiomEntry ce = true) ∧
    cExprMentionsBannedAxiom ce.type = false ∧
    (ce.isPrivate = false → cExprMentionsPrivate env ce.type = false) ∧
    (∀ v, ce.value? = some v → cExprMentionsBannedAxiom v = false) ∧
    (∀ isRed h v, ce.kind = .defn isRed h → ce.isPrivate = false → ce.value? = some v →
      cExprMentionsPrivate env v = false)) ∧
  (∀ k (hk : k < env.structs.size),
    let sm := env.structs[k]'hk
    (∀ j (hj : j < env.structs.size), j < k → (env.structs[j]'hj).structNm ≠ sm.structNm) ∧
    ∃ sCe, cEnvFind? env sm.structNm = some sCe ∧
      ∀ f ∈ sm.fields, cExprMentionsBannedAxiom f.2 = false ∧
        (sCe.isPrivate = false → cExprMentionsPrivate env f.2 = false))

private theorem checkPostElabEnvAux_sound (env : CEnv) :
    ∀ (r i : Nat),
      checkPostElabEnvAux env r i = true →
      ∀ k (hk : k < env.consts.size), i ≤ k → k < i + r →
        let ce := env.consts[k]'hk
        isBannedCAxiomName ce.name = false ∧
        (∀ j (hj : j < env.consts.size), j < k → (env.consts[j]'hj).name ≠ ce.name) ∧
        (ce.kind = .axio → isPreludeAxiomEntry ce = true) ∧
        cExprMentionsBannedAxiom ce.type = false ∧
        (ce.isPrivate = false → cExprMentionsPrivate env ce.type = false) ∧
        (∀ v, ce.value? = some v → cExprMentionsBannedAxiom v = false) ∧
        (∀ isRed h v, ce.kind = .defn isRed h → ce.isPrivate = false → ce.value? = some v →
          cExprMentionsPrivate env v = false)
  | 0, i, _, k, _, hk1, hk2 => by omega
  | r + 1, i, h, k, hk, hk1, hk2 => by
    unfold checkPostElabEnvAux at h
    by_cases hi : i < env.consts.size
    · simp only [hi, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨hbanNm, huniq⟩, hax⟩, hbanTy⟩, hprivTy⟩, hvalOk⟩, hrest⟩ := h
      by_cases hki : k = i
      · subst hki
        refine ⟨hbanNm, checkNoPriorConstName_sound env.consts _ k (by omega) huniq, ?_, hbanTy, ?_, ?_, ?_⟩
        · intro hka; rw [hka] at hax; exact hax
        · intro hnp
          rcases hprivTy with hp | hpriv
          · rw [hnp] at hp; cases hp
          · exact hpriv
        · intro v hv
          rw [hv] at hvalOk
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvalOk
          exact hvalOk.1
        · intro isRed hgt v hkd hnp hv
          rw [hv, hkd] at hvalOk
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hvalOk
          rcases hvalOk.2 with hp | hpriv
          · rw [hnp] at hp; cases hp
          · exact hpriv
      · exact checkPostElabEnvAux_sound env r (i + 1) hrest k hk (by omega) (by omega)
    · omega

private theorem checkPostElabStructsAux_sound (env : CEnv) :
    ∀ (r i : Nat),
      checkPostElabStructsAux env r i = true →
      ∀ k (hk : k < env.structs.size), i ≤ k → k < i + r →
        let sm := env.structs[k]'hk
        (∀ j (hj : j < env.structs.size), j < k → (env.structs[j]'hj).structNm ≠ sm.structNm) ∧
        ∃ sCe, cEnvFind? env sm.structNm = some sCe ∧
          ∀ f ∈ sm.fields, cExprMentionsBannedAxiom f.2 = false ∧
            (sCe.isPrivate = false → cExprMentionsPrivate env f.2 = false)
  | 0, i, _, k, _, hk1, hk2 => by omega
  | r + 1, i, h, k, hk, hk1, hk2 => by
    unfold checkPostElabStructsAux at h
    by_cases hi : i < env.structs.size
    · simp only [hi, ↓reduceDIte] at h
      cases huniq : checkNoPriorStructName env.structs (env.structs[i]'hi).structNm i with
      | false => simp [huniq] at h
      | true =>
        simp only [huniq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hfind : cEnvFind? env (env.structs[i]'hi).structNm with
        | none => simp [hfind] at h
        | some sCe =>
          simp only [hfind, Bool.and_eq_true] at h
          by_cases hki : k = i
          · subst hki
            refine ⟨checkNoPriorStructName_sound env.structs _ k (by omega) huniq, sCe, hfind, ?_⟩
            intro f hf
            have hfs := checkStructFieldsPost_sound env (!sCe.isPrivate) _ h.1 f hf
            exact ⟨hfs.1, fun hnp => hfs.2 (by simp [hnp])⟩
          · exact checkPostElabStructsAux_sound env r (i + 1) h.2 k hk (by omega) (by omega)
    · omega

theorem checkPostElabEnv_sound {env : CEnv} (h : checkPostElabEnv env = true) :
    PostElabEnvSpec env := by
  unfold checkPostElabEnv at h
  rw [Bool.and_eq_true] at h
  exact ⟨fun k hk => checkPostElabEnvAux_sound env env.consts.size 0 h.1 k hk (Nat.zero_le _) (by omega),
         fun k hk => checkPostElabStructsAux_sound env env.structs.size 0 h.2 k hk (Nat.zero_le _) (by omega)⟩

/-! ## Section 8: Master End-to-End `VerifyElabV2` Circuit Entrypoint Soundness -/

/-- Complete machine-checked semantic specification guaranteed whenever
    `verifyElabV2MutableEntry d0..d15 wit = 1` (zero vacuous tautologies!). -/
def VerifyElabV2MutableSpec
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat)
    (_wit : Array Nat) : Prop :=
  ∃ (mode : Nat) (claimBytes srcBytes : ByteArray) (ec : ElabClaimV2Core)
    (wb? : Option (List TheoremProofWitnessCore)) (targetClaim? metaIr? : Option ByteArray)
    (targetConstName? : Option CName) (modAst : SModule),
    -- 1. Valid envelope mode (`0 = standalone`, `1 = paired ClaimV1`, `2 = MetaIr`)
    mode < 3 ∧
    -- 2. Exact `B2M16` commitment binding `claimBytes` to the 16 public inputs `d0..d15`
    digestMatchesWords16 (AddressV1.b2m16Pure claimBytes).hash
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = true ∧
    -- 3. Bit-exact `ElabClaimV2` (`E8 0B 00 07 03`) decoding (retiring `0x10`, `0xC0`),
    --    Defense 2 on `moduleName`, and fail-closed rejection of unauthenticated external metadata!
    decodeElabClaimV2Core? claimBytes = some ec ∧
    ElabClaimV2.decode claimBytes = .ok (toVerifyClaim ec) ∧
    (toVerifyClaim ec).WF ∧
    Sym.validateUtf8SourceSafe (listNatToSym ec.moduleName) = true ∧
    ec.importsAddr? = none ∧ ec.syntaxAddr? = none ∧ ec.exportsAddr? = none ∧
    -- 4. Exact `B2M16` source binding + Pollack Defense 2 (`Sym.validateUtf8SourceSafe = true`)
    (AddressV1.b2m16Pure srcBytes).hash = ec.sourceAddr ∧
    Sym.validateUtf8SourceSafe (Sym.ofUInt8List srcBytes.data.toList) = true ∧
    -- 5. Tier-1 `ProofWitnessBundleV2` authenticity, `Nodup`, closedness, Defense 5, AND
    --    direct `Ix.Cert.Frontend.V2.ValidatedProofWitnessBundleSpec` instantiation!
    (ec.proofWitness? = none → wb? = none) ∧
    (∀ expWit, ec.proofWitness? = some expWit →
      ∃ ws, wb? = some ws ∧
        ValidatedCircuitWitnessBundleSpec ws expWit ∧
        Ix.Cert.Frontend.V2.ValidatedProofWitnessBundleSpec (toVerifyWitnessBundle ws) ⟨expWit⟩) ∧
    -- 6. Strict surface module parse (raw + comment-stripped Defense 1, safe `set_option` allowlist,
    --    zero unauthenticated imports, non-empty `moduleName` on `module` files)
    parseCircuitModule (byteArrayToListNat srcBytes) = some modAst ∧
    modAst.imports = [] ∧
    (modAst.isModuleFile = true → ec.moduleName ≠ []) ∧
    -- 7. Elaboration + optional pure `MetaIr` + strengthened `PostElabEnvSpec` +
    --    canonical kind-dispatched output commitment + exact `Ix.ClaimV1.de` paired envelope linkage
    ((ec.kind = 0 ∧ mode = 0 ∧
      ec.seedPrelude = false ∧ ec.proofWitness? = none ∧
      computeParsedModuleAddr modAst = ec.outputAddr) ∨
     (ec.kind ≠ 0 ∧
      ∃ (elabEnv0 finalEnv : CEnv) (consumed : List CName),
        let metaCfg : CMetaConfig := { transparency := 2, respectTransparency := modAst.respectTrans }
        let baseEnv := if ec.seedPrelude then seedCircuitPrelude {} else {}
        elabDeclList metaCfg wb? modAst.decls baseEnv [] = some (elabEnv0, consumed) ∧
        (∀ ws, wb? = some ws → allWitnessesConsumed consumed ws = true) ∧
        (match metaIr? with
          | none => finalEnv = elabEnv0
          | some irBa => mode = 2 ∧ runCircuitMetaIr metaCfg elabEnv0 irBa = some finalEnv) ∧
        PostElabEnvSpec finalEnv ∧
        computeKindOutputAddr? ec.kind baseEnv.consts.size modAst targetConstName? finalEnv = some ec.outputAddr ∧
        (mode = 1 → ∃ tBa, targetClaim? = some tBa ∧
          ValidatedPairedClaimV1Spec ec pinnedPairedSpecDigest pinnedPairedBindingDigest tBa)))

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
                cases hmeta : (!validateUtf8SourceSafeBytes ec.moduleName ||
                               ec.importsAddr?.isSome || ec.syntaxAddr?.isSome || ec.exportsAddr?.isSome) with
                | true => simp [hmeta] at hcore
                | false =>
                  simp only [hmeta, Bool.false_eq_true, ↓reduceIte] at hcore
                  simp only [Bool.or_eq_false_iff, Bool.not_eq_false',
                    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hmeta
                  obtain ⟨⟨⟨hmodSafe, himpNone⟩, hstxNone⟩, hexpNone⟩ := hmeta
                  have hmodSafeSym : Sym.validateUtf8SourceSafe (listNatToSym ec.moduleName) = true := by
                    rw [← validateUtf8SourceSafeBytes_eq_sym]; exact hmodSafe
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
                                      generalize htnResEq : (if Nat.beq ec.kind 3 = true then
                                        match decodeCNameWireAux 64 c10 with
                                        | some (tNm, c11) => some (some tNm, c11)
                                        | none => none
                                        else some (none, c10)) = targetNameRes at hcore
                                      cases targetNameRes with
                                      | none => simp at hcore
                                      | some ptn =>
                                        rcases ptn with ⟨targetConstName?, cEnd⟩
                                        dsimp only at hcore
                                        cases heof : Nat.beq cEnd.pos witBa.size with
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
                                                  cases himps : modAst.imports.isEmpty with
                                                  | false => simp [himps] at hcore
                                                  | true =>
                                                    simp only [himps, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore
                                                    have himpsNil : modAst.imports = [] := by
                                                      cases hmi : modAst.imports with
                                                      | nil => rfl
                                                      | cons _ _ => simp [hmi] at himps
                                                    cases hmodEmp : (modAst.isModuleFile && ec.moduleName.isEmpty) with
                                                    | true => simp [hmodEmp] at hcore
                                                    | false =>
                                                      simp only [hmodEmp, Bool.false_eq_true, ↓reduceIte] at hcore
                                                      have hmodFileNe : modAst.isModuleFile = true → ec.moduleName ≠ [] := by
                                                        intro hmf hnil
                                                        rw [hmf, hnil] at hmodEmp; cases hmodEmp
                                                      have hwbNone : ec.proofWitness? = none → wb? = none := by
                                                        intro hn; rw [hn] at hwbAuth
                                                        cases wb? <;> simp at hwbAuth ⊢
                                                      have hwbValid : ∀ ws, wb? = some ws →
                                                          ∀ w ∈ ws, cNameValidUtf8 w.declName = true ∧
                                                            (∀ l ∈ w.levelParams, cNameValidUtf8 l = true) ∧
                                                            cExprValidCanon w.proofTerm = true := by
                                                        intro ws hws
                                                        rw [hws] at hwbResEq
                                                        split at hwbResEq
                                                        · cases hwbResEq
                                                        · split at hwbResEq
                                                          · cases hdw : decodeWitnessBundle? c5 with
                                                            | none => simp [hdw] at hwbResEq
                                                            | some p =>
                                                              rcases p with ⟨ws', c6'⟩
                                                              simp only [hdw, Option.some.injEq, Prod.mk.injEq] at hwbResEq
                                                              obtain ⟨hwsEq, _⟩ := hwbResEq
                                                              subst hwsEq
                                                              exact decodeWitnessBundle?_valid hdw
                                                          · cases hwbResEq
                                                      have hwbSome : ∀ expWit, ec.proofWitness? = some expWit →
                                                          ∃ ws, wb? = some ws ∧
                                                            ValidatedCircuitWitnessBundleSpec ws expWit ∧
                                                            Ix.Cert.Frontend.V2.ValidatedProofWitnessBundleSpec
                                                              (toVerifyWitnessBundle ws) ⟨expWit⟩ := by
                                                        intro expWit hs; rw [hs] at hwbAuth
                                                        cases hwbEq : wb? with
                                                        | none => rw [hwbEq] at hwbAuth; simp at hwbAuth
                                                        | some ws =>
                                                          rw [hwbEq] at hwbAuth
                                                          exact ⟨ws, rfl, validateProofWitnessBundleCore_sound hwbAuth,
                                                            validateProofWitnessBundleCore_implies_v2_spec
                                                              (hwbValid ws hwbEq) hwbAuth⟩
                                                      refine ⟨baGetNat witBa 4, claimBytes, srcBytes, ec, wb?,
                                                        targetClaim?, metaIr?, targetConstName?, modAst,
                                                        Nat.blt_eq.mp hmode, hcdig, hdec, hdecS.2.2.2.2.2.2.2.2.2,
                                                        hdecS.2.2.2.2.2.2.2.2.1, hmodSafeSym, himpNone, hstxNone, hexpNone,
                                                        baEq_sound hsdig, hutfSym,
                                                        hwbNone, hwbSome, hparse, himpsNil, hmodFileNe, ?_⟩
                                                      cases hk0 : Nat.beq ec.kind 0 with
                                                      | true =>
                                                        simp only [hk0, ↓reduceIte] at hcore
                                                        cases hpf : (ec.seedPrelude || ec.proofWitness?.isSome ||
                                                            !Nat.beq (baGetNat witBa 4) 0) with
                                                        | true => simp [hpf] at hcore
                                                        | false =>
                                                          simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hcore
                                                          simp only [Bool.or_eq_false_iff, Bool.not_eq_false',
                                                            Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
                                                            Nat.beq_eq] at hpf
                                                          exact Or.inl ⟨Nat.eq_of_beq_eq_true hk0, hpf.2,
                                                            hpf.1.1, hpf.1.2, baEq_sound hcore⟩
                                                      | false =>
                                                        simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hcore
                                                        have hkNe : ec.kind ≠ 0 := fun h0 => by
                                                          rw [Nat.beq_eq.mpr h0] at hk0; cases hk0
                                                        clear h hwit hsz hmag hmode hrc1 hrc2 hcdig hdec hdecS
                                                          hmodSafe hmodSafeSym himpNone hstxNone hexpNone
                                                          hrs1 hrs2 hsdig hutf hutfSym hrwb0 hwbResEq hwbAuth hwbValid
                                                          hrt0 htResEq hri0 hiResEq htnResEq heof hm1b hparse himps himpsNil
                                                          hmodEmp hmodFileNe hwbNone hwbSome hk0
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
                                                            cases hout? : computeKindOutputAddr? ec.kind
                                                                (if ec.seedPrelude then seedCircuitPrelude {} else {}).consts.size
                                                                modAst targetConstName? elabEnv0 with
                                                            | none => rw [hout?] at hcore; cases hcore
                                                            | some outDigest =>
                                                              rw [hout?] at hcore; dsimp only at hcore
                                                              obtain ⟨hout, hcore⟩ := if_not_eq_true hcore
                                                              have houtEq := baEq_sound hout
                                                              rw [houtEq] at hout?
                                                              refine Or.inr ⟨hkNe, elabEnv0, elabEnv0, consumed,
                                                                helab, ?_, rfl, checkPostElabEnv_sound hpost,
                                                                hout?, ?_⟩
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
                                                              cases hout? : computeKindOutputAddr? ec.kind
                                                                  (if ec.seedPrelude then seedCircuitPrelude {} else {}).consts.size
                                                                  modAst targetConstName? finalEnv with
                                                              | none => rw [hout?] at hcore; cases hcore
                                                              | some outDigest =>
                                                                rw [hout?] at hcore; dsimp only at hcore
                                                                obtain ⟨hout, hcore⟩ := if_not_eq_true hcore
                                                                have houtEq := baEq_sound hout
                                                                rw [houtEq] at hout?
                                                                refine Or.inr ⟨hkNe, elabEnv0, finalEnv, consumed,
                                                                  helab, ?_, ⟨Nat.eq_of_beq_eq_true hm2, hir⟩,
                                                                  checkPostElabEnv_sound hpost, hout?, ?_⟩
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

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.witnessTermDigestCore?_eq_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witnessTermDigestCore?_eq_v2

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validateProofWitnessBundleCore_implies_v2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validateProofWitnessBundleCore_implies_v2_spec

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.cInferTypeV2_app_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cInferTypeV2_app_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabWitnessedDecl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elabWitnessedDecl_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabOneDecl_rejects_axiom' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms elabOneDecl_rejects_axiom

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabOneDecl_rejects_duplicate_name' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms elabOneDecl_rejects_duplicate_name

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.metaIrAddDecl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms metaIrAddDecl_sound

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

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.decodeWitnessBundle?_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeWitnessBundle?_valid

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.cProjFieldType_blocks_prop_large_elim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cProjFieldType_blocks_prop_large_elim

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.cInferTypeV2_proj_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cInferTypeV2_proj_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabStructFieldsAux_prop_requires_prop_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elabStructFieldsAux_prop_requires_prop_fields

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabStructFieldsAux_no_self_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elabStructFieldsAux_no_self_ref

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.cLevelLe_impredicative_type_false' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms cLevelLe_impredicative_type_false

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.cInferTypeV2_natLit_requires_canonical_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cInferTypeV2_natLit_requires_canonical_nat

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.cInferTypeV2_natLit_rejects_prop_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cInferTypeV2_natLit_rejects_prop_nat

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.pinnedPairedBindingDigest_eq_empty_roleTableV6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedPairedBindingDigest_eq_empty_roleTableV6

end Ix.Frontend.Elab.CircuitEntryV2Proof
