import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import Ix.Claim
import Ix.AssumptionTree
import IxCK.Ixon.Verify.Basic
import IxCK.Ixon.Verify.TagN
import IxCK.Ixon.Verify.ConstantTables
import IxCK.Ixon.Verify.BoundedConstant

/-! # Wire & Constant Parser Refinement (`IxCCAiur.IxVM.WireLift`)

Proves Lean-to-Lean parser refinement connecting the first-order compiled wire
decoders in `IxCCAiur.IxVM.{Wire, IxonWire, ClaimVerify}` to the baseline Ixon
and Claim specifications in `IxCK.Ixon.Codec`, `Ix.Claim`, and
`Ix.AssumptionTree`:

1. **Byte-stream and address bridges (`ByteListOk`, `PrefixReadsN`):**
   - Bijection between valid `Wire.ByteList`s (`ByteListOk`) and `ByteArray`,
     and exact 32-byte round-trips between `Wire.DigestWords` and `Address`.
   - `PrefixReadsN getm n s rest v`: compositional prefix-consumption predicate
     over `Ixon.Verify.Codec.Reads` carrying a minimum consumed byte length `n`
     (discharging `Ixon.checkCount` and `getUniv`/`getExpr` recursion budgets).
2. **Primitive decoders:**
   - `parseU8_reads`, `parseU32TrimmedLE_reads`, `popWordLE_reads`,
     `parseAddrWords_reads`, `parseOptAddrWords_reads`,
     `parseTagN0_reads`, `parseTagN2_reads`, `parseTagN4_reads`,
     `parseTagN0Small_reads`, `parseTagN0List_reads`.
3. **Full Ixon v5 constant refinement (`parseWConstantExact` → `Ixon.deConstantExact`):**
   - Total structural projection `ofIxonConstant : Ixon.Constant → WConstant`
     (covering universes, expressions with telescope compression and `LetMode`,
     all 9 `ConstantInfo` variants, constructor `FieldModes`, and binder-data
     blocks with `AllMode`).
   - `parseWConstantWithRefs_refines_deConstantExact` and
     `parseWConstantExact_refines_deConstantExact`: any buffer accepted by the
     first-order constant parser decodes under `Ixon.deConstantExact` to a
     specification `c : Ixon.Constant` with `ofIxonConstant c = w`.
4. **Claim & assumption-tree refinement (`parseClaimHeader`, `parseClaimContext` ↔ `Ix.Claim.de`):**
   - Forward (wire → `Ix.Claim.de`) and backward (`Ix.Claim.de` → wire)
     refinement for `binding`, `check`, `checkEnv`, `eval`, and `contains`
     claims on specification validators (`0`, `3`, `4`), plus
     `parseATreeBodyCircuit_refines_getBody` for `Ix.AssumptionTree.getBody`.

Pure total Lean 4 proofs depending only on standard axioms
`[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.WireLift

open Ix
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open Ixon.Verify.Codec

/-! ## Section 1: `ByteList` ↔ `ByteArray`, `DigestWords` ↔ `Address`, `PrefixReadsN` -/

/-- Every element of a `Wire.ByteList` is a valid byte (`< 256`). -/
def ByteListOk : ByteList → Prop
  | .nil => True
  | .cons b rest => b < 256 ∧ ByteListOk rest

theorem byteListOk_ofUInt8List : ∀ xs : List UInt8, ByteListOk (byteListOfUInt8List xs)
  | [] => trivial
  | b :: rest => ⟨b.toNat_lt, byteListOk_ofUInt8List rest⟩

theorem byteListOk_ofByteArray (ba : ByteArray) : ByteListOk (byteListOfByteArray ba) :=
  byteListOk_ofUInt8List ba.data.toList

theorem byteListOk_append {a b : ByteList} (ha : ByteListOk a) (hb : ByteListOk b) :
    ByteListOk (byteListAppend a b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih => exact ⟨ha.1, ih ha.2⟩

theorem byteListOk_append_inv {a b : ByteList} (h : ByteListOk (byteListAppend a b)) :
    ByteListOk a ∧ ByteListOk b := by
  induction a with
  | nil => exact ⟨trivial, h⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

theorem byteListAppend_nil_right : ∀ a : ByteList, byteListAppend a .nil = a
  | .nil => rfl
  | .cons x xs => congrArg (ByteList.cons x) (byteListAppend_nil_right xs)

theorem byteListAppend_assoc : ∀ a b c : ByteList,
    byteListAppend (byteListAppend a b) c = byteListAppend a (byteListAppend b c)
  | .nil, _, _ => rfl
  | .cons x xs, b, c => congrArg (ByteList.cons x) (byteListAppend_assoc xs b c)

theorem byteListLen_append : ∀ a b : ByteList,
    byteListLen (byteListAppend a b) = byteListLen a + byteListLen b
  | .nil, b => (Nat.zero_add _).symm
  | .cons _ xs, b => by
    simp only [byteListAppend, byteListLen, byteListLen_append xs b]
    omega

theorem byteListToUInt8List_append : ∀ a b : ByteList,
    byteListToUInt8List (byteListAppend a b) =
      byteListToUInt8List a ++ byteListToUInt8List b
  | .nil, _ => rfl
  | .cons x xs, b => congrArg (UInt8.ofNat x :: ·) (byteListToUInt8List_append xs b)

theorem byteListToUInt8List_length : ∀ bs : ByteList,
    (byteListToUInt8List bs).length = byteListLen bs
  | .nil => rfl
  | .cons _ xs => congrArg Nat.succ (byteListToUInt8List_length xs)

theorem byteArrayOfByteList_size (bs : ByteList) :
    (byteArrayOfByteList bs).size = byteListLen bs := by
  unfold byteArrayOfByteList
  exact byteListToUInt8List_length bs

private theorem byteArray_data_append (a b : ByteArray) :
    (a ++ b).data = a.data ++ b.data := by
  apply Array.ext
  · rw [Array.size_append]
    exact ByteArray.size_append
  · intro i hi1 hi2
    change (a ++ b)[i]'hi1 = (a.data ++ b.data)[i]'hi2
    by_cases hlt : i < a.size
    · rw [ByteArray.getElem_append_left hlt, Array.getElem_append_left hlt]; rfl
    · have hge : a.size ≤ i := Nat.le_of_not_lt hlt
      rw [ByteArray.getElem_append_right hge, Array.getElem_append_right hge]; rfl

theorem byteArrayOfByteList_append (a b : ByteList) :
    byteArrayOfByteList (byteListAppend a b) =
      byteArrayOfByteList a ++ byteArrayOfByteList b := by
  apply ByteArray.ext
  have hdata : (byteArrayOfByteList (byteListAppend a b)).data.toList =
      (byteArrayOfByteList a ++ byteArrayOfByteList b).data.toList := by
    rw [byteArray_data_append, Array.toList_append]
    exact byteListToUInt8List_append a b
  cases h1 : (byteArrayOfByteList (byteListAppend a b)).data
  cases h2 : (byteArrayOfByteList a ++ byteArrayOfByteList b).data
  rw [h1, h2] at hdata
  exact congrArg Array.mk hdata

theorem byteArrayOfByteList_nil : byteArrayOfByteList .nil = ByteArray.empty := rfl

theorem byteArrayOfByteList_singleton (b : Nat) :
    byteArrayOfByteList (.cons b .nil) = [UInt8.ofNat b].toByteArray :=
  ByteArray.ext (by simp [byteArrayOfByteList, byteListToUInt8List])

theorem byteListOfByteArray_singleton (b : UInt8) :
    byteListOfByteArray [b].toByteArray = .cons b.toNat .nil := by
  unfold byteListOfByteArray
  simp [byteListOfUInt8List]

theorem byteListToUInt8List_ofUInt8List : ∀ xs : List UInt8,
    byteListToUInt8List (byteListOfUInt8List xs) = xs
  | [] => rfl
  | b :: rest => by
    simp only [byteListOfUInt8List, byteListToUInt8List, UInt8.ofNat_toNat]
    exact congrArg (b :: ·) (byteListToUInt8List_ofUInt8List rest)

theorem byteArrayOfByteList_ofByteArray (ba : ByteArray) :
    byteArrayOfByteList (byteListOfByteArray ba) = ba := by
  cases ba with
  | mk arr =>
    cases arr with
    | mk xs =>
      simp only [byteListOfByteArray, byteArrayOfByteList, byteListToUInt8List_ofUInt8List]

private theorem uint8_toNat_ofNat_lt {b : Nat} (hb : b < 256) :
    (UInt8.ofNat b).toNat = b := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt hb

private theorem uint64_toNat_ofNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hn

theorem byteListOfUInt8List_toUInt8List : ∀ {bs : ByteList}, ByteListOk bs →
    byteListOfUInt8List (byteListToUInt8List bs) = bs
  | .nil, _ => rfl
  | .cons b rest, ⟨hb, hrest⟩ => by
    simp only [byteListToUInt8List, byteListOfUInt8List, uint8_toNat_ofNat_lt hb]
    exact congrArg (ByteList.cons b) (byteListOfUInt8List_toUInt8List hrest)

theorem byteListOfByteArray_ofByteList {bs : ByteList} (h : ByteListOk bs) :
    byteListOfByteArray (byteArrayOfByteList bs) = bs :=
  byteListOfUInt8List_toUInt8List h

theorem byteListOfUInt8List_append : ∀ xs ys : List UInt8,
    byteListOfUInt8List (xs ++ ys) =
      byteListAppend (byteListOfUInt8List xs) (byteListOfUInt8List ys)
  | [], _ => rfl
  | b :: xs, ys => congrArg (ByteList.cons b.toNat) (byteListOfUInt8List_append xs ys)

theorem byteListOfByteArray_append (a b : ByteArray) :
    byteListOfByteArray (a ++ b) =
      byteListAppend (byteListOfByteArray a) (byteListOfByteArray b) := by
  unfold byteListOfByteArray
  rw [byteArray_data_append, Array.toList_append, byteListOfUInt8List_append]

theorem byteListLen_ofUInt8List : ∀ xs : List UInt8,
    byteListLen (byteListOfUInt8List xs) = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (byteListLen_ofUInt8List rest)

theorem byteListLen_ofByteArray (ba : ByteArray) :
    byteListLen (byteListOfByteArray ba) = ba.size := by
  unfold byteListOfByteArray
  rw [byteListLen_ofUInt8List]
  rfl

private theorem nat_beq_self (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ _ ih => exact ih

private theorem nat_beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ nat_beq_self a⟩

/-- Every word of a `Wire.DigestWords` is a canonical 32-bit unsigned integer (`< 2^32`). -/
def DigestWordsOk (d : DigestWords) : Prop :=
  d.w0 < 4294967296 ∧ d.w1 < 4294967296 ∧ d.w2 < 4294967296 ∧ d.w3 < 4294967296 ∧
  d.w4 < 4294967296 ∧ d.w5 < 4294967296 ∧ d.w6 < 4294967296 ∧ d.w7 < 4294967296

theorem digestWordsOk_zero : DigestWordsOk zeroDigestWords := by
  unfold DigestWordsOk zeroDigestWords; decide

theorem digestWordsOk_specDigestWords : DigestWordsOk specDigestWords := by
  unfold DigestWordsOk specDigestWords; decide

/-- Convert an `IxCK` `Address` into flat 8-word `DigestWords`. -/
def digestWordsOfAddress (a : Address) : DigestWords :=
  digestWordsOfByteList (byteListOfAddress a)

private theorem packWordLE_lt (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    packWordLE b0 b1 b2 b3 < 4294967296 := by
  unfold packWordLE; omega

private theorem splitWord4_packWordLE (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    splitWord4 (packWordLE b0 b1 b2 b3) = { b0, b1, b2, b3, hi := 0 } := by
  symm
  apply splitWord4_sound
  unfold splitWord4Check packWordLE
  refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨
    (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le h0, Nat.ble_eq_true_of_le h1⟩,
    Nat.ble_eq_true_of_le h2⟩, Nat.ble_eq_true_of_le h3⟩, ?_⟩
  apply (nat_beq_true_iff _ _).mpr
  change ((((b0 + b1 * 256) + b2 * 65536) + b3 * 16777216) + 0 * 4294967296) =
    b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
  omega

theorem prependWordLE_packWordLE (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) (rest : ByteList) :
    prependWordLE (packWordLE b0 b1 b2 b3) rest =
      .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) := by
  unfold prependWordLE
  rw [splitWord4_packWordLE b0 b1 b2 b3 h0 h1 h2 h3]

private theorem splitWord4_bounds (w : Nat) :
    let sp := splitWord4 w
    sp.b0 < 256 ∧ sp.b1 < 256 ∧ sp.b2 < 256 ∧ sp.b3 < 256 ∧
    sp.b0 + sp.b1 * 256 + sp.b2 * 65536 + sp.b3 * 16777216 + sp.hi * 4294967296 = w := by
  have hc := splitWord4_complete w
  unfold splitWord4Check at hc
  have hA := (Bool.and_eq_true _ _).mp hc
  have hB := (Bool.and_eq_true _ _).mp hA.1
  have hC := (Bool.and_eq_true _ _).mp hB.1
  have hD := (Bool.and_eq_true _ _).mp hC.1
  exact ⟨Nat.le_of_ble_eq_true hD.1, Nat.le_of_ble_eq_true hD.2,
    Nat.le_of_ble_eq_true hC.2, Nat.le_of_ble_eq_true hB.2,
    Nat.eq_of_beq_eq_true hA.2⟩

theorem byteListOk_prependWordLE (w : Nat) {rest : ByteList} (hr : ByteListOk rest) :
    ByteListOk (prependWordLE w rest) := by
  obtain ⟨h0, h1, h2, h3, _⟩ := splitWord4_bounds w
  exact ⟨h0, h1, h2, h3, hr⟩

theorem byteListOk_prependDigestWords (d : DigestWords) {rest : ByteList} (hr : ByteListOk rest) :
    ByteListOk (prependDigestWords d rest) := by
  unfold prependDigestWords
  exact byteListOk_prependWordLE d.w0 <|
    byteListOk_prependWordLE d.w1 <|
    byteListOk_prependWordLE d.w2 <|
    byteListOk_prependWordLE d.w3 <|
    byteListOk_prependWordLE d.w4 <|
    byteListOk_prependWordLE d.w5 <|
    byteListOk_prependWordLE d.w6 <|
    byteListOk_prependWordLE d.w7 hr

theorem byteListOk_digestWordsToByteList (d : DigestWords) :
    ByteListOk (digestWordsToByteList d) :=
  byteListOk_prependDigestWords d trivial

theorem byteListLen_digestWordsToByteList (d : DigestWords) :
    byteListLen (digestWordsToByteList d) = 32 := rfl

theorem addressOfDigestWords_size (d : DigestWords) :
    (addressOfDigestWords d).hash.size = 32 := by
  unfold addressOfDigestWords addressOfByteList
  rw [byteArrayOfByteList_size]
  rfl

theorem popWordLE_prependWordLE {w : Nat} (hw : w < 4294967296) (rest : ByteList) :
    popWordLE (prependWordLE w rest) = { ok := true, word := w, rest := rest } := by
  obtain ⟨h0, h1, h2, h3, heq⟩ := splitWord4_bounds w
  unfold prependWordLE popWordLE packWordLE
  simp only [PopWordLE.mk.injEq, true_and, and_true]
  omega

theorem parseAddrWords_prependDigestWords {d : DigestWords} (hd : DigestWordsOk d) (rest : ByteList) :
    parseAddrWords (prependDigestWords d rest) = { ok := true, addr := d, rest := rest } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hd
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    unfold parseAddrWords prependDigestWords
    simp only [popWordLE_prependWordLE h0, popWordLE_prependWordLE h1,
      popWordLE_prependWordLE h2, popWordLE_prependWordLE h3,
      popWordLE_prependWordLE h4, popWordLE_prependWordLE h5,
      popWordLE_prependWordLE h6, popWordLE_prependWordLE h7]

theorem digestWordsOfAddress_ofDigestWords {d : DigestWords} (hd : DigestWordsOk d) :
    digestWordsOfAddress (addressOfDigestWords d) = d := by
  unfold digestWordsOfAddress digestWordsOfByteList addressOfDigestWords
    byteListOfAddress addressOfByteList
  rw [byteListOfByteArray_ofByteList (byteListOk_digestWordsToByteList d)]
  unfold digestWordsToByteList
  rw [parseAddrWords_prependDigestWords hd .nil]

theorem digestWordsEq_iff (a b : DigestWords) :
    digestWordsEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [digestWordsEq, Bool.and_eq_true, nat_beq_true_iff, DigestWords.mk.injEq,
    and_assoc, iff_self]

/-- Compositional prefix-consumption specification: `s = consumed ++ rest`,
`consumed` contains valid bytes of length at least `minLen`, and `getm` reads
`byteArrayOfByteList consumed` as `v` in any surrounding buffer. -/
def PrefixReadsN {α : Type} (getm : Ixon.GetM α) (minLen : Nat) (s rest : ByteList) (v : α) : Prop :=
  ∃ consumed : ByteList,
    s = byteListAppend consumed rest ∧
    ByteListOk consumed ∧
    minLen ≤ byteListLen consumed ∧
    Reads getm (byteArrayOfByteList consumed) v

theorem PrefixReadsN.weaken {α : Type} {getm : Ixon.GetM α} {m n : Nat} {s rest : ByteList} {v : α}
    (hmn : n ≤ m) (h : PrefixReadsN getm m s rest v) : PrefixReadsN getm n s rest v := by
  obtain ⟨c, hsp, hok, hlen, hr⟩ := h
  exact ⟨c, hsp, hok, Nat.le_trans hmn hlen, hr⟩

theorem PrefixReadsN.pure {α : Type} {s : ByteList} (v : α) :
    PrefixReadsN (Pure.pure v : Ixon.GetM α) 0 s s v :=
  ⟨.nil, rfl, trivial, Nat.le_refl 0, Reads.pure v⟩

theorem PrefixReadsN.bind {α β : Type} {getm : Ixon.GetM α} {next : α → Ixon.GetM β}
    {m n : Nat} {s s1 s2 : ByteList} {a : α} {b : β}
    (h1 : PrefixReadsN getm m s s1 a)
    (h2 : PrefixReadsN (next a) n s1 s2 b) :
    PrefixReadsN (getm >>= next) (m + n) s s2 b := by
  obtain ⟨c1, hs1, hok1, hlen1, hr1⟩ := h1
  obtain ⟨c2, hs2, hok2, hlen2, hr2⟩ := h2
  refine ⟨byteListAppend c1 c2, ?_, byteListOk_append hok1 hok2, ?_, ?_⟩
  · rw [hs1, hs2, byteListAppend_assoc]
  · rw [byteListLen_append]; omega
  · rw [byteArrayOfByteList_append]; exact Reads.bind hr1 hr2

theorem PrefixReadsN.toZero {α : Type} {getm : Ixon.GetM α} {m : Nat} {s rest : ByteList} {v : α}
    (h : PrefixReadsN getm m s rest v) : PrefixReadsN getm 0 s rest v :=
  h.weaken (Nat.zero_le m)

theorem PrefixReadsN.bind_ge {α β : Type} {getm : Ixon.GetM α} {next : α → Ixon.GetM β}
    {k m : Nat} {s s1 s2 : ByteList} {a : α} {b : β}
    (hkm : k ≤ m)
    (h1 : PrefixReadsN getm m s s1 a)
    (h2 : PrefixReadsN (next a) 0 s1 s2 b) :
    PrefixReadsN (getm >>= next) k s s2 b :=
  (h1.bind h2).weaken (Nat.le_trans hkm (Nat.le_add_right m 0))

theorem PrefixReadsN.bind_k {α β : Type} {getm : Ixon.GetM α} {next : α → Ixon.GetM β}
    {k m : Nat} (n : Nat) {s s1 s2 : ByteList} {a : α} {b : β}
    (hkm : k ≤ m + n)
    (h1 : PrefixReadsN getm m s s1 a)
    (h2 : PrefixReadsN (next a) n s1 s2 b) :
    PrefixReadsN (getm >>= next) k s s2 b :=
  (h1.bind h2).weaken hkm

private theorem getm_pure_seqRight {α : Type} (x : Ixon.GetM α) :
    (Pure.pure PUnit.unit *> x) = x := rfl

theorem PrefixReadsN.map_eq {α : Type} {getm getm' : Ixon.GetM α} {n : Nat} {s rest : ByteList} {v : α}
    (heq : getm = getm') (h : PrefixReadsN getm n s rest v) :
    PrefixReadsN getm' n s rest v := heq ▸ h

theorem PrefixReadsN.checkCount {α : Type} {getm : Ixon.GetM α} {n : Nat} {s rest : ByteList} {v : α}
    (count : UInt64) (minBytes : Nat) (hge : count.toNat * minBytes ≤ n)
    (h : PrefixReadsN getm n s rest v) :
    PrefixReadsN (do Ixon.checkCount count minBytes; getm) n s rest v := by
  obtain ⟨c, hsp, hok, hlen, hr⟩ := h
  refine ⟨c, hsp, hok, hlen, Reads.checkCount count minBytes ?_ hr⟩
  rw [byteArrayOfByteList_size]
  exact Nat.le_trans hge hlen

theorem PrefixReadsN.runGetExact_byteList {α : Type} {getm : Ixon.GetM α} {n : Nat} {s : ByteList} {v : α}
    (h : PrefixReadsN getm n s .nil v) :
    Ixon.runGetExact getm (byteArrayOfByteList s) = .ok v := by
  obtain ⟨c, hsp, _, _, hr⟩ := h
  rw [byteListAppend_nil_right] at hsp
  subst hsp
  exact Reads.runGetExact hr

theorem PrefixReadsN.runGetExact_byteArray {α : Type} {getm : Ixon.GetM α} {n : Nat} {bytes : ByteArray} {v : α}
    (h : PrefixReadsN getm n (byteListOfByteArray bytes) .nil v) :
    Ixon.runGetExact getm bytes = .ok v := by
  have h1 := h.runGetExact_byteList
  rwa [byteArrayOfByteList_ofByteArray] at h1

theorem reads_getMany_zero {α : Type} (getm : Ixon.GetM α) (s : ByteList) :
    PrefixReadsN (ConstantTables.getMany getm 0) 0 s s #[] := by
  have h0 : ConstantTables.getMany getm 0 = pure #[] := by simp [ConstantTables.getMany]
  rw [h0]
  exact PrefixReadsN.pure #[]

theorem reads_getMany_succ {α : Type} {getm : Ixon.GetM α} {n k1 k2 : Nat} {s s1 s2 : ByteList}
    {a : α} {rest : Array α}
    (h1 : PrefixReadsN getm k1 s s1 a)
    (h2 : PrefixReadsN (ConstantTables.getMany getm n) k2 s1 s2 rest) :
    PrefixReadsN (ConstantTables.getMany getm (n + 1)) (k1 + k2) s s2 (#[a] ++ rest) := by
  rw [ConstantTables.getMany_succ_head]
  exact PrefixReadsN.weaken (by omega) (h1.bind (h2.bind (PrefixReadsN.pure (#[a] ++ rest))))

theorem reads_getArray_zero {α : Type} (getm : Ixon.GetM α) (s : ByteList) :
    PrefixReadsN (Ixon.getArray getm 0) 0 s s #[] :=
  reads_getMany_zero getm s

theorem reads_getArray_succ {α : Type} {getm : Ixon.GetM α} {n k1 k2 : Nat} {s s1 s2 : ByteList}
    {a : α} {rest : Array α}
    (h1 : PrefixReadsN getm k1 s s1 a)
    (h2 : PrefixReadsN (Ixon.getArray getm n) k2 s1 s2 rest) :
    PrefixReadsN (Ixon.getArray getm (n + 1)) (k1 + k2) s s2 (#[a] ++ rest) :=
  reads_getMany_succ h1 h2

/-! ## Section 2: Low-Level Wire Decoder Refinement (`parseU8`, `parseAddrWords`, `parseTagN*`) -/

theorem getU8_reads_byteList (b : Nat) (hb : b < 256) (rest : ByteList) :
    PrefixReadsN Ixon.getU8 1 (.cons b rest) rest (UInt8.ofNat b) :=
  ⟨.cons b .nil, rfl, ⟨hb, trivial⟩, Nat.le_refl 1,
    by rw [byteArrayOfByteList_singleton]; exact getU8_reads (UInt8.ofNat b)⟩

theorem parseU8_reads {s : ByteList} {res : ParseU8}
    (hok : ByteListOk s) (h : parseU8 s = res) (ht : res.ok = true) :
    res.val < 256 ∧ ByteListOk res.rest ∧
      PrefixReadsN Ixon.getU8 1 s res.rest (UInt8.ofNat res.val) := by
  cases s with
  | nil => simp [parseU8] at h; subst h; cases ht
  | cons b rest =>
    simp only [parseU8] at h; subst h
    exact ⟨hok.1, hok.2, getU8_reads_byteList b hok.1 rest⟩

private theorem uint64_ofNat_lowByte_or {low high : Nat}
    (hlow : low < 256) (hhi : high < 2 ^ 56) :
    (UInt8.ofNat low).toUInt64 ||| (UInt64.ofNat high <<< 8) =
      UInt64.ofNat (low + 256 * high) := by
  apply UInt64.toNat_inj.mp
  have hhi64 : (UInt64.ofNat high).toNat = high := uint64_toNat_ofNat_lt (by omega)
  rw [Ixon.Verify.TagN.or_shift_toNat _ _ (by rw [hhi64]; exact hhi),
    uint8_toNat_ofNat_lt hlow, hhi64, uint64_toNat_ofNat_lt (by omega)]
  omega

private theorem uint64_ofNat_or_u32 {lo hi : Nat}
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    UInt64.ofNat lo ||| (UInt64.ofNat hi <<< 32) =
      UInt64.ofNat (lo + 2 ^ 32 * hi) := by
  apply UInt64.toNat_inj.mp
  have hsh : hi * 2 ^ 32 < 2 ^ 64 := by omega
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft,
    uint64_toNat_ofNat_lt (show lo < 2 ^ 64 by omega),
    uint64_toNat_ofNat_lt (show hi < 2 ^ 64 by omega),
    uint64_toNat_ofNat_lt (show lo + 2 ^ 32 * hi < 2 ^ 64 by omega),
    UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hsh, Nat.or_comm,
    show hi * 2 ^ 32 = hi <<< 32 by rw [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
  omega

private theorem reads_getU64TrimmedLEAux_1 {b0 : Nat} (h0 : b0 < 256) (rest : ByteList) :
    PrefixReadsN (Ixon.getU64TrimmedLEAux 1) 1 (.cons b0 rest) rest (UInt64.ofNat b0) := by
  have h1 := getU8_reads_byteList b0 h0 rest
  have heq : (UInt8.ofNat b0).toUInt64 ||| ((0 : UInt64) <<< 8) = UInt64.ofNat b0 := by
    have h := uint64_ofNat_lowByte_or h0 (by decide : 0 < 2 ^ 56)
    rw [Nat.mul_zero, Nat.add_zero] at h
    exact h
  rw [← heq]
  unfold Ixon.getU64TrimmedLEAux
  exact PrefixReadsN.weaken (by omega)
    (h1.bind ((PrefixReadsN.pure (0 : UInt64)).bind (PrefixReadsN.pure _)))

private theorem reads_getU64TrimmedLEAux_succ {k : Nat} {b0 val : Nat}
    {s1 rest : ByteList} (h0 : b0 < 256)
    (hk : PrefixReadsN (Ixon.getU64TrimmedLEAux k) k s1 rest (UInt64.ofNat val))
    (hv : val < 2 ^ 56) :
    PrefixReadsN (Ixon.getU64TrimmedLEAux (k + 1)) (k + 1)
      (.cons b0 s1) rest (UInt64.ofNat (b0 + 256 * val)) := by
  have h1 := getU8_reads_byteList b0 h0 s1
  rw [← uint64_ofNat_lowByte_or h0 hv]
  unfold Ixon.getU64TrimmedLEAux
  exact PrefixReadsN.weaken (by omega) (h1.bind (hk.bind (PrefixReadsN.pure _)))

theorem parseU32TrimmedLE_reads {k : Nat} {s : ByteList} {res : ParseU8}
    (hok : ByteListOk s) (h : parseU32TrimmedLE k s = res) (ht : res.ok = true) :
    (k = 2 ∨ k = 3 ∨ k = 4) ∧ res.val < 2 ^ (8 * k) ∧ ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getU64TrimmedLEAux k) k s res.rest (UInt64.ofNat res.val) := by
  match k, s with
  | 2, .cons b0 (.cons b1 rest) =>
    simp only [parseU32TrimmedLE] at h; subst h
    obtain ⟨hb0, hb1, hrest⟩ := hok
    have hr0 := reads_getU64TrimmedLEAux_1 hb1 rest
    have hr := reads_getU64TrimmedLEAux_succ hb0 hr0 (by omega)
    exact ⟨Or.inl rfl, by dsimp only; omega, hrest, hr⟩
  | 3, .cons b0 (.cons b1 (.cons b2 rest)) =>
    simp only [parseU32TrimmedLE] at h; subst h
    obtain ⟨hb0, hb1, hb2, hrest⟩ := hok
    have hr1 := reads_getU64TrimmedLEAux_1 hb2 rest
    have hr2 := reads_getU64TrimmedLEAux_succ hb1 hr1 (by omega)
    have hr3 := reads_getU64TrimmedLEAux_succ hb0 hr2 (by omega)
    exact ⟨Or.inr (Or.inl rfl), by dsimp only; omega, hrest, hr3⟩
  | 4, .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    simp only [parseU32TrimmedLE] at h; subst h
    obtain ⟨hb0, hb1, hb2, hb3, hrest⟩ := hok
    have hr1 := reads_getU64TrimmedLEAux_1 hb3 rest
    have hr2 := reads_getU64TrimmedLEAux_succ hb2 hr1 (by omega)
    have hr3 := reads_getU64TrimmedLEAux_succ hb1 hr2 (by omega)
    have hr4 := reads_getU64TrimmedLEAux_succ hb0 hr3 (by omega)
    refine ⟨Or.inr (Or.inr rfl), by dsimp only; unfold packWordLE; omega, hrest, hr4⟩
  | 0, _ | 1, _ | _ + 5, _
  | 2, .nil | 2, .cons _ .nil
  | 3, .nil | 3, .cons _ .nil | 3, .cons _ (.cons _ .nil)
  | 4, .nil | 4, .cons _ .nil | 4, .cons _ (.cons _ .nil) | 4, .cons _ (.cons _ (.cons _ .nil)) =>
    simp [parseU32TrimmedLE] at h; subst h; cases ht

theorem popWordLE_spec {s : ByteList} {res : PopWordLE}
    (hok : ByteListOk s) (h : popWordLE s = res) (ht : res.ok = true) :
    res.word < 4294967296 ∧ ByteListOk res.rest ∧
      s = prependWordLE res.word res.rest ∧
      ByteListOk (prependWordLE res.word .nil) ∧
      byteListLen (prependWordLE res.word .nil) = 4 ∧
      Reads (Ixon.getU64TrimmedLEAux 4) (byteArrayOfByteList (prependWordLE res.word .nil))
        (UInt64.ofNat res.word) := by
  match s with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    simp only [popWordLE] at h; subst h
    obtain ⟨hb0, hb1, hb2, hb3, hrest⟩ := hok
    have hp := prependWordLE_packWordLE b0 b1 b2 b3 hb0 hb1 hb2 hb3
    have h4' : Reads (Ixon.getU64TrimmedLEAux 4)
        (byteArrayOfByteList (.cons b0 (.cons b1 (.cons b2 (.cons b3 .nil)))))
        (UInt64.ofNat (packWordLE b0 b1 b2 b3)) := by
      have hr1 := reads_getU64TrimmedLEAux_1 hb3 .nil
      have hr2 := reads_getU64TrimmedLEAux_succ hb2 hr1 (by omega)
      have hr3 := reads_getU64TrimmedLEAux_succ hb1 hr2 (by omega)
      obtain ⟨c, hsp, _, _, hrc⟩ := reads_getU64TrimmedLEAux_succ hb0 hr3 (by omega)
      rw [byteListAppend_nil_right] at hsp
      rw [hsp]
      exact hrc
    refine ⟨packWordLE_lt b0 b1 b2 b3 hb0 hb1 hb2 hb3, hrest, (hp rest).symm, ?_, ?_, ?_⟩
    · rw [hp .nil]; exact ⟨hb0, hb1, hb2, hb3, trivial⟩
    · rw [hp .nil]; rfl
    · rw [hp .nil]; exact h4'
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil)) =>
    simp [popWordLE] at h; subst h; cases ht

private theorem popWordLE_ok_of_false_chain {s : ByteList}
    (h : (popWordLE s).ok = false) :
    popWordLE (popWordLE s).rest = { ok := false, word := 0, rest := s } := by
  match s with
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil)) => rfl
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp [popWordLE] at h

private theorem popWordLE_chain_ok {s : ByteList} {p1 p2 : PopWordLE}
    (h1 : popWordLE s = p1) (h2 : popWordLE p1.rest = p2) (hok : p2.ok = true) :
    p1.ok = true := by
  subst h1; subst h2
  cases h0 : (popWordLE s).ok with
  | true => rfl
  | false =>
    have hc := popWordLE_ok_of_false_chain h0
    rw [hc] at hok
    cases hok

theorem parseAddrWords_reads {s : ByteList} {res : ParseAddrWords}
    (hok : ByteListOk s) (h : parseAddrWords s = res) (ht : res.ok = true) :
    DigestWordsOk res.addr ∧
      ByteListOk res.rest ∧
      s = prependDigestWords res.addr res.rest ∧
      ByteListOk (digestWordsToByteList res.addr) ∧
      byteListLen (digestWordsToByteList res.addr) = 32 ∧
      PrefixReadsN (Ixon.Serialize.get : Ixon.GetM Address) 32 s res.rest
        (addressOfDigestWords res.addr) := by
  unfold parseAddrWords at h
  dsimp only at h
  generalize hp0 : popWordLE s = p0 at h
  generalize hp1 : popWordLE p0.rest = p1 at h
  generalize hp2 : popWordLE p1.rest = p2 at h
  generalize hp3 : popWordLE p2.rest = p3 at h
  generalize hp4 : popWordLE p3.rest = p4 at h
  generalize hp5 : popWordLE p4.rest = p5 at h
  generalize hp6 : popWordLE p5.rest = p6 at h
  generalize hp7 : popWordLE p6.rest = p7 at h
  cases h7 : p7.ok with
  | false => rw [h7] at h; subst h; cases ht
  | true =>
    rw [h7] at h; subst h
    have h6 := popWordLE_chain_ok hp6 hp7 h7
    have h5 := popWordLE_chain_ok hp5 hp6 h6
    have h4 := popWordLE_chain_ok hp4 hp5 h5
    have h3 := popWordLE_chain_ok hp3 hp4 h4
    have h2 := popWordLE_chain_ok hp2 hp3 h3
    have h1 := popWordLE_chain_ok hp1 hp2 h2
    have h0 := popWordLE_chain_ok hp0 hp1 h1
    obtain ⟨w0Lt, hr0, hs0, _, hl0, _⟩ := popWordLE_spec hok hp0 h0
    obtain ⟨w1Lt, hr1, hs1, _, hl1, _⟩ := popWordLE_spec hr0 hp1 h1
    obtain ⟨w2Lt, hr2, hs2, _, hl2, _⟩ := popWordLE_spec hr1 hp2 h2
    obtain ⟨w3Lt, hr3, hs3, _, hl3, _⟩ := popWordLE_spec hr2 hp3 h3
    obtain ⟨w4Lt, hr4, hs4, _, hl4, _⟩ := popWordLE_spec hr3 hp4 h4
    obtain ⟨w5Lt, hr5, hs5, _, hl5, _⟩ := popWordLE_spec hr4 hp5 h5
    obtain ⟨w6Lt, hr6, hs6, _, hl6, _⟩ := popWordLE_spec hr5 hp6 h6
    obtain ⟨w7Lt, hr7, hs7, _, hl7, _⟩ := popWordLE_spec hr6 hp7 h7
    let d : DigestWords := {
      w0 := p0.word, w1 := p1.word, w2 := p2.word, w3 := p3.word
      w4 := p4.word, w5 := p5.word, w6 := p6.word, w7 := p7.word
    }
    have hfull : s = prependDigestWords d p7.rest := by
      unfold prependDigestWords
      dsimp only [d]
      rw [← hs7, ← hs6, ← hs5, ← hs4, ← hs3, ← hs2, ← hs1, ← hs0]
    have hdigApp : prependDigestWords d p7.rest = byteListAppend (digestWordsToByteList d) p7.rest := rfl
    have hsp : s = byteListAppend (digestWordsToByteList d) p7.rest := hfull.trans hdigApp
    have hdigOk : ByteListOk (digestWordsToByteList d) := (byteListOk_append_inv (hsp ▸ hok)).1
    have hdigLen : byteListLen (digestWordsToByteList d) = 32 := byteListLen_digestWordsToByteList d
    refine ⟨⟨w0Lt, w1Lt, w2Lt, w3Lt, w4Lt, w5Lt, w6Lt, w7Lt⟩, hr7, hfull, hdigOk, hdigLen,
      digestWordsToByteList d, hsp, hdigOk, Nat.le_of_eq hdigLen.symm, ?_⟩
    exact ConstantTables.getAddress_reads (addressOfDigestWords d) (addressOfDigestWords_size d)

private theorem prependWordLE_append_eq {w : Nat} {a r : ByteList}
    (h : prependWordLE w .nil = a) : prependWordLE w r = byteListAppend a r := by
  rw [← h]; rfl

private theorem popWordLE_append_four : ∀ (a b : ByteList), ByteListOk a → byteListLen a = 4 →
    (popWordLE (byteListAppend a b)).ok = true ∧
    (popWordLE (byteListAppend a b)).rest = b ∧
    prependWordLE (popWordLE (byteListAppend a b)).word .nil = a
  | .cons x0 (.cons x1 (.cons x2 (.cons x3 .nil))), b, ⟨hx0, hx1, hx2, hx3, _⟩, _ =>
    ⟨rfl, rfl, prependWordLE_packWordLE x0 x1 x2 x3 hx0 hx1 hx2 hx3 .nil⟩
  | .nil, _, _, hl | .cons _ .nil, _, _, hl | .cons _ (.cons _ .nil), _, _, hl
  | .cons _ (.cons _ (.cons _ .nil)), _, _, hl
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), _, _, hl => by
    simp [byteListLen] at hl

private theorem byteList_split4 : ∀ {m : Nat} (xs : ByteList), ByteListOk xs → byteListLen xs = m + 4 →
    ∃ p q, xs = byteListAppend p q ∧ ByteListOk p ∧ ByteListOk q ∧
      byteListLen p = 4 ∧ byteListLen q = m
  | _, .cons x0 (.cons x1 (.cons x2 (.cons x3 tl))), ⟨hx0, hx1, hx2, hx3, htl⟩, hl => by
    refine ⟨.cons x0 (.cons x1 (.cons x2 (.cons x3 .nil))), tl, rfl,
      ⟨hx0, hx1, hx2, hx3, trivial⟩, htl, rfl, ?_⟩
    simp only [byteListLen] at hl; omega
  | _, .nil, _, hl | _, .cons _ .nil, _, hl | _, .cons _ (.cons _ .nil), _, hl
  | _, .cons _ (.cons _ (.cons _ .nil)), _, hl => by
    simp [byteListLen] at hl

theorem parseAddrWords_of_prefix {dBytes rest : ByteList}
    (hok : ByteListOk dBytes) (hlen : byteListLen dBytes = 32) :
    let res := parseAddrWords (byteListAppend dBytes rest)
    res.ok = true ∧ res.rest = rest ∧ digestWordsToByteList res.addr = dBytes := by
  obtain ⟨c0, r0, e0, ok0, okr0, l0, lr0⟩ := byteList_split4 dBytes hok hlen
  obtain ⟨c1, r1, e1, ok1, okr1, l1, lr1⟩ := byteList_split4 r0 okr0 lr0
  obtain ⟨c2, r2, e2, ok2, okr2, l2, lr2⟩ := byteList_split4 r1 okr1 lr1
  obtain ⟨c3, r3, e3, ok3, okr3, l3, lr3⟩ := byteList_split4 r2 okr2 lr2
  obtain ⟨c4, r4, e4, ok4, okr4, l4, lr4⟩ := byteList_split4 r3 okr3 lr3
  obtain ⟨c5, r5, e5, ok5, okr5, l5, lr5⟩ := byteList_split4 r4 okr4 lr4
  obtain ⟨c6, c7, e6, ok6, ok7, l6, l7⟩ := byteList_split4 r5 okr5 lr5
  subst e0; subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
  simp only [byteListAppend_assoc]
  obtain ⟨_, p0r, p0w⟩ := popWordLE_append_four c0 _ ok0 l0
  obtain ⟨_, p1r, p1w⟩ := popWordLE_append_four c1 _ ok1 l1
  obtain ⟨_, p2r, p2w⟩ := popWordLE_append_four c2 _ ok2 l2
  obtain ⟨_, p3r, p3w⟩ := popWordLE_append_four c3 _ ok3 l3
  obtain ⟨_, p4r, p4w⟩ := popWordLE_append_four c4 _ ok4 l4
  obtain ⟨_, p5r, p5w⟩ := popWordLE_append_four c5 _ ok5 l5
  obtain ⟨_, p6r, p6w⟩ := popWordLE_append_four c6 _ ok6 l6
  obtain ⟨p7ok, p7r, p7w⟩ := popWordLE_append_four c7 rest ok7 l7
  dsimp only [parseAddrWords]
  rw [p0r, p1r, p2r, p3r, p4r, p5r, p6r, p7ok, p7r]
  refine ⟨rfl, rfl, ?_⟩
  unfold digestWordsToByteList prependDigestWords
  rw [prependWordLE_append_eq p0w, prependWordLE_append_eq p1w,
    prependWordLE_append_eq p2w, prependWordLE_append_eq p3w,
    prependWordLE_append_eq p4w, prependWordLE_append_eq p5w,
    prependWordLE_append_eq p6w, p7w]

theorem addressOfDigestWords_ofAddress {a : Address} (hsz : a.hash.size = 32) :
    addressOfDigestWords (digestWordsOfAddress a) = a := by
  unfold digestWordsOfAddress digestWordsOfByteList
  have hok := byteListOk_ofByteArray a.hash
  have hlen : byteListLen (byteListOfByteArray a.hash) = 32 := by
    rw [byteListLen_ofByteArray, hsz]
  have hp := parseAddrWords_of_prefix (rest := .nil) hok hlen
  dsimp only at hp
  rw [byteListAppend_nil_right] at hp
  unfold addressOfDigestWords addressOfByteList byteListOfAddress
  rw [hp.2.2]
  cases a with
  | mk ba =>
    exact congrArg Address.mk (byteArrayOfByteList_ofByteArray ba)

theorem digestWordsOk_ofAddress {a : Address} (hsz : a.hash.size = 32) :
    DigestWordsOk (digestWordsOfAddress a) := by
  unfold digestWordsOfAddress digestWordsOfByteList byteListOfAddress
  have hok := byteListOk_ofByteArray a.hash
  have hlen : byteListLen (byteListOfByteArray a.hash) = 32 := by
    rw [byteListLen_ofByteArray, hsz]
  have hp := parseAddrWords_of_prefix (rest := .nil) hok hlen
  dsimp only at hp
  rw [byteListAppend_nil_right] at hp
  exact (parseAddrWords_reads hok rfl hp.1).1

theorem parseOptAddrWords_reads {s : ByteList} {res : ParseOptAddrWords}
    (hok : ByteListOk s) (h : parseOptAddrWords s = res) (ht : res.ok = true) :
    (res.hasAddr = true → DigestWordsOk res.addr) ∧
      ByteListOk res.rest ∧
      PrefixReadsN Claim.getOptAddr 1 s res.rest
        (if res.hasAddr then some (addressOfDigestWords res.addr) else none) := by
  cases s with
  | nil => simp [parseOptAddrWords] at h; subst h; cases ht
  | cons tag rest =>
    unfold parseOptAddrWords at h
    cases h0 : Nat.beq tag 0 with
    | true =>
      simp only [h0] at h; subst h
      have htag : tag = 0 := Nat.eq_of_beq_eq_true h0
      subst htag
      refine ⟨(fun hf => nomatch hf), hok.2, ?_⟩
      have htagR : PrefixReadsN Ixon.getU8 1 (.cons 0 rest) rest (0 : UInt8) :=
        getU8_reads_byteList 0 (by decide) rest
      unfold Claim.getOptAddr
      exact PrefixReadsN.weaken (by omega) (htagR.bind (by
        simp only [beq_self_eq_true, ↓reduceIte]
        exact PrefixReadsN.pure (none : Option Address)))
    | false =>
      simp only [h0] at h
      cases h1 : Nat.beq tag 1 with
      | false => simp only [h1] at h; subst h; cases ht
      | true =>
        simp only [h1] at h
        have htag : tag = 1 := Nat.eq_of_beq_eq_true h1
        subst htag
        cases hp : (parseAddrWords rest).ok with
        | false => simp only [hp] at h; subst h; cases ht
        | true =>
          simp only [hp] at h; subst h
          obtain ⟨hdok, hrest, _, _, _, hrA⟩ := parseAddrWords_reads hok.2 rfl hp
          refine ⟨fun _ => hdok, hrest, ?_⟩
          have htagR : PrefixReadsN Ixon.getU8 1 (.cons 1 rest) rest (1 : UInt8) :=
            getU8_reads_byteList 1 (by decide) rest
          unfold Claim.getOptAddr
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
          simp only [show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte]
          exact (hrA.bind (PrefixReadsN.pure (some (addressOfDigestWords (parseAddrWords rest).addr)))).toZero

private theorem uint64_u8_fold4 (b0 b1 b2 b3 : UInt8) :
    b0.toUInt64 ||| ((b1.toUInt64 ||| ((b2.toUInt64 ||| ((b3.toUInt64 ||| ((0 : UInt64) <<< 8)) <<< 8)) <<< 8)) <<< 8) =
      UInt64.ofNat (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have h3 : b3.toUInt64 ||| ((0 : UInt64) <<< 8) = UInt64.ofNat b3.toNat := by
    have h := uint64_ofNat_lowByte_or hb3 (by decide : 0 < 2 ^ 56)
    rw [UInt8.ofNat_toNat, Nat.mul_zero, Nat.add_zero] at h
    exact h
  have h2 : b2.toUInt64 ||| (UInt64.ofNat b3.toNat <<< 8) =
      UInt64.ofNat (b2.toNat + 256 * b3.toNat) := by
    have h := uint64_ofNat_lowByte_or hb2 (by omega : b3.toNat < 2 ^ 56)
    rw [UInt8.ofNat_toNat] at h
    exact h
  have h1 : b1.toUInt64 ||| (UInt64.ofNat (b2.toNat + 256 * b3.toNat) <<< 8) =
      UInt64.ofNat (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
    have h := uint64_ofNat_lowByte_or hb1 (by omega : b2.toNat + 256 * b3.toNat < 2 ^ 56)
    rw [UInt8.ofNat_toNat] at h
    exact h
  have h0 : b0.toUInt64 ||| (UInt64.ofNat (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) <<< 8) =
      UInt64.ofNat (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) := by
    have h := uint64_ofNat_lowByte_or hb0 (by omega : b1.toNat + 256 * (b2.toNat + 256 * b3.toNat) < 2 ^ 56)
    rw [UInt8.ofNat_toNat] at h
    exact h
  rw [h3, h2, h1, h0]

private theorem uint64_u8_fold8_eq (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    b0.toUInt64 ||| ((b1.toUInt64 ||| ((b2.toUInt64 ||| ((b3.toUInt64 |||
      ((b4.toUInt64 ||| ((b5.toUInt64 ||| ((b6.toUInt64 ||| ((b7.toUInt64 |||
      ((0 : UInt64) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8) =
    (b0.toUInt64 ||| ((b1.toUInt64 ||| ((b2.toUInt64 ||| ((b3.toUInt64 ||| ((0 : UInt64) <<< 8)) <<< 8)) <<< 8)) <<< 8)) |||
    ((b4.toUInt64 ||| ((b5.toUInt64 ||| ((b6.toUInt64 ||| ((b7.toUInt64 ||| ((0 : UInt64) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 32) := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  rw [uint64_u8_fold4 b4 b5 b6 b7, uint64_u8_fold4 b0 b1 b2 b3]
  let hi := b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))
  let lo := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
  have hlo : lo < 2 ^ 32 := by omega
  have hhi : hi < 2 ^ 32 := by omega
  have r3 : b3.toUInt64 ||| (UInt64.ofNat hi <<< 8) = UInt64.ofNat (b3.toNat + 256 * hi) := by
    have h := uint64_ofNat_lowByte_or hb3 (by omega : hi < 2 ^ 56)
    rw [UInt8.ofNat_toNat] at h
    exact h
  have r2 : b2.toUInt64 ||| (UInt64.ofNat (b3.toNat + 256 * hi) <<< 8) =
      UInt64.ofNat (b2.toNat + 256 * (b3.toNat + 256 * hi)) := by
    have h := uint64_ofNat_lowByte_or hb2 (by omega : b3.toNat + 256 * hi < 2 ^ 56)
    rw [UInt8.ofNat_toNat] at h
    exact h
  have r1 : b1.toUInt64 ||| (UInt64.ofNat (b2.toNat + 256 * (b3.toNat + 256 * hi)) <<< 8) =
      UInt64.ofNat (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * hi))) := by
    have h := uint64_ofNat_lowByte_or hb1 (by omega : b2.toNat + 256 * (b3.toNat + 256 * hi) < 2 ^ 56)
    rw [UInt8.ofNat_toNat] at h
    exact h
  have r0 : b0.toUInt64 ||| (UInt64.ofNat (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * hi))) <<< 8) =
      UInt64.ofNat (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * hi)))) := by
    have h := uint64_ofNat_lowByte_or hb0 (by omega : b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * hi)) < 2 ^ 56)
    rw [UInt8.ofNat_toNat] at h
    exact h
  change b0.toUInt64 ||| ((b1.toUInt64 ||| ((b2.toUInt64 ||| ((b3.toUInt64 ||| (UInt64.ofNat hi <<< 8)) <<< 8)) <<< 8)) <<< 8) =
    UInt64.ofNat lo ||| (UInt64.ofNat hi <<< 32)
  rw [r3, r2, r1, r0, uint64_ofNat_or_u32 hlo hhi]
  exact congrArg UInt64.ofNat (by omega)

private theorem getU64TrimmedLEAux_8_split {lo hi : Nat} {cLo cHi : ByteList}
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32)
    (rLo : Reads (Ixon.getU64TrimmedLEAux 4) (byteArrayOfByteList cLo) (UInt64.ofNat lo))
    (rHi : Reads (Ixon.getU64TrimmedLEAux 4) (byteArrayOfByteList cHi) (UInt64.ofNat hi)) :
    Reads (Ixon.getU64TrimmedLEAux 8) (byteArrayOfByteList (byteListAppend cLo cHi))
      (UInt64.ofNat (lo + 2 ^ 32 * hi)) := by
  have h8 : Ixon.getU64TrimmedLEAux 8 =
      (do
        let a ← Ixon.getU64TrimmedLEAux 4
        let b ← Ixon.getU64TrimmedLEAux 4
        pure (a ||| (b <<< 32))) := by
    funext st
    simp only [Ixon.getU64TrimmedLEAux, bind, EStateM.bind, pure, EStateM.pure]
    cases Ixon.getU8 st with
    | error _ _ => rfl
    | ok b0 s1 =>
      dsimp only
      cases Ixon.getU8 s1 with
      | error _ _ => rfl
      | ok b1 s2 =>
        dsimp only
        cases Ixon.getU8 s2 with
        | error _ _ => rfl
        | ok b2 s3 =>
          dsimp only
          cases Ixon.getU8 s3 with
          | error _ _ => rfl
          | ok b3 s4 =>
            dsimp only
            cases Ixon.getU8 s4 with
            | error _ _ => rfl
            | ok b4 s5 =>
              dsimp only
              cases Ixon.getU8 s5 with
              | error _ _ => rfl
              | ok b5 s6 =>
                dsimp only
                cases Ixon.getU8 s6 with
                | error _ _ => rfl
                | ok b6 s7 =>
                  dsimp only
                  cases Ixon.getU8 s7 with
                  | error _ _ => rfl
                  | ok b7 s8 =>
                    dsimp only
                    simp only [EStateM.Result.ok.injEq, and_true]
                    exact uint64_u8_fold8_eq b0 b1 b2 b3 b4 b5 b6 b7
  rw [h8, byteArrayOfByteList_append, ← @ByteArray.append_empty (byteArrayOfByteList cHi)]
  refine Reads.bind rLo (Reads.bind rHi ?_)
  rw [uint64_ofNat_or_u32 hlo hhi]
  exact Reads.pure _

private theorem addU64Split_ok_spec {offHi offLo hi32 lo32 : Nat}
    (hoffLo : offLo < 4294967296) (hlo32 : lo32 < 4294967296)
    (hok : (addU64Split offHi offLo hi32 lo32).ok = true) :
    (addU64Split offHi offLo hi32 lo32).lo < 4294967296 ∧
    (addU64Split offHi offLo hi32 lo32).hi < 4294967296 ∧
    (addU64Split offHi offLo hi32 lo32).hi * 4294967296 + (addU64Split offHi offLo hi32 lo32).lo =
      (offHi * 4294967296 + offLo) + (lo32 + 4294967296 * hi32) := by
  by_cases h1 : offLo + lo32 < 4294967296
  · by_cases h2 : offHi + hi32 < 4294967296
    · unfold addU64Split two32
      dsimp only
      rw [ite_eq_left h1, ite_eq_left h2]
      dsimp only
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · unfold addU64Split two32 at hok
      dsimp only at hok
      rw [ite_eq_left h1, ite_eq_right h2] at hok
      cases hok
  · by_cases h2 : offHi + hi32 + 1 < 4294967296
    · unfold addU64Split two32
      dsimp only
      rw [ite_eq_right h1, ite_eq_left h2]
      dsimp only
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · unfold addU64Split two32 at hok
      dsimp only at hok
      rw [ite_eq_right h1, ite_eq_right h2] at hok
      cases hok

theorem parseTagNWide_reads {f flag c r2 r3 r4 r5Lo : Nat} {s : ByteList} {res : ParseTagN}
    (hf : f = 0 ∨ f = 2 ∨ f = 4)
    (hr2 : Ixon.tagNEnd2 f = r2)
    (hr3 : Ixon.tagNEnd3 f = r3)
    (hr4 : Ixon.tagNEnd4 f = r4)
    (hr5 : Ixon.tagNEnd5 f = 4294967296 + r5Lo)
    (hok : ByteListOk s)
    (h : parseTagNWide flag c r2 r3 r4 r5Lo s = res)
    (ht : res.ok = true) :
    res.flag = flag ∧ res.lo32 < 4294967296 ∧ res.hi32 < 4294967296 ∧ ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getTagNWide f (UInt8.ofNat flag) c) 2 s res.rest
        ⟨UInt8.ofNat flag, UInt64.ofNat (res.hi32 * 4294967296 + res.lo32)⟩ := by
  have hr2lt : r2 < 65536 := by
    rcases hf with rfl | rfl | rfl <;> (rw [← hr2]; decide)
  have hr3lt : r3 < 131072 := by
    rcases hf with rfl | rfl | rfl <;> (rw [← hr3]; decide)
  have hr4lt : r4 < 33554432 := by
    rcases hf with rfl | rfl | rfl <;> (rw [← hr4]; decide)
  have hr5lt : r5Lo < 33554432 := by
    rcases hf with rfl | rfl | rfl
    · have h5 : Ixon.tagNEnd5 0 = 4311826560 := by decide
      omega
    · have h5 : Ixon.tagNEnd5 2 = 4311814176 := by decide
      omega
    · have h5 : Ixon.tagNEnd5 4 = 4311811080 := by decide
      omega
  cases c with
  | zero =>
    simp only [parseTagNWide] at h
    cases hx : (parseU32TrimmedLE 2 s).ok with
    | false => simp only [hx] at h; subst h; cases ht
    | true =>
      simp only [hx] at h; subst h
      obtain ⟨_, hvlt, hrest, hpr⟩ := parseU32TrimmedLE_reads hok rfl hx
      obtain ⟨hloLt, hhiLt, hvalEq⟩ := addU64Split_ok_spec (by omega) (by omega) ht
      have hvalEq' : (addU64Split 0 r2 0 (parseU32TrimmedLE 2 s).val).hi * 4294967296 +
          (addU64Split 0 r2 0 (parseU32TrimmedLE 2 s).val).lo =
          r2 + (parseU32TrimmedLE 2 s).val := by omega
      refine ⟨rfl, hloLt, hhiLt, hrest, ?_⟩
      unfold Ixon.getTagNWide
      simp only [↓reduceIte, hr2]
      refine PrefixReadsN.bind_ge (Nat.le_refl 2) hpr ?_
      have htoNat : (UInt64.ofNat (parseU32TrimmedLE 2 s).val).toNat = (parseU32TrimmedLE 2 s).val :=
        uint64_toNat_ofNat_lt (by omega)
      rw [htoNat, hvalEq']
      exact PrefixReadsN.pure _
  | succ c1 =>
    cases c1 with
    | zero =>
      simp only [parseTagNWide] at h
      cases hx : (parseU32TrimmedLE 3 s).ok with
      | false => simp only [hx] at h; subst h; cases ht
      | true =>
        simp only [hx] at h; subst h
        obtain ⟨_, hvlt, hrest, hpr⟩ := parseU32TrimmedLE_reads hok rfl hx
        obtain ⟨hloLt, hhiLt, hvalEq⟩ := addU64Split_ok_spec (by omega) (by omega) ht
        have hvalEq' : (addU64Split 0 r3 0 (parseU32TrimmedLE 3 s).val).hi * 4294967296 +
            (addU64Split 0 r3 0 (parseU32TrimmedLE 3 s).val).lo =
            r3 + (parseU32TrimmedLE 3 s).val := by omega
        refine ⟨rfl, hloLt, hhiLt, hrest, ?_⟩
        unfold Ixon.getTagNWide
        simp only [Nat.succ_ne_zero, ↓reduceIte, hr3]
        refine PrefixReadsN.bind_ge (by decide) hpr ?_
        have htoNat : (UInt64.ofNat (parseU32TrimmedLE 3 s).val).toNat = (parseU32TrimmedLE 3 s).val :=
          uint64_toNat_ofNat_lt (by omega)
        rw [htoNat, hvalEq']
        exact PrefixReadsN.pure _
    | succ c2 =>
      cases c2 with
      | zero =>
        simp only [parseTagNWide] at h
        cases hx : (parseU32TrimmedLE 4 s).ok with
        | false => simp only [hx] at h; subst h; cases ht
        | true =>
          simp only [hx] at h; subst h
          obtain ⟨_, hvlt, hrest, hpr⟩ := parseU32TrimmedLE_reads hok rfl hx
          obtain ⟨hloLt, hhiLt, hvalEq⟩ := addU64Split_ok_spec (by omega) (by omega) ht
          have hvalEq' : (addU64Split 0 r4 0 (parseU32TrimmedLE 4 s).val).hi * 4294967296 +
              (addU64Split 0 r4 0 (parseU32TrimmedLE 4 s).val).lo =
              r4 + (parseU32TrimmedLE 4 s).val := by omega
          refine ⟨rfl, hloLt, hhiLt, hrest, ?_⟩
          unfold Ixon.getTagNWide
          simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, hr4]
          refine PrefixReadsN.bind_ge (by decide) hpr ?_
          have htoNat : (UInt64.ofNat (parseU32TrimmedLE 4 s).val).toNat = (parseU32TrimmedLE 4 s).val :=
            uint64_toNat_ofNat_lt (by omega)
          rw [htoNat, hvalEq']
          exact PrefixReadsN.pure _
      | succ c3 =>
        cases c3 with
        | zero =>
          simp only [parseTagNWide] at h
          cases hlo : (popWordLE s).ok with
          | false => simp only [hlo] at h; subst h; cases ht
          | true =>
            simp only [hlo] at h
            cases hhi : (popWordLE (popWordLE s).rest).ok with
            | false => simp only [hhi] at h; subst h; cases ht
            | true =>
              simp only [hhi] at h; subst h
              obtain ⟨wLoLt, hrLo, hsLo, hokLo, hlLo, rLo⟩ := popWordLE_spec hok rfl hlo
              obtain ⟨wHiLt, hrHi, hsHi, hokHi, hlHi, rHi⟩ := popWordLE_spec hrLo rfl hhi
              obtain ⟨hloLt, hhiLt, hvalEq⟩ := addU64Split_ok_spec (by omega) wLoLt ht
              have hvalEq' : (addU64Split 1 r5Lo (popWordLE (popWordLE s).rest).word (popWordLE s).word).hi * 4294967296 +
                  (addU64Split 1 r5Lo (popWordLE (popWordLE s).rest).word (popWordLE s).word).lo =
                  (4294967296 + r5Lo) + ((popWordLE s).word + 4294967296 * (popWordLE (popWordLE s).rest).word) := by
                omega
              have hlt64 : (4294967296 + r5Lo) +
                  ((popWordLE s).word + 4294967296 * (popWordLE (popWordLE s).rest).word) < 2 ^ 64 := by
                omega
              have hsp8 : s = byteListAppend (byteListAppend (prependWordLE (popWordLE s).word .nil)
                  (prependWordLE (popWordLE (popWordLE s).rest).word .nil))
                  (popWordLE (popWordLE s).rest).rest :=
                calc s = prependWordLE (popWordLE s).word (popWordLE s).rest := hsLo
                  _ = byteListAppend (prependWordLE (popWordLE s).word .nil) (popWordLE s).rest :=
                        prependWordLE_append_eq rfl
                  _ = byteListAppend (prependWordLE (popWordLE s).word .nil)
                        (prependWordLE (popWordLE (popWordLE s).rest).word (popWordLE (popWordLE s).rest).rest) :=
                        congrArg (byteListAppend _) hsHi
                  _ = byteListAppend (prependWordLE (popWordLE s).word .nil)
                        (byteListAppend (prependWordLE (popWordLE (popWordLE s).rest).word .nil)
                          (popWordLE (popWordLE s).rest).rest) :=
                        congrArg (byteListAppend _) (prependWordLE_append_eq rfl)
                  _ = _ := (byteListAppend_assoc _ _ _).symm
              have hr8 : PrefixReadsN (Ixon.getU64TrimmedLEAux 8) 8 s
                  (popWordLE (popWordLE s).rest).rest
                  (UInt64.ofNat ((popWordLE s).word + 2 ^ 32 * (popWordLE (popWordLE s).rest).word)) :=
                ⟨_, hsp8, byteListOk_append hokLo hokHi, by rw [byteListLen_append, hlLo, hlHi]; exact Nat.le_refl 8,
                  getU64TrimmedLEAux_8_split wLoLt wHiLt rLo rHi⟩
              refine ⟨rfl, hloLt, hhiLt, hrHi, ?_⟩
              unfold Ixon.getTagNWide
              simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
                show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hr5]
              refine PrefixReadsN.bind_ge (by decide) hr8 ?_
              have htoNat : (UInt64.ofNat ((popWordLE s).word + 2 ^ 32 * (popWordLE (popWordLE s).rest).word)).toNat =
                  (popWordLE s).word + 4294967296 * (popWordLE (popWordLE s).rest).word :=
                uint64_toNat_ofNat_lt (by omega)
              rw [htoNat, ite_eq_left hlt64, hvalEq']
              exact PrefixReadsN.pure _
        | succ _ =>
          simp only [parseTagNWide] at h; subst h; cases ht

theorem parseTagN0_reads {s : ByteList} {res : ParseTagN}
    (hok : ByteListOk s) (h : parseTagN0 s = res) (ht : res.ok = true) :
    res.flag = 0 ∧ res.lo32 < 4294967296 ∧ res.hi32 < 4294967296 ∧ ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getTagN 0) 1 s res.rest
        ⟨0, UInt64.ofNat (res.hi32 * 4294967296 + res.lo32)⟩ := by
  cases s with
  | nil => simp [parseTagN0] at h; subst h; cases ht
  | cons b rest =>
    obtain ⟨hb, hrest⟩ := hok
    have hbToNat : (UInt8.ofNat b).toNat = b := uint8_toNat_ofNat_lt hb
    have hbR : PrefixReadsN Ixon.getU8 1 (.cons b rest) rest (UInt8.ofNat b) :=
      getU8_reads_byteList b hb rest
    unfold parseTagN0 at h
    dsimp only at h
    split at h
    · rename_i hlt128
      subst h
      refine ⟨rfl, by dsimp only; omega, by dsimp only; decide, hrest, ?_⟩
      unfold Ixon.getTagN
      refine PrefixReadsN.bind_ge (Nat.le_refl 1) hbR ?_
      simp only [hbToNat, show 2 ^ (8 - 0) = 256 by decide, Nat.div_eq_of_lt hb,
        Nat.mod_eq_of_lt hb, show 2 ^ (8 - 0 - 1) = 128 by decide, ite_eq_left hlt128,
        Nat.zero_mul, Nat.zero_add]
      exact PrefixReadsN.pure _
    · rename_i hge128
      split at h
      · rename_i hlt192
        cases rest with
        | nil => subst h; cases ht
        | cons lo rest2 =>
          subst h
          obtain ⟨hlo, hrest2⟩ := hrest
          have hloToNat : (UInt8.ofNat lo).toNat = lo := uint8_toNat_ofNat_lt hlo
          have hloR : PrefixReadsN Ixon.getU8 1 (.cons lo rest2) rest2 (UInt8.ofNat lo) :=
            getU8_reads_byteList lo hlo rest2
          refine ⟨rfl, by dsimp only; omega, by dsimp only; decide, hrest2, ?_⟩
          unfold Ixon.getTagN
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hbR ?_
          simp only [hbToNat, show 2 ^ (8 - 0) = 256 by decide, Nat.div_eq_of_lt hb,
            Nat.mod_eq_of_lt hb, show 2 ^ (8 - 0 - 1) = 128 by decide,
            show 2 ^ (8 - 0 - 2) = 64 by decide, show Ixon.tagNEnd1 0 = 128 by decide,
            ite_eq_right hge128, ite_eq_left (show b - 128 < 64 by omega),
            Nat.zero_mul, Nat.zero_add]
          refine PrefixReadsN.bind_ge (Nat.zero_le 1) hloR ?_
          rw [hloToNat]
          exact PrefixReadsN.pure _
      · rename_i hge192
        cases hrw : (parseTagNWide 0 (b - 192) 16512 82048 16859264 16859264 rest).ok with
        | false => simp only [hrw] at h; subst h; cases ht
        | true =>
          simp only [hrw] at h
          obtain ⟨hfl, hlo32, hhi32, hrest', hwide⟩ :=
            parseTagNWide_reads (f := 0) (Or.inl rfl) (by decide) (by decide)
              (by decide) (by decide) hrest h ht
          refine ⟨hfl, hlo32, hhi32, hrest', ?_⟩
          unfold Ixon.getTagN
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hbR ?_
          simp only [hbToNat, show 2 ^ (8 - 0) = 256 by decide, Nat.div_eq_of_lt hb,
            Nat.mod_eq_of_lt hb, show 2 ^ (8 - 0 - 1) = 128 by decide,
            show 2 ^ (8 - 0 - 2) = 64 by decide,
            ite_eq_right hge128, ite_eq_right (show ¬ b - 128 < 64 by omega)]
          rw [show b - 128 - 64 = b - 192 by omega]
          exact hwide.toZero

theorem parseTagN2_reads {s : ByteList} {res : ParseTagN}
    (hok : ByteListOk s) (h : parseTagN2 s = res) (ht : res.ok = true) :
    res.flag < 4 ∧ res.lo32 < 4294967296 ∧ res.hi32 < 4294967296 ∧ ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getTagN 2) 1 s res.rest
        ⟨UInt8.ofNat res.flag, UInt64.ofNat (res.hi32 * 4294967296 + res.lo32)⟩ := by
  cases s with
  | nil => simp [parseTagN2] at h; subst h; cases ht
  | cons b rest =>
    obtain ⟨hb, hrest⟩ := hok
    have hbToNat : (UInt8.ofNat b).toNat = b := uint8_toNat_ofNat_lt hb
    have hbR : PrefixReadsN Ixon.getU8 1 (.cons b rest) rest (UInt8.ofNat b) :=
      getU8_reads_byteList b hb rest
    have hflLt : b / 64 < 4 := by omega
    unfold parseTagN2 splitTag2 at h
    dsimp only at h
    rw [show Nat.div b 64 = b / 64 from rfl, show Nat.mod b 64 = b % 64 from rfl] at h
    cases h32 : Nat.blt (b % 64) 32 with
    | true =>
      simp only [h32] at h; subst h
      have hp : b % 64 < 32 := Nat.le_of_ble_eq_true h32
      refine ⟨hflLt, by dsimp only; omega, by dsimp only; decide, hrest, ?_⟩
      unfold Ixon.getTagN
      refine PrefixReadsN.bind_ge (Nat.le_refl 1) hbR ?_
      simp only [hbToNat, show 2 ^ (8 - 2) = 64 by decide,
        show 2 ^ (8 - 2 - 1) = 32 by decide, ite_eq_left hp,
        Nat.zero_mul, Nat.zero_add]
      exact PrefixReadsN.pure _
    | false =>
      simp only [h32] at h
      have hge32 : ¬ b % 64 < 32 := fun hlt => by
        unfold Nat.blt at h32; rw [Nat.ble_eq_true_of_le hlt] at h32; cases h32
      cases h48 : Nat.blt (b % 64) 48 with
      | true =>
        simp only [h48] at h
        have hp : b % 64 < 48 := Nat.le_of_ble_eq_true h48
        cases rest with
        | nil => subst h; cases ht
        | cons lo rest2 =>
          subst h
          obtain ⟨hlo, hrest2⟩ := hrest
          have hloToNat : (UInt8.ofNat lo).toNat = lo := uint8_toNat_ofNat_lt hlo
          have hloR : PrefixReadsN Ixon.getU8 1 (.cons lo rest2) rest2 (UInt8.ofNat lo) :=
            getU8_reads_byteList lo hlo rest2
          refine ⟨hflLt, by dsimp only; omega, by dsimp only; decide, hrest2, ?_⟩
          unfold Ixon.getTagN
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hbR ?_
          simp only [hbToNat, show 2 ^ (8 - 2) = 64 by decide,
            show 2 ^ (8 - 2 - 1) = 32 by decide, show 2 ^ (8 - 2 - 2) = 16 by decide,
            show Ixon.tagNEnd1 2 = 32 by decide,
            ite_eq_right hge32, ite_eq_left (show b % 64 - 32 < 16 by omega),
            Nat.zero_mul, Nat.zero_add]
          refine PrefixReadsN.bind_ge (Nat.zero_le 1) hloR ?_
          rw [hloToNat]
          exact PrefixReadsN.pure _
      | false =>
        simp only [h48] at h
        have hge48 : ¬ b % 64 < 48 := fun hlt => by
          unfold Nat.blt at h48; rw [Nat.ble_eq_true_of_le hlt] at h48; cases h48
        cases hrw : (parseTagNWide (b / 64) (b % 64 - 48) 4128 69664 16846880 16846880 rest).ok with
        | false => simp only [hrw] at h; subst h; cases ht
        | true =>
          simp only [hrw] at h
          obtain ⟨hfl, hlo32, hhi32, hrest', hwide⟩ :=
            parseTagNWide_reads (f := 2) (Or.inr (Or.inl rfl)) (by decide) (by decide)
              (by decide) (by decide) hrest h ht
          refine ⟨hfl ▸ hflLt, hlo32, hhi32, hrest', ?_⟩
          rw [hfl]
          unfold Ixon.getTagN
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hbR ?_
          simp only [hbToNat, show 2 ^ (8 - 2) = 64 by decide,
            show 2 ^ (8 - 2 - 1) = 32 by decide, show 2 ^ (8 - 2 - 2) = 16 by decide,
            ite_eq_right hge32, ite_eq_right (show ¬ b % 64 - 32 < 16 by omega)]
          rw [show b % 64 - 32 - 16 = b % 64 - 48 by omega]
          exact hwide.toZero

theorem parseTagN4_reads {s : ByteList} {res : ParseTagN}
    (hok : ByteListOk s) (h : parseTagN4 s = res) (ht : res.ok = true) :
    res.flag < 16 ∧ res.lo32 < 4294967296 ∧ res.hi32 < 4294967296 ∧ ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getTagN 4) 1 s res.rest
        ⟨UInt8.ofNat res.flag, UInt64.ofNat (res.hi32 * 4294967296 + res.lo32)⟩ := by
  cases s with
  | nil => simp [parseTagN4] at h; subst h; cases ht
  | cons b rest =>
    obtain ⟨hb, hrest⟩ := hok
    have hbToNat : (UInt8.ofNat b).toNat = b := uint8_toNat_ofNat_lt hb
    have hbR : PrefixReadsN Ixon.getU8 1 (.cons b rest) rest (UInt8.ofNat b) :=
      getU8_reads_byteList b hb rest
    have hflLt : b / 16 < 16 := by omega
    unfold parseTagN4 splitTag4 at h
    dsimp only at h
    rw [show Nat.div b 16 = b / 16 from rfl, show Nat.mod b 16 = b % 16 from rfl] at h
    cases h8 : Nat.blt (b % 16) 8 with
    | true =>
      simp only [h8] at h; subst h
      have hp : b % 16 < 8 := Nat.le_of_ble_eq_true h8
      refine ⟨hflLt, by dsimp only; omega, by dsimp only; decide, hrest, ?_⟩
      unfold Ixon.getTagN
      refine PrefixReadsN.bind_ge (Nat.le_refl 1) hbR ?_
      simp only [hbToNat, show 2 ^ (8 - 4) = 16 by decide,
        show 2 ^ (8 - 4 - 1) = 8 by decide, ite_eq_left hp,
        Nat.zero_mul, Nat.zero_add]
      exact PrefixReadsN.pure _
    | false =>
      simp only [h8] at h
      have hge8 : ¬ b % 16 < 8 := fun hlt => by
        unfold Nat.blt at h8; rw [Nat.ble_eq_true_of_le hlt] at h8; cases h8
      cases h12 : Nat.blt (b % 16) 12 with
      | true =>
        simp only [h12] at h
        have hp : b % 16 < 12 := Nat.le_of_ble_eq_true h12
        cases rest with
        | nil => subst h; cases ht
        | cons lo rest2 =>
          subst h
          obtain ⟨hlo, hrest2⟩ := hrest
          have hloToNat : (UInt8.ofNat lo).toNat = lo := uint8_toNat_ofNat_lt hlo
          have hloR : PrefixReadsN Ixon.getU8 1 (.cons lo rest2) rest2 (UInt8.ofNat lo) :=
            getU8_reads_byteList lo hlo rest2
          refine ⟨hflLt, by dsimp only; omega, by dsimp only; decide, hrest2, ?_⟩
          unfold Ixon.getTagN
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hbR ?_
          simp only [hbToNat, show 2 ^ (8 - 4) = 16 by decide,
            show 2 ^ (8 - 4 - 1) = 8 by decide, show 2 ^ (8 - 4 - 2) = 4 by decide,
            show Ixon.tagNEnd1 4 = 8 by decide,
            ite_eq_right hge8, ite_eq_left (show b % 16 - 8 < 4 by omega),
            Nat.zero_mul, Nat.zero_add]
          refine PrefixReadsN.bind_ge (Nat.zero_le 1) hloR ?_
          rw [hloToNat]
          exact PrefixReadsN.pure _
      | false =>
        simp only [h12] at h
        have hge12 : ¬ b % 16 < 12 := fun hlt => by
          unfold Nat.blt at h12; rw [Nat.ble_eq_true_of_le hlt] at h12; cases h12
        cases hrw : (parseTagNWide (b / 16) (b % 16 - 12) 1032 66568 16843784 16843784 rest).ok with
        | false => simp only [hrw] at h; subst h; cases ht
        | true =>
          simp only [hrw] at h
          obtain ⟨hfl, hlo32, hhi32, hrest', hwide⟩ :=
            parseTagNWide_reads (f := 4) (Or.inr (Or.inr rfl)) (by decide) (by decide)
              (by decide) (by decide) hrest h ht
          refine ⟨hfl ▸ hflLt, hlo32, hhi32, hrest', ?_⟩
          rw [hfl]
          unfold Ixon.getTagN
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hbR ?_
          simp only [hbToNat, show 2 ^ (8 - 4) = 16 by decide,
            show 2 ^ (8 - 4 - 1) = 8 by decide, show 2 ^ (8 - 4 - 2) = 4 by decide,
            ite_eq_right hge8, ite_eq_right (show ¬ b % 16 - 8 < 4 by omega)]
          rw [show b % 16 - 8 - 4 = b % 16 - 12 by omega]
          exact hwide.toZero

theorem parseTagN0Small_reads {s : ByteList} {res : ParseSmallNat}
    (hok : ByteListOk s) (h : parseTagN0Small s = res) (ht : res.ok = true) :
    res.val < 4294967296 ∧ ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getTagN 0) 1 s res.rest ⟨0, UInt64.ofNat res.val⟩ := by
  unfold parseTagN0Small at h
  cases ht0 : (parseTagN0 s).ok with
  | false => simp only [ht0] at h; subst h; cases ht
  | true =>
    simp only [ht0] at h
    cases hhi : (parseTagN0 s).hi32 with
    | succ _ => simp only [hhi] at h; subst h; cases ht
    | zero =>
      simp only [hhi] at h; subst h
      obtain ⟨_, hlo, _, hrest, hr⟩ := parseTagN0_reads hok rfl ht0
      rw [hhi, Nat.zero_mul, Nat.zero_add] at hr
      exact ⟨hlo, hrest, hr⟩

theorem parseTagN0List_reads : ∀ (n : Nat) {s : ByteList} {res : ParseNatList},
    ByteListOk s → parseTagN0List n s = res → res.ok = true →
    ByteListOk res.rest ∧
      (∀ x ∈ natListToList res.vals, x < 4294967296) ∧
      PrefixReadsN (Ixon.getTagN0Values n) n s res.rest
        ((natListToList res.vals).map UInt64.ofNat)
  | 0, s, res, hok, h, _ => by
    simp only [parseTagN0List] at h; subst h
    exact ⟨hok, (fun _ hx => nomatch hx), PrefixReadsN.pure []⟩
  | n + 1, s, res, hok, h, ht => by
    unfold parseTagN0List at h
    cases hp : (parseTagN0Small s).ok with
    | false => simp only [hp] at h; subst h; cases ht
    | true =>
      simp only [hp] at h
      cases hpr : (parseTagN0List n (parseTagN0Small s).rest).ok with
      | false => simp only [hpr] at h; subst h; cases ht
      | true =>
        simp only [hpr] at h; subst h
        obtain ⟨hvLt, hr1, hread1⟩ := parseTagN0Small_reads hok rfl hp
        obtain ⟨hr2, hvsLt, hread2⟩ := parseTagN0List_reads n hr1 rfl hpr
        refine ⟨hr2, ?_, ?_⟩
        · intro x hx
          simp only [natListToList, List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact hvLt
          · exact hvsLt x hmem
        · unfold Ixon.getTagN0Values
          refine PrefixReadsN.weaken ?_ (hread1.bind (hread2.bind (PrefixReadsN.pure _)))
          omega

/-! ## Section 3: Total Structural Projection `ofIxonConstant` & `parseWConstantExact` Refinement -/

/-- Convert a `List UInt64` to a `Wire.NatList`. -/
def natListOfUInt64List : List UInt64 → NatList
  | [] => .nil
  | x :: xs => .cons x.toNat (natListOfUInt64List xs)

/-- Convert an `Array UInt64` to a `Wire.NatList`. -/
def natListOfUInt64Array (xs : Array UInt64) : NatList :=
  natListOfUInt64List xs.toList

private theorem natListOfUInt64List_map {xs : NatList}
    (h : ∀ x ∈ natListToList xs, x < 4294967296) :
    natListOfUInt64List ((natListToList xs).map UInt64.ofNat) = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [natListToList, List.map, natListOfUInt64List]
    have ha : a < 4294967296 := h a (List.mem_cons_self ..)
    have htoNat : (UInt64.ofNat a).toNat = a := uint64_toNat_ofNat_lt (by omega)
    rw [htoNat, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Structural projection from specification `Ixon.Univ` to wire `WUniv`. -/
def ofIxonUniv : Ixon.Univ → WUniv
  | .zero => .zero
  | .succ u => .succ (ofIxonUniv u)
  | .max a b => .max (ofIxonUniv a) (ofIxonUniv b)
  | .imax a b => .imax (ofIxonUniv a) (ofIxonUniv b)
  | .var idx => .var idx.toNat

private theorem ofIxonUniv_addSucc : ∀ (k : Nat) (u : Ixon.Univ),
    ofIxonUniv (u.addSucc k) = wUnivAddSucc k (ofIxonUniv u)
  | 0, _ => rfl
  | k + 1, u => congrArg WUniv.succ (ofIxonUniv_addSucc k u)

/-- Structural projection from specification `Ixon.Expr` to wire `WExpr`. -/
def ofIxonExpr : Ixon.Expr → WExpr
  | .sort u => .sort u.toNat
  | .var i => .var i.toNat
  | .ref idx us => .ref idx.toNat (natListOfUInt64Array us)
  | .recur idx us => .recur idx.toNat (natListOfUInt64Array us)
  | .prj tIdx fIdx v => .prj tIdx.toNat (.prjTail fIdx.toNat (ofIxonExpr v))
  | .str idx => .str idx.toNat
  | .nat idx => .nat idx.toNat
  | .app f a => .app (ofIxonExpr f) (ofIxonExpr a)
  | .lam ty b => .lam (ofIxonExpr ty) (ofIxonExpr b)
  | .all ty b => .all (ofIxonExpr ty) (ofIxonExpr b)
  | .letE nonDep mode ty v b =>
    .letE ((if nonDep then 1 else 0) + 2 * mode.toCode.toNat)
      (.letTail (ofIxonExpr ty) (.letTail (ofIxonExpr v) (ofIxonExpr b)))
  | .share idx => .share idx.toNat

def ofIxonDefKind : Ix.DefKind → WDefKind
  | .defn => .defn
  | .opaq => .opaq
  | .thm => .thm

def ofIxonDefSafety : Ix.DefinitionSafety → WDefSafety
  | .unsaf => .unsaf
  | .safe => .safe
  | .part => .part

def ofIxonQuotKind : Ix.QuotKind → Ix.Kernel.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

def ofIxonDef (d : Ixon.Definition) : WDef :=
  { kind := ofIxonDefKind d.kind
    safety := ofIxonDefSafety d.safety
    assertsCode := d.asserts.toCode.toNat
    lvls := d.lvls.toNat
    typ := ofIxonExpr d.typ
    value := ofIxonExpr d.value }

def ofIxonRecRule (r : Ixon.RecursorRule) : WRecRule :=
  { fields := r.fields.toNat, rhs := ofIxonExpr r.rhs }

def ofIxonRec (r : Ixon.Recursor) : WRec :=
  { k := r.k, isUnsafe := r.isUnsafe, lvls := r.lvls.toNat,
    params := r.params.toNat, indices := r.indices.toNat,
    motives := r.motives.toNat, minors := r.minors.toNat,
    typ := ofIxonExpr r.typ, rules := r.rules.toList.map ofIxonRecRule }

def ofIxonAxiom (a : Ixon.Axiom) : WAxiom :=
  { isUnsafe := a.isUnsafe, lvls := a.lvls.toNat, typ := ofIxonExpr a.typ }

def ofIxonQuot (q : Ixon.Quotient) : WQuot :=
  { kind := ofIxonQuotKind q.kind, lvls := q.lvls.toNat, typ := ofIxonExpr q.typ }

def natListOfFieldModes : List Ixon.FieldMode → NatList
  | [] => .nil
  | m :: ms => .cons m.toCode.toNat (natListOfFieldModes ms)

def ofIxonCtor (c : Ixon.Constructor) : WCtor :=
  { isUnsafe := c.isUnsafe
    lvls := c.lvls.toNat
    cidx := c.cidx.toNat
    params := c.params.toNat
    fields := c.fields.toNat
    listedModes := !c.fieldModes.isInherited
    fieldModes := natListOfFieldModes c.fieldModes.toArray.toList
    typ := ofIxonExpr c.typ }

def ofIxonInd (i : Ixon.Inductive) : WInd :=
  { isUnsafe := i.isUnsafe, lvls := i.lvls.toNat, params := i.params.toNat,
    indices := i.indices.toNat, typ := ofIxonExpr i.typ,
    ctors := i.ctors.toList.map ofIxonCtor }

def ofIxonMutConst : Ixon.MutConst → WMutConst
  | .defn d => .defn (ofIxonDef d)
  | .indc i => .indc (ofIxonInd i)
  | .recr r => .recr (ofIxonRec r)

def ofIxonConstInfo : Ixon.ConstantInfo → WConstInfo
  | .defn d => .defn (ofIxonDef d)
  | .recr r => .recr (ofIxonRec r)
  | .axio a => .axio (ofIxonAxiom a)
  | .quot q => .quot (ofIxonQuot q)
  | .cPrj p => .cPrj p.idx.toNat p.cidx.toNat (digestWordsOfAddress p.block)
  | .rPrj p => .rPrj p.idx.toNat (digestWordsOfAddress p.block)
  | .iPrj p => .iPrj p.idx.toNat (digestWordsOfAddress p.block)
  | .dPrj p => .dPrj p.idx.toNat (digestWordsOfAddress p.block)
  | .muts ms => .muts (ms.toList.map ofIxonMutConst)

def ofIxonBinderNode : Ixon.BinderNode → WBinderNode
  | .never m => .never m.toCode.toNat
  | .zero m => .zero m.toCode.toNat
  | .ifAllZero ps m => .ifAllZero (natListOfUInt64Array ps) m.toCode.toNat
  | .share v => .share v.toNat
  | .undecided m => .undecided m.toCode.toNat

def ofIxonBinderBlock (b : Ixon.BinderBlock) : WBinderBlock :=
  { shared := b.shared, index := b.index.toNat, variant := b.variant.toNat,
    nodes := b.nodes.toList.map ofIxonBinderNode }

/-- Total structural projection from specification `Ixon.Constant` to wire `WConstant`. -/
def ofIxonConstant (c : Ixon.Constant) : WConstant :=
  { info := ofIxonConstInfo c.info
    sharing := c.sharing.toList.map ofIxonExpr
    refs := c.refs.toList.map digestWordsOfAddress
    univs := c.univs.toList.map ofIxonUniv
    binders := c.binders.toList.map ofIxonBinderBlock }

private theorem uint64_ofNat_toNat_lt {n : Nat} (hn : n < 4294967296) :
    (UInt64.ofNat n).toNat = n :=
  uint64_toNat_ofNat_lt (by omega)

private theorem uint64_ofNat_succ_beq_zero {k : Nat} (hk : k + 1 < 4294967296) :
    (UInt64.ofNat (k + 1) == 0) = false := by
  cases h : (UInt64.ofNat (k + 1) == 0) with
  | false => rfl
  | true =>
    have heq : UInt64.ofNat (k + 1) = 0 := eq_of_beq h
    have hnat := congrArg UInt64.toNat heq
    rw [uint64_ofNat_toNat_lt hk] at hnat
    cases hnat

private theorem prefixReadsN_map {α β : Type} {getm : Ixon.GetM α} {n : Nat} {s rest : ByteList} {v : α}
    (f : α → β) (h : PrefixReadsN getm n s rest v) :
    PrefixReadsN (f <$> getm) n s rest (f v) := by
  obtain ⟨c, hsp, hok, hlen, hr⟩ := h
  exact ⟨c, hsp, hok, hlen, Constant.reads_map f hr⟩

private theorem forIn_range_eq_getMany_bind {α β : Type} (getm : Ixon.GetM α) (n : Nat) (k : Array α → Ixon.GetM β) :
    (do
      let mut values := #[]
      for _ in [0:n] do
        values := values.push (← getm)
      k values) = (ConstantTables.getMany getm n >>= k) := by
  simp [ConstantTables.getMany]

theorem parseWUnivFuel_reads : ∀ (fuel : Nat) {s : ByteList} {res : ParseWUniv},
    ByteListOk s → parseWUnivFuel fuel s = res → res.ok = true →
    ∃ (u : Ixon.Univ) (consumed : ByteList),
      ofIxonUniv u = res.val ∧
      s = byteListAppend consumed res.rest ∧
      ByteListOk consumed ∧
      ByteListOk res.rest ∧
      1 ≤ byteListLen consumed ∧
      ∀ f', byteListLen consumed < f' →
        Reads (Ixon.getUnivFuel f') (byteArrayOfByteList consumed) u
  | 0, s, res, _, h, ht => by
    simp only [parseWUnivFuel] at h; subst h; cases ht
  | fuel + 1, s, res, hok, h, ht => by
    unfold parseWUnivFuel at h
    dsimp only at h
    generalize htDef : parseTagN2 s = t at h
    cases htok : t.ok with
    | false => simp only [htok] at h; subst h; cases ht
    | true =>
      simp only [htok] at h
      cases hhi : t.hi32 with
      | succ _ => simp only [hhi] at h; subst h; cases ht
      | zero =>
        simp only [hhi] at h
        obtain ⟨_, hloLt, _, hrestOk, cTag, hsTag, hokTag, hlenTag, hrTag⟩ :=
          parseTagN2_reads hok htDef htok
        rw [hhi, Nat.zero_mul, Nat.zero_add] at hrTag
        cases hfl : t.flag with
        | zero =>
          simp only [hfl] at h
          cases hlo : t.lo32 with
          | zero =>
            simp only [hlo] at h; subst h
            refine ⟨.zero, cTag, rfl, hsTag, hokTag, hrestOk, hlenTag, ?_⟩
            intro f' hf'
            cases f' with
            | zero => omega
            | succ f =>
              unfold Ixon.getUnivFuel
              rw [hfl, hlo] at hrTag
              rw [← @ByteArray.append_empty (byteArrayOfByteList cTag)]
              refine Reads.bind hrTag ?_
              unfold Ixon.getUnivFromTag
              exact Reads.pure Ixon.Univ.zero
          | succ k =>
            simp only [hlo] at h
            generalize hbDef : parseWUnivFuel fuel t.rest = base at h
            cases hbok : base.ok with
            | false => simp only [hbok] at h; subst h; cases ht
            | true =>
              simp only [hbok] at h; subst h
              obtain ⟨uBase, cBase, huBase, hsBase, hokBase, hrestBase, hlenBase, hrBase⟩ :=
                parseWUnivFuel_reads fuel hrestOk hbDef hbok
              have hkLt : k + 1 < 4294967296 := hlo ▸ hloLt
              refine ⟨uBase.addSucc (k + 1), byteListAppend cTag cBase, ?_, ?_,
                byteListOk_append hokTag hokBase, hrestBase, ?_, ?_⟩
              · rw [ofIxonUniv_addSucc, huBase]
              · simp only [hsTag, hsBase, byteListAppend_assoc]
              · rw [byteListLen_append]; omega
              · intro f' hf'
                cases f' with
                | zero => omega
                | succ f =>
                  rw [byteListLen_append] at hf'
                  have hfBase : byteListLen cBase < f := by omega
                  unfold Ixon.getUnivFuel
                  rw [hfl, hlo] at hrTag
                  rw [byteArrayOfByteList_append]
                  refine Reads.bind hrTag ?_
                  unfold Ixon.getUnivFromTag
                  dsimp only
                  rw [uint64_ofNat_succ_beq_zero hkLt]
                  simp only [Bool.false_eq_true, ↓reduceIte, uint64_ofNat_toNat_lt hkLt]
                  rw [← @ByteArray.append_empty (byteArrayOfByteList cBase)]
                  refine Reads.bind (hrBase f hfBase) ?_
                  exact Reads.pure _
        | succ fl1 =>
          cases fl1 with
          | zero =>
            simp only [hfl] at h
            generalize haDef : parseWUnivFuel fuel t.rest = a at h
            cases haok : a.ok with
            | false => simp only [haok] at h; subst h; cases ht
            | true =>
              simp only [haok] at h
              generalize hbDef : parseWUnivFuel fuel a.rest = b at h
              cases hbok : b.ok with
              | false => simp only [hbok] at h; subst h; cases ht
              | true =>
                simp only [hbok] at h; subst h
                obtain ⟨uA, cA, huA, hsA, hokA, hrestA, hlenA, hrA⟩ :=
                  parseWUnivFuel_reads fuel hrestOk haDef haok
                obtain ⟨uB, cB, huB, hsB, hokB, hrestB, hlenB, hrB⟩ :=
                  parseWUnivFuel_reads fuel hrestA hbDef hbok
                refine ⟨.max uA uB, byteListAppend cTag (byteListAppend cA cB), ?_, ?_,
                  byteListOk_append hokTag (byteListOk_append hokA hokB), hrestB, ?_, ?_⟩
                · simp only [ofIxonUniv, huA, huB]
                · simp only [hsTag, hsA, hsB, byteListAppend_assoc]
                · rw [byteListLen_append, byteListLen_append]; omega
                · intro f' hf'
                  cases f' with
                  | zero => omega
                  | succ f =>
                    rw [byteListLen_append, byteListLen_append] at hf'
                    unfold Ixon.getUnivFuel
                    rw [hfl] at hrTag
                    rw [byteArrayOfByteList_append, byteArrayOfByteList_append]
                    refine Reads.bind hrTag ?_
                    unfold Ixon.getUnivFromTag
                    dsimp only
                    rw [← @ByteArray.append_empty (byteArrayOfByteList cB)]
                    refine Reads.bind (hrA f (by omega)) (Reads.bind (hrB f (by omega)) ?_)
                    exact Reads.pure _
          | succ fl2 =>
            cases fl2 with
            | zero =>
              simp only [hfl] at h
              generalize haDef : parseWUnivFuel fuel t.rest = a at h
              cases haok : a.ok with
              | false => simp only [haok] at h; subst h; cases ht
              | true =>
                simp only [haok] at h
                generalize hbDef : parseWUnivFuel fuel a.rest = b at h
                cases hbok : b.ok with
                | false => simp only [hbok] at h; subst h; cases ht
                | true =>
                  simp only [hbok] at h; subst h
                  obtain ⟨uA, cA, huA, hsA, hokA, hrestA, hlenA, hrA⟩ :=
                    parseWUnivFuel_reads fuel hrestOk haDef haok
                  obtain ⟨uB, cB, huB, hsB, hokB, hrestB, hlenB, hrB⟩ :=
                    parseWUnivFuel_reads fuel hrestA hbDef hbok
                  refine ⟨.imax uA uB, byteListAppend cTag (byteListAppend cA cB), ?_, ?_,
                    byteListOk_append hokTag (byteListOk_append hokA hokB), hrestB, ?_, ?_⟩
                  · simp only [ofIxonUniv, huA, huB]
                  · simp only [hsTag, hsA, hsB, byteListAppend_assoc]
                  · rw [byteListLen_append, byteListLen_append]; omega
                  · intro f' hf'
                    cases f' with
                    | zero => omega
                    | succ f =>
                      rw [byteListLen_append, byteListLen_append] at hf'
                      unfold Ixon.getUnivFuel
                      rw [hfl] at hrTag
                      rw [byteArrayOfByteList_append, byteArrayOfByteList_append]
                      refine Reads.bind hrTag ?_
                      unfold Ixon.getUnivFromTag
                      dsimp only
                      rw [← @ByteArray.append_empty (byteArrayOfByteList cB)]
                      refine Reads.bind (hrA f (by omega)) (Reads.bind (hrB f (by omega)) ?_)
                      exact Reads.pure _
            | succ fl3 =>
              cases fl3 with
              | zero =>
                simp only [hfl] at h; subst h
                refine ⟨.var (UInt64.ofNat t.lo32), cTag, ?_, hsTag, hokTag, hrestOk, hlenTag, ?_⟩
                · simp only [ofIxonUniv, uint64_ofNat_toNat_lt hloLt]
                · intro f' hf'
                  cases f' with
                  | zero => omega
                  | succ f =>
                    unfold Ixon.getUnivFuel
                    rw [hfl] at hrTag
                    rw [← @ByteArray.append_empty (byteArrayOfByteList cTag)]
                    refine Reads.bind hrTag ?_
                    unfold Ixon.getUnivFromTag
                    exact Reads.pure (Ixon.Univ.var (UInt64.ofNat t.lo32))
              | succ _ =>
                simp only [hfl] at h; subst h; cases ht

theorem parseWUniv_reads {fuel : Nat} {s : ByteList} {res : ParseWUniv}
    (hok : ByteListOk s) (h : parseWUnivFuel fuel s = res) (ht : res.ok = true) :
    ∃ u : Ixon.Univ,
      ofIxonUniv u = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getUniv 1 s res.rest u := by
  obtain ⟨u, c, hu, hs, hokC, hrest, hlen, hreads⟩ := parseWUnivFuel_reads fuel hok h ht
  refine ⟨u, hu, hrest, c, hs, hokC, hlen, ?_⟩
  intro before after
  unfold Ixon.getUniv
  change (EStateM.bind EStateM.get (fun st => Ixon.getUnivFuel (st.bytes.size - st.idx + 1))) _ = _
  simp only [EStateM.bind, EStateM.get]
  have hf : byteListLen c < (before ++ byteArrayOfByteList c ++ after).size - before.size + 1 := by
    simp only [ByteArray.size_append, byteArrayOfByteList_size]
    omega
  exact hreads _ hf before after

private theorem letMode_ofHeader_eq_hdr (lo32 : Nat) (h : lo32 < 16) :
    ∃ (nonDep : Bool) (m : Ixon.LetMode),
      Ixon.LetMode.ofHeader? (UInt64.ofNat lo32) = some (nonDep, m) ∧
        (if nonDep then 1 else 0) + 2 * m.toCode.toNat = lo32 := by
  match lo32 with
  | 0 => exact ⟨false, .value .many, by decide⟩
  | 1 => exact ⟨true, .value .many, by decide⟩
  | 2 => exact ⟨false, .value .borrowed, by decide⟩
  | 3 => exact ⟨true, .value .borrowed, by decide⟩
  | 4 => exact ⟨false, .value .unique, by decide⟩
  | 5 => exact ⟨true, .value .unique, by decide⟩
  | 6 => exact ⟨false, .value .uniqueBorrowed, by decide⟩
  | 7 => exact ⟨true, .value .uniqueBorrowed, by decide⟩
  | 8 => exact ⟨false, .value .once, by decide⟩
  | 9 => exact ⟨true, .value .once, by decide⟩
  | 10 => exact ⟨false, .value .onceBorrowed, by decide⟩
  | 11 => exact ⟨true, .value .onceBorrowed, by decide⟩
  | 12 => exact ⟨false, .value .erased, by decide⟩
  | 13 => exact ⟨true, .value .erased, by decide⟩
  | 14 => exact ⟨false, .borrow, by decide⟩
  | 15 => exact ⟨true, .borrow, by decide⟩
  | _ + 16 => omega

private def notLamExpr : Ixon.Expr → Prop
  | .lam _ _ => False
  | _ => True

private def notAllExpr : Ixon.Expr → Prop
  | .all _ _ => False
  | _ => True

private def notLamWExpr : WExpr → Prop
  | .lam _ _ => False
  | _ => True

private def notAllWExpr : WExpr → Prop
  | .all _ _ => False
  | _ => True

private theorem ofIxonExpr_not_app {e : Ixon.Expr}
    (h : match ofIxonExpr e with | .app _ _ => False | _ => True) :
    match e with | .app _ _ => False | _ => True := by
  cases e <;> simp only [ofIxonExpr] at h <;> exact h

private theorem ofIxonExpr_not_lam {e : Ixon.Expr}
    (h : notLamWExpr (ofIxonExpr e)) : notLamExpr e := by
  cases e <;> exact h

private theorem ofIxonExpr_not_all {e : Ixon.Expr}
    (h : notAllWExpr (ofIxonExpr e)) : notAllExpr e := by
  cases e <;> exact h

private def ExprFuelSpec (fuel : Nat) : Prop :=
  (∀ {acc : WConstRefs} {s : ByteList} {res : ParseWExpr},
    ByteListOk s → parseWExprFuel fuel acc s = res → res.ok = true →
    ∃ (e : Ixon.Expr) (consumed : ByteList),
      ofIxonExpr e = res.val ∧
      s = byteListAppend consumed res.rest ∧
      ByteListOk consumed ∧
      ByteListOk res.rest ∧
      1 ≤ byteListLen consumed ∧
      ∀ f', byteListLen consumed < f' →
        Reads (Ixon.getExprFuel f') (byteArrayOfByteList consumed) e) ∧
  (∀ {n : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWExpr},
    n + 1 < 4294967296 →
    ByteListOk s → parseWAppHeadFuel fuel (n + 1) acc s = res → res.ok = true →
    ∃ (e : Ixon.Expr) (consumed : ByteList),
      ofIxonExpr e = res.val ∧
      s = byteListAppend consumed res.rest ∧
      ByteListOk consumed ∧
      ByteListOk res.rest ∧
      ∀ f', byteListLen consumed ≤ f' →
        Reads (Ixon.getExprFromTag (Ixon.getExprFuel f') ⟨UInt8.ofNat 7, UInt64.ofNat (n + 1)⟩)
          (byteArrayOfByteList consumed) e) ∧
  (∀ {flag lo32 : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWExpr},
    lo32 < 4294967296 →
    ByteListOk s → parseWExprWarmFuel fuel flag lo32 acc s = res → res.ok = true →
    ∃ (e : Ixon.Expr) (consumed : ByteList),
      ofIxonExpr e = res.val ∧
      s = byteListAppend consumed res.rest ∧
      ByteListOk consumed ∧
      ByteListOk res.rest ∧
      ∀ f', byteListLen consumed ≤ f' →
        Reads (Ixon.getExprFromTag (Ixon.getExprFuel f') ⟨UInt8.ofNat flag, UInt64.ofNat lo32⟩)
          (byteArrayOfByteList consumed) e) ∧
  (∀ {flag lo32 : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWExpr},
    lo32 < 4294967296 →
    ByteListOk s → parseWExprColdFuel fuel flag lo32 acc s = res → res.ok = true →
    ∃ (e : Ixon.Expr) (consumed : ByteList),
      ofIxonExpr e = res.val ∧
      s = byteListAppend consumed res.rest ∧
      ByteListOk consumed ∧
      ByteListOk res.rest ∧
      ∀ f', byteListLen consumed ≤ f' →
        Reads (Ixon.getExprFromTag (Ixon.getExprFuel f') ⟨UInt8.ofNat flag, UInt64.ofNat lo32⟩)
          (byteArrayOfByteList consumed) e) ∧
  (∀ {n : Nat} {rAcc : WConstRefs} {base : Ixon.Expr} {baseAcc : WExpr}
    {s : ByteList} {res : ParseWExpr},
    ofIxonExpr base = baseAcc →
    ByteListOk s → parseWAppFoldFuel fuel n rAcc baseAcc s = res → res.ok = true →
    ∃ (e : Ixon.Expr) (consumed : ByteList),
      ofIxonExpr e = res.val ∧
      s = byteListAppend consumed res.rest ∧
      ByteListOk consumed ∧
      ByteListOk res.rest ∧
      n ≤ byteListLen consumed ∧
      ∀ f', byteListLen consumed < f' →
        Reads (Ixon.getExprAppArgs (Ixon.getExprFuel f') n base)
          (byteArrayOfByteList consumed) e) ∧
  (∀ {n : Nat} {rAcc : WConstRefs} {s : ByteList} {res : ParseWExpr},
    ByteListOk s → parseWLamFoldFuel fuel n rAcc s = res → res.ok = true →
    ∃ (binders : List Ixon.Expr) (body : Ixon.Expr) (cBinders cBody : ByteList),
      notLamExpr body ∧
      ofIxonExpr (binders.foldr (fun ty result => .lam ty result) body) = res.val ∧
      s = byteListAppend (byteListAppend cBinders cBody) res.rest ∧
      ByteListOk cBinders ∧ ByteListOk cBody ∧ ByteListOk res.rest ∧
      n ≤ byteListLen cBinders ∧ 1 ≤ byteListLen cBody ∧
      (∀ f', byteListLen cBinders < f' →
        Reads (Ixon.getExprLamBinders (Ixon.getExprFuel f') n)
          (byteArrayOfByteList cBinders) binders) ∧
      (∀ f', byteListLen cBody < f' →
        Reads (Ixon.getExprFuel f') (byteArrayOfByteList cBody) body)) ∧
  (∀ {n : Nat} {rAcc : WConstRefs} {s : ByteList} {res : ParseWExpr},
    ByteListOk s → parseWAllFoldFuel fuel n rAcc s = res → res.ok = true →
    ∃ (binders : List Ixon.Expr) (body : Ixon.Expr) (cBinders cBody : ByteList),
      notAllExpr body ∧
      ofIxonExpr (binders.foldr (fun ty result => .all ty result) body) = res.val ∧
      s = byteListAppend (byteListAppend cBinders cBody) res.rest ∧
      ByteListOk cBinders ∧ ByteListOk cBody ∧ ByteListOk res.rest ∧
      n ≤ byteListLen cBinders ∧ 1 ≤ byteListLen cBody ∧
      (∀ f', byteListLen cBinders < f' →
        Reads (Ixon.getExprAllBinders (Ixon.getExprFuel f') n)
          (byteArrayOfByteList cBinders) binders) ∧
      (∀ f', byteListLen cBody < f' →
        Reads (Ixon.getExprFuel f') (byteArrayOfByteList cBody) body))

private theorem exprFuelSpec_holds : ∀ fuel : Nat, ExprFuelSpec fuel
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ h ht; simp only [parseWExprFuel] at h; subst h; cases ht
    · intro _ _ _ _ _ _ h ht; simp only [parseWAppHeadFuel] at h; subst h; cases ht
    · intro _ _ _ _ _ _ _ h ht; simp only [parseWExprWarmFuel] at h; subst h; cases ht
    · intro _ _ _ _ _ _ _ h ht; simp only [parseWExprColdFuel] at h; subst h; cases ht
    · intro _ _ _ _ _ _ _ _ h ht; simp only [parseWAppFoldFuel] at h; subst h; cases ht
    · intro _ _ _ _ _ h ht; simp only [parseWLamFoldFuel] at h; subst h; cases ht
    · intro _ _ _ _ _ h ht; simp only [parseWAllFoldFuel] at h; subst h; cases ht
  | fuel + 1 => by
    obtain ⟨ihExpr, ihAppHead, ihWarm, ihCold, ihApp, ihLam, ihAll⟩ := exprFuelSpec_holds fuel
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. parseWExprFuel (fuel + 1)
    · intro acc s res hok h ht
      unfold parseWExprFuel at h
      dsimp only at h
      generalize htDef : parseTagN4 s = t at h
      cases htok : t.ok with
      | false => simp only [htok] at h; subst h; cases ht
      | true =>
        simp only [htok] at h
        cases hhi : t.hi32 with
        | succ _ => simp only [hhi] at h; subst h; cases ht
        | zero =>
          simp only [hhi] at h
          obtain ⟨_, hloLt, _, hrestOk, cTag, hsTag, hokTag, hlenTag, hrTag⟩ :=
            parseTagN4_reads hok htDef htok
          rw [hhi, Nat.zero_mul, Nat.zero_add] at hrTag
          match hfl : t.flag with
          | 0 =>
            simp only [hfl] at h; subst h
            refine ⟨.sort (UInt64.ofNat t.lo32), cTag, ?_, hsTag, hokTag, hrestOk, hlenTag, ?_⟩
            · simp only [ofIxonExpr, uint64_ofNat_toNat_lt hloLt]
            · intro f' hf'
              cases f' with
              | zero => omega
              | succ f =>
                unfold Ixon.getExprFuel
                rw [hfl] at hrTag
                rw [← @ByteArray.append_empty (byteArrayOfByteList cTag)]
                refine Reads.bind hrTag ?_
                unfold Ixon.getExprFromTag
                exact Reads.pure _
          | 1 =>
            simp only [hfl] at h; subst h
            refine ⟨.var (UInt64.ofNat t.lo32), cTag, ?_, hsTag, hokTag, hrestOk, hlenTag, ?_⟩
            · simp only [ofIxonExpr, uint64_ofNat_toNat_lt hloLt]
            · intro f' hf'
              cases f' with
              | zero => omega
              | succ f =>
                unfold Ixon.getExprFuel
                rw [hfl] at hrTag
                rw [← @ByteArray.append_empty (byteArrayOfByteList cTag)]
                refine Reads.bind hrTag ?_
                unfold Ixon.getExprFromTag
                exact Reads.pure _
          | 7 =>
            simp only [hfl] at h
            cases hlo : t.lo32 with
            | zero => simp only [hlo] at h; subst h; cases ht
            | succ n =>
              simp only [hlo] at h
              have hnLt : n + 1 < 4294967296 := hlo ▸ hloLt
              obtain ⟨eOut, cApp, heOut, hsApp, hokApp, hrestApp, hrApp⟩ :=
                ihAppHead hnLt hrestOk h ht
              refine ⟨eOut, byteListAppend cTag cApp, heOut, ?_,
                byteListOk_append hokTag hokApp, hrestApp, ?_, ?_⟩
              · simp only [hsTag, hsApp, byteListAppend_assoc]
              · rw [byteListLen_append]; omega
              · intro f' hf'
                cases f' with
                | zero => omega
                | succ f =>
                  rw [byteListLen_append] at hf'
                  unfold Ixon.getExprFuel
                  rw [hfl, hlo] at hrTag
                  rw [byteArrayOfByteList_append]
                  refine Reads.bind hrTag ?_
                  exact hrApp f (by omega)
          | 11 =>
            simp only [hfl] at h; subst h
            refine ⟨.share (UInt64.ofNat t.lo32), cTag, ?_, hsTag, hokTag, hrestOk, hlenTag, ?_⟩
            · simp only [ofIxonExpr, uint64_ofNat_toNat_lt hloLt]
            · intro f' hf'
              cases f' with
              | zero => omega
              | succ f =>
                unfold Ixon.getExprFuel
                rw [hfl] at hrTag
                rw [← @ByteArray.append_empty (byteArrayOfByteList cTag)]
                refine Reads.bind hrTag ?_
                unfold Ixon.getExprFromTag
                exact Reads.pure _
          | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 10 | _ + 12 =>
            simp only [hfl] at h
            obtain ⟨e, cWarm, he, hsWarm, hokWarm, hrestWarm, hrWarm⟩ :=
              ihWarm hloLt hrestOk h ht
            refine ⟨e, byteListAppend cTag cWarm, he, ?_, byteListOk_append hokTag hokWarm,
              hrestWarm, ?_, ?_⟩
            · simp only [hsTag, hsWarm, byteListAppend_assoc]
            · rw [byteListLen_append]; omega
            · intro f' hf'
              cases f' with
              | zero => omega
              | succ f =>
                rw [byteListLen_append] at hf'
                unfold Ixon.getExprFuel
                rw [hfl] at hrTag
                rw [byteArrayOfByteList_append]
                refine Reads.bind hrTag ?_
                exact hrWarm f (by omega)
    -- 2. parseWAppHeadFuel (fuel + 1)
    · intro n acc s res hnLt hok h ht
      unfold parseWAppHeadFuel at h
      dsimp only at h
      generalize hpBaseDef : parseWExprFuel fuel acc s = pBase at h
      cases hpBaseOk : pBase.ok with
      | false => simp only [hpBaseOk] at h; subst h; cases ht
      | true =>
        simp only [hpBaseOk] at h
        obtain ⟨eBase, cBase, heBase, hsBase, hokBase, hrestBase, hlenBase, hrBase⟩ :=
          ihExpr hok hpBaseDef hpBaseOk
        have hnotApp : match pBase.val with | .app _ _ => False | _ => True := by
          cases hv : pBase.val with
          | app _ _ => simp only [hv] at h; subst h; cases ht
          | _ => trivial
        have hparseApp : parseWAppFoldFuel fuel (n + 1) pBase.refs pBase.val pBase.rest = res := by
          cases hv : pBase.val with
          | app _ _ => rw [hv] at hnotApp; exact nomatch hnotApp
          | _ => simp only [hv] at h; exact h
        obtain ⟨eOut, cArgs, heOut, hsArgs, hokArgs, hrestArgs, hlenArgs, hrArgs⟩ :=
          ihApp heBase hrestBase hparseApp ht
        have heBaseNotApp := ofIxonExpr_not_app (by rw [heBase]; exact hnotApp)
        refine ⟨eOut, byteListAppend cBase cArgs, heOut, ?_,
          byteListOk_append hokBase hokArgs, hrestArgs, ?_⟩
        · simp only [hsBase, hsArgs, byteListAppend_assoc]
        · intro f' hf'
          rw [byteListLen_append] at hf'
          unfold Ixon.getExprFromTag
          dsimp only
          rw [uint64_ofNat_succ_beq_zero hnLt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [byteArrayOfByteList_append]
          refine Reads.checkCount (UInt64.ofNat (n + 1)) 1 ?_ ?_
          · rw [uint64_ofNat_toNat_lt hnLt, ByteArray.size_append,
              byteArrayOfByteList_size, byteArrayOfByteList_size]
            omega
          · refine Reads.bind (hrBase f' (by omega)) ?_
            rw [uint64_ofNat_toNat_lt hnLt]
            cases eBase with
            | app _ _ => exact nomatch heBaseNotApp
            | _ => exact hrArgs f' (by omega)
    -- 3. parseWExprWarmFuel (fuel + 1)
    · intro flag lo32 acc s res hloLt hok h ht
      unfold parseWExprWarmFuel at h
      match flag with
      | 2 =>
        simp only at h
        unfold parseWRef at h
        dsimp only at h
        generalize hpRefDef : parseTagN0Small s = pRef at h
        cases hpRefOk : pRef.ok with
        | false => simp only [hpRefOk] at h; subst h; cases ht
        | true =>
          simp only [hpRefOk] at h
          obtain ⟨hRefLt, hRefRest, cRef, hsRef, hokRef, _, hrRef⟩ :=
            parseTagN0Small_reads hok hpRefDef hpRefOk
          cases lo32 with
          | zero =>
            simp only at h; subst h
            refine ⟨.ref (UInt64.ofNat pRef.val) #[], cRef, ?_, hsRef, hokRef, hRefRest, ?_⟩
            · simp only [ofIxonExpr, natListOfUInt64Array, uint64_ofNat_toNat_lt hRefLt]; rfl
            · intro f' _
              unfold Ixon.getExprFromTag
              dsimp only
              rw [← @ByteArray.append_empty (byteArrayOfByteList cRef)]
              refine Reads.bind hrRef ?_
              refine Reads.checkCount 0 1 (by decide) ?_
              unfold Ixon.getTagN0Values
              rw [← @ByteArray.append_empty ByteArray.empty]
              refine Reads.bind (Reads.pure ([] : List UInt64)) ?_
              exact Reads.pure _
          | succ n =>
            simp only at h
            unfold parseWRefPoly at h
            dsimp only at h
            generalize hpUsDef : parseTagN0List (Nat.succ n) pRef.rest = pUs at h
            cases hpUsOk : pUs.ok with
            | false => simp only [hpUsOk] at h; subst h; cases ht
            | true =>
              simp only [hpUsOk] at h; subst h
              obtain ⟨hUsRest, hUsLt, cUs, hsUs, hokUs, hlenUs, hrUs⟩ :=
                parseTagN0List_reads (n + 1) hRefRest hpUsDef hpUsOk
              refine ⟨.ref (UInt64.ofNat pRef.val) ((natListToList pUs.vals).map UInt64.ofNat).toArray,
                byteListAppend cRef cUs, ?_, ?_,
                byteListOk_append hokRef hokUs, hUsRest, ?_⟩
              · simp only [ofIxonExpr, natListOfUInt64Array,
                  uint64_ofNat_toNat_lt hRefLt, natListOfUInt64List_map hUsLt]
              · simp only [hsRef, hsUs, byteListAppend_assoc]
              · intro f' _
                unfold Ixon.getExprFromTag
                dsimp only
                rw [byteArrayOfByteList_append]
                refine Reads.bind hrRef ?_
                refine Reads.checkCount (UInt64.ofNat (n + 1)) 1 ?_ ?_
                · rw [uint64_ofNat_toNat_lt hloLt, byteArrayOfByteList_size]; omega
                · rw [uint64_ofNat_toNat_lt hloLt]
                  rw [← @ByteArray.append_empty (byteArrayOfByteList cUs)]
                  refine Reads.bind hrUs ?_
                  exact Reads.pure _
      | 8 =>
        simp only at h
        cases lo32 with
        | zero => simp only at h; subst h; cases ht
        | succ n =>
          simp only at h
          obtain ⟨binders, body, cBinders, cBody, hNotLam, heOut, hsLam,
            hokBinders, hokBody, hrestLam, hlenBinders, hlenBody, hrBinders, hrBody⟩ :=
            ihLam hok h ht
          refine ⟨binders.foldr (fun ty result => .lam ty result) body,
            byteListAppend cBinders cBody, heOut, hsLam,
            byteListOk_append hokBinders hokBody, hrestLam, ?_⟩
          intro f' hf'
          rw [byteListLen_append] at hf'
          unfold Ixon.getExprFromTag
          dsimp only
          rw [uint64_ofNat_succ_beq_zero hloLt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [byteArrayOfByteList_append]
          refine Reads.checkCount (UInt64.ofNat (n + 1)) 1 ?_ ?_
          · rw [uint64_ofNat_toNat_lt hloLt, ByteArray.size_append,
              byteArrayOfByteList_size, byteArrayOfByteList_size]
            omega
          · rw [uint64_ofNat_toNat_lt hloLt]
            refine Reads.bind (hrBinders f' (by omega)) ?_
            rw [← @ByteArray.append_empty (byteArrayOfByteList cBody)]
            refine Reads.bind (hrBody f' (by omega)) ?_
            cases body with
            | lam _ _ => exact nomatch hNotLam
            | _ => exact Reads.pure _
      | 9 =>
        simp only at h
        cases lo32 with
        | zero => simp only at h; subst h; cases ht
        | succ n =>
          simp only at h
          obtain ⟨binders, body, cBinders, cBody, hNotAll, heOut, hsAll,
            hokBinders, hokBody, hrestAll, hlenBinders, hlenBody, hrBinders, hrBody⟩ :=
            ihAll hok h ht
          refine ⟨binders.foldr (fun ty result => .all ty result) body,
            byteListAppend cBinders cBody, heOut, hsAll,
            byteListOk_append hokBinders hokBody, hrestAll, ?_⟩
          intro f' hf'
          rw [byteListLen_append] at hf'
          unfold Ixon.getExprFromTag
          dsimp only
          rw [uint64_ofNat_succ_beq_zero hloLt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [byteArrayOfByteList_append]
          refine Reads.checkCount (UInt64.ofNat (n + 1)) 1 ?_ ?_
          · rw [uint64_ofNat_toNat_lt hloLt, ByteArray.size_append,
              byteArrayOfByteList_size, byteArrayOfByteList_size]
            omega
          · rw [uint64_ofNat_toNat_lt hloLt]
            refine Reads.bind (hrBinders f' (by omega)) ?_
            rw [← @ByteArray.append_empty (byteArrayOfByteList cBody)]
            refine Reads.bind (hrBody f' (by omega)) ?_
            cases body with
            | all _ _ => exact nomatch hNotAll
            | _ => exact Reads.pure _
      | 0 | 1 | 3 | 4 | 5 | 6 | 7 | 10 | 11 | _ + 12 =>
        simp only at h
        exact ihCold hloLt hok h ht
    -- 4. parseWExprColdFuel (fuel + 1)
    · intro flag lo32 acc s res hloLt hok h ht
      unfold parseWExprColdFuel at h
      match flag with
      | 3 =>
        simp only at h
        generalize hpRecDef : parseTagN0Small s = pRec at h
        cases hpRecOk : pRec.ok with
        | false => simp only [hpRecOk] at h; subst h; cases ht
        | true =>
          simp only [hpRecOk] at h
          generalize hpUsDef : parseTagN0List lo32 pRec.rest = pUs at h
          cases hpUsOk : pUs.ok with
          | false => simp only [hpUsOk] at h; subst h; cases ht
          | true =>
            simp only [hpUsOk] at h; subst h
            obtain ⟨hRecLt, hRecRest, cRec, hsRec, hokRec, _, hrRec⟩ :=
              parseTagN0Small_reads hok hpRecDef hpRecOk
            obtain ⟨hUsRest, hUsLt, cUs, hsUs, hokUs, hlenUs, hrUs⟩ :=
              parseTagN0List_reads lo32 hRecRest hpUsDef hpUsOk
            refine ⟨.recur (UInt64.ofNat pRec.val) ((natListToList pUs.vals).map UInt64.ofNat).toArray,
              byteListAppend cRec cUs, ?_, ?_, byteListOk_append hokRec hokUs, hUsRest, ?_⟩
            · simp only [ofIxonExpr, natListOfUInt64Array,
                uint64_ofNat_toNat_lt hRecLt, natListOfUInt64List_map hUsLt]
            · simp only [hsRec, hsUs, byteListAppend_assoc]
            · intro f' _
              unfold Ixon.getExprFromTag
              dsimp only
              rw [byteArrayOfByteList_append]
              refine Reads.bind hrRec ?_
              refine Reads.checkCount (UInt64.ofNat lo32) 1 ?_ ?_
              · rw [uint64_ofNat_toNat_lt hloLt, byteArrayOfByteList_size]; omega
              · rw [uint64_ofNat_toNat_lt hloLt]
                rw [← @ByteArray.append_empty (byteArrayOfByteList cUs)]
                refine Reads.bind hrUs ?_
                exact Reads.pure _
      | 4 =>
        simp only at h
        generalize hpTyDef : parseTagN0Small s = pTy at h
        cases hpTyOk : pTy.ok with
        | false => simp only [hpTyOk] at h; subst h; cases ht
        | true =>
          simp only [hpTyOk] at h
          generalize hpValDef : parseWExprFuel fuel (recordConstRefIdx acc pTy.val) pTy.rest = pVal at h
          cases hpValOk : pVal.ok with
          | false => simp only [hpValOk] at h; subst h; cases ht
          | true =>
            simp only [hpValOk] at h; subst h
            obtain ⟨hTyLt, hTyRest, cTy, hsTy, hokTy, hlenTy, hrTy⟩ :=
              parseTagN0Small_reads hok hpTyDef hpTyOk
            obtain ⟨eVal, cVal, heVal, hsVal, hokVal, hrestVal, _, hrVal⟩ :=
              ihExpr hTyRest hpValDef hpValOk
            refine ⟨.prj (UInt64.ofNat pTy.val) (UInt64.ofNat lo32) eVal,
              byteListAppend cTy cVal, ?_, ?_, byteListOk_append hokTy hokVal, hrestVal, ?_⟩
            · simp only [ofIxonExpr, uint64_ofNat_toNat_lt hTyLt, uint64_ofNat_toNat_lt hloLt, heVal]
            · simp only [hsTy, hsVal, byteListAppend_assoc]
            · intro f' hf'
              rw [byteListLen_append] at hf'
              unfold Ixon.getExprFromTag
              dsimp only
              rw [byteArrayOfByteList_append]
              refine Reads.bind hrTy ?_
              rw [← @ByteArray.append_empty (byteArrayOfByteList cVal)]
              refine Reads.bind (hrVal f' (by omega)) ?_
              exact Reads.pure _
      | 5 =>
        simp only at h; subst h
        refine ⟨.str (UInt64.ofNat lo32), .nil, ?_, rfl, trivial, hok, ?_⟩
        · simp only [ofIxonExpr, uint64_ofNat_toNat_lt hloLt]
        · intro f' _
          unfold Ixon.getExprFromTag
          exact Reads.pure _
      | 6 =>
        simp only at h; subst h
        refine ⟨.nat (UInt64.ofNat lo32), .nil, ?_, rfl, trivial, hok, ?_⟩
        · simp only [ofIxonExpr, uint64_ofNat_toNat_lt hloLt]
        · intro f' _
          unfold Ixon.getExprFromTag
          exact Reads.pure _
      | 10 =>
        simp only at h
        cases hlt16 : Nat.blt lo32 16 with
        | false => simp only [hlt16] at h; subst h; cases ht
        | true =>
          simp only [hlt16] at h
          have h16 : lo32 < 16 := Nat.le_of_ble_eq_true hlt16
          obtain ⟨nonDep, m, hmHdr, hmLo⟩ := letMode_ofHeader_eq_hdr lo32 h16
          generalize hpTyDef : parseWExprFuel fuel acc s = pTy at h
          cases hpTyOk : pTy.ok with
          | false => simp only [hpTyOk] at h; subst h; cases ht
          | true =>
            simp only [hpTyOk] at h
            generalize hpValDef : parseWExprFuel fuel pTy.refs pTy.rest = pVal at h
            cases hpValOk : pVal.ok with
            | false => simp only [hpValOk] at h; subst h; cases ht
            | true =>
              simp only [hpValOk] at h
              generalize hpBodyDef : parseWExprFuel fuel pVal.refs pVal.rest = pBody at h
              cases hpBodyOk : pBody.ok with
              | false => simp only [hpBodyOk] at h; subst h; cases ht
              | true =>
                simp only [hpBodyOk] at h; subst h
                obtain ⟨eTy, cTy, heTy, hsTy, hokTy, hrestTy, hlenTy, hrTy⟩ :=
                  ihExpr hok hpTyDef hpTyOk
                obtain ⟨eVal, cVal, heVal, hsVal, hokVal, hrestVal, hlenVal, hrVal⟩ :=
                  ihExpr hrestTy hpValDef hpValOk
                obtain ⟨eBody, cBody, heBody, hsBody, hokBody, hrestBody, hlenBody, hrBody⟩ :=
                  ihExpr hrestVal hpBodyDef hpBodyOk
                refine ⟨.letE nonDep m eTy eVal eBody,
                  byteListAppend cTy (byteListAppend cVal cBody), ?_, ?_,
                  byteListOk_append hokTy (byteListOk_append hokVal hokBody), hrestBody, ?_⟩
                · simp only [ofIxonExpr, hmLo, heTy, heVal, heBody]
                · simp only [hsTy, hsVal, hsBody, byteListAppend_assoc]
                · intro f' hf'
                  rw [byteListLen_append, byteListLen_append] at hf'
                  unfold Ixon.getExprFromTag
                  dsimp only
                  rw [hmHdr]
                  rw [byteArrayOfByteList_append, byteArrayOfByteList_append,
                    ← @ByteArray.append_empty (byteArrayOfByteList cBody)]
                  refine Reads.bind (hrTy f' (by omega))
                    (Reads.bind (hrVal f' (by omega))
                      (Reads.bind (hrBody f' (by omega)) ?_))
                  exact Reads.pure _
      | 0 | 1 | 2 | 7 | 8 | 9 | 11 | _ + 12 =>
        simp only at h; subst h; cases ht
    -- 5. parseWAppFoldFuel (fuel + 1)
    · intro n rAcc base baseAcc s res hbase hok h ht
      cases n with
      | zero =>
        simp only [parseWAppFoldFuel] at h; subst h
        refine ⟨base, .nil, hbase, rfl, trivial, hok, Nat.le_refl 0, ?_⟩
        intro f' _; exact Reads.pure base
      | succ n =>
        unfold parseWAppFoldFuel at h
        dsimp only at h
        generalize hpArgDef : parseWExprFuel fuel rAcc s = pArg at h
        cases hpArgOk : pArg.ok with
        | false => simp only [hpArgOk] at h; subst h; cases ht
        | true =>
          simp only [hpArgOk] at h
          obtain ⟨eArg, cArg, heArg, hsArg, hokArg, hrestArg, hlenArg, hrArg⟩ :=
            ihExpr hok hpArgDef hpArgOk
          have hbase' : ofIxonExpr (.app base eArg) = .app baseAcc pArg.val := by
            simp only [ofIxonExpr, hbase, heArg]
          cases n with
          | zero =>
            simp only at h; subst h
            refine ⟨.app base eArg, cArg, hbase', hsArg, hokArg, hrestArg, hlenArg, ?_⟩
            intro f' hf'
            unfold Ixon.getExprAppArgs
            rw [← @ByteArray.append_empty (byteArrayOfByteList cArg)]
            refine Reads.bind (hrArg f' hf') ?_
            unfold Ixon.getExprAppArgs
            exact Reads.pure _
          | succ m =>
            simp only at h
            obtain ⟨eOut, cRest, heOut, hsRest, hokRest, hrestRest, hlenRest, hrRest⟩ :=
              ihApp hbase' hrestArg h ht
            refine ⟨eOut, byteListAppend cArg cRest, heOut, ?_,
              byteListOk_append hokArg hokRest, hrestRest, ?_, ?_⟩
            · simp only [hsArg, hsRest, byteListAppend_assoc]
            · rw [byteListLen_append]; omega
            · intro f' hf'
              rw [byteListLen_append] at hf'
              unfold Ixon.getExprAppArgs
              rw [byteArrayOfByteList_append]
              refine Reads.bind (hrArg f' (by omega)) ?_
              exact hrRest f' (by omega)
    -- 6. parseWLamFoldFuel (fuel + 1)
    · intro n rAcc s res hok h ht
      cases n with
      | zero =>
        unfold parseWLamFoldFuel at h
        dsimp only at h
        generalize hpBodyDef : parseWExprFuel fuel rAcc s = pBody at h
        cases hpBodyOk : pBody.ok with
        | false => simp only [hpBodyOk] at h; subst h; cases ht
        | true =>
          simp only [hpBodyOk] at h
          obtain ⟨eBody, cBody, heBody, hsBody, hokBody, hrestBody, hlenBody, hrBody⟩ :=
            ihExpr hok hpBodyDef hpBodyOk
          have hNotLamW : notLamWExpr pBody.val := by
            cases hv : pBody.val with
            | lam _ _ => simp only [hv] at h; subst h; cases ht
            | _ => trivial
          have hresEq : pBody = res := by
            cases hv : pBody.val with
            | lam _ _ => rw [hv] at hNotLamW; exact nomatch hNotLamW
            | _ => simp only [hv] at h; exact h
          subst hresEq
          refine ⟨[], eBody, .nil, cBody, ofIxonExpr_not_lam (by rw [heBody]; exact hNotLamW),
            heBody, hsBody, trivial, hokBody, hrestBody, Nat.le_refl 0, hlenBody, ?_, hrBody⟩
          intro f' _; exact Reads.pure []
      | succ n =>
        unfold parseWLamFoldFuel at h
        dsimp only at h
        generalize hpTyDef : parseWExprFuel fuel rAcc s = pTy at h
        cases hpTyOk : pTy.ok with
        | false => simp only [hpTyOk] at h; subst h; cases ht
        | true =>
          simp only [hpTyOk] at h
          obtain ⟨eTy, cTy, heTy, hsTy, hokTy, hrestTy, hlenTy, hrTy⟩ :=
            ihExpr hok hpTyDef hpTyOk
          cases n with
          | zero =>
            simp only at h
            generalize hpBodyDef : parseWExprFuel fuel pTy.refs pTy.rest = pBody at h
            cases hpBodyOk : pBody.ok with
            | false => simp only [hpBodyOk] at h; subst h; cases ht
            | true =>
              simp only [hpBodyOk] at h
              obtain ⟨eBody, cBody, heBody, hsBody, hokBody, hrestBody, hlenBody, hrBody⟩ :=
                ihExpr hrestTy hpBodyDef hpBodyOk
              have hNotLamW : notLamWExpr pBody.val := by
                cases hv : pBody.val with
                | lam _ _ => simp only [hv] at h; subst h; cases ht
                | _ => trivial
              have hresEq : ParseWExpr.mk true (.lam pTy.val pBody.val) pBody.refs pBody.rest = res := by
                cases hv : pBody.val with
                | lam _ _ => rw [hv] at hNotLamW; exact nomatch hNotLamW
                | _ => simp only [hv] at h; exact h
              subst hresEq
              refine ⟨[eTy], eBody, cTy, cBody, ofIxonExpr_not_lam (by rw [heBody]; exact hNotLamW),
                by simp only [List.foldr, ofIxonExpr, heTy, heBody], ?_,
                hokTy, hokBody, hrestBody, hlenTy, hlenBody, ?_, hrBody⟩
              · simp only [hsTy, hsBody, byteListAppend_assoc]
              · intro f' hf'
                unfold Ixon.getExprLamBinders
                rw [← @ByteArray.append_empty (byteArrayOfByteList cTy)]
                refine Reads.bind (hrTy f' hf') ?_
                rw [← @ByteArray.append_empty ByteArray.empty]
                refine Reads.bind (show Reads (Ixon.getExprLamBinders (Ixon.getExprFuel f') 0)
                  ByteArray.empty [] from Reads.pure []) (Reads.pure _)
          | succ m =>
            simp only at h
            generalize hpRestDef : parseWLamFoldFuel fuel (Nat.succ m) pTy.refs pTy.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              obtain ⟨tailBinders, eBody, cTail, cBody, hNotLam, heRest, hsRest,
                hokTail, hokBody, hrestBody, hlenTail, hlenBody, hrTail, hrBody⟩ :=
                ihLam hrestTy hpRestDef hpRestOk
              refine ⟨eTy :: tailBinders, eBody, byteListAppend cTy cTail, cBody, hNotLam,
                by simp only [List.foldr, ofIxonExpr, heTy, heRest], ?_,
                byteListOk_append hokTy hokTail, hokBody, hrestBody,
                by rw [byteListLen_append]; omega, hlenBody, ?_, hrBody⟩
              · simp only [hsTy, hsRest, byteListAppend_assoc]
              · intro f' hf'
                rw [byteListLen_append] at hf'
                unfold Ixon.getExprLamBinders
                rw [byteArrayOfByteList_append, ← @ByteArray.append_empty (byteArrayOfByteList cTail)]
                refine Reads.bind (hrTy f' (by omega))
                  (Reads.bind (hrTail f' (by omega)) ?_)
                exact Reads.pure _
    -- 7. parseWAllFoldFuel (fuel + 1)
    · intro n rAcc s res hok h ht
      cases n with
      | zero =>
        unfold parseWAllFoldFuel at h
        dsimp only at h
        generalize hpBodyDef : parseWExprFuel fuel rAcc s = pBody at h
        cases hpBodyOk : pBody.ok with
        | false => simp only [hpBodyOk] at h; subst h; cases ht
        | true =>
          simp only [hpBodyOk] at h
          obtain ⟨eBody, cBody, heBody, hsBody, hokBody, hrestBody, hlenBody, hrBody⟩ :=
            ihExpr hok hpBodyDef hpBodyOk
          have hNotAllW : notAllWExpr pBody.val := by
            cases hv : pBody.val with
            | all _ _ => simp only [hv] at h; subst h; cases ht
            | _ => trivial
          have hresEq : pBody = res := by
            cases hv : pBody.val with
            | all _ _ => rw [hv] at hNotAllW; exact nomatch hNotAllW
            | _ => simp only [hv] at h; exact h
          subst hresEq
          refine ⟨[], eBody, .nil, cBody, ofIxonExpr_not_all (by rw [heBody]; exact hNotAllW),
            heBody, hsBody, trivial, hokBody, hrestBody, Nat.le_refl 0, hlenBody, ?_, hrBody⟩
          intro f' _; exact Reads.pure []
      | succ n =>
        unfold parseWAllFoldFuel at h
        dsimp only at h
        generalize hpTyDef : parseWExprFuel fuel rAcc s = pTy at h
        cases hpTyOk : pTy.ok with
        | false => simp only [hpTyOk] at h; subst h; cases ht
        | true =>
          simp only [hpTyOk] at h
          obtain ⟨eTy, cTy, heTy, hsTy, hokTy, hrestTy, hlenTy, hrTy⟩ :=
            ihExpr hok hpTyDef hpTyOk
          cases n with
          | zero =>
            simp only at h
            generalize hpBodyDef : parseWExprFuel fuel pTy.refs pTy.rest = pBody at h
            cases hpBodyOk : pBody.ok with
            | false => simp only [hpBodyOk] at h; subst h; cases ht
            | true =>
              simp only [hpBodyOk] at h
              obtain ⟨eBody, cBody, heBody, hsBody, hokBody, hrestBody, hlenBody, hrBody⟩ :=
                ihExpr hrestTy hpBodyDef hpBodyOk
              have hNotAllW : notAllWExpr pBody.val := by
                cases hv : pBody.val with
                | all _ _ => simp only [hv] at h; subst h; cases ht
                | _ => trivial
              have hresEq : ParseWExpr.mk true (.all pTy.val pBody.val) pBody.refs pBody.rest = res := by
                cases hv : pBody.val with
                | all _ _ => rw [hv] at hNotAllW; exact nomatch hNotAllW
                | _ => simp only [hv] at h; exact h
              subst hresEq
              refine ⟨[eTy], eBody, cTy, cBody, ofIxonExpr_not_all (by rw [heBody]; exact hNotAllW),
                by simp only [List.foldr, ofIxonExpr, heTy, heBody], ?_,
                hokTy, hokBody, hrestBody, hlenTy, hlenBody, ?_, hrBody⟩
              · simp only [hsTy, hsBody, byteListAppend_assoc]
              · intro f' hf'
                unfold Ixon.getExprAllBinders
                rw [← @ByteArray.append_empty (byteArrayOfByteList cTy)]
                refine Reads.bind (hrTy f' hf') ?_
                rw [← @ByteArray.append_empty ByteArray.empty]
                refine Reads.bind (show Reads (Ixon.getExprAllBinders (Ixon.getExprFuel f') 0)
                  ByteArray.empty [] from Reads.pure []) (Reads.pure _)
          | succ m =>
            simp only at h
            generalize hpRestDef : parseWAllFoldFuel fuel (Nat.succ m) pTy.refs pTy.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              obtain ⟨tailBinders, eBody, cTail, cBody, hNotAll, heRest, hsRest,
                hokTail, hokBody, hrestBody, hlenTail, hlenBody, hrTail, hrBody⟩ :=
                ihAll hrestTy hpRestDef hpRestOk
              refine ⟨eTy :: tailBinders, eBody, byteListAppend cTy cTail, cBody, hNotAll,
                by simp only [List.foldr, ofIxonExpr, heTy, heRest], ?_,
                byteListOk_append hokTy hokTail, hokBody, hrestBody,
                by rw [byteListLen_append]; omega, hlenBody, ?_, hrBody⟩
              · simp only [hsTy, hsRest, byteListAppend_assoc]
              · intro f' hf'
                rw [byteListLen_append] at hf'
                unfold Ixon.getExprAllBinders
                rw [byteArrayOfByteList_append, ← @ByteArray.append_empty (byteArrayOfByteList cTail)]
                refine Reads.bind (hrTy f' (by omega))
                  (Reads.bind (hrTail f' (by omega)) ?_)
                exact Reads.pure _

theorem parseWExpr_reads {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWExpr}
    (hok : ByteListOk s) (h : parseWExprFuel fuel acc s = res) (ht : res.ok = true) :
    ∃ e : Ixon.Expr,
      ofIxonExpr e = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getExpr 1 s res.rest e := by
  obtain ⟨e, c, he, hs, hokC, hrest, hlen, hreads⟩ := (exprFuelSpec_holds fuel).1 hok h ht
  refine ⟨e, he, hrest, c, hs, hokC, hlen, ?_⟩
  intro before after
  unfold Ixon.getExpr
  change (EStateM.bind EStateM.get (fun st => Ixon.getExprFuel (st.bytes.size - st.idx + 1))) _ = _
  simp only [EStateM.bind, EStateM.get]
  have hf : byteListLen c < (before ++ byteArrayOfByteList c ++ after).size - before.size + 1 := by
    simp only [ByteArray.size_append, byteArrayOfByteList_size]
    omega
  exact hreads _ hf before after

theorem parseWExprListFuel_reads : ∀ (fuel n : Nat) {rAcc : WConstRefs} {s : ByteList}
    {res : ParseWExprList},
    ByteListOk s → parseWExprListFuel fuel n rAcc s = res → res.ok = true →
    ∃ es : Array Ixon.Expr,
      es.toList.map ofIxonExpr = res.vals ∧
      ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getArray Ixon.getExpr n) n s res.rest es
  | 0, _, _, _, _, _, h, ht => by
    simp only [parseWExprListFuel] at h; subst h; cases ht
  | _ + 1, 0, _, s, res, hok, h, _ => by
    simp only [parseWExprListFuel] at h; subst h
    exact ⟨#[], rfl, hok, reads_getArray_zero Ixon.getExpr s⟩
  | fuel + 1, n + 1, rAcc, s, res, hok, h, ht => by
    unfold parseWExprListFuel at h
    dsimp only at h
    generalize hpHDef : parseWExprFuel fuel rAcc s = pH at h
    cases hpHOk : pH.ok with
    | false => simp only [hpHOk] at h; subst h; cases ht
    | true =>
      simp only [hpHOk] at h
      generalize hpTDef : parseWExprListFuel fuel n pH.refs pH.rest = pT at h
      cases hpTOk : pT.ok with
      | false => simp only [hpTOk] at h; subst h; cases ht
      | true =>
        simp only [hpTOk] at h; subst h
        obtain ⟨eH, heH, hrestH, hrH⟩ := parseWExpr_reads hok hpHDef hpHOk
        obtain ⟨esT, hesT, hrestT, hrT⟩ := parseWExprListFuel_reads fuel n hrestH hpTDef hpTOk
        refine ⟨#[eH] ++ esT, ?_, hrestT, ?_⟩
        · simp only [Array.toList_append, List.cons_append, List.nil_append,
            List.map_cons, heH, hesT]
        · exact (reads_getArray_succ hrH hrT).weaken (by omega)

private theorem defFlags_valid_ok_grid : ∀ (hi lo : Fin 16),
    let b := 16 * hi.val + lo.val
    let sp4 := splitTag4 b
    let spQ := splitQuad sp4.r
    (Nat.ble spQ.q 2 && Nat.ble (quadVal spQ.r) 2 && validDefAssertsCode sp4.q) = true →
    (((UInt8.ofNat b >>> 2) &&& 3 > 2) || (UInt8.ofNat b &&& 3 > 2)) = false := by
  decide

private theorem defFlags_valid_ok (b : Fin 256) :
    let sp4 := splitTag4 b.val
    let spQ := splitQuad sp4.r
    (Nat.ble spQ.q 2 && Nat.ble (quadVal spQ.r) 2 && validDefAssertsCode sp4.q) = true →
    (((UInt8.ofNat b.val >>> 2) &&& 3 > 2) || (UInt8.ofNat b.val &&& 3 > 2)) = false := by
  have h := defFlags_valid_ok_grid ⟨b.val / 16, by omega⟩ ⟨b.val % 16, by omega⟩
  rwa [show 16 * (b.val / 16) + b.val % 16 = b.val by omega] at h

private theorem defFlags_asserts_eq_grid : ∀ (hi lo : Fin 16),
    let b := 16 * hi.val + lo.val
    let sp4 := splitTag4 b
    validDefAssertsCode sp4.q = true →
    (Ixon.DefAsserts.ofCode? (UInt8.ofNat b >>> 4)).isSome = true ∧
      ((Ixon.DefAsserts.ofCode? (UInt8.ofNat b >>> 4)).getD default).toCode.toNat = sp4.q := by
  decide

private theorem defFlags_asserts_eq (b : Fin 256) :
    let sp4 := splitTag4 b.val
    validDefAssertsCode sp4.q = true →
    (Ixon.DefAsserts.ofCode? (UInt8.ofNat b.val >>> 4)).isSome = true ∧
      ((Ixon.DefAsserts.ofCode? (UInt8.ofNat b.val >>> 4)).getD default).toCode.toNat = sp4.q := by
  have h := defFlags_asserts_eq_grid ⟨b.val / 16, by omega⟩ ⟨b.val % 16, by omega⟩
  rwa [show 16 * (b.val / 16) + b.val % 16 = b.val by omega] at h

private theorem defFlags_noExt_grid : ∀ (hi lo : Fin 16),
    let b := 16 * hi.val + lo.val
    let sp4 := splitTag4 b
    validDefAssertsCode sp4.q = true →
    ((UInt8.ofNat b >>> 4) &&& 8 == 8) = false ∧
      Ixon.DefAsserts.ofCodes? (UInt8.ofNat b >>> 4) 0 = Ixon.DefAsserts.ofCode? (UInt8.ofNat b >>> 4) := by
  decide

/-- An assertion code the circuit accepts (`validDefAssertsCode`) never announces the extension
byte, so the decoder reads none and decodes the code alone. -/
private theorem defFlags_noExt (b : Fin 256) :
    let sp4 := splitTag4 b.val
    validDefAssertsCode sp4.q = true →
    Ixon.getDefAssertsExt (UInt8.ofNat b.val >>> 4) = pure 0 ∧
      Ixon.DefAsserts.ofCodes? (UInt8.ofNat b.val >>> 4) 0 =
        Ixon.DefAsserts.ofCode? (UInt8.ofNat b.val >>> 4) := by
  intro sp4 hv
  have h := defFlags_noExt_grid ⟨b.val / 16, by omega⟩ ⟨b.val % 16, by omega⟩
  rw [show 16 * (b.val / 16) + b.val % 16 = b.val by omega] at h
  obtain ⟨h8, hc⟩ := h hv
  exact ⟨by simp only [Ixon.getDefAssertsExt, h8, Bool.false_eq_true, ↓reduceIte], hc⟩

private theorem defFlags_kindSafety_eq_grid : ∀ (hi lo : Fin 16),
    let b := 16 * hi.val + lo.val
    let sp4 := splitTag4 b
    let spQ := splitQuad sp4.r
    (Nat.ble spQ.q 2 && Nat.ble (quadVal spQ.r) 2) = true →
    ofIxonDefKind (Ixon.unpackDefKindSafety (UInt8.ofNat b &&& 15)).1 =
      (match spQ.q with | 0 => .defn | 1 => .opaq | _ => .thm) ∧
    ofIxonDefSafety (Ixon.unpackDefKindSafety (UInt8.ofNat b &&& 15)).2 =
      (match spQ.r with | .q0 => .unsaf | .q1 => .safe | _ => .part) := by
  decide

private theorem defFlags_kindSafety_eq (b : Fin 256) :
    let sp4 := splitTag4 b.val
    let spQ := splitQuad sp4.r
    (Nat.ble spQ.q 2 && Nat.ble (quadVal spQ.r) 2) = true →
    ofIxonDefKind (Ixon.unpackDefKindSafety (UInt8.ofNat b.val &&& 15)).1 =
      (match spQ.q with | 0 => .defn | 1 => .opaq | _ => .thm) ∧
    ofIxonDefSafety (Ixon.unpackDefKindSafety (UInt8.ofNat b.val &&& 15)).2 =
      (match spQ.r with | .q0 => .unsaf | .q1 => .safe | _ => .part) := by
  have h := defFlags_kindSafety_eq_grid ⟨b.val / 16, by omega⟩ ⟨b.val % 16, by omega⟩
  rwa [show 16 * (b.val / 16) + b.val % 16 = b.val by omega] at h

private theorem recFlags_eq : ∀ b : Fin 4,
    let u := UInt8.ofNat b.val
    ¬ (u > 3) ∧
    (Ixon.unpackBools 2 u)[0]! = (match b.val with | 1 | 3 => true | _ => false) ∧
    (Ixon.unpackBools 2 u)[1]! = (match b.val with | 2 | 3 => true | _ => false) := by
  decide

private theorem ctorFlags_eq : ∀ b : Fin 4,
    let u := UInt8.ofNat b.val
    ¬ (u > 3) ∧
    (u &&& 1 == 1) = (match b.val with | 1 | 3 => true | _ => false) ∧
    (u &&& 2 == 2) = (match b.val with | 2 | 3 => true | _ => false) := by
  decide

private theorem binderNodeByte_eq_grid : ∀ (hi lo : Fin 16),
    let b := 16 * hi.val + lo.val
    Nat.beq b 3 = false →
    let sp := splitByte8 b
    validAllModeCode sp.q = true →
    (UInt8.ofNat b == 3) = false ∧
    (Ixon.AllMode.ofCode? (UInt8.ofNat b >>> 3)).isSome = true ∧
    ((Ixon.AllMode.ofCode? (UInt8.ofNat b >>> 3)).getD default).toCode.toNat = sp.q ∧
    (UInt8.ofNat b &&& 7) = UInt8.ofNat sp.r := by
  decide

private theorem binderNodeByte_eq (b : Fin 256) :
    Nat.beq b.val 3 = false →
    let sp := splitByte8 b.val
    validAllModeCode sp.q = true →
    (UInt8.ofNat b.val == 3) = false ∧
    (Ixon.AllMode.ofCode? (UInt8.ofNat b.val >>> 3)).isSome = true ∧
    ((Ixon.AllMode.ofCode? (UInt8.ofNat b.val >>> 3)).getD default).toCode.toNat = sp.q ∧
    (UInt8.ofNat b.val &&& 7) = UInt8.ofNat sp.r := by
  have h := binderNodeByte_eq_grid ⟨b.val / 16, by omega⟩ ⟨b.val % 16, by omega⟩
  rwa [show 16 * (b.val / 16) + b.val % 16 = b.val by omega] at h

private theorem getBool_reads_of_parseU8 {s : ByteList} {p : ParseU8}
    (hok : ByteListOk s) (hp : parseU8 s = p) (ht : p.ok = true) (hle : Nat.ble p.val 1 = true) :
    ByteListOk p.rest ∧
      PrefixReadsN (Ixon.Serialize.get : Ixon.GetM Bool) 1 s p.rest (Nat.beq p.val 1) := by
  cases s with
  | nil => simp [parseU8] at hp; subst hp; cases ht
  | cons b rest =>
    simp only [parseU8] at hp; subst hp
    have hlt : b ≤ 1 := Nat.le_of_ble_eq_true hle
    refine ⟨hok.2, .cons b .nil, rfl, ⟨hok.1, trivial⟩, Nat.le_refl 1, ?_⟩
    rw [byteArrayOfByteList_singleton]
    match b with
    | 0 => exact Constant.getBool_reads false
    | 1 => exact Constant.getBool_reads true
    | _ + 2 => omega

theorem parseWDef_reads {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWDef}
    (hok : ByteListOk s) (h : parseWDef fuel acc s = res) (ht : res.ok = true) :
    ∃ d : Ixon.Definition,
      ofIxonDef d = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getDefinition 4 s res.rest d := by
  unfold parseWDef at h
  dsimp only at h
  generalize hpFDef : parseU8 s = pF at h
  cases hpFOk : pF.ok with
  | false => simp only [hpFOk] at h; subst h; cases ht
  | true =>
    simp only [hpFOk] at h
    cases hvalid : (Nat.ble (splitQuad (splitTag4 pF.val).r).q 2 &&
        Nat.ble (quadVal (splitQuad (splitTag4 pF.val).r).r) 2 &&
        validDefAssertsCode (splitTag4 pF.val).q) with
    | false => simp only [hvalid] at h; subst h; cases ht
    | true =>
      simp only [hvalid] at h
      generalize hpLvlsDef : parseTagN0Small pF.rest = pLvls at h
      cases hpLvlsOk : pLvls.ok with
      | false => simp only [hpLvlsOk] at h; subst h; cases ht
      | true =>
        simp only [hpLvlsOk] at h
        generalize hpTypDef : parseWExprFuel fuel acc pLvls.rest = pTyp at h
        cases hpTypOk : pTyp.ok with
        | false => simp only [hpTypOk] at h; subst h; cases ht
        | true =>
          simp only [hpTypOk] at h
          generalize hpValDef : parseWExprFuel fuel pTyp.refs pTyp.rest = pVal at h
          cases hpValOk : pVal.ok with
          | false => simp only [hpValOk] at h; subst h; cases ht
          | true =>
            simp only [hpValOk] at h; subst h
            obtain ⟨hFLt, hFRest, hrF⟩ := parseU8_reads hok hpFDef hpFOk
            obtain ⟨hLvlsLt, hLvlsRest, hrLvls⟩ := parseTagN0Small_reads hFRest hpLvlsDef hpLvlsOk
            obtain ⟨eTyp, heTyp, hTypRest, hrTyp⟩ := parseWExpr_reads hLvlsRest hpTypDef hpTypOk
            obtain ⟨eVal, heVal, hValRest, hrVal⟩ := parseWExpr_reads hTypRest hpValDef hpValOk
            have hA := (Bool.and_eq_true _ _).mp hvalid
            have hNotBad := defFlags_valid_ok ⟨pF.val, hFLt⟩ hvalid
            obtain ⟨hAssSome, hAssCode⟩ := defFlags_asserts_eq ⟨pF.val, hFLt⟩ hA.2
            obtain ⟨hKindEq, hSafEq⟩ := defFlags_kindSafety_eq ⟨pF.val, hFLt⟩ hA.1
            obtain ⟨hExt, hCodes⟩ := defFlags_noExt ⟨pF.val, hFLt⟩ hA.2
            cases hAss : Ixon.DefAsserts.ofCode? (UInt8.ofNat pF.val >>> 4) with
            | none => rw [hAss] at hAssSome; cases hAssSome
            | some asserts =>
              rw [hAss] at hAssCode
              dsimp only [Option.getD] at hAssCode
              let ks := Ixon.unpackDefKindSafety (UInt8.ofNat pF.val &&& 15)
              refine ⟨⟨ks.1, ks.2, asserts, UInt64.ofNat pLvls.val, eTyp, eVal⟩, ?_, hValRest, ?_⟩
              · have hKS := (Bool.and_eq_true _ _).mp hA.1
                have hqLe : (splitQuad (splitTag4 pF.val).r).q ≤ 2 := Nat.le_of_ble_eq_true hKS.1
                rcases (show (splitQuad (splitTag4 pF.val).r).q = 0 ∨
                    (splitQuad (splitTag4 pF.val).r).q = 1 ∨
                    (splitQuad (splitTag4 pF.val).r).q = 2 by omega) with hq | hq | hq
                all_goals
                  cases hr : (splitQuad (splitTag4 pF.val).r).r <;>
                  simp only [ofIxonDef, ks, hKindEq, hSafEq, hq, hr, hAssCode,
                    uint64_ofNat_toNat_lt hLvlsLt, heTyp, heVal]
              · unfold Ixon.getDefinition
                refine PrefixReadsN.bind_k 3 (by decide) hrF ?_
                simp only [hNotBad, Bool.false_eq_true, ↓reduceIte, hExt, pure_bind, hCodes, hAss]
                try rw [pure_bind]
                try rw [getm_pure_seqRight]
                refine PrefixReadsN.bind_k 2 (by decide) hrLvls ?_
                refine PrefixReadsN.bind_k 1 (by decide) hrTyp ?_
                refine PrefixReadsN.bind_k 0 (by decide) hrVal ?_
                exact PrefixReadsN.pure _

theorem parseWRecRules_reads : ∀ (fuel n : Nat) {acc : WConstRefs} {s : ByteList}
    {res : ParseWRecRules},
    ByteListOk s → parseWRecRules fuel acc n s = res → res.ok = true →
    ∃ rs : Array Ixon.RecursorRule,
      rs.toList.map ofIxonRecRule = res.vals ∧
      ByteListOk res.rest ∧
      PrefixReadsN (ConstantTables.getMany Ixon.getRecursorRule n) (2 * n) s res.rest rs
  | _, 0, _, s, res, hok, h, _ => by
    simp only [parseWRecRules] at h; subst h
    exact ⟨#[], rfl, hok, reads_getMany_zero Ixon.getRecursorRule s⟩
  | fuel, n + 1, acc, s, res, hok, h, ht => by
    unfold parseWRecRules at h
    dsimp only at h
    generalize hpFDef : parseTagN0Small s = pF at h
    cases hpFOk : pF.ok with
    | false => simp only [hpFOk] at h; subst h; cases ht
    | true =>
      simp only [hpFOk] at h
      generalize hpRhsDef : parseWExprFuel fuel acc pF.rest = pRhs at h
      cases hpRhsOk : pRhs.ok with
      | false => simp only [hpRhsOk] at h; subst h; cases ht
      | true =>
        simp only [hpRhsOk] at h
        generalize hpRestDef : parseWRecRules fuel pRhs.refs n pRhs.rest = pRest at h
        cases hpRestOk : pRest.ok with
        | false => simp only [hpRestOk] at h; subst h; cases ht
        | true =>
          simp only [hpRestOk] at h; subst h
          obtain ⟨hFLt, hFRest, hrF⟩ := parseTagN0Small_reads hok hpFDef hpFOk
          obtain ⟨eRhs, heRhs, hRhsRest, hrRhs⟩ := parseWExpr_reads hFRest hpRhsDef hpRhsOk
          obtain ⟨rsT, hrsT, hRestOk, hrT⟩ := parseWRecRules_reads fuel n hRhsRest hpRestDef hpRestOk
          have hrOne : PrefixReadsN Ixon.getRecursorRule 2 s pRhs.rest
              ⟨UInt64.ofNat pF.val, eRhs⟩ := by
            unfold Ixon.getRecursorRule
            exact PrefixReadsN.weaken (by omega) (hrF.bind (hrRhs.bind (PrefixReadsN.pure _)))
          refine ⟨#[⟨UInt64.ofNat pF.val, eRhs⟩] ++ rsT, ?_, hRestOk, ?_⟩
          · simp only [Array.toList_append, List.cons_append,
              List.nil_append, List.map_cons, ofIxonRecRule, uint64_ofNat_toNat_lt hFLt,
              heRhs, hrsT]
          · exact (reads_getMany_succ hrOne hrT).weaken (by omega)

theorem parseWRec_reads {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWRec}
    (hok : ByteListOk s) (h : parseWRec fuel acc s = res) (ht : res.ok = true) :
    ∃ r : Ixon.Recursor,
      ofIxonRec r = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getRecursor 8 s res.rest r := by
  unfold parseWRec at h
  dsimp only at h
  generalize hpFDef : parseU8 s = pF at h
  cases hpFOk : (pF.ok && Nat.ble pF.val 3) with
  | false => simp only [hpFOk] at h; subst h; cases ht
  | true =>
    simp only [hpFOk] at h
    obtain ⟨hF1, hF2⟩ := (Bool.and_eq_true _ _).mp hpFOk
    generalize hpLvlsDef : parseTagN0Small pF.rest = pLvls at h
    cases hpLvlsOk : pLvls.ok with
    | false => simp only [hpLvlsOk] at h; subst h; cases ht
    | true =>
      simp only [hpLvlsOk] at h
      generalize hpParDef : parseTagN0Small pLvls.rest = pPar at h
      cases hpParOk : pPar.ok with
      | false => simp only [hpParOk] at h; subst h; cases ht
      | true =>
        simp only [hpParOk] at h
        generalize hpIdxDef : parseTagN0Small pPar.rest = pIdx at h
        cases hpIdxOk : pIdx.ok with
        | false => simp only [hpIdxOk] at h; subst h; cases ht
        | true =>
          simp only [hpIdxOk] at h
          generalize hpMotDef : parseTagN0Small pIdx.rest = pMot at h
          cases hpMotOk : pMot.ok with
          | false => simp only [hpMotOk] at h; subst h; cases ht
          | true =>
            simp only [hpMotOk] at h
            generalize hpMinDef : parseTagN0Small pMot.rest = pMin at h
            cases hpMinOk : pMin.ok with
            | false => simp only [hpMinOk] at h; subst h; cases ht
            | true =>
              simp only [hpMinOk] at h
              generalize hpTypDef : parseWExprFuel fuel acc pMin.rest = pTyp at h
              cases hpTypOk : pTyp.ok with
              | false => simp only [hpTypOk] at h; subst h; cases ht
              | true =>
                simp only [hpTypOk] at h
                generalize hpNRDef : parseTagN0Small pTyp.rest = pNR at h
                cases hpNROk : pNR.ok with
                | false => simp only [hpNROk] at h; subst h; cases ht
                | true =>
                  simp only [hpNROk] at h
                  generalize hpRlsDef : parseWRecRules fuel pTyp.refs pNR.val pNR.rest = pRls at h
                  cases hpRlsOk : pRls.ok with
                  | false => simp only [hpRlsOk] at h; subst h; cases ht
                  | true =>
                    simp only [hpRlsOk] at h; subst h
                    obtain ⟨_, hFRest, hrF⟩ := parseU8_reads hok hpFDef hF1
                    have hFle3 : pF.val < 4 := by have := Nat.le_of_ble_eq_true hF2; omega
                    obtain ⟨hNotGt3, hKeq, hUeq⟩ := recFlags_eq ⟨pF.val, hFle3⟩
                    dsimp only at hKeq hUeq
                    obtain ⟨hLvlsLt, hLvlsRest, hrLvls⟩ := parseTagN0Small_reads hFRest hpLvlsDef hpLvlsOk
                    obtain ⟨hParLt, hParRest, hrPar⟩ := parseTagN0Small_reads hLvlsRest hpParDef hpParOk
                    obtain ⟨hIdxLt, hIdxRest, hrIdx⟩ := parseTagN0Small_reads hParRest hpIdxDef hpIdxOk
                    obtain ⟨hMotLt, hMotRest, hrMot⟩ := parseTagN0Small_reads hIdxRest hpMotDef hpMotOk
                    obtain ⟨hMinLt, hMinRest, hrMin⟩ := parseTagN0Small_reads hMotRest hpMinDef hpMinOk
                    obtain ⟨eTyp, heTyp, hTypRest, hrTyp⟩ := parseWExpr_reads hMinRest hpTypDef hpTypOk
                    obtain ⟨hNRLt, hNRRest, hrNR⟩ := parseTagN0Small_reads hTypRest hpNRDef hpNROk
                    obtain ⟨rs, hrs, hRlsRest, hrRls⟩ := parseWRecRules_reads fuel pNR.val hNRRest hpRlsDef hpRlsOk
                    let bools := Ixon.unpackBools 2 (UInt8.ofNat pF.val)
                    refine ⟨⟨bools[0]!, bools[1]!, UInt64.ofNat pLvls.val, UInt64.ofNat pPar.val,
                      UInt64.ofNat pIdx.val, UInt64.ofNat pMot.val, UInt64.ofNat pMin.val,
                      eTyp, rs⟩, ?_, hRlsRest, ?_⟩
                    · dsimp only [ofIxonRec, bools]
                      rw [hKeq, hUeq]
                      rcases (show pF.val = 0 ∨ pF.val = 1 ∨ pF.val = 2 ∨ pF.val = 3 by omega) with
                        hfv | hfv | hfv | hfv <;>
                      simp only [hfv,
                        uint64_ofNat_toNat_lt hLvlsLt, uint64_ofNat_toNat_lt hParLt,
                        uint64_ofNat_toNat_lt hIdxLt, uint64_ofNat_toNat_lt hMotLt,
                        uint64_ofNat_toNat_lt hMinLt, heTyp, hrs]
                    · unfold Ixon.getRecursor
                      refine PrefixReadsN.bind_k 7 (by decide) hrF ?_
                      rw [ite_eq_right hNotGt3]
                      try rw [getm_pure_seqRight]
                      refine PrefixReadsN.bind_k 6 (by decide) hrLvls ?_
                      refine PrefixReadsN.bind_k 5 (by decide) hrPar ?_
                      refine PrefixReadsN.bind_k 4 (by decide) hrIdx ?_
                      refine PrefixReadsN.bind_k 3 (by decide) hrMot ?_
                      refine PrefixReadsN.bind_k 2 (by decide) hrMin ?_
                      refine PrefixReadsN.bind_k 1 (by decide) hrTyp ?_
                      refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrNR ?_
                      rw [uint64_ofNat_toNat_lt hNRLt]
                      refine PrefixReadsN.weaken (Nat.zero_le (2 * pNR.val)) ?_
                      refine PrefixReadsN.checkCount pNR.val.toUInt64 2 ?_ ?_
                      · rw [Nat.toUInt64_eq, uint64_ofNat_toNat_lt hNRLt]; omega
                      · rw [forIn_range_eq_getMany_bind]
                        refine PrefixReadsN.bind_ge (Nat.le_refl _) hrRls ?_
                        exact PrefixReadsN.pure _

theorem parseWAxiom_reads {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWAxiom}
    (hok : ByteListOk s) (h : parseWAxiom fuel acc s = res) (ht : res.ok = true) :
    ∃ a : Ixon.Axiom,
      ofIxonAxiom a = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getAxiom 3 s res.rest a := by
  unfold parseWAxiom at h
  dsimp only at h
  generalize hpUDef : parseU8 s = pU at h
  cases hpUOk : (pU.ok && Nat.ble pU.val 1) with
  | false => simp only [hpUOk] at h; subst h; cases ht
  | true =>
    simp only [hpUOk] at h
    obtain ⟨hU1, hU2⟩ := (Bool.and_eq_true _ _).mp hpUOk
    generalize hpLvlsDef : parseTagN0Small pU.rest = pLvls at h
    cases hpLvlsOk : pLvls.ok with
    | false => simp only [hpLvlsOk] at h; subst h; cases ht
    | true =>
      simp only [hpLvlsOk] at h
      generalize hpTypDef : parseWExprFuel fuel acc pLvls.rest = pTyp at h
      cases hpTypOk : pTyp.ok with
      | false => simp only [hpTypOk] at h; subst h; cases ht
      | true =>
        simp only [hpTypOk] at h; subst h
        obtain ⟨hURest, hrU⟩ := getBool_reads_of_parseU8 hok hpUDef hU1 hU2
        obtain ⟨hLvlsLt, hLvlsRest, hrLvls⟩ := parseTagN0Small_reads hURest hpLvlsDef hpLvlsOk
        obtain ⟨eTyp, heTyp, hTypRest, hrTyp⟩ := parseWExpr_reads hLvlsRest hpTypDef hpTypOk
        refine ⟨⟨Nat.beq pU.val 1, UInt64.ofNat pLvls.val, eTyp⟩, ?_, hTypRest, ?_⟩
        · simp only [ofIxonAxiom, uint64_ofNat_toNat_lt hLvlsLt, heTyp]
        · unfold Ixon.getAxiom
          exact PrefixReadsN.weaken (by omega)
            (hrU.bind (hrLvls.bind (hrTyp.bind (PrefixReadsN.pure _))))

theorem parseWQuot_reads {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWQuot}
    (hok : ByteListOk s) (h : parseWQuot fuel acc s = res) (ht : res.ok = true) :
    ∃ q : Ixon.Quotient,
      ofIxonQuot q = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getQuotient 3 s res.rest q := by
  unfold parseWQuot at h
  dsimp only at h
  generalize hpKDef : parseU8 s = pK at h
  cases hpKOk : (pK.ok && Nat.ble pK.val 3) with
  | false => simp only [hpKOk] at h; subst h; cases ht
  | true =>
    simp only [hpKOk] at h
    obtain ⟨hK1, hK2⟩ := (Bool.and_eq_true _ _).mp hpKOk
    generalize hpLvlsDef : parseTagN0Small pK.rest = pLvls at h
    cases hpLvlsOk : pLvls.ok with
    | false => simp only [hpLvlsOk] at h; subst h; cases ht
    | true =>
      simp only [hpLvlsOk] at h
      generalize hpTypDef : parseWExprFuel fuel acc pLvls.rest = pTyp at h
      cases hpTypOk : pTyp.ok with
      | false => simp only [hpTypOk] at h; subst h; cases ht
      | true =>
        simp only [hpTypOk] at h; subst h
        obtain ⟨_, hKRest, hrK⟩ := parseU8_reads hok hpKDef hK1
        have hKle3 : pK.val ≤ 3 := Nat.le_of_ble_eq_true hK2
        obtain ⟨hLvlsLt, hLvlsRest, hrLvls⟩ := parseTagN0Small_reads hKRest hpLvlsDef hpLvlsOk
        obtain ⟨eTyp, heTyp, hTypRest, hrTyp⟩ := parseWExpr_reads hLvlsRest hpTypDef hpTypOk
        let qk : Ix.QuotKind := match pK.val with
          | 0 => .type | 1 => .ctor | 2 => .lift | _ => .ind
        refine ⟨⟨qk, UInt64.ofNat pLvls.val, eTyp⟩, ?_, hTypRest, ?_⟩
        · rcases (show pK.val = 0 ∨ pK.val = 1 ∨ pK.val = 2 ∨ pK.val = 3 by omega) with
            hkv | hkv | hkv | hkv <;>
          simp only [ofIxonQuot, qk, hkv, ofIxonQuotKind, uint64_ofNat_toNat_lt hLvlsLt, heTyp]
        · unfold Ixon.getQuotient
          refine PrefixReadsN.bind_k 2 (by decide) hrK ?_
          rcases (show pK.val = 0 ∨ pK.val = 1 ∨ pK.val = 2 ∨ pK.val = 3 by omega) with
            hkv | hkv | hkv | hkv
          all_goals
            simp only [qk, hkv]
            refine PrefixReadsN.bind_k 2 (by decide) (PrefixReadsN.pure _) ?_
            refine PrefixReadsN.bind_k 1 (by decide) hrLvls ?_
            refine PrefixReadsN.bind_k 0 (by decide) hrTyp ?_
            exact PrefixReadsN.pure _

private theorem array_any_singleton_append {α : Type} (p : α → Bool) (m : α) (ms : Array α) :
    ((#[m] ++ ms).any p = true) ↔ (p m = true ∨ ms.any p = true) := by
  rw [Array.any_eq_true, Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hp⟩
    cases i with
    | zero =>
      left
      simpa using hp
    | succ j =>
      right
      have hj : j < ms.size := by
        simp only [Array.size_append, List.size_toArray, List.length_singleton] at hi; omega
      refine ⟨j, hj, ?_⟩
      have hge : (#[m]).size ≤ j + 1 := by simp
      simpa [Array.getElem_append_right hge] using hp
  · rintro (hm | ⟨j, hj, hp⟩)
    · refine ⟨0, by simp only [Array.size_append, List.size_toArray, List.length_singleton]; omega, ?_⟩
      simpa using hm
    · refine ⟨j + 1, by simp only [Array.size_append, List.size_toArray, List.length_singleton]; omega, ?_⟩
      have hge : (#[m]).size ≤ j + 1 := by simp
      simpa [Array.getElem_append_right hge] using hp

theorem parseFieldModesAux_reads : ∀ (n : Nat) (acc : NatList) (anyShared : Bool)
    {s : ByteList} {res : ParseFieldModes},
    ByteListOk s → parseFieldModesAux acc anyShared n s = res → res.ok = true →
    ∃ ms : Array Ixon.FieldMode,
      ms.size = n ∧
      (anyShared || ms.any (· == .shared)) = true ∧
      res.modes = natListRevAppend acc (natListOfFieldModes ms.toList) ∧
      ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getArray Ixon.getFieldMode n) n s res.rest ms
  | 0, acc, anyShared, s, res, hok, h, ht => by
    simp only [parseFieldModesAux] at h; subst h
    dsimp only at ht
    refine ⟨#[], rfl, by simp [ht], rfl, hok, reads_getArray_zero Ixon.getFieldMode s⟩
  | n + 1, acc, anyShared, s, res, hok, h, ht => by
    unfold parseFieldModesAux at h
    dsimp only at h
    generalize hpDef : parseU8 s = p at h
    cases hpOk : (p.ok && Nat.ble p.val 1) with
    | false => simp only [hpOk] at h; subst h; cases ht
    | true =>
      simp only [hpOk] at h
      obtain ⟨hP1, hP2⟩ := (Bool.and_eq_true _ _).mp hpOk
      obtain ⟨_, hPRest, hrP⟩ := parseU8_reads hok hpDef hP1
      have hPle1 : p.val ≤ 1 := Nat.le_of_ble_eq_true hP2
      obtain ⟨msT, hszT, hshT, hmodesT, hRestOk, hrT⟩ :=
        parseFieldModesAux_reads n (.cons p.val acc) (anyShared || Nat.beq p.val 1) hPRest h ht
      let fm : Ixon.FieldMode := match p.val with | 0 => .inherited | _ => .shared
      have hfmCode : fm.toCode.toNat = p.val := by
        rcases (show p.val = 0 ∨ p.val = 1 by omega) with hv | hv <;> simp only [fm, hv] <;> decide
      have hfmShared : (fm == .shared) = Nat.beq p.val 1 := by
        rcases (show p.val = 0 ∨ p.val = 1 by omega) with hv | hv <;> simp only [fm, hv] <;> decide
      have hrOne : PrefixReadsN Ixon.getFieldMode 1 s p.rest fm := by
        unfold Ixon.getFieldMode
        refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrP ?_
        have hdec : Ixon.FieldMode.ofCode? (UInt8.ofNat p.val) = some fm := by
          rcases (show p.val = 0 ∨ p.val = 1 by omega) with hv | hv <;> simp only [fm, hv] <;> decide
        rw [hdec]
        exact PrefixReadsN.pure fm
      refine ⟨#[fm] ++ msT, ?_, ?_, ?_, hRestOk, ?_⟩
      · simp only [Array.size_append, List.size_toArray, List.length_singleton, hszT]; omega
      · rw [Bool.or_eq_true] at hshT ⊢
        rw [Bool.or_eq_true] at hshT
        rw [array_any_singleton_append, hfmShared]
        rcases hshT with (hA | hB) | hC
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr hC)
      · rw [hmodesT]
        simp only [Array.toList_append, List.cons_append, List.nil_append,
          natListOfFieldModes, hfmCode]
        rfl
      · exact (reads_getArray_succ hrOne hrT).weaken (by omega)

theorem parseWCtor_reads {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWCtor}
    (hok : ByteListOk s) (h : parseWCtor fuel acc s = res) (ht : res.ok = true) :
    ∃ c : Ixon.Constructor,
      ofIxonCtor c = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getConstructor 6 s res.rest c := by
  unfold parseWCtor at h
  dsimp only at h
  generalize hpFDef : parseU8 s = pF at h
  cases hpFOk : (pF.ok && Nat.ble pF.val 3) with
  | false => simp only [hpFOk] at h; subst h; cases ht
  | true =>
    simp only [hpFOk] at h
    obtain ⟨hF1, hF2⟩ := (Bool.and_eq_true _ _).mp hpFOk
    generalize hpLvlsDef : parseTagN0Small pF.rest = pLvls at h
    cases hpLvlsOk : pLvls.ok with
    | false => simp only [hpLvlsOk] at h; subst h; cases ht
    | true =>
      simp only [hpLvlsOk] at h
      generalize hpCidxDef : parseTagN0Small pLvls.rest = pCidx at h
      cases hpCidxOk : pCidx.ok with
      | false => simp only [hpCidxOk] at h; subst h; cases ht
      | true =>
        simp only [hpCidxOk] at h
        generalize hpParDef : parseTagN0Small pCidx.rest = pPar at h
        cases hpParOk : pPar.ok with
        | false => simp only [hpParOk] at h; subst h; cases ht
        | true =>
          simp only [hpParOk] at h
          generalize hpFldsDef : parseTagN0Small pPar.rest = pFlds at h
          cases hpFldsOk : pFlds.ok with
          | false => simp only [hpFldsOk] at h; subst h; cases ht
          | true =>
            simp only [hpFldsOk] at h
            obtain ⟨_, hFRest, hrF⟩ := parseU8_reads hok hpFDef hF1
            have hFle3 : pF.val < 4 := by have := Nat.le_of_ble_eq_true hF2; omega
            obtain ⟨hNotGt3, hUeq, hLeq⟩ := ctorFlags_eq ⟨pF.val, hFle3⟩
            dsimp only at hUeq hLeq
            obtain ⟨hLvlsLt, hLvlsRest, hrLvls⟩ := parseTagN0Small_reads hFRest hpLvlsDef hpLvlsOk
            obtain ⟨hCidxLt, hCidxRest, hrCidx⟩ := parseTagN0Small_reads hLvlsRest hpCidxDef hpCidxOk
            obtain ⟨hParLt, hParRest, hrPar⟩ := parseTagN0Small_reads hCidxRest hpParDef hpParOk
            obtain ⟨hFldsLt, hFldsRest, hrFlds⟩ := parseTagN0Small_reads hParRest hpFldsDef hpFldsOk
            have hFldsToNat : (UInt64.ofNat pFlds.val).toNat = pFlds.val := uint64_ofNat_toNat_lt hFldsLt
            rcases (show (pF.val = 0 ∨ pF.val = 1) ∨ (pF.val = 2 ∨ pF.val = 3) by omega) with h01 | h23
            · rcases h01 with hfv | hfv
              all_goals
                simp only [hfv] at h
                generalize hpTypDef : parseWExprFuel fuel acc pFlds.rest = pTyp at h
                cases hpTypOk : pTyp.ok with
                | false => simp only [hpTypOk] at h; subst h; cases ht
                | true =>
                  simp only [hpTypOk] at h; subst h
                  obtain ⟨eTyp, heTyp, hTypRest, hrTyp⟩ := parseWExpr_reads hFldsRest hpTypDef hpTypOk
                  refine ⟨⟨(UInt8.ofNat pF.val &&& 1 == 1), UInt64.ofNat pLvls.val,
                    UInt64.ofNat pCidx.val, UInt64.ofNat pPar.val, UInt64.ofNat pFlds.val,
                    .inherited, eTyp⟩, ?_, hTypRest, ?_⟩
                  · dsimp only [ofIxonCtor]
                    rw [hUeq]
                    simp only [hfv, uint64_ofNat_toNat_lt hLvlsLt,
                      uint64_ofNat_toNat_lt hCidxLt, uint64_ofNat_toNat_lt hParLt,
                      uint64_ofNat_toNat_lt hFldsLt, Ixon.FieldModes.isInherited,
                      Ixon.FieldModes.toArray, heTyp]; rfl
                  · unfold Ixon.getConstructor
                    refine PrefixReadsN.bind_k 5 (by decide) hrF ?_
                    rw [ite_eq_right hNotGt3]
                    try rw [getm_pure_seqRight]
                    refine PrefixReadsN.bind_k 4 (by decide) hrLvls ?_
                    refine PrefixReadsN.bind_k 3 (by decide) hrCidx ?_
                    refine PrefixReadsN.bind_k 2 (by decide) hrPar ?_
                    refine PrefixReadsN.bind_k 1 (by decide) hrFlds ?_
                    rw [hLeq]
                    unfold Ixon.getConstructorFieldModes
                    simp only [hfv, Bool.false_eq_true, ↓reduceIte]
                    refine PrefixReadsN.bind_k 1 (by decide) (PrefixReadsN.pure Ixon.FieldModes.inherited) ?_
                    refine PrefixReadsN.bind_k 0 (by decide) hrTyp ?_
                    exact PrefixReadsN.pure _
            · rcases h23 with hfv | hfv
              all_goals
                simp only [hfv] at h
                generalize hpMDef : parseFieldModesAux .nil false pFlds.val pFlds.rest = pM at h
                cases hpMOk : pM.ok with
                | false => simp only [hpMOk] at h; subst h; cases ht
                | true =>
                  simp only [hpMOk] at h
                  generalize hpTypDef : parseWExprFuel fuel acc pM.rest = pTyp at h
                  cases hpTypOk : pTyp.ok with
                  | false => simp only [hpTypOk] at h; subst h; cases ht
                  | true =>
                    simp only [hpTypOk] at h; subst h
                    obtain ⟨ms, hsz, hsh, hmodesEq, hMRest, hrM⟩ :=
                      parseFieldModesAux_reads pFlds.val .nil false hFldsRest hpMDef hpMOk
                    simp only [Bool.false_or] at hsh
                    obtain ⟨eTyp, heTyp, hTypRest, hrTyp⟩ := parseWExpr_reads hMRest hpTypDef hpTypOk
                    have hszU : ms.size = (UInt64.ofNat pFlds.val).toNat := by rw [hFldsToNat, hsz]
                    let fm : Ixon.FieldModes (UInt64.ofNat pFlds.val).toNat := .listed ⟨ms, hszU⟩ hsh
                    refine ⟨⟨(UInt8.ofNat pF.val &&& 1 == 1), UInt64.ofNat pLvls.val,
                      UInt64.ofNat pCidx.val, UInt64.ofNat pPar.val, UInt64.ofNat pFlds.val,
                      fm, eTyp⟩, ?_, hTypRest, ?_⟩
                    · dsimp only [ofIxonCtor, fm]
                      rw [hUeq]
                      simp only [hfv, uint64_ofNat_toNat_lt hLvlsLt,
                        uint64_ofNat_toNat_lt hCidxLt, uint64_ofNat_toNat_lt hParLt,
                        uint64_ofNat_toNat_lt hFldsLt, Ixon.FieldModes.isInherited,
                        Ixon.FieldModes.toArray, heTyp, hmodesEq]; rfl
                    · unfold Ixon.getConstructor
                      refine PrefixReadsN.bind_k 5 (by decide) hrF ?_
                      rw [ite_eq_right hNotGt3]
                      try rw [getm_pure_seqRight]
                      refine PrefixReadsN.bind_k 4 (by decide) hrLvls ?_
                      refine PrefixReadsN.bind_k 3 (by decide) hrCidx ?_
                      refine PrefixReadsN.bind_k 2 (by decide) hrPar ?_
                      refine PrefixReadsN.bind_k 1 (by decide) hrFlds ?_
                      rw [hLeq]
                      unfold Ixon.getConstructorFieldModes
                      simp only [hfv, ↓reduceIte]
                      have hrFM : PrefixReadsN
                          (Ixon.getFieldModes (UInt64.ofNat pFlds.val).toNat)
                          pFlds.val pFlds.rest pM.rest fm := by
                        unfold Ixon.getFieldModes
                        refine PrefixReadsN.checkCount (UInt64.ofNat pFlds.val).toNat.toUInt64 1 ?_ ?_
                        · rw [hFldsToNat, Nat.toUInt64_eq, hFldsToNat]; omega
                        · have hrM' : PrefixReadsN
                              (Ixon.getArray Ixon.getFieldMode (UInt64.ofNat pFlds.val).toNat)
                              pFlds.val pFlds.rest pM.rest ms := by
                            rw [hFldsToNat]; exact hrM
                          refine PrefixReadsN.bind_ge (Nat.le_refl _) hrM' ?_
                          have hlist : Ixon.FieldModes.listed? (n := (UInt64.ofNat pFlds.val).toNat) ms = some fm := by
                            unfold Ixon.FieldModes.listed?
                            rw [dite_eq_left hszU, dite_eq_left hsh]
                          rw [hlist]
                          exact PrefixReadsN.pure fm
                      refine PrefixReadsN.bind_k 1 (by omega) hrFM ?_
                      refine PrefixReadsN.bind_k 0 (by decide) hrTyp ?_
                      exact PrefixReadsN.pure _

theorem parseWCtors_reads : ∀ (fuel n : Nat) {acc : WConstRefs} {s : ByteList}
    {res : ParseWCtors},
    ByteListOk s → parseWCtors fuel acc n s = res → res.ok = true →
    ∃ cs : Array Ixon.Constructor,
      cs.toList.map ofIxonCtor = res.vals ∧
      ByteListOk res.rest ∧
      PrefixReadsN (ConstantTables.getMany Ixon.getConstructor n) (6 * n) s res.rest cs
  | _, 0, _, s, res, hok, h, _ => by
    simp only [parseWCtors] at h; subst h
    exact ⟨#[], rfl, hok, reads_getMany_zero Ixon.getConstructor s⟩
  | fuel, n + 1, acc, s, res, hok, h, ht => by
    unfold parseWCtors at h
    dsimp only at h
    generalize hpCDef : parseWCtor fuel acc s = pC at h
    cases hpCOk : pC.ok with
    | false => simp only [hpCOk] at h; subst h; cases ht
    | true =>
      simp only [hpCOk] at h
      generalize hpRestDef : parseWCtors fuel pC.refs n pC.rest = pRest at h
      cases hpRestOk : pRest.ok with
      | false => simp only [hpRestOk] at h; subst h; cases ht
      | true =>
        simp only [hpRestOk] at h; subst h
        obtain ⟨c, hc, hCRest, hrC⟩ := parseWCtor_reads hok hpCDef hpCOk
        obtain ⟨csT, hcsT, hRestOk, hrT⟩ := parseWCtors_reads fuel n hCRest hpRestDef hpRestOk
        refine ⟨#[c] ++ csT, ?_, hRestOk, ?_⟩
        · simp only [Array.toList_append, List.cons_append,
            List.nil_append, List.map_cons, hc, hcsT]
        · exact (reads_getMany_succ hrC hrT).weaken (by omega)

theorem parseWInd_reads {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWInd}
    (hok : ByteListOk s) (h : parseWInd fuel acc s = res) (ht : res.ok = true) :
    ∃ ind : Ixon.Inductive,
      ofIxonInd ind = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getInductive 6 s res.rest ind := by
  unfold parseWInd at h
  dsimp only at h
  generalize hpUDef : parseU8 s = pU at h
  cases hpUOk : (pU.ok && Nat.ble pU.val 1) with
  | false => simp only [hpUOk] at h; subst h; cases ht
  | true =>
    simp only [hpUOk] at h
    obtain ⟨hU1, hU2⟩ := (Bool.and_eq_true _ _).mp hpUOk
    generalize hpLvlsDef : parseTagN0Small pU.rest = pLvls at h
    cases hpLvlsOk : pLvls.ok with
    | false => simp only [hpLvlsOk] at h; subst h; cases ht
    | true =>
      simp only [hpLvlsOk] at h
      generalize hpParDef : parseTagN0Small pLvls.rest = pPar at h
      cases hpParOk : pPar.ok with
      | false => simp only [hpParOk] at h; subst h; cases ht
      | true =>
        simp only [hpParOk] at h
        generalize hpIdxDef : parseTagN0Small pPar.rest = pIdx at h
        cases hpIdxOk : pIdx.ok with
        | false => simp only [hpIdxOk] at h; subst h; cases ht
        | true =>
          simp only [hpIdxOk] at h
          generalize hpTypDef : parseWExprFuel fuel acc pIdx.rest = pTyp at h
          cases hpTypOk : pTyp.ok with
          | false => simp only [hpTypOk] at h; subst h; cases ht
          | true =>
            simp only [hpTypOk] at h
            generalize hpNCDef : parseTagN0Small pTyp.rest = pNC at h
            cases hpNCOk : pNC.ok with
            | false => simp only [hpNCOk] at h; subst h; cases ht
            | true =>
              simp only [hpNCOk] at h
              generalize hpCsDef : parseWCtors fuel pTyp.refs pNC.val pNC.rest = pCs at h
              cases hpCsOk : pCs.ok with
              | false => simp only [hpCsOk] at h; subst h; cases ht
              | true =>
                simp only [hpCsOk] at h; subst h
                obtain ⟨hURest, hrU⟩ := getBool_reads_of_parseU8 hok hpUDef hU1 hU2
                obtain ⟨hLvlsLt, hLvlsRest, hrLvls⟩ := parseTagN0Small_reads hURest hpLvlsDef hpLvlsOk
                obtain ⟨hParLt, hParRest, hrPar⟩ := parseTagN0Small_reads hLvlsRest hpParDef hpParOk
                obtain ⟨hIdxLt, hIdxRest, hrIdx⟩ := parseTagN0Small_reads hParRest hpIdxDef hpIdxOk
                obtain ⟨eTyp, heTyp, hTypRest, hrTyp⟩ := parseWExpr_reads hIdxRest hpTypDef hpTypOk
                obtain ⟨hNCLt, hNCRest, hrNC⟩ := parseTagN0Small_reads hTypRest hpNCDef hpNCOk
                obtain ⟨cs, hcs, hCsRest, hrCs⟩ := parseWCtors_reads fuel pNC.val hNCRest hpCsDef hpCsOk
                refine ⟨⟨Nat.beq pU.val 1, UInt64.ofNat pLvls.val, UInt64.ofNat pPar.val,
                  UInt64.ofNat pIdx.val, eTyp, cs⟩, ?_, hCsRest, ?_⟩
                · simp only [ofIxonInd, uint64_ofNat_toNat_lt hLvlsLt,
                    uint64_ofNat_toNat_lt hParLt, uint64_ofNat_toNat_lt hIdxLt, heTyp, hcs]
                · unfold Ixon.getInductive
                  refine PrefixReadsN.bind_k 5 (by decide) hrU ?_
                  refine PrefixReadsN.bind_k 4 (by decide) hrLvls ?_
                  refine PrefixReadsN.bind_k 3 (by decide) hrPar ?_
                  refine PrefixReadsN.bind_k 2 (by decide) hrIdx ?_
                  refine PrefixReadsN.bind_k 1 (by decide) hrTyp ?_
                  refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrNC ?_
                  rw [uint64_ofNat_toNat_lt hNCLt]
                  refine PrefixReadsN.weaken (Nat.zero_le (6 * pNC.val)) ?_
                  refine PrefixReadsN.checkCount pNC.val.toUInt64 6 ?_ ?_
                  · rw [Nat.toUInt64_eq, uint64_ofNat_toNat_lt hNCLt]; omega
                  · rw [forIn_range_eq_getMany_bind]
                    refine PrefixReadsN.bind_ge (Nat.le_refl _) hrCs ?_
                    exact PrefixReadsN.pure _

theorem parseWMutConstsAux_reads : ∀ (fuel mode n : Nat) {acc : WConstRefs} {s : ByteList}
    {res : ParseWMutConsts},
    ByteListOk s → parseWMutConstsAux fuel acc mode n s = res → res.ok = true →
    ∃ ms : Array Ixon.MutConst,
      ms.toList.map ofIxonMutConst = res.vals ∧
      ByteListOk res.rest ∧
      PrefixReadsN (ConstantTables.getMany Ixon.getMutConst n) n s res.rest ms
  | _, _, 0, _, s, res, hok, h, _ => by
    simp only [parseWMutConstsAux] at h; subst h
    exact ⟨#[], rfl, hok, reads_getMany_zero Ixon.getMutConst s⟩
  | fuel, mode, n + 1, acc, s, res, hok, h, ht => by
    unfold parseWMutConstsAux at h
    dsimp only at h
    generalize hpTagDef : parseU8 s = pTag at h
    cases hpTagOk : pTag.ok with
    | false => simp only [hpTagOk] at h; subst h; cases ht
    | true =>
      simp only [hpTagOk] at h
      obtain ⟨_, hTagRest, hrTag⟩ := parseU8_reads hok hpTagDef hpTagOk
      match htv : pTag.val with
      | 0 =>
        simp only [htv] at h
        cases hm : Nat.beq mode 2 with
        | true => simp only [hm] at h; subst h; cases ht
        | false =>
          simp only [hm] at h
          generalize hpDDef : parseWDef fuel acc pTag.rest = pD at h
          cases hpDOk : pD.ok with
          | false => simp only [hpDOk] at h; subst h; cases ht
          | true =>
            simp only [hpDOk] at h
            generalize hpRestDef : parseWMutConstsAux fuel pD.refs 1 n pD.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              obtain ⟨d, hd, hDRest, hrD⟩ := parseWDef_reads hTagRest hpDDef hpDOk
              obtain ⟨msT, hmsT, hRestOk, hrT⟩ := parseWMutConstsAux_reads fuel 1 n hDRest hpRestDef hpRestOk
              have hrOne : PrefixReadsN Ixon.getMutConst 1 s pD.rest (.defn d) := by
                unfold Ixon.getMutConst
                rw [htv] at hrTag
                exact PrefixReadsN.weaken (by omega) (hrTag.bind (prefixReadsN_map Ixon.MutConst.defn hrD))
              refine ⟨#[.defn d] ++ msT, ?_, hRestOk, ?_⟩
              · simp only [Array.toList_append, List.cons_append,
                  List.nil_append, List.map_cons, ofIxonMutConst, hd, hmsT]
              · exact (reads_getMany_succ hrOne hrT).weaken (by omega)
      | 1 =>
        simp only [htv] at h
        cases hm : Nat.beq mode 1 with
        | true => simp only [hm] at h; subst h; cases ht
        | false =>
          simp only [hm] at h
          generalize hpIDef : parseWInd fuel acc pTag.rest = pI at h
          cases hpIOk : pI.ok with
          | false => simp only [hpIOk] at h; subst h; cases ht
          | true =>
            simp only [hpIOk] at h
            generalize hpRestDef : parseWMutConstsAux fuel pI.refs 2 n pI.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              obtain ⟨ind, hind, hIRest, hrI⟩ := parseWInd_reads hTagRest hpIDef hpIOk
              obtain ⟨msT, hmsT, hRestOk, hrT⟩ := parseWMutConstsAux_reads fuel 2 n hIRest hpRestDef hpRestOk
              have hrOne : PrefixReadsN Ixon.getMutConst 1 s pI.rest (.indc ind) := by
                unfold Ixon.getMutConst
                rw [htv] at hrTag
                exact PrefixReadsN.weaken (by omega) (hrTag.bind (prefixReadsN_map Ixon.MutConst.indc hrI))
              refine ⟨#[.indc ind] ++ msT, ?_, hRestOk, ?_⟩
              · simp only [Array.toList_append, List.cons_append,
                  List.nil_append, List.map_cons, ofIxonMutConst, hind, hmsT]
              · exact (reads_getMany_succ hrOne hrT).weaken (by omega)
      | 2 =>
        simp only [htv] at h
        cases hm : Nat.beq mode 1 with
        | true => simp only [hm] at h; subst h; cases ht
        | false =>
          simp only [hm] at h
          generalize hpRDef : parseWRec fuel acc pTag.rest = pR at h
          cases hpROk : pR.ok with
          | false => simp only [hpROk] at h; subst h; cases ht
          | true =>
            simp only [hpROk] at h
            generalize hpRestDef : parseWMutConstsAux fuel pR.refs 2 n pR.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              obtain ⟨r, hr, hRRest, hrR⟩ := parseWRec_reads hTagRest hpRDef hpROk
              obtain ⟨msT, hmsT, hRestOk, hrT⟩ := parseWMutConstsAux_reads fuel 2 n hRRest hpRestDef hpRestOk
              have hrOne : PrefixReadsN Ixon.getMutConst 1 s pR.rest (.recr r) := by
                unfold Ixon.getMutConst
                rw [htv] at hrTag
                exact PrefixReadsN.weaken (by omega) (hrTag.bind (prefixReadsN_map Ixon.MutConst.recr hrR))
              refine ⟨#[.recr r] ++ msT, ?_, hRestOk, ?_⟩
              · simp only [Array.toList_append, List.cons_append,
                  List.nil_append, List.map_cons, ofIxonMutConst, hr, hmsT]
              · exact (reads_getMany_succ hrOne hrT).weaken (by omega)
      | _ + 3 =>
        simp only [htv] at h; subst h; cases ht

theorem parseWMutConsts_reads (fuel n : Nat) {acc : WConstRefs} {s : ByteList}
    {res : ParseWMutConsts}
    (hok : ByteListOk s) (h : parseWMutConsts fuel acc n s = res) (ht : res.ok = true) :
    ∃ ms : Array Ixon.MutConst,
      ms.toList.map ofIxonMutConst = res.vals ∧
      ByteListOk res.rest ∧
      PrefixReadsN (ConstantTables.getMany Ixon.getMutConst n) n s res.rest ms :=
  parseWMutConstsAux_reads fuel 0 n hok h ht

theorem parseWConstInfo_reads {fuel : Nat} {acc : WConstRefs} {s : ByteList}
    {res : ParseWConstInfo}
    (hok : ByteListOk s) (h : parseWConstInfo fuel acc s = res) (ht : res.ok = true) :
    ∃ info : Ixon.ConstantInfo,
      ofIxonConstInfo info = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getConstantInfo 1 s res.rest info := by
  unfold parseWConstInfo at h
  dsimp only at h
  generalize htDef : parseTagN4 s = t at h
  cases htOk : (t.ok && Nat.beq t.hi32 0) with
  | false => simp only [htOk] at h; subst h; cases ht
  | true =>
    simp only [htOk] at h
    obtain ⟨hT1, hT2⟩ := (Bool.and_eq_true _ _).mp htOk
    have hhi0 : t.hi32 = 0 := Nat.eq_of_beq_eq_true hT2
    obtain ⟨_, hloLt, _, hTRest, hrTag⟩ := parseTagN4_reads hok htDef hT1
    rw [hhi0, Nat.zero_mul, Nat.zero_add] at hrTag
    match hfl : t.flag with
    | 12 =>
      simp only [hfl] at h
      generalize hpMDef : parseWMutConsts fuel acc t.lo32 t.rest = pM at h
      cases hpMOk : pM.ok with
      | false => simp only [hpMOk] at h; subst h; cases ht
      | true =>
        simp only [hpMOk] at h; subst h
        obtain ⟨ms, hms, hMRest, hrM⟩ := parseWMutConsts_reads fuel t.lo32 hTRest hpMDef hpMOk
        refine ⟨.muts ms, by simp only [ofIxonConstInfo, hms], hMRest, ?_⟩
        unfold Ixon.getConstantInfo
        rw [hfl] at hrTag
        refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
        simp only [Ixon.Constant.FLAG_MUTS,
          show ((UInt8.ofNat 12 : UInt8) == 0xC) = true by decide, ↓reduceIte,
          uint64_ofNat_toNat_lt hloLt]
        rw [forIn_range_eq_getMany_bind]
        refine PrefixReadsN.bind_ge (Nat.zero_le _) hrM ?_
        exact PrefixReadsN.pure _
    | 13 =>
      simp only [hfl] at h
      unfold parseWConstFlag13 at h
      dsimp only at h
      rw [hfl] at hrTag
      match hlo : t.lo32 with
      | 0 =>
        simp only [hlo] at h; rw [hlo] at hrTag
        generalize hpDef : parseWDef fuel acc t.rest = p at h
        cases hpOk : p.ok with
        | false => simp only [hpOk] at h; subst h; cases ht
        | true =>
          simp only [hpOk] at h; subst h
          obtain ⟨d, hd, hRest, hrD⟩ := parseWDef_reads hTRest hpDef hpOk
          refine ⟨.defn d, by simp only [ofIxonConstInfo, hd], hRest, ?_⟩
          unfold Ixon.getConstantInfo
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
          simp only [Ixon.Constant.FLAG_MUTS, Ixon.Constant.FLAG,
            show ((UInt8.ofNat 13 : UInt8) == 0xC) = false by decide,
            show ((UInt8.ofNat 13 : UInt8) == 0xD) = true by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact (prefixReadsN_map Ixon.ConstantInfo.defn hrD).toZero
      | 1 =>
        simp only [hlo] at h; rw [hlo] at hrTag
        generalize hpDef : parseWRec fuel acc t.rest = p at h
        cases hpOk : p.ok with
        | false => simp only [hpOk] at h; subst h; cases ht
        | true =>
          simp only [hpOk] at h; subst h
          obtain ⟨r, hr, hRest, hrR⟩ := parseWRec_reads hTRest hpDef hpOk
          refine ⟨.recr r, by simp only [ofIxonConstInfo, hr], hRest, ?_⟩
          unfold Ixon.getConstantInfo
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
          simp only [Ixon.Constant.FLAG_MUTS, Ixon.Constant.FLAG,
            show ((UInt8.ofNat 13 : UInt8) == 0xC) = false by decide,
            show ((UInt8.ofNat 13 : UInt8) == 0xD) = true by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact (prefixReadsN_map Ixon.ConstantInfo.recr hrR).toZero
      | 2 =>
        simp only [hlo] at h; rw [hlo] at hrTag
        generalize hpDef : parseWAxiom fuel acc t.rest = p at h
        cases hpOk : p.ok with
        | false => simp only [hpOk] at h; subst h; cases ht
        | true =>
          simp only [hpOk] at h; subst h
          obtain ⟨a, ha, hRest, hrA⟩ := parseWAxiom_reads hTRest hpDef hpOk
          refine ⟨.axio a, by simp only [ofIxonConstInfo, ha], hRest, ?_⟩
          unfold Ixon.getConstantInfo
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
          simp only [Ixon.Constant.FLAG_MUTS, Ixon.Constant.FLAG,
            show ((UInt8.ofNat 13 : UInt8) == 0xC) = false by decide,
            show ((UInt8.ofNat 13 : UInt8) == 0xD) = true by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact (prefixReadsN_map Ixon.ConstantInfo.axio hrA).toZero
      | 3 =>
        simp only [hlo] at h; rw [hlo] at hrTag
        generalize hpDef : parseWQuot fuel acc t.rest = p at h
        cases hpOk : p.ok with
        | false => simp only [hpOk] at h; subst h; cases ht
        | true =>
          simp only [hpOk] at h; subst h
          obtain ⟨q, hq, hRest, hrQ⟩ := parseWQuot_reads hTRest hpDef hpOk
          refine ⟨.quot q, by simp only [ofIxonConstInfo, hq], hRest, ?_⟩
          unfold Ixon.getConstantInfo
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
          simp only [Ixon.Constant.FLAG_MUTS, Ixon.Constant.FLAG,
            show ((UInt8.ofNat 13 : UInt8) == 0xC) = false by decide,
            show ((UInt8.ofNat 13 : UInt8) == 0xD) = true by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact (prefixReadsN_map Ixon.ConstantInfo.quot hrQ).toZero
      | 4 =>
        simp only [hlo] at h; rw [hlo] at hrTag
        generalize hpIdxDef : parseTagN0Small t.rest = pIdx at h
        cases hpIdxOk : pIdx.ok with
        | false => simp only [hpIdxOk] at h; subst h; cases ht
        | true =>
          simp only [hpIdxOk] at h
          generalize hpCidxDef : parseTagN0Small pIdx.rest = pCidx at h
          cases hpCidxOk : pCidx.ok with
          | false => simp only [hpCidxOk] at h; subst h; cases ht
          | true =>
            simp only [hpCidxOk] at h
            generalize hpBlkDef : parseAddrWords pCidx.rest = pBlk at h
            cases hpBlkOk : pBlk.ok with
            | false => simp only [hpBlkOk] at h; subst h; cases ht
            | true =>
              simp only [hpBlkOk] at h; subst h
              obtain ⟨hIdxLt, hIdxRest, hrIdx⟩ := parseTagN0Small_reads hTRest hpIdxDef hpIdxOk
              obtain ⟨hCidxLt, hCidxRest, hrCidx⟩ := parseTagN0Small_reads hIdxRest hpCidxDef hpCidxOk
              obtain ⟨hdBlk, hBlkRest, _, _, _, hrBlk⟩ := parseAddrWords_reads hCidxRest hpBlkDef hpBlkOk
              refine ⟨.cPrj ⟨UInt64.ofNat pIdx.val, UInt64.ofNat pCidx.val,
                addressOfDigestWords pBlk.addr⟩, ?_, hBlkRest, ?_⟩
              · simp only [ofIxonConstInfo, uint64_ofNat_toNat_lt hIdxLt,
                  uint64_ofNat_toNat_lt hCidxLt, digestWordsOfAddress_ofDigestWords hdBlk]
              · unfold Ixon.getConstantInfo
                refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
                simp only [Ixon.Constant.FLAG_MUTS, Ixon.Constant.FLAG,
                  show ((UInt8.ofNat 13 : UInt8) == 0xC) = false by decide,
                  show ((UInt8.ofNat 13 : UInt8) == 0xD) = true by decide,
                  Bool.false_eq_true, ↓reduceIte]
                refine prefixReadsN_map Ixon.ConstantInfo.cPrj ?_
                unfold Ixon.getConstructorProj
                refine PrefixReadsN.bind_ge (Nat.zero_le _) hrIdx ?_
                refine PrefixReadsN.bind_ge (Nat.zero_le _) hrCidx ?_
                refine PrefixReadsN.bind_ge (Nat.zero_le _) hrBlk ?_
                exact PrefixReadsN.pure _
      | 5 =>
        simp only [hlo] at h; rw [hlo] at hrTag
        generalize hpIdxDef : parseTagN0Small t.rest = pIdx at h
        cases hpIdxOk : pIdx.ok with
        | false => simp only [hpIdxOk] at h; subst h; cases ht
        | true =>
          simp only [hpIdxOk] at h
          generalize hpBlkDef : parseAddrWords pIdx.rest = pBlk at h
          cases hpBlkOk : pBlk.ok with
          | false => simp only [hpBlkOk] at h; subst h; cases ht
          | true =>
            simp only [hpBlkOk] at h; subst h
            obtain ⟨hIdxLt, hIdxRest, hrIdx⟩ := parseTagN0Small_reads hTRest hpIdxDef hpIdxOk
            obtain ⟨hdBlk, hBlkRest, _, _, _, hrBlk⟩ := parseAddrWords_reads hIdxRest hpBlkDef hpBlkOk
            refine ⟨.rPrj ⟨UInt64.ofNat pIdx.val, addressOfDigestWords pBlk.addr⟩, ?_, hBlkRest, ?_⟩
            · simp only [ofIxonConstInfo, uint64_ofNat_toNat_lt hIdxLt,
                digestWordsOfAddress_ofDigestWords hdBlk]
            · unfold Ixon.getConstantInfo
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
              simp only [Ixon.Constant.FLAG_MUTS, Ixon.Constant.FLAG,
                show ((UInt8.ofNat 13 : UInt8) == 0xC) = false by decide,
                show ((UInt8.ofNat 13 : UInt8) == 0xD) = true by decide,
                Bool.false_eq_true, ↓reduceIte]
              refine prefixReadsN_map Ixon.ConstantInfo.rPrj ?_
              unfold Ixon.getRecursorProj
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrIdx ?_
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrBlk ?_
              exact PrefixReadsN.pure _
      | 6 =>
        simp only [hlo] at h; rw [hlo] at hrTag
        generalize hpIdxDef : parseTagN0Small t.rest = pIdx at h
        cases hpIdxOk : pIdx.ok with
        | false => simp only [hpIdxOk] at h; subst h; cases ht
        | true =>
          simp only [hpIdxOk] at h
          generalize hpBlkDef : parseAddrWords pIdx.rest = pBlk at h
          cases hpBlkOk : pBlk.ok with
          | false => simp only [hpBlkOk] at h; subst h; cases ht
          | true =>
            simp only [hpBlkOk] at h; subst h
            obtain ⟨hIdxLt, hIdxRest, hrIdx⟩ := parseTagN0Small_reads hTRest hpIdxDef hpIdxOk
            obtain ⟨hdBlk, hBlkRest, _, _, _, hrBlk⟩ := parseAddrWords_reads hIdxRest hpBlkDef hpBlkOk
            refine ⟨.iPrj ⟨UInt64.ofNat pIdx.val, addressOfDigestWords pBlk.addr⟩, ?_, hBlkRest, ?_⟩
            · simp only [ofIxonConstInfo, uint64_ofNat_toNat_lt hIdxLt,
                digestWordsOfAddress_ofDigestWords hdBlk]
            · unfold Ixon.getConstantInfo
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
              simp only [Ixon.Constant.FLAG_MUTS, Ixon.Constant.FLAG,
                show ((UInt8.ofNat 13 : UInt8) == 0xC) = false by decide,
                show ((UInt8.ofNat 13 : UInt8) == 0xD) = true by decide,
                Bool.false_eq_true, ↓reduceIte]
              refine prefixReadsN_map Ixon.ConstantInfo.iPrj ?_
              unfold Ixon.getInductiveProj
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrIdx ?_
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrBlk ?_
              exact PrefixReadsN.pure _
      | 7 =>
        simp only [hlo] at h; rw [hlo] at hrTag
        generalize hpIdxDef : parseTagN0Small t.rest = pIdx at h
        cases hpIdxOk : pIdx.ok with
        | false => simp only [hpIdxOk] at h; subst h; cases ht
        | true =>
          simp only [hpIdxOk] at h
          generalize hpBlkDef : parseAddrWords pIdx.rest = pBlk at h
          cases hpBlkOk : pBlk.ok with
          | false => simp only [hpBlkOk] at h; subst h; cases ht
          | true =>
            simp only [hpBlkOk] at h; subst h
            obtain ⟨hIdxLt, hIdxRest, hrIdx⟩ := parseTagN0Small_reads hTRest hpIdxDef hpIdxOk
            obtain ⟨hdBlk, hBlkRest, _, _, _, hrBlk⟩ := parseAddrWords_reads hIdxRest hpBlkDef hpBlkOk
            refine ⟨.dPrj ⟨UInt64.ofNat pIdx.val, addressOfDigestWords pBlk.addr⟩, ?_, hBlkRest, ?_⟩
            · simp only [ofIxonConstInfo, uint64_ofNat_toNat_lt hIdxLt,
                digestWordsOfAddress_ofDigestWords hdBlk]
            · unfold Ixon.getConstantInfo
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
              simp only [Ixon.Constant.FLAG_MUTS, Ixon.Constant.FLAG,
                show ((UInt8.ofNat 13 : UInt8) == 0xC) = false by decide,
                show ((UInt8.ofNat 13 : UInt8) == 0xD) = true by decide,
                Bool.false_eq_true, ↓reduceIte]
              refine prefixReadsN_map Ixon.ConstantInfo.dPrj ?_
              unfold Ixon.getDefinitionProj
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrIdx ?_
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrBlk ?_
              exact PrefixReadsN.pure _
      | _ + 8 =>
        simp only [hlo] at h; subst h; cases ht
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 14 =>
      simp only [hfl] at h; subst h; cases ht

theorem parseAddrWordsList_reads : ∀ (n : Nat) {s : ByteList} {res : ParseAddrWordsList},
    ByteListOk s → parseAddrWordsList n s = res → res.ok = true →
    ∃ as : Array Address,
      as.toList.map digestWordsOfAddress = res.vals ∧
      ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getArray (Ixon.Serialize.get : Ixon.GetM Address) n) (32 * n) s res.rest as
  | 0, s, res, hok, h, _ => by
    simp only [parseAddrWordsList] at h; subst h
    exact ⟨#[], rfl, hok, reads_getArray_zero _ s⟩
  | n + 1, s, res, hok, h, ht => by
    unfold parseAddrWordsList at h
    dsimp only at h
    generalize hpADef : parseAddrWords s = pA at h
    cases hpAOk : pA.ok with
    | false => simp only [hpAOk] at h; subst h; cases ht
    | true =>
      simp only [hpAOk] at h
      generalize hpRestDef : parseAddrWordsList n pA.rest = pRest at h
      cases hpRestOk : pRest.ok with
      | false => simp only [hpRestOk] at h; subst h; cases ht
      | true =>
        simp only [hpRestOk] at h; subst h
        obtain ⟨hdA, hARest, _, _, _, hrA⟩ := parseAddrWords_reads hok hpADef hpAOk
        obtain ⟨asT, hasT, hRestOk, hrT⟩ := parseAddrWordsList_reads n hARest hpRestDef hpRestOk
        refine ⟨#[addressOfDigestWords pA.addr] ++ asT, ?_, hRestOk, ?_⟩
        · simp only [Array.toList_append, List.cons_append, List.nil_append,
            List.map_cons, digestWordsOfAddress_ofDigestWords hdA, hasT]
        · exact (reads_getArray_succ hrA hrT).weaken (by omega)

theorem parseWUnivList_reads : ∀ (fuel n : Nat) {s : ByteList} {res : ParseWUnivList},
    ByteListOk s → parseWUnivList fuel n s = res → res.ok = true →
    ∃ us : Array Ixon.Univ,
      us.toList.map ofIxonUniv = res.vals ∧
      ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getArray Ixon.getUniv n) n s res.rest us
  | _, 0, s, res, hok, h, _ => by
    simp only [parseWUnivList] at h; subst h
    exact ⟨#[], rfl, hok, reads_getArray_zero Ixon.getUniv s⟩
  | fuel, n + 1, s, res, hok, h, ht => by
    unfold parseWUnivList at h
    dsimp only at h
    generalize hpUDef : parseWUnivFuel fuel s = pU at h
    cases hpUOk : pU.ok with
    | false => rw [hpUOk] at h; simp only [Bool.not_false, ↓reduceIte] at h; subst h; cases ht
    | true =>
      rw [hpUOk] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      generalize hpRestDef : parseWUnivList fuel n pU.rest = pRest at h
      cases hpRestOk : pRest.ok with
      | false => rw [hpRestOk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; subst h; cases ht
      | true =>
        rw [hpRestOk] at h; simp only [↓reduceIte] at h; subst h
        obtain ⟨u, hu, hURest, hrU⟩ := parseWUniv_reads hok hpUDef hpUOk
        obtain ⟨usT, husT, hRestOk, hrT⟩ := parseWUnivList_reads fuel n hURest hpRestDef hpRestOk
        refine ⟨#[u] ++ usT, ?_, hRestOk, ?_⟩
        · simp only [Array.toList_append, List.cons_append, List.nil_append,
            List.map_cons, hu, husT]
        · exact (reads_getArray_succ hrU hrT).weaken (by omega)

private theorem parseWBinderNode_eq_canonical (s : ByteList) :
    parseWBinderNode s =
      let pB := parseU8 s
      match pB.ok with
      | false => { ok := false, val := .never 0, rest := s }
      | true =>
        match Nat.beq pB.val 3 with
        | true =>
          let pV := parseTagN0Small pB.rest
          match pV.ok with
          | true => { ok := true, val := .share pV.val, rest := pV.rest }
          | false => { ok := false, val := .never 0, rest := pB.rest }
        | false => parseWBinderNodeCold pB.val pB.rest := by
  unfold parseWBinderNode
  dsimp only
  generalize parseU8 s = pB
  cases pB.ok with
  | false => rfl
  | true =>
    cases h0 : Nat.beq pB.val 0 with
    | true =>
      have hv : pB.val = 0 := Nat.eq_of_beq_eq_true h0
      rw [hv]; rfl
    | false =>
      cases h1 : Nat.beq pB.val 1 with
      | true =>
        have hv : pB.val = 1 := Nat.eq_of_beq_eq_true h1
        rw [hv]; rfl
      | false => rfl

theorem parseWBinderNode_reads {s : ByteList} {res : ParseWBinderNode}
    (hok : ByteListOk s) (h : parseWBinderNode s = res) (ht : res.ok = true) :
    ∃ nd : Ixon.BinderNode,
      ofIxonBinderNode nd = res.val ∧
      ByteListOk res.rest ∧
      PrefixReadsN Ixon.getBinderNode 1 s res.rest nd := by
  rw [parseWBinderNode_eq_canonical] at h
  unfold parseWBinderNodeCold at h
  dsimp only at h
  generalize hpBDef : parseU8 s = pB at h
  cases hpBOk : pB.ok with
  | false => simp only [hpBOk] at h; subst h; cases ht
  | true =>
    simp only [hpBOk] at h
    obtain ⟨hBLt, hBRest, hrB⟩ := parseU8_reads hok hpBDef hpBOk
    cases hEq3 : Nat.beq pB.val 3 with
    | true =>
      simp only [hEq3] at h
      have hb3 : pB.val = 3 := Nat.eq_of_beq_eq_true hEq3
      generalize hpVDef : parseTagN0Small pB.rest = pV at h
      cases hpVOk : pV.ok with
      | false => simp only [hpVOk] at h; subst h; cases ht
      | true =>
        simp only [hpVOk] at h; subst h
        obtain ⟨hVLt, hVRest, hrV⟩ := parseTagN0Small_reads hBRest hpVDef hpVOk
        refine ⟨.share (UInt64.ofNat pV.val), ?_, hVRest, ?_⟩
        · simp only [ofIxonBinderNode, uint64_ofNat_toNat_lt hVLt]
        · unfold Ixon.getBinderNode
          rw [hb3] at hrB
          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrB ?_
          simp only [show (UInt8.ofNat 3 == 3) = true by decide, ↓reduceIte]
          refine PrefixReadsN.bind_ge (Nat.zero_le _) hrV ?_
          exact PrefixReadsN.pure _
    | false =>
      simp only [hEq3] at h
      cases hModeOk : validAllModeCode (splitByte8 pB.val).q with
      | false => simp only [hModeOk] at h; subst h; cases ht
      | true =>
        simp only [hModeOk] at h
        obtain ⟨hNeq3, hMSome, hMCode, hTagAnd⟩ := binderNodeByte_eq ⟨pB.val, hBLt⟩ hEq3 hModeOk
        cases hMode : Ixon.AllMode.ofCode? (UInt8.ofNat pB.val >>> 3) with
        | none => rw [hMode] at hMSome; cases hMSome
        | some m =>
          rw [hMode] at hMCode
          dsimp only [Option.getD] at hMCode
          match htr : (splitByte8 pB.val).r with
          | 0 =>
            simp only [htr] at h; rw [htr] at hTagAnd; subst h
            refine ⟨.never m, by simp only [ofIxonBinderNode, hMCode], hBRest, ?_⟩
            unfold Ixon.getBinderNode
            refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrB ?_
            simp only [hNeq3, Bool.false_eq_true, ↓reduceIte, hMode, hTagAnd]
            exact PrefixReadsN.pure _
          | 1 =>
            simp only [htr] at h; rw [htr] at hTagAnd; subst h
            refine ⟨.zero m, by simp only [ofIxonBinderNode, hMCode], hBRest, ?_⟩
            unfold Ixon.getBinderNode
            refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrB ?_
            simp only [hNeq3, Bool.false_eq_true, ↓reduceIte, hMode, hTagAnd]
            exact PrefixReadsN.pure _
          | 2 =>
            simp only [htr] at h; rw [htr] at hTagAnd
            unfold parseWBinderNodeIfAllZero at h; dsimp only at h
            generalize hpCntDef : parseTagN0Small pB.rest = pCnt at h
            cases hpCntOk : pCnt.ok with
            | false => simp only [hpCntOk] at h; subst h; cases ht
            | true =>
              simp only [hpCntOk] at h
              generalize hpPsDef : parseTagN0List pCnt.val pCnt.rest = pPs at h
              cases hpPsOk : pPs.ok with
              | false => simp only [hpPsOk] at h; subst h; cases ht
              | true =>
                simp only [hpPsOk] at h; subst h
                obtain ⟨hCntLt, hCntRest, hrCnt⟩ := parseTagN0Small_reads hBRest hpCntDef hpCntOk
                obtain ⟨hPsRest, hPsLt, hrPs⟩ := parseTagN0List_reads pCnt.val hCntRest hpPsDef hpPsOk
                refine ⟨.ifAllZero ((natListToList pPs.vals).map UInt64.ofNat).toArray m, ?_, hPsRest, ?_⟩
                · simp only [ofIxonBinderNode, natListOfUInt64Array,
                    natListOfUInt64List_map hPsLt, hMCode]
                · unfold Ixon.getBinderNode
                  refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrB ?_
                  simp only [hNeq3, Bool.false_eq_true, ↓reduceIte, hMode, hTagAnd]
                  refine PrefixReadsN.bind_ge (Nat.zero_le 1) hrCnt ?_
                  refine (PrefixReadsN.checkCount (n := pCnt.val + 0) (UInt64.ofNat pCnt.val) 1 ?_ ?_).toZero
                  · rw [uint64_ofNat_toNat_lt hCntLt]; omega
                  · rw [uint64_ofNat_toNat_lt hCntLt]
                    exact hrPs.bind (PrefixReadsN.pure _)
          | 4 =>
            simp only [htr] at h; rw [htr] at hTagAnd; subst h
            refine ⟨.undecided m, by simp only [ofIxonBinderNode, hMCode], hBRest, ?_⟩
            unfold Ixon.getBinderNode
            refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrB ?_
            simp only [hNeq3, Bool.false_eq_true, ↓reduceIte, hMode, hTagAnd]
            exact PrefixReadsN.pure _
          | 3 | _ + 5 =>
            simp only [htr] at h; subst h; cases ht

theorem parseWBinderNodeList_reads : ∀ (n : Nat) {s : ByteList} {res : ParseWBinderNodeList},
    ByteListOk s → parseWBinderNodeList n s = res → res.ok = true →
    ∃ ns : Array Ixon.BinderNode,
      ns.toList.map ofIxonBinderNode = res.vals ∧
      ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getArray Ixon.getBinderNode n) n s res.rest ns
  | 0, s, res, hok, h, _ => by
    simp only [parseWBinderNodeList] at h; subst h
    exact ⟨#[], rfl, hok, reads_getArray_zero Ixon.getBinderNode s⟩
  | n + 1, s, res, hok, h, ht => by
    unfold parseWBinderNodeList at h
    dsimp only at h
    generalize hpNDef : parseWBinderNode s = pN at h
    cases hpNOk : pN.ok with
    | false => simp only [hpNOk] at h; subst h; cases ht
    | true =>
      simp only [hpNOk] at h
      generalize hpRestDef : parseWBinderNodeList n pN.rest = pRest at h
      cases hpRestOk : pRest.ok with
      | false => simp only [hpRestOk] at h; subst h; cases ht
      | true =>
        simp only [hpRestOk] at h; subst h
        obtain ⟨nd, hnd, hNRest, hrN⟩ := parseWBinderNode_reads hok hpNDef hpNOk
        obtain ⟨nsT, hnsT, hRestOk, hrT⟩ := parseWBinderNodeList_reads n hNRest hpRestDef hpRestOk
        refine ⟨#[nd] ++ nsT, ?_, hRestOk, ?_⟩
        · simp only [Array.toList_append, List.cons_append, List.nil_append,
            List.map_cons, hnd, hnsT]
        · exact (reads_getArray_succ hrN hrT).weaken (by omega)

theorem parseWBinderBlockList_reads : ∀ (n : Nat) {s : ByteList} {res : ParseWBinderBlockList},
    ByteListOk s → parseWBinderBlockList n s = res → res.ok = true →
    ∃ bs : Array Ixon.BinderBlock,
      bs.toList.map ofIxonBinderBlock = res.vals ∧
      ByteListOk res.rest ∧
      PrefixReadsN (Ixon.getArray Ixon.getBinderBlock n) (4 * n) s res.rest bs
  | 0, s, res, hok, h, _ => by
    simp only [parseWBinderBlockList] at h; subst h
    exact ⟨#[], rfl, hok, reads_getArray_zero Ixon.getBinderBlock s⟩
  | n + 1, s, res, hok, h, ht => by
    unfold parseWBinderBlockList at h
    dsimp only at h
    generalize hpShDef : parseU8 s = pSh at h
    cases hpShOk : (pSh.ok && Nat.ble pSh.val 1) with
    | false => simp only [hpShOk] at h; subst h; cases ht
    | true =>
      simp only [hpShOk] at h
      obtain ⟨hSh1, hSh2⟩ := (Bool.and_eq_true _ _).mp hpShOk
      generalize hpIdxDef : parseTagN0Small pSh.rest = pIdx at h
      cases hpIdxOk : pIdx.ok with
      | false => simp only [hpIdxOk] at h; subst h; cases ht
      | true =>
        simp only [hpIdxOk] at h
        generalize hpVarDef : parseTagN0Small pIdx.rest = pVar at h
        cases hpVarOk : pVar.ok with
        | false => simp only [hpVarOk] at h; subst h; cases ht
        | true =>
          simp only [hpVarOk] at h
          generalize hpCntDef : parseTagN0Small pVar.rest = pCnt at h
          cases hpCntOk : pCnt.ok with
          | false => simp only [hpCntOk] at h; subst h; cases ht
          | true =>
            simp only [hpCntOk] at h
            generalize hpNodesDef : parseWBinderNodeList pCnt.val pCnt.rest = pNodes at h
            cases hpNodesOk : pNodes.ok with
            | false => simp only [hpNodesOk] at h; subst h; cases ht
            | true =>
              simp only [hpNodesOk] at h
              generalize hpRestDef : parseWBinderBlockList n pNodes.rest = pRest at h
              cases hpRestOk : pRest.ok with
              | false => simp only [hpRestOk] at h; subst h; cases ht
              | true =>
                simp only [hpRestOk] at h; subst h
                obtain ⟨hShRest, hrSh⟩ := getBool_reads_of_parseU8 hok hpShDef hSh1 hSh2
                obtain ⟨hIdxLt, hIdxRest, hrIdx⟩ := parseTagN0Small_reads hShRest hpIdxDef hpIdxOk
                obtain ⟨hVarLt, hVarRest, hrVar⟩ := parseTagN0Small_reads hIdxRest hpVarDef hpVarOk
                obtain ⟨hCntLt, hCntRest, hrCnt⟩ := parseTagN0Small_reads hVarRest hpCntDef hpCntOk
                obtain ⟨ns, hns, hNodesRest, hrNodes⟩ :=
                  parseWBinderNodeList_reads pCnt.val hCntRest hpNodesDef hpNodesOk
                obtain ⟨bsT, hbsT, hRestOk, hrT⟩ :=
                  parseWBinderBlockList_reads n hNodesRest hpRestDef hpRestOk
                let blk : Ixon.BinderBlock :=
                  ⟨Nat.beq pSh.val 1, UInt64.ofNat pIdx.val, UInt64.ofNat pVar.val, ns⟩
                have hrOne : PrefixReadsN Ixon.getBinderBlock 4 s pNodes.rest blk := by
                  unfold Ixon.getBinderBlock
                  refine PrefixReadsN.bind_k 3 (by decide) hrSh ?_
                  refine PrefixReadsN.bind_k 2 (by decide) hrIdx ?_
                  refine PrefixReadsN.bind_k 1 (by decide) hrVar ?_
                  refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrCnt ?_
                  rw [uint64_ofNat_toNat_lt hCntLt]
                  refine PrefixReadsN.bind_ge (Nat.zero_le _) hrNodes ?_
                  exact PrefixReadsN.pure blk
                refine ⟨#[blk] ++ bsT, ?_, hRestOk, ?_⟩
                · simp only [Array.toList_append, List.cons_append,
                    List.nil_append, List.map_cons, ofIxonBinderBlock, blk,
                    uint64_ofNat_toNat_lt hIdxLt, uint64_ofNat_toNat_lt hVarLt, hns, hbsT]
                · exact (reads_getArray_succ hrOne hrT).weaken (by omega)

/-- Any `ByteList` accepted by `parseWConstantWithRefs` decodes identically under
`Ixon.deConstantExact`, with structural projection `ofIxonConstant c = pc.c`. -/
theorem parseWConstantWithRefs_refines_deConstantExact_byteList {bs : ByteList} {pc : ParsedWConst}
    (hok : ByteListOk bs) (h : parseWConstantWithRefs bs = some pc) :
    ∃ c : Ixon.Constant,
      Ixon.deConstantExact (byteArrayOfByteList bs) = .ok c ∧ ofIxonConstant c = pc.c := by
  unfold parseWConstantWithRefs at h
  dsimp only at h
  generalize hpInfoDef : parseWConstInfo wireParseFuel emptyWConstRefs bs = pInfo at h
  cases hpInfoOk : pInfo.ok with
  | false => simp only [hpInfoOk] at h; cases h
  | true =>
    simp only [hpInfoOk] at h
    generalize hpNSDef : parseTagN0Small pInfo.rest = pNS at h
    cases hpNSOk : pNS.ok with
    | false => simp only [hpNSOk] at h; cases h
    | true =>
      simp only [hpNSOk] at h
      generalize hpShDef : parseWExprListFuel wireParseFuel pNS.val pInfo.refs pNS.rest = pSh at h
      cases hpShOk : pSh.ok with
      | false => simp only [hpShOk] at h; cases h
      | true =>
        simp only [hpShOk] at h
        generalize hpNRDef : parseTagN0Small pSh.rest = pNR at h
        cases hpNROk : pNR.ok with
        | false => simp only [hpNROk] at h; cases h
        | true =>
          simp only [hpNROk] at h
          generalize hpRfDef : parseAddrWordsList pNR.val pNR.rest = pRf at h
          cases hpRfOk : pRf.ok with
          | false => simp only [hpRfOk] at h; cases h
          | true =>
            simp only [hpRfOk] at h
            generalize hpNUDef : parseTagN0Small pRf.rest = pNU at h
            cases hpNUOk : pNU.ok with
            | false => simp only [hpNUOk] at h; cases h
            | true =>
              simp only [hpNUOk] at h
              generalize hpUnDef : parseWUnivList wireParseFuel pNU.val pNU.rest = pUn at h
              cases hpUnOk : pUn.ok with
              | false => simp only [hpUnOk] at h; cases h
              | true =>
                simp only [hpUnOk] at h
                generalize hpNBDef : parseTagN0Small pUn.rest = pNB at h
                cases hpNBOk : pNB.ok with
                | false => simp only [hpNBOk] at h; cases h
                | true =>
                  simp only [hpNBOk] at h
                  generalize hpBdDef : parseWBinderBlockList pNB.val pNB.rest = pBd at h
                  cases hpBdOk : pBd.ok with
                  | false => simp only [hpBdOk] at h; cases h
                  | true =>
                    simp only [hpBdOk] at h
                    cases hpEnd : pBd.rest with
                    | cons _ _ => simp only [hpEnd] at h; cases h
                    | nil =>
                      simp only [hpEnd] at h
                      injection h with hpc
                      subst hpc
                      obtain ⟨info, hinfo, hInfoRest, hrInfo⟩ :=
                        parseWConstInfo_reads hok hpInfoDef hpInfoOk
                      obtain ⟨hNSLt, hNSRest, hrNS⟩ := parseTagN0Small_reads hInfoRest hpNSDef hpNSOk
                      obtain ⟨sh, hsh, hShRest, hrSh⟩ :=
                        parseWExprListFuel_reads wireParseFuel pNS.val hNSRest hpShDef hpShOk
                      obtain ⟨hNRLt, hNRRest, hrNR⟩ := parseTagN0Small_reads hShRest hpNRDef hpNROk
                      obtain ⟨refs, hrefs, hRfRest, hrRf⟩ :=
                        parseAddrWordsList_reads pNR.val hNRRest hpRfDef hpRfOk
                      obtain ⟨hNULt, hNURest, hrNU⟩ := parseTagN0Small_reads hRfRest hpNUDef hpNUOk
                      obtain ⟨univs, hunivs, hUnRest, hrUn⟩ :=
                        parseWUnivList_reads wireParseFuel pNU.val hNURest hpUnDef hpUnOk
                      obtain ⟨hNBLt, hNBRest, hrNB⟩ := parseTagN0Small_reads hUnRest hpNBDef hpNBOk
                      obtain ⟨binders, hbinders, _, hrBd⟩ :=
                        parseWBinderBlockList_reads pNB.val hNBRest hpBdDef hpBdOk
                      rw [hpEnd] at hrBd
                      let c : Ixon.Constant := ⟨info, sh, refs, univs, binders⟩
                      have hrAll : PrefixReadsN Ixon.getConstant 1 bs .nil c := by
                        unfold Ixon.getConstant Ixon.getConstantWithUnivs Ixon.getBinders
                        refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrInfo ?_
                        refine PrefixReadsN.bind_ge (Nat.zero_le 1) hrNS ?_
                        rw [uint64_ofNat_toNat_lt hNSLt]
                        refine PrefixReadsN.bind_ge (Nat.zero_le _) hrSh ?_
                        refine PrefixReadsN.bind_ge (Nat.zero_le 1) hrNR ?_
                        rw [uint64_ofNat_toNat_lt hNRLt]
                        refine PrefixReadsN.bind_ge (Nat.zero_le _) hrRf ?_
                        refine PrefixReadsN.bind_ge (Nat.zero_le 1) hrNU ?_
                        rw [uint64_ofNat_toNat_lt hNULt]
                        refine PrefixReadsN.bind_ge (Nat.zero_le _) hrUn ?_
                        have hrBinders : PrefixReadsN
                            (Ixon.getTagN 0 >>= fun t => Ixon.getArray Ixon.getBinderBlock t.value.toNat)
                            1 pUn.rest .nil binders := by
                          refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrNB ?_
                          rw [uint64_ofNat_toNat_lt hNBLt]
                          exact hrBd.toZero
                        exact (hrBinders.bind (PrefixReadsN.pure c)).toZero
                      refine ⟨c, hrAll.runGetExact_byteList, ?_⟩
                      simp only [ofIxonConstant, c, hinfo, hsh, hrefs, hunivs, hbinders]

/-- Any `ByteArray` accepted by `parseWConstantWithRefs` decodes identically under
`Ixon.deConstantExact`, with structural projection `ofIxonConstant c = pc.c`. -/
theorem parseWConstantWithRefs_refines_deConstantExact {bytes : ByteArray} {pc : ParsedWConst}
    (h : parseWConstantWithRefs (byteListOfByteArray bytes) = some pc) :
    ∃ c : Ixon.Constant,
      Ixon.deConstantExact bytes = .ok c ∧ ofIxonConstant c = pc.c := by
  obtain ⟨c, hde, hproj⟩ :=
    parseWConstantWithRefs_refines_deConstantExact_byteList (byteListOk_ofByteArray bytes) h
  rw [byteArrayOfByteList_ofByteArray] at hde
  exact ⟨c, hde, hproj⟩

/-- Any `ByteList` accepted by `parseWConstantExact` decodes identically under
`Ixon.deConstantExact`, with structural projection `ofIxonConstant c = w`. -/
theorem parseWConstantExact_refines_deConstantExact_byteList {bs : ByteList} {w : WConstant}
    (hok : ByteListOk bs) (h : parseWConstantExact bs = some w) :
    ∃ c : Ixon.Constant,
      Ixon.deConstantExact (byteArrayOfByteList bs) = .ok c ∧ ofIxonConstant c = w := by
  unfold parseWConstantExact at h
  cases hp : parseWConstantWithRefs bs with
  | none => rw [hp] at h; cases h
  | some pc =>
    rw [hp] at h
    injection h with hw
    subst hw
    exact parseWConstantWithRefs_refines_deConstantExact_byteList hok hp

/-- Any `ByteArray` accepted by `parseWConstantExact` decodes identically under
`Ixon.deConstantExact`, with structural projection `ofIxonConstant c = w`. -/
theorem parseWConstantExact_refines_deConstantExact {bytes : ByteArray} {w : WConstant}
    (h : parseWConstantExact (byteListOfByteArray bytes) = some w) :
    ∃ c : Ixon.Constant,
      Ixon.deConstantExact bytes = .ok c ∧ ofIxonConstant c = w := by
  obtain ⟨c, hde, hproj⟩ :=
    parseWConstantExact_refines_deConstantExact_byteList (byteListOk_ofByteArray bytes) h
  rw [byteArrayOfByteList_ofByteArray] at hde
  exact ⟨c, hde, hproj⟩

/-! ## Section 4: Claim Header, Claim Context, `Ix.Claim.de` & `AssumptionTree` Refinement -/

/-- Specification variant number corresponding to an accepted `Wire.ClaimKind`. -/
def claimVariantOfKind : ClaimKind → UInt64
  | .eval => Claim.VARIANT_EVAL_CLAIM
  | .check => Claim.VARIANT_CHECK_CLAIM
  | .checkEnv => Claim.VARIANT_CHECK_ENV_CLAIM
  | .reveal => Claim.VARIANT_REVEAL_CLAIM
  | .contains => Claim.VARIANT_CONTAINS_CLAIM
  | .binding => Claim.VARIANT_BINDING_CLAIM
  | .retired => Claim.VARIANT_RESOURCE_CLAIM_RETIRED
  | .unknown => 0

private theorem finishClaimHeader_spec {kind : ClaimKind} {s : ByteList} {hdr : ClaimHeader}
    (hok : ByteListOk s) (h : finishClaimHeader kind s = hdr) (ht : hdr.ok = true) :
    kind ≠ .unknown ∧ kind ≠ .retired ∧
      hdr.kind = kind ∧ hdr.validator < 256 ∧ ByteListOk hdr.rest ∧
      s = .cons 4 (.cons hdr.validator hdr.rest) := by
  cases s with
  | nil => simp [finishClaimHeader] at h; subst h; cases ht
  | cons fmt rest0 =>
    cases rest0 with
    | nil => simp [finishClaimHeader] at h; subst h; cases ht
    | cons val rest =>
      unfold finishClaimHeader at h
      cases h4 : Nat.beq fmt 4 with
      | false => simp only [h4] at h; subst h; cases ht
      | true =>
        simp only [h4] at h
        have hfmt : fmt = 4 := Nat.eq_of_beq_eq_true h4
        subst hfmt
        cases kind with
        | unknown | retired => simp only at h; subst h; cases ht
        | eval | check | checkEnv | reveal | contains | binding =>
          simp only at h; subst h
          exact ⟨(by intro hc; cases hc), (by intro hc; cases hc), rfl, hok.2.1, hok.2.2, rfl⟩

private theorem getTagN4_claimByte_reads (b : Nat) (v : UInt64)
    (hb : (b = 227 ∧ v = 3) ∨ (b = 228 ∧ v = 4) ∨ (b = 229 ∧ v = 5) ∨
          (b = 230 ∧ v = 6) ∨ (b = 231 ∧ v = 7)) :
    Reads (Ixon.getTagN 4) (byteArrayOfByteList (.cons b .nil)) ⟨Claim.FLAG_CLAIM, v⟩ := by
  have hbOk : ByteListOk (.cons b .nil) := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide, trivial⟩
  have hpr : PrefixReadsN (Ixon.getTagN 4) 1 (.cons b .nil) .nil ⟨Claim.FLAG_CLAIM, v⟩ := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact (parseTagN4_reads hbOk rfl rfl).2.2.2.2
  obtain ⟨c, hsp, _, _, hr⟩ := hpr
  rw [byteListAppend_nil_right] at hsp
  subst hsp
  exact hr

private theorem getTagN4_bindingBytes_reads :
    Reads (Ixon.getTagN 4) (byteArrayOfByteList (.cons 232 (.cons 2 .nil)))
      ⟨Claim.FLAG_CLAIM, Claim.VARIANT_BINDING_CLAIM⟩ := by
  have hok : ByteListOk (.cons 232 (.cons 2 .nil)) := ⟨by decide, by decide, trivial⟩
  have hpr : PrefixReadsN (Ixon.getTagN 4) 1 (.cons 232 (.cons 2 .nil)) .nil
      ⟨Claim.FLAG_CLAIM, Claim.VARIANT_BINDING_CLAIM⟩ :=
    (parseTagN4_reads hok rfl rfl).2.2.2.2
  obtain ⟨c, hsp, _, _, hr⟩ := hpr
  rw [byteListAppend_nil_right] at hsp
  subst hsp
  exact hr

private theorem getScope_reads_exact {v : UInt64} {val : UInt8}
    (hspec : (v = 3 ∧ val = 3) ∨ (v = 4 ∧ (val = 3 ∨ val = 4)) ∨
             (v = 5 ∧ (val = 3 ∨ val = 4)) ∨ (v = 6 ∧ val = 0) ∨
             (v = 7 ∧ val = 0) ∨ (v = 10 ∧ val = 3)) :
    Reads (Claim.getScope v) ([4].toByteArray ++ [val].toByteArray) val := by
  rw [← @ByteArray.append_empty [val].toByteArray]
  rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    unfold Claim.getScope
    refine Reads.bind (getU8_reads (4 : UInt8)) ?_
    simp only [Ixon.Env.OBJECT_FORMAT]
    refine Reads.bind (getU8_reads _) ?_
    exact Reads.pure _

/-- `Wire.parseClaimHeader` refines `Ixon.getTagN 4` followed by `Claim.getScope` on
all specification validators (`0` for `reveal`/`contains`, `3` for `eval`/`binding`,
`3` or `4` for `check`/`checkEnv`). -/
theorem parseClaimHeader_reads {bs : ByteList} {hdr : ClaimHeader}
    (hok : ByteListOk bs) (h : parseClaimHeader bs = hdr) (ht : hdr.ok = true)
    (hval : (hdr.kind = .eval ∧ hdr.validator = 3) ∨
            (hdr.kind = .check ∧ (hdr.validator = 3 ∨ hdr.validator = 4)) ∨
            (hdr.kind = .checkEnv ∧ (hdr.validator = 3 ∨ hdr.validator = 4)) ∨
            (hdr.kind = .reveal ∧ hdr.validator = 0) ∨
            (hdr.kind = .contains ∧ hdr.validator = 0) ∨
            (hdr.kind = .binding ∧ hdr.validator = 3)) :
    ByteListOk hdr.rest ∧
      PrefixReadsN (do
          let tag ← Ixon.getTagN 4
          if tag.flag != Claim.FLAG_CLAIM then
            throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
          if tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
            throw s!"claim: variant {tag.value} (the resource claim) is retired"
          let validator ← Claim.getScope tag.value
          return (tag.value, validator))
        3 bs hdr.rest (claimVariantOfKind hdr.kind, UInt8.ofNat hdr.validator) := by
  have hbuild : ∀ (cTag : ByteList) (v : UInt64) (val : Nat),
      ByteListOk cTag → 1 ≤ byteListLen cTag →
      bs = byteListAppend cTag (.cons 4 (.cons val hdr.rest)) →
      Reads (Ixon.getTagN 4) (byteArrayOfByteList cTag) ⟨Claim.FLAG_CLAIM, v⟩ →
      ((v = 3 ∧ UInt8.ofNat val = 3) ∨ (v = 4 ∧ (UInt8.ofNat val = 3 ∨ UInt8.ofNat val = 4)) ∨
       (v = 5 ∧ (UInt8.ofNat val = 3 ∨ UInt8.ofNat val = 4)) ∨ (v = 6 ∧ UInt8.ofNat val = 0) ∨
       (v = 7 ∧ UInt8.ofNat val = 0) ∨ (v = 10 ∧ UInt8.ofNat val = 3)) →
      val < 256 →
      PrefixReadsN (do
          let tag ← Ixon.getTagN 4
          if tag.flag != Claim.FLAG_CLAIM then
            throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
          if tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
            throw s!"claim: variant {tag.value} (the resource claim) is retired"
          let validator ← Claim.getScope tag.value
          return (tag.value, validator))
        3 bs hdr.rest (v, UInt8.ofNat val) := by
    intro cTag v val hokT hlenT hsp hrT hspec hvalLt
    have htagPR : PrefixReadsN (Ixon.getTagN 4) 1 bs (.cons 4 (.cons val hdr.rest))
        ⟨Claim.FLAG_CLAIM, v⟩ := ⟨cTag, hsp, hokT, hlenT, hrT⟩
    have hscPR : PrefixReadsN (Claim.getScope v) 2 (.cons 4 (.cons val hdr.rest)) hdr.rest
        (UInt8.ofNat val) := by
      refine ⟨.cons 4 (.cons val .nil), rfl, ⟨by decide, hvalLt, trivial⟩, Nat.le_refl 2, ?_⟩
      rw [show (.cons 4 (.cons val .nil) : ByteList) =
            byteListAppend (.cons 4 .nil) (.cons val .nil) from rfl,
          byteArrayOfByteList_append, byteArrayOfByteList_singleton, byteArrayOfByteList_singleton]
      exact getScope_reads_exact hspec
    refine PrefixReadsN.bind_k 2 (by decide) htagPR ?_
    have hnotRet : (v == Claim.VARIANT_RESOURCE_CLAIM_RETIRED) = false := by
      rcases hspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnotRet]
    repeat (first | rw [pure_bind] | rw [getm_pure_seqRight])
    refine PrefixReadsN.bind_k 0 (by decide) hscPR ?_
    exact PrefixReadsN.pure _
  cases bs with
  | nil => simp [parseClaimHeader] at h; subst h; cases ht
  | cons b rest0 =>
    unfold parseClaimHeader at h
    cases h227 : Nat.beq b 227 with
    | true =>
      simp only [h227] at h
      have hb : b = 227 := Nat.eq_of_beq_eq_true h227; subst hb
      obtain ⟨_, _, hkind, hvalLt, hrestOk, hrest0⟩ := finishClaimHeader_spec hok.2 h ht
      have hv3 : hdr.validator = 3 := by
        rw [hkind] at hval
        rcases hval with ⟨_, hv⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
        · exact hv
        all_goals cases hc
      refine ⟨hrestOk, hkind ▸ hbuild (.cons 227 .nil) 3 hdr.validator ⟨by decide, trivial⟩ (Nat.le_refl 1)
        (by rw [hrest0]; rfl) (getTagN4_claimByte_reads 227 3 (Or.inl ⟨rfl, rfl⟩))
        (Or.inl ⟨rfl, by rw [hv3]; rfl⟩) hvalLt⟩
    | false =>
      simp only [h227] at h
      cases h228 : Nat.beq b 228 with
      | true =>
        simp only [h228] at h
        have hb : b = 228 := Nat.eq_of_beq_eq_true h228; subst hb
        obtain ⟨_, _, hkind, hvalLt, hrestOk, hrest0⟩ := finishClaimHeader_spec hok.2 h ht
        have hv34 : hdr.validator = 3 ∨ hdr.validator = 4 := by
          rw [hkind] at hval
          rcases hval with ⟨hc, _⟩ | ⟨_, hv⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
          · cases hc
          · exact hv
          all_goals cases hc
        have hv34u : UInt8.ofNat hdr.validator = 3 ∨ UInt8.ofNat hdr.validator = 4 := by
          rcases hv34 with hv | hv
          · left; rw [hv]; rfl
          · right; rw [hv]; rfl
        refine ⟨hrestOk, hkind ▸ hbuild (.cons 228 .nil) 4 hdr.validator ⟨by decide, trivial⟩ (Nat.le_refl 1)
          (by rw [hrest0]; rfl) (getTagN4_claimByte_reads 228 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (Or.inr (Or.inl ⟨rfl, hv34u⟩)) hvalLt⟩
      | false =>
        simp only [h228] at h
        cases h229 : Nat.beq b 229 with
        | true =>
          simp only [h229] at h
          have hb : b = 229 := Nat.eq_of_beq_eq_true h229; subst hb
          obtain ⟨_, _, hkind, hvalLt, hrestOk, hrest0⟩ := finishClaimHeader_spec hok.2 h ht
          have hv34 : hdr.validator = 3 ∨ hdr.validator = 4 := by
            rw [hkind] at hval
            rcases hval with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hv⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
            · cases hc
            · cases hc
            · exact hv
            all_goals cases hc
          have hv34u : UInt8.ofNat hdr.validator = 3 ∨ UInt8.ofNat hdr.validator = 4 := by
            rcases hv34 with hv | hv
            · left; rw [hv]; rfl
            · right; rw [hv]; rfl
          refine ⟨hrestOk, hkind ▸ hbuild (.cons 229 .nil) 5 hdr.validator ⟨by decide, trivial⟩ (Nat.le_refl 1)
            (by rw [hrest0]; rfl) (getTagN4_claimByte_reads 229 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            (Or.inr (Or.inr (Or.inl ⟨rfl, hv34u⟩))) hvalLt⟩
        | false =>
          simp only [h229] at h
          cases h230 : Nat.beq b 230 with
          | true =>
            simp only [h230] at h
            have hb : b = 230 := Nat.eq_of_beq_eq_true h230; subst hb
            obtain ⟨_, _, hkind, hvalLt, hrestOk, hrest0⟩ := finishClaimHeader_spec hok.2 h ht
            have hv0 : hdr.validator = 0 := by
              rw [hkind] at hval
              rcases hval with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hv⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
              · cases hc
              · cases hc
              · cases hc
              · exact hv
              all_goals cases hc
            refine ⟨hrestOk, hkind ▸ hbuild (.cons 230 .nil) 6 hdr.validator ⟨by decide, trivial⟩ (Nat.le_refl 1)
              (by rw [hrest0]; rfl) (getTagN4_claimByte_reads 230 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hv0]; rfl⟩)))) hvalLt⟩
          | false =>
            simp only [h230] at h
            cases h231 : Nat.beq b 231 with
            | true =>
              simp only [h231] at h
              have hb : b = 231 := Nat.eq_of_beq_eq_true h231; subst hb
              obtain ⟨_, _, hkind, hvalLt, hrestOk, hrest0⟩ := finishClaimHeader_spec hok.2 h ht
              have hv0 : hdr.validator = 0 := by
                rw [hkind] at hval
                rcases hval with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hv⟩ | ⟨hc, _⟩
                · cases hc
                · cases hc
                · cases hc
                · cases hc
                · exact hv
                · cases hc
              refine ⟨hrestOk, hkind ▸ hbuild (.cons 231 .nil) 7 hdr.validator ⟨by decide, trivial⟩ (Nat.le_refl 1)
                (by rw [hrest0]; rfl) (getTagN4_claimByte_reads 231 7 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hv0]; rfl⟩))))) hvalLt⟩
            | false =>
              simp only [h231] at h
              cases h232 : Nat.beq b 232 with
              | false => simp only [h232] at h; subst h; cases ht
              | true =>
                simp only [h232] at h
                have hb : b = 232 := Nat.eq_of_beq_eq_true h232; subst hb
                cases rest0 with
                | nil => simp only at h; subst h; cases ht
                | cons lo rest1 =>
                  simp only at h
                  cases hlo1 : Nat.beq lo 1 with
                  | true =>
                    simp only [hlo1] at h
                    obtain ⟨_, hnr, _⟩ := finishClaimHeader_spec hok.2.2 h ht
                    exact absurd rfl hnr
                  | false =>
                    simp only [hlo1] at h
                    cases hlo2 : Nat.beq lo 2 with
                    | false => simp only [hlo2] at h; subst h; cases ht
                    | true =>
                      simp only [hlo2] at h
                      have hlo : lo = 2 := Nat.eq_of_beq_eq_true hlo2; subst hlo
                      obtain ⟨_, _, hkind, hvalLt, hrestOk, hrest1⟩ := finishClaimHeader_spec hok.2.2 h ht
                      have hv3 : hdr.validator = 3 := by
                        rw [hkind] at hval
                        rcases hval with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hv⟩
                        · cases hc
                        · cases hc
                        · cases hc
                        · cases hc
                        · cases hc
                        · exact hv
                      refine ⟨hrestOk, hkind ▸ hbuild (.cons 232 (.cons 2 .nil)) 10 hdr.validator
                        ⟨by decide, by decide, trivial⟩ (by decide)
                        (by rw [hrest1]; rfl) getTagN4_bindingBytes_reads
                        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hv3]; rfl⟩))))) hvalLt⟩

/-- `ClaimVerify.parseClaimContext` refines `Ix.Claim.getContext` and pins
`spec = addressOfDigestWords specDigestWords`. -/
theorem parseClaimContext_reads {s : ByteList} {res : ParseClaimContext}
    (hok : ByteListOk s) (h : parseClaimContext s = res) (ht : res.ok = true) :
    DigestWordsOk res.bindingAddr ∧
      (res.hasAxioms = true → DigestWordsOk res.axiomsAddr) ∧
      ByteListOk res.rest ∧
      PrefixReadsN Claim.getContext 65 s res.rest
        { spec := addressOfDigestWords specDigestWords
          binding := addressOfDigestWords res.bindingAddr
          axioms := if res.hasAxioms then some (addressOfDigestWords res.axiomsAddr) else none } := by
  unfold parseClaimContext at h
  dsimp only at h
  generalize hpSpecDef : parseAddrWords s = pSpec at h
  cases hpSpecOk : (pSpec.ok && digestWordsEq pSpec.addr specDigestWords) with
  | false => simp only [hpSpecOk] at h; subst h; cases ht
  | true =>
    simp only [hpSpecOk] at h
    obtain ⟨hS1, hS2⟩ := (Bool.and_eq_true _ _).mp hpSpecOk
    have hSpecEq : pSpec.addr = specDigestWords := (digestWordsEq_iff _ _).mp hS2
    generalize hpBindDef : parseAddrWords pSpec.rest = pBind at h
    cases hpBindOk : pBind.ok with
    | false => simp only [hpBindOk] at h; subst h; cases ht
    | true =>
      simp only [hpBindOk] at h
      generalize hpAxDef : parseOptAddrWords pBind.rest = pAx at h
      cases hpAxOk : pAx.ok with
      | false => simp only [hpAxOk] at h; subst h; cases ht
      | true =>
        simp only [hpAxOk] at h; subst h
        obtain ⟨_, hSRest, _, _, _, hrSpec⟩ := parseAddrWords_reads hok hpSpecDef hS1
        obtain ⟨hdBind, hBRest, _, _, _, hrBind⟩ := parseAddrWords_reads hSRest hpBindDef hpBindOk
        obtain ⟨hdAx, hAxRest, hrAx⟩ := parseOptAddrWords_reads hBRest hpAxDef hpAxOk
        rw [hSpecEq] at hrSpec
        refine ⟨hdBind, hdAx, hAxRest, ?_⟩
        unfold Claim.getContext
        refine PrefixReadsN.weaken ?_
          (hrSpec.bind (hrBind.bind (hrAx.bind (PrefixReadsN.pure _))))
        omega

private theorem claimGet_eq_hdr_bind :
    (do
      let pair ← (do
        let tag ← Ixon.getTagN 4
        if tag.flag != Claim.FLAG_CLAIM then
          throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
        if tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
          throw s!"claim: variant {tag.value} (the resource claim) is retired"
        let validator ← Claim.getScope tag.value
        return (tag.value, validator))
      Claim.getPayload pair.1 pair.2) = Claim.get := by
  unfold Claim.get
  funext st
  simp only [bind, EStateM.bind]
  cases Ixon.getTagN 4 st with
  | error _ _ => rfl
  | ok tag s1 =>
    dsimp only
    cases (tag.flag != Claim.FLAG_CLAIM) with
    | true =>
      simp only [↓reduceIte]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [bind, SeqRight.seqRight, EStateM.bind, pure, EStateM.pure]
      cases (tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED) with
      | true =>
        simp only [↓reduceIte]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [bind, SeqRight.seqRight, EStateM.bind, pure, EStateM.pure]
        cases Claim.getScope tag.value s1 <;> rfl

/-- Forward refinement for `Binding` claims (variant `10`, validator `3`): any byte stream
accepted by the circuit header + `(spec, binding)` parser decodes identically under
`Ix.Claim.de`. -/
theorem wireBinding_refines_claimDe {bs : ByteList} {hdr : ClaimHeader}
    {pSpec pBind : ParseAddrWords}
    (hok : ByteListOk bs)
    (hhdr : parseClaimHeader bs = hdr) (hhdrOk : hdr.ok = true)
    (hkind : hdr.kind = .binding) (hval : hdr.validator = 3)
    (hSpec : parseAddrWords hdr.rest = pSpec) (hSpecOk : pSpec.ok = true)
    (hSpecEq : digestWordsEq pSpec.addr specDigestWords = true)
    (hBind : parseAddrWords pSpec.rest = pBind) (hBindOk : pBind.ok = true)
    (hEnd : pBind.rest = .nil) :
    Claim.de (byteArrayOfByteList bs) =
      .ok (.binding (addressOfDigestWords specDigestWords) (addressOfDigestWords pBind.addr)) := by
  obtain ⟨hRestOk, hrHdr⟩ := parseClaimHeader_reads hok hhdr hhdrOk
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hkind, hval⟩)))))
  obtain ⟨_, hSRest, _, _, _, hrSpec⟩ := parseAddrWords_reads hRestOk hSpec hSpecOk
  obtain ⟨_, _, _, _, _, hrBind⟩ := parseAddrWords_reads hSRest hBind hBindOk
  rw [(digestWordsEq_iff _ _).mp hSpecEq] at hrSpec
  rw [hEnd] at hrBind
  have hrClaim : PrefixReadsN Claim.get 3 bs .nil
      (.binding (addressOfDigestWords specDigestWords) (addressOfDigestWords pBind.addr)) := by
    have hcomb : PrefixReadsN (do
        let pair ← (do
          let tag ← Ixon.getTagN 4
          if tag.flag != Claim.FLAG_CLAIM then
            throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
          if tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
            throw s!"claim: variant {tag.value} (the resource claim) is retired"
          let validator ← Claim.getScope tag.value
          return (tag.value, validator))
        Claim.getPayload pair.1 pair.2) 3 bs .nil
        (.binding (addressOfDigestWords specDigestWords) (addressOfDigestWords pBind.addr)) := by
      refine PrefixReadsN.bind_ge (Nat.le_refl 3) hrHdr ?_
      rw [hkind, hval]
      unfold claimVariantOfKind Claim.getPayload
      simp only [Claim.VARIANT_EVAL_CLAIM, Claim.VARIANT_CHECK_CLAIM, Claim.VARIANT_CHECK_ENV_CLAIM,
        Claim.VARIANT_REVEAL_CLAIM, Claim.VARIANT_CONTAINS_CLAIM, Claim.VARIANT_CATALOG_CLAIM,
        Claim.VARIANT_BINDING_CLAIM,
        show ((10 : UInt64) == 3) = false by decide, show ((10 : UInt64) == 4) = false by decide,
        show ((10 : UInt64) == 5) = false by decide, show ((10 : UInt64) == 6) = false by decide,
        show ((10 : UInt64) == 7) = false by decide, show ((10 : UInt64) == 8) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrSpec ?_
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrBind ?_
      exact PrefixReadsN.pure _
    exact hcomb.map_eq claimGet_eq_hdr_bind
  exact hrClaim.runGetExact_byteList

/-- Forward refinement for `Check` claims (variant `4`) on specification validators
(`3` = self-validated binding, `4` = assumed binding). Note: `ClaimVerify.isCheckValidator`
also accepts extended validators `10`/`11` carrying a trailing 32-byte `eval_root`, which
lie outside `Ix.Claim.de`'s validator set `{3, 4}`. -/
theorem wireCheck_refines_claimDe {bs : ByteList} {hdr : ClaimHeader}
    {pCtx : ParseClaimContext} {pTarget : ParseAddrWords} {pAsm : ParseOptAddrWords}
    (hok : ByteListOk bs)
    (hhdr : parseClaimHeader bs = hdr) (hhdrOk : hdr.ok = true)
    (hkind : hdr.kind = .check) (hval : hdr.validator = 3 ∨ hdr.validator = 4)
    (hCtx : parseClaimContext hdr.rest = pCtx) (hCtxOk : pCtx.ok = true)
    (hTarget : parseAddrWords pCtx.rest = pTarget) (hTargetOk : pTarget.ok = true)
    (hAsm : parseOptAddrWords pTarget.rest = pAsm) (hAsmOk : pAsm.ok = true)
    (hEnd : pAsm.rest = .nil) :
    Claim.de (byteArrayOfByteList bs) =
      .ok (.check
        { spec := addressOfDigestWords specDigestWords
          binding := addressOfDigestWords pCtx.bindingAddr
          axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
          bindingAssumed := Nat.beq hdr.validator 4
          literalClass := false }
        (addressOfDigestWords pTarget.addr)
        (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)) := by
  obtain ⟨hRestOk, hrHdr⟩ := parseClaimHeader_reads hok hhdr hhdrOk
    (Or.inr (Or.inl ⟨hkind, hval⟩))
  obtain ⟨_, _, hCtxRest, hrCtx⟩ := parseClaimContext_reads hRestOk hCtx hCtxOk
  obtain ⟨_, hTRest, _, _, _, hrTarget⟩ := parseAddrWords_reads hCtxRest hTarget hTargetOk
  obtain ⟨_, _, hrAsm⟩ := parseOptAddrWords_reads hTRest hAsm hAsmOk
  rw [hEnd] at hrAsm
  have hAssEq : (UInt8.ofNat hdr.validator == Claim.VALIDATOR_ERASED_LEAN_ASSUMED) =
      Nat.beq hdr.validator 4 := by
    rcases hval with hv | hv <;> rw [hv] <;> decide
  have hrClaim : PrefixReadsN Claim.get 3 bs .nil
      (.check
        { spec := addressOfDigestWords specDigestWords
          binding := addressOfDigestWords pCtx.bindingAddr
          axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
          bindingAssumed := Nat.beq hdr.validator 4
          literalClass := false }
        (addressOfDigestWords pTarget.addr)
        (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)) := by
    have hcomb : PrefixReadsN (do
        let pair ← (do
          let tag ← Ixon.getTagN 4
          if tag.flag != Claim.FLAG_CLAIM then
            throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
          if tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
            throw s!"claim: variant {tag.value} (the resource claim) is retired"
          let validator ← Claim.getScope tag.value
          return (tag.value, validator))
        Claim.getPayload pair.1 pair.2) 3 bs .nil
        (.check
          { spec := addressOfDigestWords specDigestWords
            binding := addressOfDigestWords pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 4
            literalClass := false }
          (addressOfDigestWords pTarget.addr)
          (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)) := by
      refine PrefixReadsN.bind_ge (Nat.le_refl 3) hrHdr ?_
      rw [hkind]
      unfold claimVariantOfKind Claim.getPayload
      simp only [Claim.VARIANT_EVAL_CLAIM, Claim.VARIANT_CHECK_CLAIM,
        show ((4 : UInt64) == 3) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, hAssEq]
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrCtx ?_
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrTarget ?_
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrAsm ?_
      exact PrefixReadsN.pure _
    exact hcomb.map_eq claimGet_eq_hdr_bind
  exact hrClaim.runGetExact_byteList

/-- Forward refinement for `CheckEnv` claims (variant `5`) on specification validators
(`3` = self-validated binding, `4` = assumed binding; `literalClass = false`). -/
theorem wireCheckEnv_refines_claimDe {bs : ByteList} {hdr : ClaimHeader}
    {pCtx : ParseClaimContext} {pRoot : ParseAddrWords} {pAsm : ParseOptAddrWords}
    (hok : ByteListOk bs)
    (hhdr : parseClaimHeader bs = hdr) (hhdrOk : hdr.ok = true)
    (hkind : hdr.kind = .checkEnv) (hval : hdr.validator = 3 ∨ hdr.validator = 4)
    (hCtx : parseClaimContext hdr.rest = pCtx) (hCtxOk : pCtx.ok = true)
    (hRoot : parseAddrWords pCtx.rest = pRoot) (hRootOk : pRoot.ok = true)
    (hAsm : parseOptAddrWords pRoot.rest = pAsm) (hAsmOk : pAsm.ok = true)
    (hEnd : pAsm.rest = .nil) :
    Claim.de (byteArrayOfByteList bs) =
      .ok (.checkEnv
        { spec := addressOfDigestWords specDigestWords
          binding := addressOfDigestWords pCtx.bindingAddr
          axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
          bindingAssumed := Nat.beq hdr.validator 4
          literalClass := false }
        (addressOfDigestWords pRoot.addr)
        (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)) := by
  obtain ⟨hRestOk, hrHdr⟩ := parseClaimHeader_reads hok hhdr hhdrOk
    (Or.inr (Or.inr (Or.inl ⟨hkind, hval⟩)))
  obtain ⟨_, _, hCtxRest, hrCtx⟩ := parseClaimContext_reads hRestOk hCtx hCtxOk
  obtain ⟨_, hRRest, _, _, _, hrRoot⟩ := parseAddrWords_reads hCtxRest hRoot hRootOk
  obtain ⟨_, _, hrAsm⟩ := parseOptAddrWords_reads hRRest hAsm hAsmOk
  rw [hEnd] at hrAsm
  have hAssEq : (UInt8.ofNat hdr.validator == Claim.VALIDATOR_ERASED_LEAN_ASSUMED) =
      Nat.beq hdr.validator 4 := by
    rcases hval with hv | hv <;> rw [hv] <;> decide
  have hClsEq : (UInt8.ofNat hdr.validator == Claim.VALIDATOR_ERASED_LEAN_CLASS) = false := by
    rcases hval with hv | hv <;> rw [hv] <;> decide
  have hrClaim : PrefixReadsN Claim.get 3 bs .nil
      (.checkEnv
        { spec := addressOfDigestWords specDigestWords
          binding := addressOfDigestWords pCtx.bindingAddr
          axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
          bindingAssumed := Nat.beq hdr.validator 4
          literalClass := false }
        (addressOfDigestWords pRoot.addr)
        (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)) := by
    have hcomb : PrefixReadsN (do
        let pair ← (do
          let tag ← Ixon.getTagN 4
          if tag.flag != Claim.FLAG_CLAIM then
            throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
          if tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
            throw s!"claim: variant {tag.value} (the resource claim) is retired"
          let validator ← Claim.getScope tag.value
          return (tag.value, validator))
        Claim.getPayload pair.1 pair.2) 3 bs .nil
        (.checkEnv
          { spec := addressOfDigestWords specDigestWords
            binding := addressOfDigestWords pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 4
            literalClass := false }
          (addressOfDigestWords pRoot.addr)
          (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)) := by
      refine PrefixReadsN.bind_ge (Nat.le_refl 3) hrHdr ?_
      rw [hkind]
      unfold claimVariantOfKind Claim.getPayload
      simp only [Claim.VARIANT_EVAL_CLAIM, Claim.VARIANT_CHECK_CLAIM, Claim.VARIANT_CHECK_ENV_CLAIM,
        show ((5 : UInt64) == 3) = false by decide, show ((5 : UInt64) == 4) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hAssEq, hClsEq]
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrCtx ?_
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrRoot ?_
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrAsm ?_
      exact PrefixReadsN.pure _
    exact hcomb.map_eq claimGet_eq_hdr_bind
  exact hrClaim.runGetExact_byteList

/-- Forward refinement for `Eval` claims (variant `3`, validator `3`). -/
theorem wireEval_refines_claimDe {bs : ByteList} {hdr : ClaimHeader}
    {pCtx : ParseClaimContext} {pIn pOut : ParseAddrWords} {pAsm : ParseOptAddrWords}
    (hok : ByteListOk bs)
    (hhdr : parseClaimHeader bs = hdr) (hhdrOk : hdr.ok = true)
    (hkind : hdr.kind = .eval) (hval : hdr.validator = 3)
    (hCtx : parseClaimContext hdr.rest = pCtx) (hCtxOk : pCtx.ok = true)
    (hIn : parseAddrWords pCtx.rest = pIn) (hInOk : pIn.ok = true)
    (hOut : parseAddrWords pIn.rest = pOut) (hOutOk : pOut.ok = true)
    (hAsm : parseOptAddrWords pOut.rest = pAsm) (hAsmOk : pAsm.ok = true)
    (hEnd : pAsm.rest = .nil) :
    Claim.de (byteArrayOfByteList bs) =
      .ok (.eval
        { spec := addressOfDigestWords specDigestWords
          binding := addressOfDigestWords pCtx.bindingAddr
          axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
          bindingAssumed := false
          literalClass := false }
        (addressOfDigestWords pIn.addr)
        (addressOfDigestWords pOut.addr)
        (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)) := by
  obtain ⟨hRestOk, hrHdr⟩ := parseClaimHeader_reads hok hhdr hhdrOk (Or.inl ⟨hkind, hval⟩)
  obtain ⟨_, _, hCtxRest, hrCtx⟩ := parseClaimContext_reads hRestOk hCtx hCtxOk
  obtain ⟨_, hInRest, _, _, _, hrIn⟩ := parseAddrWords_reads hCtxRest hIn hInOk
  obtain ⟨_, hOutRest, _, _, _, hrOut⟩ := parseAddrWords_reads hInRest hOut hOutOk
  obtain ⟨_, _, hrAsm⟩ := parseOptAddrWords_reads hOutRest hAsm hAsmOk
  rw [hEnd] at hrAsm
  have hrClaim : PrefixReadsN Claim.get 3 bs .nil
      (.eval
        { spec := addressOfDigestWords specDigestWords
          binding := addressOfDigestWords pCtx.bindingAddr
          axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
          bindingAssumed := false
          literalClass := false }
        (addressOfDigestWords pIn.addr)
        (addressOfDigestWords pOut.addr)
        (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)) := by
    have hcomb : PrefixReadsN (do
        let pair ← (do
          let tag ← Ixon.getTagN 4
          if tag.flag != Claim.FLAG_CLAIM then
            throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
          if tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
            throw s!"claim: variant {tag.value} (the resource claim) is retired"
          let validator ← Claim.getScope tag.value
          return (tag.value, validator))
        Claim.getPayload pair.1 pair.2) 3 bs .nil
        (.eval
          { spec := addressOfDigestWords specDigestWords
            binding := addressOfDigestWords pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
            bindingAssumed := false
            literalClass := false }
          (addressOfDigestWords pIn.addr)
          (addressOfDigestWords pOut.addr)
          (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)) := by
      refine PrefixReadsN.bind_ge (Nat.le_refl 3) hrHdr ?_
      rw [hkind]
      unfold claimVariantOfKind Claim.getPayload
      simp only [Claim.VARIANT_EVAL_CLAIM, beq_self_eq_true, ↓reduceIte]
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrCtx ?_
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrIn ?_
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrOut ?_
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrAsm ?_
      exact PrefixReadsN.pure _
    exact hcomb.map_eq claimGet_eq_hdr_bind
  exact hrClaim.runGetExact_byteList

/-- Forward refinement for `Contains` claims (variant `7`, validator `0`). -/
theorem wireContains_refines_claimDe {bs : ByteList} {hdr : ClaimHeader}
    {pTree pTarget : ParseAddrWords}
    (hok : ByteListOk bs)
    (hhdr : parseClaimHeader bs = hdr) (hhdrOk : hdr.ok = true)
    (hkind : hdr.kind = .contains) (hval : hdr.validator = 0)
    (hTree : parseAddrWords hdr.rest = pTree) (hTreeOk : pTree.ok = true)
    (hTarget : parseAddrWords pTree.rest = pTarget) (hTargetOk : pTarget.ok = true)
    (hEnd : pTarget.rest = .nil) :
    Claim.de (byteArrayOfByteList bs) =
      .ok (.contains (addressOfDigestWords pTree.addr) (addressOfDigestWords pTarget.addr)) := by
  obtain ⟨hRestOk, hrHdr⟩ := parseClaimHeader_reads hok hhdr hhdrOk
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hkind, hval⟩)))))
  obtain ⟨_, hTRest, _, _, _, hrTree⟩ := parseAddrWords_reads hRestOk hTree hTreeOk
  obtain ⟨_, _, _, _, _, hrTarget⟩ := parseAddrWords_reads hTRest hTarget hTargetOk
  rw [hEnd] at hrTarget
  have hrClaim : PrefixReadsN Claim.get 3 bs .nil
      (.contains (addressOfDigestWords pTree.addr) (addressOfDigestWords pTarget.addr)) := by
    have hcomb : PrefixReadsN (do
        let pair ← (do
          let tag ← Ixon.getTagN 4
          if tag.flag != Claim.FLAG_CLAIM then
            throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
          if tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
            throw s!"claim: variant {tag.value} (the resource claim) is retired"
          let validator ← Claim.getScope tag.value
          return (tag.value, validator))
        Claim.getPayload pair.1 pair.2) 3 bs .nil
        (.contains (addressOfDigestWords pTree.addr) (addressOfDigestWords pTarget.addr)) := by
      refine PrefixReadsN.bind_ge (Nat.le_refl 3) hrHdr ?_
      rw [hkind]
      unfold claimVariantOfKind Claim.getPayload
      simp only [Claim.VARIANT_EVAL_CLAIM, Claim.VARIANT_CHECK_CLAIM, Claim.VARIANT_CHECK_ENV_CLAIM,
        Claim.VARIANT_REVEAL_CLAIM, Claim.VARIANT_CONTAINS_CLAIM,
        show ((7 : UInt64) == 3) = false by decide, show ((7 : UInt64) == 4) = false by decide,
        show ((7 : UInt64) == 5) = false by decide, show ((7 : UInt64) == 6) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrTree ?_
      refine PrefixReadsN.bind_ge (Nat.zero_le _) hrTarget ?_
      exact PrefixReadsN.pure _
    exact hcomb.map_eq claimGet_eq_hdr_bind
  exact hrClaim.runGetExact_byteList

/-! ### Backward Refinement (`Ix.Claim.de` → Wire Decoders) -/

private def tailByteList (bytes : ByteArray) (idx : Nat) : ByteList :=
  byteListOfByteArray (bytes.extract idx bytes.size)

private theorem tailByteList_zero (bytes : ByteArray) :
    tailByteList bytes 0 = byteListOfByteArray bytes := by
  unfold tailByteList
  rw [ByteArray.extract_zero_size]

private theorem tailByteList_end (bytes : ByteArray) :
    tailByteList bytes bytes.size = .nil := by
  unfold tailByteList byteListOfByteArray
  have hsz : (bytes.extract bytes.size bytes.size).size = 0 := by simp
  have hempty : (bytes.extract bytes.size bytes.size).data.toList = [] := by
    cases hxs : (bytes.extract bytes.size bytes.size).data.toList with
    | nil => rfl
    | cons _ _ =>
      have : (bytes.extract bytes.size bytes.size).size = (bytes.extract bytes.size bytes.size).data.toList.length := rfl
      rw [hsz, hxs] at this; cases this
  rw [hempty]; rfl

private theorem tailByteList_of_consumed {s s' : Ixon.GetState} {chunk : ByteArray}
    (hc : Ixon.Verify.TagN.Consumed s s' chunk) (hle : s'.idx ≤ s.bytes.size) :
    tailByteList s.bytes s.idx =
      byteListAppend (byteListOfByteArray chunk) (tailByteList s'.bytes s'.idx) := by
  obtain ⟨rfl, hex⟩ := hc
  dsimp only at hle ⊢
  unfold tailByteList
  rw [ByteArray.extract_eq_extract_append_extract (s.idx + chunk.size) (by omega) hle,
    hex, byteListOfByteArray_append]

private theorem getBytes_ok_consumed {n : Nat} {s s' : Ixon.GetState} {chunk : ByteArray}
    (h : Ixon.getBytes n s = .ok chunk s') :
    Ixon.Verify.TagN.Consumed s s' chunk ∧ chunk.size = n ∧ s'.idx ≤ s.bytes.size := by
  unfold Ixon.getBytes at h
  change EStateM.bind EStateM.get _ s = _ at h
  simp only [EStateM.bind, EStateM.get] at h
  split at h
  · rename_i hle
    change EStateM.Result.ok _ _ = _ at h
    cases h
    have hsz : (s.bytes.extract s.idx (s.idx + n)).size = n := by
      have h1 : (s.bytes.extract s.idx (s.idx + n)).size =
          min (s.idx + n) s.bytes.size - s.idx := by simp
      omega
    refine ⟨⟨?_, ?_⟩, hsz, hle⟩
    · rw [hsz]
    · rw [hsz]
  · cases h

private theorem getAddr_ok_inv {s s' : Ixon.GetState} {a : Address}
    (h : (Ixon.Serialize.get : Ixon.GetM Address) s = .ok a s') :
    Ixon.Verify.TagN.Consumed s s' a.hash ∧ a.hash.size = 32 ∧ s'.idx ≤ s.bytes.size := by
  change (Address.mk <$> Ixon.getBytes 32) s = .ok a s' at h
  rw [map_eq_pure_bind] at h
  obtain ⟨chunk, s1, hgb, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv hp
  exact getBytes_ok_consumed hgb

private theorem parseAddrWords_of_getAddr {s s' : Ixon.GetState} {a : Address}
    (h : (Ixon.Serialize.get : Ixon.GetM Address) s = .ok a s') :
    let res := parseAddrWords (tailByteList s.bytes s.idx)
    res.ok = true ∧ res.rest = tailByteList s'.bytes s'.idx ∧
      res.addr = digestWordsOfAddress a ∧ addressOfDigestWords res.addr = a := by
  obtain ⟨hc, hsz, hle⟩ := getAddr_ok_inv h
  have htail := tailByteList_of_consumed hc hle
  have hok : ByteListOk (byteListOfByteArray a.hash) := byteListOk_ofByteArray a.hash
  have hlen : byteListLen (byteListOfByteArray a.hash) = 32 := by
    rw [byteListLen_ofByteArray, hsz]
  have hp := parseAddrWords_of_prefix (rest := tailByteList s'.bytes s'.idx) hok hlen
  rw [← htail] at hp
  have hokTail : ByteListOk (tailByteList s.bytes s.idx) := byteListOk_ofByteArray _
  have hdOk := (parseAddrWords_reads hokTail rfl hp.1).1
  have haddrEq : addressOfDigestWords (parseAddrWords (tailByteList s.bytes s.idx)).addr = a := by
    unfold addressOfDigestWords addressOfByteList
    rw [hp.2.2]
    cases a with
    | mk ba => exact congrArg Address.mk (byteArrayOfByteList_ofByteArray ba)
  refine ⟨hp.1, hp.2.1, ?_, haddrEq⟩
  rw [← haddrEq, digestWordsOfAddress_ofDigestWords hdOk]

private theorem getOptAddr_ok_inv {s s' : Ixon.GetState} {oa : Option Address}
    (h : Claim.getOptAddr s = .ok oa s') (hle : s'.idx ≤ s.bytes.size) :
    let res := parseOptAddrWords (tailByteList s.bytes s.idx)
    res.ok = true ∧ res.rest = tailByteList s'.bytes s'.idx ∧
      res.hasAddr = oa.isSome ∧
      (if res.hasAddr then some (addressOfDigestWords res.addr) else none) = oa ∧
      s.idx ≤ s'.idx ∧ s'.bytes = s.bytes := by
  unfold Claim.getOptAddr at h
  obtain ⟨b, s1, hb, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
  obtain ⟨hcB, _⟩ := Ixon.Verify.TagN.getU8_ok hb
  have hs1Bytes : s1.bytes = s.bytes := by obtain ⟨rfl, _⟩ := hcB; rfl
  have hs1Idx : s1.idx = s.idx + 1 := by obtain ⟨rfl, _⟩ := hcB; simp
  split at h
  · rename_i hb0
    have hbe : b = 0 := eq_of_beq hb0; subst hbe
    obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv h
    have htail := tailByteList_of_consumed hcB hle
    rw [htail, byteListOfByteArray_singleton]
    refine ⟨rfl, rfl, rfl, rfl, by omega, hs1Bytes⟩
  · split at h
    · rename_i hb1
      have hbe : b = 1 := eq_of_beq hb1; subst hbe
      obtain ⟨a, s2, ha, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv hp
      obtain ⟨hcA, _, hleA⟩ := getAddr_ok_inv ha
      have hs2Idx : s'.idx = s1.idx + a.hash.size := by obtain ⟨rfl, _⟩ := hcA; rfl
      have hs2Bytes : s'.bytes = s1.bytes := by obtain ⟨rfl, _⟩ := hcA; rfl
      have hs1Le : s1.idx ≤ s.bytes.size := by rw [← hs1Bytes]; omega
      have htail := tailByteList_of_consumed hcB hs1Le
      have hpa := parseAddrWords_of_getAddr ha
      dsimp only at hpa
      rw [htail, byteListOfByteArray_singleton]
      dsimp only [byteListAppend, parseOptAddrWords]
      rw [hpa.1]
      dsimp only
      exact ⟨rfl, hpa.2.1, rfl, congrArg some hpa.2.2.2, by omega, hs2Bytes.trans hs1Bytes⟩
    · exact (Ixon.Verify.TagN.throw_ok_false h).elim

private theorem getContext_ok_inv {s s' : Ixon.GetState} {ctx : ClaimContext}
    (h : Claim.getContext s = .ok ctx s')
    (hspec : ctx.spec = addressOfDigestWords specDigestWords)
    (hle : s'.idx ≤ s.bytes.size) :
    let res := parseClaimContext (tailByteList s.bytes s.idx)
    res.ok = true ∧ res.rest = tailByteList s'.bytes s'.idx ∧
      addressOfDigestWords res.bindingAddr = ctx.binding ∧
      (if res.hasAxioms then some (addressOfDigestWords res.axiomsAddr) else none) = ctx.axioms ∧
      s.idx ≤ s'.idx ∧ s'.bytes = s.bytes := by
  unfold Claim.getContext at h
  obtain ⟨spec, s1, hSpec, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
  obtain ⟨bind, s2, hBind, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
  obtain ⟨ax, s3, hAx, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv hp
  dsimp only at hspec
  obtain ⟨hc1, _, _⟩ := getAddr_ok_inv hSpec
  obtain ⟨hc2, _, _⟩ := getAddr_ok_inv hBind
  have hs1Bytes : s1.bytes = s.bytes := by obtain ⟨rfl, _⟩ := hc1; rfl
  have hs2Bytes : s2.bytes = s1.bytes := by obtain ⟨rfl, _⟩ := hc2; rfl
  have hle2 : s'.idx ≤ s2.bytes.size := by rw [hs2Bytes, hs1Bytes]; exact hle
  obtain ⟨hAxOk, hAxRest, _, hAxVal, hs2Le, hs3Bytes⟩ := getOptAddr_ok_inv hAx hle2
  have hpSpec := parseAddrWords_of_getAddr hSpec
  have hpBind := parseAddrWords_of_getAddr hBind
  dsimp only at hpSpec hpBind
  have hSpecDig : (parseAddrWords (tailByteList s.bytes s.idx)).addr = specDigestWords := by
    rw [hpSpec.2.2.1, hspec, digestWordsOfAddress_ofDigestWords digestWordsOk_specDigestWords]
  have hEqSpec : digestWordsEq (parseAddrWords (tailByteList s.bytes s.idx)).addr specDigestWords = true :=
    (digestWordsEq_iff _ _).mpr hSpecDig
  have hSpecIdx : s.idx ≤ s1.idx := by obtain ⟨rfl, _⟩ := hc1; dsimp only; exact Nat.le_add_right _ _
  have hBindIdx : s1.idx ≤ s2.idx := by obtain ⟨rfl, _⟩ := hc2; dsimp only; exact Nat.le_add_right _ _
  dsimp only [parseClaimContext]
  rw [hpSpec.1, hEqSpec, hpSpec.2.1, hpBind.1, hpBind.2.1, hAxOk, hAxRest]
  exact ⟨rfl, rfl, hpBind.2.2.2, hAxVal, by omega, (hs3Bytes.trans hs2Bytes).trans hs1Bytes⟩

private theorem getScope_ok_inv {v : UInt64} {s s' : Ixon.GetState} {val : UInt8}
    (h : Claim.getScope v s = .ok val s') :
    Ixon.Verify.TagN.Consumed s s' ([4].toByteArray ++ [val].toByteArray) ∧
    s'.idx ≤ s.bytes.size ∧
    (val == Claim.validatorForVariant v ||
     (val == Claim.VALIDATOR_ERASED_LEAN_ASSUMED && Claim.variantMayAssume v) ||
     (val == Claim.VALIDATOR_ERASED_LEAN_CLASS && v == Claim.VARIANT_CHECK_ENV_CLAIM)) = true := by
  unfold Claim.getScope at h
  obtain ⟨fmt, s1, hfmt, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
  obtain ⟨hc1, _⟩ := Ixon.Verify.TagN.getU8_ok hfmt
  have hs1Bytes : s1.bytes = s.bytes := by obtain ⟨rfl, _⟩ := hc1; rfl
  cases hfmtEq : (fmt == Ixon.Env.OBJECT_FORMAT) with
  | false =>
    simp only [hfmtEq, Bool.false_eq_true, ↓reduceIte] at h
    change EStateM.Result.error _ s1 = .ok val s' at h
    cases h
  | true =>
    simp only [hfmtEq, ↓reduceIte] at h
    have hfmt4 : fmt = 4 := eq_of_beq hfmtEq
    subst hfmt4
    change (Ixon.getU8 >>= _) s1 = .ok val s' at h
    obtain ⟨found, s2, hfound, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨hc2, _⟩ := Ixon.Verify.TagN.getU8_ok hfound
    have hs2Le : s2.idx ≤ s.bytes.size := by
      have hlt : s1.idx < s1.bytes.size := by
        unfold Ixon.getU8 at hfound
        change EStateM.bind EStateM.get _ s1 = _ at hfound
        simp only [EStateM.bind, EStateM.get] at hfound
        split at hfound
        · assumption
        · cases hfound
      obtain ⟨rfl, _⟩ := hc2
      rw [hs1Bytes] at hlt
      simp only [List.size_toByteArray, List.length_cons, List.length_nil]
      omega
    split at h
    · rename_i h1
      obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv h
      exact ⟨hc1.trans hc2, hs2Le, by simp [h1]⟩
    · split at h
      · rename_i h2
        obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv h
        exact ⟨hc1.trans hc2, hs2Le, by simp [h2]⟩
      · split at h
        · rename_i h3
          obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv h
          exact ⟨hc1.trans hc2, hs2Le, by simp [h3]⟩
        · exfalso
          split at h
          · change EStateM.Result.error _ s2 = .ok val s' at h; cases h
          · split at h
            · change EStateM.Result.error _ s2 = .ok val s' at h; cases h
            · split at h
              · change EStateM.Result.error _ s2 = .ok val s' at h; cases h
              · split at h
                · change EStateM.Result.error _ s2 = .ok val s' at h; cases h
                · change EStateM.Result.error _ s2 = .ok val s' at h; cases h

private theorem byteList_tagNBytes_claim3 :
    byteListOfByteArray (tagNBytes 4 Claim.FLAG_CLAIM 3) = .cons 227 .nil := by
  have h1 : tagNBytes 4 Claim.FLAG_CLAIM 3 = [227].toByteArray := by
    unfold tagNBytes; dsimp only; rw [ite_eq_left (by decide)]; rfl
  rw [h1, byteListOfByteArray_singleton]; rfl

private theorem byteList_tagNBytes_claim4 :
    byteListOfByteArray (tagNBytes 4 Claim.FLAG_CLAIM 4) = .cons 228 .nil := by
  have h1 : tagNBytes 4 Claim.FLAG_CLAIM 4 = [228].toByteArray := by
    unfold tagNBytes; dsimp only; rw [ite_eq_left (by decide)]; rfl
  rw [h1, byteListOfByteArray_singleton]; rfl

private theorem byteList_tagNBytes_claim5 :
    byteListOfByteArray (tagNBytes 4 Claim.FLAG_CLAIM 5) = .cons 229 .nil := by
  have h1 : tagNBytes 4 Claim.FLAG_CLAIM 5 = [229].toByteArray := by
    unfold tagNBytes; dsimp only; rw [ite_eq_left (by decide)]; rfl
  rw [h1, byteListOfByteArray_singleton]; rfl

private theorem byteList_tagNBytes_claim7 :
    byteListOfByteArray (tagNBytes 4 Claim.FLAG_CLAIM 7) = .cons 231 .nil := by
  have h1 : tagNBytes 4 Claim.FLAG_CLAIM 7 = [231].toByteArray := by
    unfold tagNBytes; dsimp only; rw [ite_eq_left (by decide)]; rfl
  rw [h1, byteListOfByteArray_singleton]; rfl

private theorem byteList_tagNBytes_claim10 :
    byteListOfByteArray (tagNBytes 4 Claim.FLAG_CLAIM 10) = .cons 232 (.cons 2 .nil) := by
  have h1 : tagNBytes 4 Claim.FLAG_CLAIM 10 = [232].toByteArray ++ [2].toByteArray := by
    unfold tagNBytes; dsimp only; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
  rw [h1, byteListOfByteArray_append, byteListOfByteArray_singleton,
    byteListOfByteArray_singleton]
  rfl

private theorem parseClaimHeader_of_tag_scope {s s1 s2 : Ixon.GetState}
    {v : UInt64} {val : UInt8}
    (htag : Ixon.getTagN 4 s = .ok ⟨Claim.FLAG_CLAIM, v⟩ s1)
    (hscope : Claim.getScope v s1 = .ok val s2)
    (hv : v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 7 ∨ v = 10) :
    let hdr := parseClaimHeader (tailByteList s.bytes s.idx)
    hdr.ok = true ∧ hdr.validator = val.toNat ∧ hdr.rest = tailByteList s2.bytes s2.idx ∧
      claimVariantOfKind hdr.kind = v := by
  obtain ⟨hcTag, _⟩ := Ixon.Verify.TagN.getTagN_consumed 4 (Or.inr (Or.inr rfl)) htag
  obtain ⟨hcSc, hs2Le, _⟩ := getScope_ok_inv hscope
  have hcAll := hcTag.trans hcSc
  have hs1Bytes : s1.bytes = s.bytes := by obtain ⟨rfl, _⟩ := hcTag; rfl
  have hs2Le' : s2.idx ≤ s.bytes.size := hs1Bytes ▸ hs2Le
  have htail := tailByteList_of_consumed hcAll hs2Le'
  rw [htail]
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rw [byteListOfByteArray_append, byteListOfByteArray_append,
      byteListOfByteArray_singleton, byteListOfByteArray_singleton,
      byteList_tagNBytes_claim3]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [byteListOfByteArray_append, byteListOfByteArray_append,
      byteListOfByteArray_singleton, byteListOfByteArray_singleton,
      byteList_tagNBytes_claim4]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [byteListOfByteArray_append, byteListOfByteArray_append,
      byteListOfByteArray_singleton, byteListOfByteArray_singleton,
      byteList_tagNBytes_claim5]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [byteListOfByteArray_append, byteListOfByteArray_append,
      byteListOfByteArray_singleton, byteListOfByteArray_singleton,
      byteList_tagNBytes_claim7]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [byteListOfByteArray_append, byteListOfByteArray_append,
      byteListOfByteArray_singleton, byteListOfByteArray_singleton,
      byteList_tagNBytes_claim10]
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem runGetExact_claim_inv {bytes : ByteArray} {c : Claim}
    (h : Claim.de bytes = .ok c) :
    ∃ (tag : Ixon.TagN) (val : UInt8) (s1 s2 s3 : Ixon.GetState),
      tag.flag = Claim.FLAG_CLAIM ∧
      Ixon.getTagN 4 { idx := 0, bytes } = .ok tag s1 ∧
      Claim.getScope tag.value s1 = .ok val s2 ∧
      Claim.getPayload tag.value val s2 = .ok c s3 ∧
      s2.bytes = bytes ∧ s3.idx = bytes.size := by
  unfold Claim.de Ixon.runGetExact at h
  cases hrun : Claim.get.run { idx := 0, bytes } with
  | error _ _ => rw [hrun] at h; cases h
  | ok a s3 =>
    rw [hrun] at h
    dsimp only at h
    split at h
    · rename_i hidx
      injection h with ha; subst a
      change Claim.get { idx := 0, bytes } = .ok c s3 at hrun
      unfold Claim.get at hrun
      obtain ⟨tag, s1, htag, hrun⟩ := Ixon.Verify.TagN.bind_ok_inv hrun
      cases hne : (tag.flag != Claim.FLAG_CLAIM) with
      | true =>
        simp only [hne, ↓reduceIte] at hrun
        change EStateM.Result.error _ s1 = .ok c s3 at hrun
        cases hrun
      | false =>
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hrun
        have hfl : tag.flag = Claim.FLAG_CLAIM := by
          cases hf : (tag.flag == Claim.FLAG_CLAIM) with
          | true => exact eq_of_beq hf
          | false => unfold bne at hne; rw [hf] at hne; cases hne
        cases hret : (tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED) with
        | true =>
          simp only [hret, ↓reduceIte] at hrun
          change EStateM.Result.error _ s1 = .ok c s3 at hrun
          cases hrun
        | false =>
          simp only [hret, Bool.false_eq_true, ↓reduceIte] at hrun
          change (Claim.getScope tag.value >>= fun validator =>
            Claim.getPayload tag.value validator) s1 = .ok c s3 at hrun
          obtain ⟨val, s2, hsc, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hrun
          obtain ⟨hcT, _⟩ := Ixon.Verify.TagN.getTagN_consumed 4 (Or.inr (Or.inr rfl)) htag
          obtain ⟨hcS, _, _⟩ := getScope_ok_inv hsc
          have hs2b : s2.bytes = bytes := by
            obtain ⟨rfl, _⟩ := hcT; obtain ⟨rfl, _⟩ := hcS; rfl
          exact ⟨tag, val, s1, s2, s3, hfl, htag, hsc, hpay, hs2b, hidx⟩
    · cases h

private theorem getPayload_variant_of_claim {v : UInt64} {val : UInt8} {s s' : Ixon.GetState}
    {c : Claim} (h : Claim.getPayload v val s = .ok c s') :
    v = Claim.variantOf c := by
  unfold Claim.getPayload at h
  split at h
  · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
    exact eq_of_beq hv
  · split at h
    · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
      obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
      obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
      obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
      exact eq_of_beq hv
    · split at h
      · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
        obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
        obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
        obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
        exact eq_of_beq hv
      · split at h
        · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
          obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
          obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
          obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
          exact eq_of_beq hv
        · split at h
          · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
            obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
            obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
            exact eq_of_beq hv
          · split at h
            · rename_i hv; obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
              obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
              exact eq_of_beq hv
            · split at h
              · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
                obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
                obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
                exact eq_of_beq hv
              · split at h
                · rename_i hv; obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
                  obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
                  exact eq_of_beq hv
                · split at h
                  · rename_i hv; obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
                    obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
                    exact eq_of_beq hv
                  · exact (Ixon.Verify.TagN.throw_ok_false h).elim

private theorem claimKind_of_variant_3 {k : ClaimKind} (h : claimVariantOfKind k = 3) :
    k = .eval := by
  cases k with
  | eval => rfl
  | _ => exact absurd h (by decide)

private theorem claimKind_of_variant_4 {k : ClaimKind} (h : claimVariantOfKind k = 4) :
    k = .check := by
  cases k with
  | check => rfl
  | _ => exact absurd h (by decide)

private theorem claimKind_of_variant_5 {k : ClaimKind} (h : claimVariantOfKind k = 5) :
    k = .checkEnv := by
  cases k with
  | checkEnv => rfl
  | _ => exact absurd h (by decide)

private theorem claimKind_of_variant_7 {k : ClaimKind} (h : claimVariantOfKind k = 7) :
    k = .contains := by
  cases k with
  | contains => rfl
  | _ => exact absurd h (by decide)

private theorem claimKind_of_variant_10 {k : ClaimKind} (h : claimVariantOfKind k = 10) :
    k = .binding := by
  cases k with
  | binding => rfl
  | _ => exact absurd h (by decide)

/-- Backward refinement for `Binding` claims: any `ByteArray` decoding under `Ix.Claim.de`
to `.binding (addressOfDigestWords specDigestWords) bound` parses identically through
`parseClaimHeader` and `parseAddrWords` with `validator = 3` and EOF. -/
theorem claimDe_binding_refines_wire {bytes : ByteArray} {bound : Address}
    (h : Claim.de bytes = .ok (.binding (addressOfDigestWords specDigestWords) bound)) :
    let hdr := parseClaimHeader (byteListOfByteArray bytes)
    let pSpec := parseAddrWords hdr.rest
    let pBind := parseAddrWords pSpec.rest
    hdr.ok = true ∧ hdr.kind = .binding ∧ hdr.validator = 3 ∧
      pSpec.ok = true ∧ digestWordsEq pSpec.addr specDigestWords = true ∧
      pBind.ok = true ∧ addressOfDigestWords pBind.addr = bound ∧ pBind.rest = .nil := by
  obtain ⟨tag, val, s1, s2, s3, hfl, htag, hsc, hpay, hs2b, hs3idx⟩ := runGetExact_claim_inv h
  have hv : tag.value = 10 := getPayload_variant_of_claim hpay
  cases tag with
  | mk fl tv =>
    dsimp only at hfl hv; subst hfl; subst hv
    obtain ⟨_, _, hvalOk⟩ := getScope_ok_inv hsc
    have hval3 : val = 3 := by
      rw [show Claim.validatorForVariant 10 = 3 by decide,
        show Claim.variantMayAssume 10 = false by decide,
        show ((10 : UInt64) == Claim.VARIANT_CHECK_ENV_CLAIM) = false by decide] at hvalOk
      simp only [Bool.and_false, Bool.or_false, beq_iff_eq] at hvalOk
      exact hvalOk
    subst hval3
    have hhdr := parseClaimHeader_of_tag_scope htag hsc (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rw [tailByteList_zero] at hhdr
    dsimp only at hhdr
    have hkind : (parseClaimHeader (byteListOfByteArray bytes)).kind = .binding :=
      claimKind_of_variant_10 hhdr.2.2.2
    unfold Claim.getPayload at hpay
    simp only [Claim.VARIANT_EVAL_CLAIM, Claim.VARIANT_CHECK_CLAIM, Claim.VARIANT_CHECK_ENV_CLAIM,
      Claim.VARIANT_REVEAL_CLAIM, Claim.VARIANT_CONTAINS_CLAIM, Claim.VARIANT_CATALOG_CLAIM,
      Claim.VARIANT_BINDING_CLAIM,
      show ((10 : UInt64) == 3) = false by decide, show ((10 : UInt64) == 4) = false by decide,
      show ((10 : UInt64) == 5) = false by decide, show ((10 : UInt64) == 6) = false by decide,
      show ((10 : UInt64) == 7) = false by decide, show ((10 : UInt64) == 8) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hpay
    obtain ⟨aSpec, s2a, haSpec, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨aBind, s2b, haBind, hp⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨hce, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv hp
    injection hce with hSpecEq hBindEq
    subst hSpecEq; subst hBindEq
    have hpSpec := parseAddrWords_of_getAddr haSpec
    have hpBind := parseAddrWords_of_getAddr haBind
    dsimp only at hpSpec hpBind
    obtain ⟨hc1, _, _⟩ := getAddr_ok_inv haSpec
    obtain ⟨hc2, _, _⟩ := getAddr_ok_inv haBind
    have hs3b : s3.bytes = bytes := by
      obtain ⟨rfl, _⟩ := hc1; obtain ⟨rfl, _⟩ := hc2; exact hs2b
    have hEnd : tailByteList s3.bytes s3.idx = .nil := by
      rw [hs3b, hs3idx]; exact tailByteList_end bytes
    have hSpecDig : (parseAddrWords (parseClaimHeader (byteListOfByteArray bytes)).rest).addr = specDigestWords := by
      rw [hhdr.2.2.1, hpSpec.2.2.1, digestWordsOfAddress_ofDigestWords digestWordsOk_specDigestWords]
    refine ⟨hhdr.1, hkind, hhdr.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hhdr.2.2.1]; exact hpSpec.1
    · exact (digestWordsEq_iff _ _).mpr hSpecDig
    · rw [hhdr.2.2.1, hpSpec.2.1]; exact hpBind.1
    · rw [hhdr.2.2.1, hpSpec.2.1]; exact hpBind.2.2.2
    · rw [hhdr.2.2.1, hpSpec.2.1, hpBind.2.1]; exact hEnd

/-- Backward refinement for `Check` claims: any `ByteArray` decoding under `Ix.Claim.de`
to `.check ctx target asm` (with `ctx.spec = addressOfDigestWords specDigestWords`)
parses identically through `parseClaimHeader`, `parseClaimContext`, `parseAddrWords`, and
`parseOptAddrWords` with `validator ∈ {3, 4}` and EOF. -/
theorem claimDe_check_refines_wire {bytes : ByteArray} {ctx : ClaimContext}
    {target : Address} {asm : Option Address}
    (hspec : ctx.spec = addressOfDigestWords specDigestWords)
    (h : Claim.de bytes = .ok (.check ctx target asm)) :
    let hdr := parseClaimHeader (byteListOfByteArray bytes)
    let pCtx := parseClaimContext hdr.rest
    let pTarget := parseAddrWords pCtx.rest
    let pAsm := parseOptAddrWords pTarget.rest
    hdr.ok = true ∧ hdr.kind = .check ∧
      hdr.validator = (if ctx.bindingAssumed then 4 else 3) ∧
      pCtx.ok = true ∧
      addressOfDigestWords pCtx.bindingAddr = ctx.binding ∧
      (if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none) = ctx.axioms ∧
      pTarget.ok = true ∧ addressOfDigestWords pTarget.addr = target ∧
      pAsm.ok = true ∧
      (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none) = asm ∧
      pAsm.rest = .nil := by
  obtain ⟨tag, val, s1, s2, s3, hfl, htag, hsc, hpay, hs2b, hs3idx⟩ := runGetExact_claim_inv h
  have hv : tag.value = 4 := getPayload_variant_of_claim hpay
  cases tag with
  | mk fl tv =>
    dsimp only at hfl hv; subst hfl; subst hv
    obtain ⟨_, _, hvalOk⟩ := getScope_ok_inv hsc
    have hval34 : val = 3 ∨ val = 4 := by
      rw [show Claim.validatorForVariant 4 = 3 by decide,
        show Claim.variantMayAssume 4 = true by decide,
        show ((4 : UInt64) == Claim.VARIANT_CHECK_ENV_CLAIM) = false by decide] at hvalOk
      simp only [Claim.VALIDATOR_ERASED_LEAN_ASSUMED, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hvalOk
      exact hvalOk
    have hhdr := parseClaimHeader_of_tag_scope htag hsc (Or.inr (Or.inl rfl))
    rw [tailByteList_zero] at hhdr
    dsimp only at hhdr
    have hkind : (parseClaimHeader (byteListOfByteArray bytes)).kind = .check :=
      claimKind_of_variant_4 hhdr.2.2.2
    unfold Claim.getPayload at hpay
    simp only [Claim.VARIANT_EVAL_CLAIM, Claim.VARIANT_CHECK_CLAIM,
      show ((4 : UInt64) == 3) = false by decide, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte] at hpay
    obtain ⟨ctx0, s2a, hCtx, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨aTgt, s2b, hTgt, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨aAsm, s2c, hAsm, hp⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨hce, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv hp
    injection hce with hCtxEq hTgtEq hAsmEq
    subst hTgtEq; subst hAsmEq
    have hctx0Spec : ctx0.spec = addressOfDigestWords specDigestWords := by
      rw [← hCtxEq] at hspec; exact hspec
    have hvalEq : val.toNat = (if ctx.bindingAssumed then 4 else 3) := by
      rw [← hCtxEq]
      rcases hval34 with rfl | rfl <;> rfl
    obtain ⟨hcTgt, _, hleTgt⟩ := getAddr_ok_inv hTgt
    have hs2bBytes : s2b.bytes = s2a.bytes := by obtain ⟨rfl, _⟩ := hcTgt; rfl
    have hs2aLe : s2a.idx ≤ s2b.idx := by obtain ⟨rfl, _⟩ := hcTgt; dsimp only; exact Nat.le_add_right _ _
    -- Propagate bytes equality through getContext, getAddr, getOptAddr
    have hctxBytes : s2a.bytes = bytes := by
      unfold Claim.getContext at hCtx
      obtain ⟨_, t1, g1, hCtx⟩ := Ixon.Verify.TagN.bind_ok_inv hCtx
      obtain ⟨_, t2, g2, hCtx⟩ := Ixon.Verify.TagN.bind_ok_inv hCtx
      obtain ⟨_, t3, g3, gp⟩ := Ixon.Verify.TagN.bind_ok_inv hCtx
      obtain ⟨_, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv gp
      obtain ⟨⟨rfl, _⟩, _, _⟩ := getAddr_ok_inv g1
      obtain ⟨⟨rfl, _⟩, _, _⟩ := getAddr_ok_inv g2
      unfold Claim.getOptAddr at g3
      obtain ⟨_, u1, gu, g3⟩ := Ixon.Verify.TagN.bind_ok_inv g3
      obtain ⟨⟨rfl, _⟩, _⟩ := Ixon.Verify.TagN.getU8_ok gu
      split at g3
      · obtain ⟨_, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv g3; exact hs2b
      · split at g3
        · obtain ⟨_, u2, ga, gp2⟩ := Ixon.Verify.TagN.bind_ok_inv g3
          obtain ⟨_, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv gp2
          obtain ⟨⟨rfl, _⟩, _, _⟩ := getAddr_ok_inv ga; exact hs2b
        · exact (Ixon.Verify.TagN.throw_ok_false g3).elim
    have hleAsm : s3.idx ≤ s2b.bytes.size := by
      rw [hs2bBytes, hctxBytes, hs3idx]; exact Nat.le_refl _
    obtain ⟨hAsmOk, hAsmRest, _, hAsmVal, _, hs3Bytes⟩ := getOptAddr_ok_inv hAsm hleAsm
    have hleCtx : s2a.idx ≤ s2.bytes.size := by rw [hs2b, ← hctxBytes]; omega
    obtain ⟨hCtxOk, hCtxRest, hBindEq, hAxEq, _, _⟩ := getContext_ok_inv hCtx hctx0Spec hleCtx
    have hpTgt := parseAddrWords_of_getAddr hTgt
    dsimp only at hpTgt
    have hEnd : tailByteList s3.bytes s3.idx = .nil := by
      rw [hs3Bytes, hs2bBytes, hctxBytes, hs3idx]; exact tailByteList_end bytes
    refine ⟨hhdr.1, hkind, hhdr.2.1.trans hvalEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hhdr.2.2.1]; exact hCtxOk
    · rw [hhdr.2.2.1, ← hCtxEq]; exact hBindEq
    · rw [hhdr.2.2.1, ← hCtxEq]; exact hAxEq
    · rw [hhdr.2.2.1, hCtxRest]; exact hpTgt.1
    · rw [hhdr.2.2.1, hCtxRest]; exact hpTgt.2.2.2
    · rw [hhdr.2.2.1, hCtxRest, hpTgt.2.1]; exact hAsmOk
    · rw [hhdr.2.2.1, hCtxRest, hpTgt.2.1]; exact hAsmVal
    · rw [hhdr.2.2.1, hCtxRest, hpTgt.2.1, hAsmRest]; exact hEnd

/-- Backward refinement for `CheckEnv` claims with `ctx.literalClass = false` and
`ctx.spec = addressOfDigestWords specDigestWords`. -/
theorem claimDe_checkEnv_refines_wire {bytes : ByteArray} {ctx : ClaimContext}
    {root : Address} {asm : Option Address}
    (hspec : ctx.spec = addressOfDigestWords specDigestWords)
    (hnoClass : ctx.literalClass = false)
    (h : Claim.de bytes = .ok (.checkEnv ctx root asm)) :
    let hdr := parseClaimHeader (byteListOfByteArray bytes)
    let pCtx := parseClaimContext hdr.rest
    let pRoot := parseAddrWords pCtx.rest
    let pAsm := parseOptAddrWords pRoot.rest
    hdr.ok = true ∧ hdr.kind = .checkEnv ∧
      hdr.validator = (if ctx.bindingAssumed then 4 else 3) ∧
      pCtx.ok = true ∧
      addressOfDigestWords pCtx.bindingAddr = ctx.binding ∧
      (if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none) = ctx.axioms ∧
      pRoot.ok = true ∧ addressOfDigestWords pRoot.addr = root ∧
      pAsm.ok = true ∧
      (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none) = asm ∧
      pAsm.rest = .nil := by
  obtain ⟨tag, val, s1, s2, s3, hfl, htag, hsc, hpay, hs2b, hs3idx⟩ := runGetExact_claim_inv h
  have hv : tag.value = 5 := getPayload_variant_of_claim hpay
  cases tag with
  | mk fl tv =>
    dsimp only at hfl hv; subst hfl; subst hv
    obtain ⟨_, _, hvalOk⟩ := getScope_ok_inv hsc
    have hval345 : val = 3 ∨ val = 4 ∨ val = 5 := by
      rw [show Claim.validatorForVariant 5 = 3 by decide,
        show Claim.variantMayAssume 5 = true by decide,
        show ((5 : UInt64) == Claim.VARIANT_CHECK_ENV_CLAIM) = true by decide] at hvalOk
      simp only [Claim.VALIDATOR_ERASED_LEAN_ASSUMED, Claim.VALIDATOR_ERASED_LEAN_CLASS,
        Bool.and_true, Bool.or_eq_true, beq_iff_eq] at hvalOk
      rcases hvalOk with (h3 | h4) | h5
      · exact Or.inl h3
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr h5)
    have hhdr := parseClaimHeader_of_tag_scope htag hsc (Or.inr (Or.inr (Or.inl rfl)))
    rw [tailByteList_zero] at hhdr
    dsimp only at hhdr
    have hkind : (parseClaimHeader (byteListOfByteArray bytes)).kind = .checkEnv :=
      claimKind_of_variant_5 hhdr.2.2.2
    unfold Claim.getPayload at hpay
    simp only [Claim.VARIANT_EVAL_CLAIM, Claim.VARIANT_CHECK_CLAIM, Claim.VARIANT_CHECK_ENV_CLAIM,
      show ((5 : UInt64) == 3) = false by decide, show ((5 : UInt64) == 4) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hpay
    obtain ⟨ctx0, s2a, hCtx, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨aRoot, s2b, hRoot, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨aAsm, s2c, hAsm, hp⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨hce, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv hp
    injection hce with hCtxEq hRootEq hAsmEq
    subst hRootEq; subst hAsmEq
    have hval34 : val = 3 ∨ val = 4 := by
      rcases hval345 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [← hCtxEq] at hnoClass; cases hnoClass
    have hctx0Spec : ctx0.spec = addressOfDigestWords specDigestWords := by
      rw [← hCtxEq] at hspec; exact hspec
    have hvalEq : val.toNat = (if ctx.bindingAssumed then 4 else 3) := by
      rw [← hCtxEq]
      rcases hval34 with rfl | rfl <;> rfl
    obtain ⟨hcRoot, _, hleRoot⟩ := getAddr_ok_inv hRoot
    have hs2bBytes : s2b.bytes = s2a.bytes := by obtain ⟨rfl, _⟩ := hcRoot; rfl
    have hs2aLe : s2a.idx ≤ s2b.idx := by obtain ⟨rfl, _⟩ := hcRoot; dsimp only; exact Nat.le_add_right _ _
    have hctxBytes : s2a.bytes = bytes := by
      unfold Claim.getContext at hCtx
      obtain ⟨_, t1, g1, hCtx⟩ := Ixon.Verify.TagN.bind_ok_inv hCtx
      obtain ⟨_, t2, g2, hCtx⟩ := Ixon.Verify.TagN.bind_ok_inv hCtx
      obtain ⟨_, t3, g3, gp⟩ := Ixon.Verify.TagN.bind_ok_inv hCtx
      obtain ⟨_, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv gp
      obtain ⟨⟨rfl, _⟩, _, _⟩ := getAddr_ok_inv g1
      obtain ⟨⟨rfl, _⟩, _, _⟩ := getAddr_ok_inv g2
      unfold Claim.getOptAddr at g3
      obtain ⟨_, u1, gu, g3⟩ := Ixon.Verify.TagN.bind_ok_inv g3
      obtain ⟨⟨rfl, _⟩, _⟩ := Ixon.Verify.TagN.getU8_ok gu
      split at g3
      · obtain ⟨_, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv g3; exact hs2b
      · split at g3
        · obtain ⟨_, u2, ga, gp2⟩ := Ixon.Verify.TagN.bind_ok_inv g3
          obtain ⟨_, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv gp2
          obtain ⟨⟨rfl, _⟩, _, _⟩ := getAddr_ok_inv ga; exact hs2b
        · exact (Ixon.Verify.TagN.throw_ok_false g3).elim
    have hleAsm : s3.idx ≤ s2b.bytes.size := by
      rw [hs2bBytes, hctxBytes, hs3idx]; exact Nat.le_refl _
    obtain ⟨hAsmOk, hAsmRest, _, hAsmVal, _, hs3Bytes⟩ := getOptAddr_ok_inv hAsm hleAsm
    have hleCtx : s2a.idx ≤ s2.bytes.size := by rw [hs2b, ← hctxBytes]; omega
    obtain ⟨hCtxOk, hCtxRest, hBindEq, hAxEq, _, _⟩ := getContext_ok_inv hCtx hctx0Spec hleCtx
    have hpRoot := parseAddrWords_of_getAddr hRoot
    dsimp only at hpRoot
    have hEnd : tailByteList s3.bytes s3.idx = .nil := by
      rw [hs3Bytes, hs2bBytes, hctxBytes, hs3idx]; exact tailByteList_end bytes
    refine ⟨hhdr.1, hkind, hhdr.2.1.trans hvalEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hhdr.2.2.1]; exact hCtxOk
    · rw [hhdr.2.2.1, ← hCtxEq]; exact hBindEq
    · rw [hhdr.2.2.1, ← hCtxEq]; exact hAxEq
    · rw [hhdr.2.2.1, hCtxRest]; exact hpRoot.1
    · rw [hhdr.2.2.1, hCtxRest]; exact hpRoot.2.2.2
    · rw [hhdr.2.2.1, hCtxRest, hpRoot.2.1]; exact hAsmOk
    · rw [hhdr.2.2.1, hCtxRest, hpRoot.2.1]; exact hAsmVal
    · rw [hhdr.2.2.1, hCtxRest, hpRoot.2.1, hAsmRest]; exact hEnd

/-- Backward refinement for `Eval` claims (variant `3`, validator `3`). -/
theorem claimDe_eval_refines_wire {bytes : ByteArray} {ctx : ClaimContext}
    {input output : Address} {asm : Option Address}
    (hspec : ctx.spec = addressOfDigestWords specDigestWords)
    (h : Claim.de bytes = .ok (.eval ctx input output asm)) :
    let hdr := parseClaimHeader (byteListOfByteArray bytes)
    let pCtx := parseClaimContext hdr.rest
    let pIn := parseAddrWords pCtx.rest
    let pOut := parseAddrWords pIn.rest
    let pAsm := parseOptAddrWords pOut.rest
    hdr.ok = true ∧ hdr.kind = .eval ∧ hdr.validator = 3 ∧
      pCtx.ok = true ∧
      addressOfDigestWords pCtx.bindingAddr = ctx.binding ∧
      (if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none) = ctx.axioms ∧
      pIn.ok = true ∧ addressOfDigestWords pIn.addr = input ∧
      pOut.ok = true ∧ addressOfDigestWords pOut.addr = output ∧
      pAsm.ok = true ∧
      (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none) = asm ∧
      pAsm.rest = .nil := by
  obtain ⟨tag, val, s1, s2, s3, hfl, htag, hsc, hpay, hs2b, hs3idx⟩ := runGetExact_claim_inv h
  have hv : tag.value = 3 := getPayload_variant_of_claim hpay
  cases tag with
  | mk fl tv =>
    dsimp only at hfl hv; subst hfl; subst hv
    obtain ⟨_, _, hvalOk⟩ := getScope_ok_inv hsc
    have hval3 : val = 3 := by
      rw [show Claim.validatorForVariant 3 = 3 by decide,
        show Claim.variantMayAssume 3 = false by decide,
        show ((3 : UInt64) == Claim.VARIANT_CHECK_ENV_CLAIM) = false by decide] at hvalOk
      simp only [Bool.and_false, Bool.or_false, beq_iff_eq] at hvalOk
      exact hvalOk
    subst hval3
    have hhdr := parseClaimHeader_of_tag_scope htag hsc (Or.inl rfl)
    rw [tailByteList_zero] at hhdr
    dsimp only at hhdr
    have hkind : (parseClaimHeader (byteListOfByteArray bytes)).kind = .eval :=
      claimKind_of_variant_3 hhdr.2.2.2
    unfold Claim.getPayload at hpay
    simp only [Claim.VARIANT_EVAL_CLAIM, beq_self_eq_true, ↓reduceIte] at hpay
    obtain ⟨ctx0, s2a, hCtx, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨aIn, s2b, hIn, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨aOut, s2c, hOut, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨aAsm, s2d, hAsm, hp⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨hce, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv hp
    injection hce with hCtxEq hInEq hOutEq hAsmEq
    subst hCtxEq; subst hInEq; subst hOutEq; subst hAsmEq
    obtain ⟨hcIn, _, _⟩ := getAddr_ok_inv hIn
    obtain ⟨hcOut, _, hleOut⟩ := getAddr_ok_inv hOut
    have hs2bBytes : s2b.bytes = s2a.bytes := by obtain ⟨rfl, _⟩ := hcIn; rfl
    have hs2cBytes : s2c.bytes = s2b.bytes := by obtain ⟨rfl, _⟩ := hcOut; rfl
    have hs2aLe : s2a.idx ≤ s2b.idx := by obtain ⟨rfl, _⟩ := hcIn; dsimp only; exact Nat.le_add_right _ _
    have hs2bLe : s2b.idx ≤ s2c.idx := by obtain ⟨rfl, _⟩ := hcOut; dsimp only; exact Nat.le_add_right _ _
    have hctxBytes : s2a.bytes = bytes := by
      unfold Claim.getContext at hCtx
      obtain ⟨_, t1, g1, hCtx⟩ := Ixon.Verify.TagN.bind_ok_inv hCtx
      obtain ⟨_, t2, g2, hCtx⟩ := Ixon.Verify.TagN.bind_ok_inv hCtx
      obtain ⟨_, t3, g3, gp⟩ := Ixon.Verify.TagN.bind_ok_inv hCtx
      obtain ⟨_, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv gp
      obtain ⟨⟨rfl, _⟩, _, _⟩ := getAddr_ok_inv g1
      obtain ⟨⟨rfl, _⟩, _, _⟩ := getAddr_ok_inv g2
      unfold Claim.getOptAddr at g3
      obtain ⟨_, u1, gu, g3⟩ := Ixon.Verify.TagN.bind_ok_inv g3
      obtain ⟨⟨rfl, _⟩, _⟩ := Ixon.Verify.TagN.getU8_ok gu
      split at g3
      · obtain ⟨_, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv g3; exact hs2b
      · split at g3
        · obtain ⟨_, u2, ga, gp2⟩ := Ixon.Verify.TagN.bind_ok_inv g3
          obtain ⟨_, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv gp2
          obtain ⟨⟨rfl, _⟩, _, _⟩ := getAddr_ok_inv ga; exact hs2b
        · exact (Ixon.Verify.TagN.throw_ok_false g3).elim
    have hleAsm : s3.idx ≤ s2c.bytes.size := by
      rw [hs2cBytes, hs2bBytes, hctxBytes, hs3idx]; exact Nat.le_refl _
    obtain ⟨hAsmOk, hAsmRest, _, hAsmVal, _, hs3Bytes⟩ := getOptAddr_ok_inv hAsm hleAsm
    have hleCtx : s2a.idx ≤ s2.bytes.size := by
      rw [hs2b, ← hctxBytes, ← hs2bBytes]; omega
    obtain ⟨hCtxOk, hCtxRest, hBindEq, hAxEq, _, _⟩ := getContext_ok_inv hCtx hspec hleCtx
    have hpIn := parseAddrWords_of_getAddr hIn
    have hpOut := parseAddrWords_of_getAddr hOut
    dsimp only at hpIn hpOut
    have hEnd : tailByteList s3.bytes s3.idx = .nil := by
      rw [hs3Bytes, hs2cBytes, hs2bBytes, hctxBytes, hs3idx]; exact tailByteList_end bytes
    refine ⟨hhdr.1, hkind, hhdr.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hhdr.2.2.1]; exact hCtxOk
    · rw [hhdr.2.2.1]; exact hBindEq
    · rw [hhdr.2.2.1]; exact hAxEq
    · rw [hhdr.2.2.1, hCtxRest]; exact hpIn.1
    · rw [hhdr.2.2.1, hCtxRest]; exact hpIn.2.2.2
    · rw [hhdr.2.2.1, hCtxRest, hpIn.2.1]; exact hpOut.1
    · rw [hhdr.2.2.1, hCtxRest, hpIn.2.1]; exact hpOut.2.2.2
    · rw [hhdr.2.2.1, hCtxRest, hpIn.2.1, hpOut.2.1]; exact hAsmOk
    · rw [hhdr.2.2.1, hCtxRest, hpIn.2.1, hpOut.2.1]; exact hAsmVal
    · rw [hhdr.2.2.1, hCtxRest, hpIn.2.1, hpOut.2.1, hAsmRest]; exact hEnd

/-- Backward refinement for `Contains` claims (variant `7`, validator `0`). -/
theorem claimDe_contains_refines_wire {bytes : ByteArray} {tree target : Address}
    (h : Claim.de bytes = .ok (.contains tree target)) :
    let hdr := parseClaimHeader (byteListOfByteArray bytes)
    let pTree := parseAddrWords hdr.rest
    let pTarget := parseAddrWords pTree.rest
    hdr.ok = true ∧ hdr.kind = .contains ∧ hdr.validator = 0 ∧
      pTree.ok = true ∧ addressOfDigestWords pTree.addr = tree ∧
      pTarget.ok = true ∧ addressOfDigestWords pTarget.addr = target ∧
      pTarget.rest = .nil := by
  obtain ⟨tag, val, s1, s2, s3, hfl, htag, hsc, hpay, hs2b, hs3idx⟩ := runGetExact_claim_inv h
  have hv : tag.value = 7 := getPayload_variant_of_claim hpay
  cases tag with
  | mk fl tv =>
    dsimp only at hfl hv; subst hfl; subst hv
    obtain ⟨_, _, hvalOk⟩ := getScope_ok_inv hsc
    have hval0 : val = 0 := by
      rw [show Claim.validatorForVariant 7 = 0 by decide,
        show Claim.variantMayAssume 7 = false by decide,
        show ((7 : UInt64) == Claim.VARIANT_CHECK_ENV_CLAIM) = false by decide] at hvalOk
      simp only [Bool.and_false, Bool.or_false, beq_iff_eq] at hvalOk
      exact hvalOk
    subst hval0
    have hhdr := parseClaimHeader_of_tag_scope htag hsc (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [tailByteList_zero] at hhdr
    dsimp only at hhdr
    have hkind : (parseClaimHeader (byteListOfByteArray bytes)).kind = .contains :=
      claimKind_of_variant_7 hhdr.2.2.2
    unfold Claim.getPayload at hpay
    simp only [Claim.VARIANT_EVAL_CLAIM, Claim.VARIANT_CHECK_CLAIM, Claim.VARIANT_CHECK_ENV_CLAIM,
      Claim.VARIANT_REVEAL_CLAIM, Claim.VARIANT_CONTAINS_CLAIM,
      show ((7 : UInt64) == 3) = false by decide, show ((7 : UInt64) == 4) = false by decide,
      show ((7 : UInt64) == 5) = false by decide, show ((7 : UInt64) == 6) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hpay
    obtain ⟨aTree, s2a, haTree, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨aTgt, s2b, haTgt, hp⟩ := Ixon.Verify.TagN.bind_ok_inv hpay
    obtain ⟨hce, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv hp
    injection hce with hTreeEq hTgtEq
    subst hTreeEq; subst hTgtEq
    have hpTree := parseAddrWords_of_getAddr haTree
    have hpTgt := parseAddrWords_of_getAddr haTgt
    dsimp only at hpTree hpTgt
    obtain ⟨hc1, _, _⟩ := getAddr_ok_inv haTree
    obtain ⟨hc2, _, _⟩ := getAddr_ok_inv haTgt
    have hs3b : s3.bytes = bytes := by
      obtain ⟨rfl, _⟩ := hc1; obtain ⟨rfl, _⟩ := hc2; exact hs2b
    have hEnd : tailByteList s3.bytes s3.idx = .nil := by
      rw [hs3b, hs3idx]; exact tailByteList_end bytes
    refine ⟨hhdr.1, hkind, hhdr.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hhdr.2.2.1]; exact hpTree.1
    · rw [hhdr.2.2.1]; exact hpTree.2.2.2
    · rw [hhdr.2.2.1, hpTree.2.1]; exact hpTgt.1
    · rw [hhdr.2.2.1, hpTree.2.1]; exact hpTgt.2.2.2
    · rw [hhdr.2.2.1, hpTree.2.1, hpTgt.2.1]; exact hEnd

/-! ### `AssumptionTree` Body & Full Decoder Refinement -/

/-- Structural node depth of an `Ix.AssumptionTree` (`0` for leaves and padding). -/
def atreeDepth : AssumptionTree → Nat
  | .leaf _ => 0
  | .padding => 0
  | .node l r => max (atreeDepth l) (atreeDepth r) + 1

/-- Total in-order leaf list of an `Ix.AssumptionTree` (skipping `padding`). -/
def atreeLeaves : AssumptionTree → List Address
  | .leaf a => [a]
  | .padding => []
  | .node l r => atreeLeaves l ++ atreeLeaves r

/-- Circuit-side root digest computation structurally lifted to `Ix.AssumptionTree`. -/
def atreeRootCircuit : AssumptionTree → DigestWords
  | .leaf a => hashLeaf33Circuit (digestWordsOfAddress a)
  | .padding => zeroDigestWords
  | .node l r => hashNode65Circuit (atreeRootCircuit l) (atreeRootCircuit r)

private theorem digestWordsListToList_append : ∀ xs ys : DigestWordsList,
    digestWordsListToList (digestWordsListAppend xs ys) =
      digestWordsListToList xs ++ digestWordsListToList ys
  | .nil, _ => rfl
  | .cons h t, ys => congrArg (h :: ·) (digestWordsListToList_append t ys)

/-- Any byte stream accepted by `ClaimVerify.parseATreeBodyCircuit` decodes identically
under `Ix.AssumptionTree.getBody depth` for every `depth ≥ atreeDepth t`, preserving
both the in-order leaf list and the Merkle root hash structure. -/
theorem parseATreeBodyCircuit_refines_getBody : ∀ (fuel : Nat) {s : ByteList}
    {res : ParseATreeWords},
    ByteListOk s → parseATreeBodyCircuit fuel s = res → res.ok = true →
    ∃ t : AssumptionTree,
      atreeDepth t < fuel ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      (∀ d ∈ digestWordsListToList res.leaves, DigestWordsOk d) ∧
      res.rootHash = atreeRootCircuit t ∧
      ByteListOk res.rest ∧
      ∀ depth, atreeDepth t ≤ depth →
        PrefixReadsN (AssumptionTree.getBody depth) 1 s res.rest t
  | 0, s, res, _, h, ht => by
    simp only [parseATreeBodyCircuit] at h; subst h; cases ht
  | fuel + 1, s, res, hok, h, ht => by
    cases s with
    | nil => simp [parseATreeBodyCircuit] at h; subst h; cases ht
    | cons tag rest =>
      unfold parseATreeBodyCircuit at h
      dsimp only at h
      cases h0 : Nat.beq tag 0 with
      | true =>
        simp only [h0] at h
        have htag : tag = 0 := Nat.eq_of_beq_eq_true h0; subst htag
        generalize hpADef : parseAddrWords rest = pA at h
        cases hpAOk : pA.ok with
        | false => simp only [hpAOk] at h; subst h; cases ht
        | true =>
          simp only [hpAOk] at h; subst h
          obtain ⟨hdA, hARest, _, _, _, hrA⟩ := parseAddrWords_reads hok.2 hpADef hpAOk
          refine ⟨.leaf (addressOfDigestWords pA.addr), Nat.zero_lt_succ _, rfl, ?_, ?_, hARest, ?_⟩
          · intro d hd
            simp only [digestWordsListToList, List.mem_singleton] at hd
            exact hd ▸ hdA
          · simp only [atreeRootCircuit, digestWordsOfAddress_ofDigestWords hdA]
          · intro depth _
            have htagR : PrefixReadsN Ixon.getU8 1 (.cons 0 rest) rest (0 : UInt8) :=
              getU8_reads_byteList 0 (by decide) rest
            cases depth with
            | zero =>
              unfold AssumptionTree.getBody
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
              simp only [AssumptionTree.BODY_LEAF, beq_self_eq_true, ↓reduceIte]
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrA ?_
              exact PrefixReadsN.pure _
            | succ _ =>
              unfold AssumptionTree.getBody
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
              simp only [AssumptionTree.BODY_LEAF, beq_self_eq_true, ↓reduceIte]
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrA ?_
              exact PrefixReadsN.pure _
      | false =>
        simp only [h0] at h
        cases h1 : Nat.beq tag 1 with
        | true =>
          simp only [h1] at h; subst h
          have htag : tag = 1 := Nat.eq_of_beq_eq_true h1; subst htag
          refine ⟨.padding, Nat.zero_lt_succ _, rfl, (fun _ hd => nomatch hd), rfl, hok.2, ?_⟩
          intro depth _
          have htagR : PrefixReadsN Ixon.getU8 1 (.cons 1 rest) rest (1 : UInt8) :=
            getU8_reads_byteList 1 (by decide) rest
          cases depth with
          | zero =>
            unfold AssumptionTree.getBody
            refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
            simp only [AssumptionTree.BODY_LEAF, AssumptionTree.BODY_PADDING,
              show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte]
            exact PrefixReadsN.pure AssumptionTree.padding
          | succ _ =>
            unfold AssumptionTree.getBody
            refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
            simp only [AssumptionTree.BODY_LEAF, AssumptionTree.BODY_PADDING,
              show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte]
            exact PrefixReadsN.pure AssumptionTree.padding
        | false =>
          simp only [h1] at h
          cases h2 : Nat.beq tag 2 with
          | false => simp only [h2] at h; subst h; cases ht
          | true =>
            simp only [h2] at h
            have htag : tag = 2 := Nat.eq_of_beq_eq_true h2; subst htag
            generalize hpLDef : parseATreeBodyCircuit fuel rest = pL at h
            cases hpLOk : pL.ok with
            | false => simp only [hpLOk] at h; subst h; cases ht
            | true =>
              simp only [hpLOk] at h
              generalize hpRDef : parseATreeBodyCircuit fuel pL.rest = pR at h
              cases hpROk : pR.ok with
              | false => simp only [hpROk] at h; subst h; cases ht
              | true =>
                simp only [hpROk] at h; subst h
                obtain ⟨tL, hdL, hlL, hokL, hrtL, hLRest, hrL⟩ :=
                  parseATreeBodyCircuit_refines_getBody fuel hok.2 hpLDef hpLOk
                obtain ⟨tR, hdR, hlR, hokR, hrtR, hRRest, hrR⟩ :=
                  parseATreeBodyCircuit_refines_getBody fuel hLRest hpRDef hpROk
                refine ⟨.node tL tR, ?_, ?_, ?_, ?_, hRRest, ?_⟩
                · simp only [atreeDepth]; omega
                · simp only [digestWordsListToList_append, List.map_append, hlL, hlR, atreeLeaves]
                · intro d hd
                  rw [digestWordsListToList_append, List.mem_append] at hd
                  rcases hd with hdl | hdr
                  · exact hokL d hdl
                  · exact hokR d hdr
                · simp only [atreeRootCircuit, hrtL, hrtR]
                · intro depth hdepth
                  cases depth with
                  | zero => simp only [atreeDepth] at hdepth; omega
                  | succ d =>
                    simp only [atreeDepth] at hdepth
                    have htagR : PrefixReadsN Ixon.getU8 1 (.cons 2 rest) rest (2 : UInt8) :=
                      getU8_reads_byteList 2 (by decide) rest
                    unfold AssumptionTree.getBody
                    refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
                    simp only [AssumptionTree.BODY_LEAF, AssumptionTree.BODY_PADDING,
                      AssumptionTree.BODY_NODE,
                      show ((2 : UInt8) == 0) = false by decide,
                      show ((2 : UInt8) == 1) = false by decide,
                      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                    refine PrefixReadsN.bind_ge (Nat.zero_le _) (hrL d (by omega)) ?_
                    refine PrefixReadsN.bind_ge (Nat.zero_le _) (hrR d (by omega)) ?_
                    exact PrefixReadsN.pure _

/-- Full `AssumptionTree` refinement: a `0xE2`-framed buffer whose body is accepted by
`parseATreeBodyCircuit` (with EOF and `atreeDepth t ≤ AssumptionTree.maxDepth`, which holds
automatically whenever `fuel ≤ AssumptionTree.maxDepth + 1`) decodes identically under
`Ix.AssumptionTree.de`. -/
theorem parseATree_refines_assumptionTreeDe {fuel : Nat} {body : ByteList} {res : ParseATreeWords}
    (hok : ByteListOk body) (h : parseATreeBodyCircuit fuel body = res) (ht : res.ok = true)
    (hEnd : res.rest = .nil) (hFuel : fuel ≤ AssumptionTree.maxDepth + 1) :
    ∃ t : AssumptionTree,
      AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      res.rootHash = atreeRootCircuit t := by
  obtain ⟨t, hdepth, hleaves, _, hroot, _, hrBody⟩ :=
    parseATreeBodyCircuit_refines_getBody fuel hok h ht
  have hrMax := hrBody AssumptionTree.maxDepth (by omega)
  rw [hEnd] at hrMax
  have hrTag : PrefixReadsN (Ixon.getTagN 4) 1 (.cons 226 body) body ⟨0xE, 2⟩ := by
    unfold Ixon.getTagN
    refine PrefixReadsN.bind_ge (Nat.le_refl 1) (getU8_reads_byteList 226 (by decide) body) ?_
    rw [show (UInt8.ofNat 226).toNat = 226 by decide,
      show 2 ^ (8 - 4) = 16 by decide,
      show 2 ^ (8 - 4 - 1) = 8 by decide,
      ite_eq_left (by decide : 226 % 16 < 8)]
    exact PrefixReadsN.pure (⟨0xE, 2⟩ : Ixon.TagN)
  have hrFull : PrefixReadsN AssumptionTree.get 1 (.cons 226 body) .nil t := by
    unfold AssumptionTree.get
    refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
    simp only [AssumptionTree.FLAG, AssumptionTree.VARIANT, bne_self_eq_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    try rw [pure_bind]
    try rw [getm_pure_seqRight]
    exact hrMax.toZero
  exact ⟨t, hrFull.runGetExact_byteList, hleaves, hroot⟩

/-! ## Section 5: Standard-Axiom Verification Fences -/

/-- info: 'IxCCAiur.IxVM.WireLift.parseWConstantWithRefs_refines_deConstantExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseWConstantWithRefs_refines_deConstantExact

/-- info: 'IxCCAiur.IxVM.WireLift.parseWConstantExact_refines_deConstantExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseWConstantExact_refines_deConstantExact

/-- info: 'IxCCAiur.IxVM.WireLift.wireBinding_refines_claimDe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireBinding_refines_claimDe

/-- info: 'IxCCAiur.IxVM.WireLift.wireCheck_refines_claimDe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireCheck_refines_claimDe

/-- info: 'IxCCAiur.IxVM.WireLift.wireCheckEnv_refines_claimDe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireCheckEnv_refines_claimDe

/-- info: 'IxCCAiur.IxVM.WireLift.wireEval_refines_claimDe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireEval_refines_claimDe

/-- info: 'IxCCAiur.IxVM.WireLift.wireContains_refines_claimDe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireContains_refines_claimDe

/-- info: 'IxCCAiur.IxVM.WireLift.claimDe_binding_refines_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claimDe_binding_refines_wire

/-- info: 'IxCCAiur.IxVM.WireLift.claimDe_check_refines_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claimDe_check_refines_wire

/-- info: 'IxCCAiur.IxVM.WireLift.claimDe_checkEnv_refines_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claimDe_checkEnv_refines_wire

/-- info: 'IxCCAiur.IxVM.WireLift.claimDe_eval_refines_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claimDe_eval_refines_wire

/-- info: 'IxCCAiur.IxVM.WireLift.claimDe_contains_refines_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claimDe_contains_refines_wire

/-- info: 'IxCCAiur.IxVM.WireLift.parseATreeBodyCircuit_refines_getBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseATreeBodyCircuit_refines_getBody

/-- info: 'IxCCAiur.IxVM.WireLift.parseATree_refines_assumptionTreeDe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseATree_refines_assumptionTreeDe

end IxCCAiur.IxVM.WireLift

/-! ## Section 6: Shipped Pure `AssumptionTree` Refinement (`PureVerify.parseATreeBodyPure`)

Self-contained refinement connecting the shipped `PureVerify.parseATreeBodyPure` and
`PureVerify.loadAssumptionTreeStore` decoders to `Ix.AssumptionTree.getBody` and
`Ix.AssumptionTree.de` (closing the `R13` gap left after deleting `*Circuit` twins). -/

namespace IxCCAiur.IxVM.WireLift

open Ix
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open Ixon.Verify.Codec

/-- Structural node depth of an `Ix.AssumptionTree` (`0` for leaves and padding). -/
def assumptionTreeDepth : AssumptionTree → Nat
  | .leaf _ => 0
  | .padding => 0
  | .node l r => max (assumptionTreeDepth l) (assumptionTreeDepth r) + 1

/-- Total in-order leaf list of an `Ix.AssumptionTree` (skipping `padding`). -/
def assumptionTreeLeaves : AssumptionTree → List Address
  | .leaf a => [a]
  | .padding => []
  | .node l r => assumptionTreeLeaves l ++ assumptionTreeLeaves r

/-- Pure-`blake3PureWords` root digest computation structurally lifted to `Ix.AssumptionTree`. -/
def atreeRootPure : AssumptionTree → DigestWords
  | .leaf a => hashLeaf33Pure (digestWordsOfAddress a)
  | .padding => zeroDigestWords
  | .node l r => hashNode65Pure (atreeRootPure l) (atreeRootPure r)

/-- Pure-BLAKE3 `Address` root hash of an `Ix.AssumptionTree` (total pure twin of
`Ix.AssumptionTree.root` using `_root_.Address.blake3Pure`). -/
def atreeRootPureAddr : AssumptionTree → Address
  | .leaf a => _root_.Address.blake3Pure (⟨#[Ix.Merkle.LEAF_DOMAIN]⟩ ++ a.hash)
  | .padding => Ix.Merkle.zeroAddress
  | .node l r =>
    _root_.Address.blake3Pure
      (⟨#[Ix.Merkle.NODE_DOMAIN]⟩ ++ (atreeRootPureAddr l).hash ++ (atreeRootPureAddr r).hash)

private theorem digestWordsListToList_append_pure : ∀ xs ys : DigestWordsList,
    digestWordsListToList (digestWordsListAppend xs ys) =
      digestWordsListToList xs ++ digestWordsListToList ys
  | .nil, _ => rfl
  | .cons h t, ys => congrArg (h :: ·) (digestWordsListToList_append_pure t ys)

private theorem blake3PureWords_eq_digestWordsOfAddr (bs : ByteList) :
    blake3PureWords bs =
      digestWordsOfAddress (_root_.Address.blake3Pure (byteArrayOfByteList bs)) := by
  rw [blake3PureWords_eq_ixcc]
  rfl

private theorem addressOfDigestWords_blake3PureWords (bs : ByteList) :
    addressOfDigestWords (blake3PureWords bs) =
      _root_.Address.blake3Pure (byteArrayOfByteList bs) := by
  rw [blake3PureWords_eq_digestWordsOfAddr]
  exact addressOfDigestWords_ofAddress (Blake3.Pure.hash (byteArrayOfByteList bs)).property

private theorem addressOfDigestWords_zero :
    addressOfDigestWords zeroDigestWords = Ix.Merkle.zeroAddress := by
  apply congrArg Address.mk
  apply ByteArray.ext
  decide

private theorem byteArrayOfByteList_cons_eq (b : Nat) (rest : ByteList) :
    byteArrayOfByteList (.cons b rest) =
      ⟨#[UInt8.ofNat b]⟩ ++ byteArrayOfByteList rest := by
  change byteArrayOfByteList (byteListAppend (.cons b .nil) rest) = _
  rw [byteArrayOfByteList_append, byteArrayOfByteList_singleton]
  rfl

/-- `atreeRootPure` agrees with `atreeRootPureAddr` under `addressOfDigestWords` on every
`AssumptionTree` whose leaf addresses are 32 bytes. -/
theorem addressOfDigestWords_atreeRootPure : ∀ (t : AssumptionTree),
    (∀ a ∈ assumptionTreeLeaves t, a.hash.size = 32) →
    addressOfDigestWords (atreeRootPure t) = atreeRootPureAddr t
  | .leaf a, hsz => by
    have ha : a.hash.size = 32 := hsz a (List.Mem.head _)
    unfold atreeRootPure hashLeaf33Pure atreeRootPureAddr
    rw [addressOfDigestWords_blake3PureWords, byteArrayOfByteList_cons_eq]
    have hdig : byteArrayOfByteList (digestWordsToByteList (digestWordsOfAddress a)) = a.hash := by
      change (addressOfDigestWords (digestWordsOfAddress a)).hash = a.hash
      rw [addressOfDigestWords_ofAddress ha]
    rw [hdig]
    rfl
  | .padding, _ => addressOfDigestWords_zero
  | .node l r, hsz => by
    have hL : addressOfDigestWords (atreeRootPure l) = atreeRootPureAddr l :=
      addressOfDigestWords_atreeRootPure l fun a ha =>
        hsz a (List.mem_append.mpr (Or.inl ha))
    have hR : addressOfDigestWords (atreeRootPure r) = atreeRootPureAddr r :=
      addressOfDigestWords_atreeRootPure r fun a ha =>
        hsz a (List.mem_append.mpr (Or.inr ha))
    unfold atreeRootPure hashNode65Pure atreeRootPureAddr
    rw [addressOfDigestWords_blake3PureWords, byteArrayOfByteList_cons_eq]
    have happ : prependDigestWords (atreeRootPure l) (digestWordsToByteList (atreeRootPure r)) =
        byteListAppend (digestWordsToByteList (atreeRootPure l))
          (digestWordsToByteList (atreeRootPure r)) := rfl
    rw [happ, byteArrayOfByteList_append]
    have hLs : byteArrayOfByteList (digestWordsToByteList (atreeRootPure l)) =
        (atreeRootPureAddr l).hash := by
      change (addressOfDigestWords (atreeRootPure l)).hash = _
      rw [hL]
    have hRs : byteArrayOfByteList (digestWordsToByteList (atreeRootPure r)) =
        (atreeRootPureAddr r).hash := by
      change (addressOfDigestWords (atreeRootPure r)).hash = _
      rw [hR]
    rw [hLs, hRs]
    have hassoc : (⟨#[UInt8.ofNat 1]⟩ : ByteArray) ++ ((atreeRootPureAddr l).hash ++ (atreeRootPureAddr r).hash) =
        ⟨#[Ix.Merkle.NODE_DOMAIN]⟩ ++ (atreeRootPureAddr l).hash ++ (atreeRootPureAddr r).hash := by
      apply ByteArray.ext
      simp only [byteArray_data_append, Array.append_assoc]
      rfl
    rw [hassoc]

/-- Any byte stream accepted by the shipped `IxCCAiur.IxVM.parseATreeBodyPure` decodes identically
under `Ix.AssumptionTree.getBody depth` for every `depth ≥ assumptionTreeDepth t`, preserving
both the in-order leaf list and the pure-BLAKE3 Merkle root (`atreeRootPure` / `atreeRootPureAddr`),
with exact consumed-length depth bound `assumptionTreeDepth t + byteListLen res.rest < byteListLen s`. -/
theorem parseATreeBodyPure_refines_getBody : ∀ (fuel : Nat) {s : ByteList}
    {res : ParseATreeWords},
    ByteListOk s → parseATreeBodyPure fuel s = res → res.ok = true →
    ∃ t : AssumptionTree,
      assumptionTreeDepth t < fuel ∧
      assumptionTreeDepth t + byteListLen res.rest < byteListLen s ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = assumptionTreeLeaves t ∧
      (∀ d ∈ digestWordsListToList res.leaves, DigestWordsOk d) ∧
      res.rootHash = atreeRootPure t ∧
      addressOfDigestWords res.rootHash = atreeRootPureAddr t ∧
      ByteListOk res.rest ∧
      ∀ depth, assumptionTreeDepth t ≤ depth →
        PrefixReadsN (AssumptionTree.getBody depth) 1 s res.rest t
  | 0, s, res, _, h, ht => by
    simp only [parseATreeBodyPure] at h; subst h; cases ht
  | fuel + 1, s, res, hok, h, ht => by
    cases s with
    | nil => simp [parseATreeBodyPure] at h; subst h; cases ht
    | cons tag rest =>
      unfold parseATreeBodyPure at h
      dsimp only at h
      cases h0 : Nat.beq tag 0 with
      | true =>
        simp only [h0] at h
        have htag : tag = 0 := Nat.eq_of_beq_eq_true h0; subst htag
        generalize hpADef : parseAddrWords rest = pA at h
        cases hpAOk : pA.ok with
        | false => simp only [hpAOk] at h; subst h; cases ht
        | true =>
          simp only [hpAOk] at h; subst h
          obtain ⟨hdA, hARest, hRestEq, _, hDigLen, hrA⟩ := parseAddrWords_reads hok.2 hpADef hpAOk
          have hLen : byteListLen (.cons 0 rest) = 33 + byteListLen pA.rest := by
            have hsp : rest = byteListAppend (digestWordsToByteList pA.addr) pA.rest := hRestEq
            simp only [byteListLen, hsp, byteListLen_append, hDigLen]
            omega
          have hRootEq : hashLeaf33Pure pA.addr = atreeRootPure (.leaf (addressOfDigestWords pA.addr)) := by
            simp only [atreeRootPure, digestWordsOfAddress_ofDigestWords hdA]
          have hRootAddr : addressOfDigestWords (hashLeaf33Pure pA.addr) =
              atreeRootPureAddr (.leaf (addressOfDigestWords pA.addr)) := by
            rw [hRootEq]
            apply addressOfDigestWords_atreeRootPure
            intro a ha
            simp only [assumptionTreeLeaves, List.mem_singleton] at ha
            rw [ha]
            exact addressOfDigestWords_size pA.addr
          refine ⟨.leaf (addressOfDigestWords pA.addr), Nat.zero_lt_succ _, ?_, rfl, ?_,
            hRootEq, hRootAddr, hARest, ?_⟩
          · dsimp only [assumptionTreeDepth]; omega
          · intro d hd
            simp only [digestWordsListToList, List.mem_singleton] at hd
            exact hd ▸ hdA
          · intro depth _
            have htagR : PrefixReadsN Ixon.getU8 1 (.cons 0 rest) rest (0 : UInt8) :=
              getU8_reads_byteList 0 (by decide) rest
            cases depth with
            | zero =>
              unfold AssumptionTree.getBody
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
              simp only [AssumptionTree.BODY_LEAF, beq_self_eq_true, ↓reduceIte]
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrA ?_
              exact PrefixReadsN.pure _
            | succ _ =>
              unfold AssumptionTree.getBody
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
              simp only [AssumptionTree.BODY_LEAF, beq_self_eq_true, ↓reduceIte]
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrA ?_
              exact PrefixReadsN.pure _
      | false =>
        simp only [h0] at h
        cases h1 : Nat.beq tag 1 with
        | true =>
          simp only [h1] at h; subst h
          have htag : tag = 1 := Nat.eq_of_beq_eq_true h1; subst htag
          refine ⟨.padding, Nat.zero_lt_succ _, ?_, rfl, (fun _ hd => nomatch hd), rfl,
            addressOfDigestWords_zero, hok.2, ?_⟩
          · simp only [assumptionTreeDepth, byteListLen]; omega
          · intro depth _
            have htagR : PrefixReadsN Ixon.getU8 1 (.cons 1 rest) rest (1 : UInt8) :=
              getU8_reads_byteList 1 (by decide) rest
            cases depth with
            | zero =>
              unfold AssumptionTree.getBody
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
              simp only [AssumptionTree.BODY_LEAF, AssumptionTree.BODY_PADDING,
                show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte]
              exact PrefixReadsN.pure AssumptionTree.padding
            | succ _ =>
              unfold AssumptionTree.getBody
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
              simp only [AssumptionTree.BODY_LEAF, AssumptionTree.BODY_PADDING,
                show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte]
              exact PrefixReadsN.pure AssumptionTree.padding
        | false =>
          simp only [h1] at h
          cases h2 : Nat.beq tag 2 with
          | false => simp only [h2] at h; subst h; cases ht
          | true =>
            simp only [h2] at h
            have htag : tag = 2 := Nat.eq_of_beq_eq_true h2; subst htag
            generalize hpLDef : parseATreeBodyPure fuel rest = pL at h
            cases hpLOk : pL.ok with
            | false => simp only [hpLOk] at h; subst h; cases ht
            | true =>
              simp only [hpLOk] at h
              generalize hpRDef : parseATreeBodyPure fuel pL.rest = pR at h
              cases hpROk : pR.ok with
              | false => simp only [hpROk] at h; subst h; cases ht
              | true =>
                simp only [hpROk] at h; subst h
                obtain ⟨tL, hdL, hlenL, hlL, hokL, hrtL, _, hLRest, hrL⟩ :=
                  parseATreeBodyPure_refines_getBody fuel hok.2 hpLDef hpLOk
                obtain ⟨tR, hdR, hlenR, hlR, hokR, hrtR, _, hRRest, hrR⟩ :=
                  parseATreeBodyPure_refines_getBody fuel hLRest hpRDef hpROk
                have hRootEq : hashNode65Pure pL.rootHash pR.rootHash = atreeRootPure (.node tL tR) := by
                  simp only [atreeRootPure, hrtL, hrtR]
                have hLeavesEq : (digestWordsListToList (digestWordsListAppend pL.leaves pR.leaves)).map
                    addressOfDigestWords = assumptionTreeLeaves (.node tL tR) := by
                  simp only [digestWordsListToList_append_pure, List.map_append, hlL, hlR,
                    assumptionTreeLeaves]
                have hRootAddr : addressOfDigestWords (hashNode65Pure pL.rootHash pR.rootHash) =
                    atreeRootPureAddr (.node tL tR) := by
                  rw [hRootEq]
                  apply addressOfDigestWords_atreeRootPure
                  intro a ha
                  rw [← hLeavesEq] at ha
                  obtain ⟨d, _, rfl⟩ := List.mem_map.mp ha
                  exact addressOfDigestWords_size d
                refine ⟨.node tL tR, ?_, ?_, hLeavesEq, ?_, hRootEq, hRootAddr, hRRest, ?_⟩
                · simp only [assumptionTreeDepth]; omega
                · simp only [assumptionTreeDepth, byteListLen]; omega
                · intro d hd
                  rw [digestWordsListToList_append_pure, List.mem_append] at hd
                  rcases hd with hdl | hdr
                  · exact hokL d hdl
                  · exact hokR d hdr
                · intro depth hdepth
                  cases depth with
                  | zero => simp only [assumptionTreeDepth] at hdepth; omega
                  | succ d =>
                    simp only [assumptionTreeDepth] at hdepth
                    have htagR : PrefixReadsN Ixon.getU8 1 (.cons 2 rest) rest (2 : UInt8) :=
                      getU8_reads_byteList 2 (by decide) rest
                    unfold AssumptionTree.getBody
                    refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
                    simp only [AssumptionTree.BODY_LEAF, AssumptionTree.BODY_PADDING,
                      AssumptionTree.BODY_NODE,
                      show ((2 : UInt8) == 0) = false by decide,
                      show ((2 : UInt8) == 1) = false by decide,
                      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                    refine PrefixReadsN.bind_ge (Nat.zero_le _) (hrL d (by omega)) ?_
                    refine PrefixReadsN.bind_ge (Nat.zero_le _) (hrR d (by omega)) ?_
                    exact PrefixReadsN.pure _

private theorem prefixReadsN_atreeTag (body : ByteList) :
    PrefixReadsN (Ixon.getTagN 4) 1 (.cons 226 body) body ⟨0xE, 2⟩ := by
  unfold Ixon.getTagN
  refine PrefixReadsN.bind_ge (Nat.le_refl 1) (getU8_reads_byteList 226 (by decide) body) ?_
  rw [show (UInt8.ofNat 226).toNat = 226 by decide,
    show 2 ^ (8 - 4) = 16 by decide,
    show 2 ^ (8 - 4 - 1) = 8 by decide,
    ite_eq_left (by decide : 226 % 16 < 8)]
  exact PrefixReadsN.pure (⟨0xE, 2⟩ : Ixon.TagN)

private theorem assumptionTreeDe_of_bodyReads {body : ByteList} {t : AssumptionTree}
    (hrMax : PrefixReadsN (AssumptionTree.getBody AssumptionTree.maxDepth) 1 body .nil t) :
    AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t := by
  have hrFull : PrefixReadsN AssumptionTree.get 1 (.cons 226 body) .nil t := by
    unfold AssumptionTree.get
    refine PrefixReadsN.bind_ge (Nat.le_refl 1) (prefixReadsN_atreeTag body) ?_
    simp only [AssumptionTree.FLAG, AssumptionTree.VARIANT, bne_self_eq_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    try rw [pure_bind]
    try rw [getm_pure_seqRight]
    exact hrMax.toZero
  exact hrFull.runGetExact_byteList

/-- Full `AssumptionTree` refinement for the shipped `parseATreeBodyPure`: a `0xE2`-framed buffer
whose body is accepted by `parseATreeBodyPure` (with EOF and `fuel ≤ AssumptionTree.maxDepth + 1`)
decodes identically under `Ix.AssumptionTree.de`. -/
theorem parseATreePure_refines_assumptionTreeDe {fuel : Nat} {body : ByteList}
    {res : ParseATreeWords}
    (hok : ByteListOk body) (h : parseATreeBodyPure fuel body = res) (ht : res.ok = true)
    (hEnd : res.rest = .nil) (hFuel : fuel ≤ AssumptionTree.maxDepth + 1) :
    ∃ t : AssumptionTree,
      AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = assumptionTreeLeaves t ∧
      res.rootHash = atreeRootPure t ∧
      addressOfDigestWords res.rootHash = atreeRootPureAddr t := by
  obtain ⟨t, hdepth, _, hleaves, _, hroot, hrootAddr, _, hrBody⟩ :=
    parseATreeBodyPure_refines_getBody fuel hok h ht
  have hrMax := hrBody AssumptionTree.maxDepth (by omega)
  rw [hEnd] at hrMax
  exact ⟨t, assumptionTreeDe_of_bodyReads hrMax, hleaves, hroot, hrootAddr⟩

/-- Full `AssumptionTree` refinement for the shipped `parseATreeBodyPure` at ANY fuel
(including `wireParseFuel`), discharged purely from the byte-length bound
`byteListLen body ≤ AssumptionTree.maxDepth + 1`. -/
theorem parseATreePure_refines_assumptionTreeDe_of_len {fuel : Nat} {body : ByteList}
    {res : ParseATreeWords}
    (hok : ByteListOk body) (h : parseATreeBodyPure fuel body = res) (ht : res.ok = true)
    (hEnd : res.rest = .nil) (hLen : byteListLen body ≤ AssumptionTree.maxDepth + 1) :
    ∃ t : AssumptionTree,
      AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = assumptionTreeLeaves t ∧
      res.rootHash = atreeRootPure t ∧
      addressOfDigestWords res.rootHash = atreeRootPureAddr t := by
  obtain ⟨t, _, hlenT, hleaves, _, hroot, hrootAddr, _, hrBody⟩ :=
    parseATreeBodyPure_refines_getBody fuel hok h ht
  rw [hEnd] at hlenT
  have hrMax := hrBody AssumptionTree.maxDepth (by simp [byteListLen] at hlenT; omega)
  rw [hEnd] at hrMax
  exact ⟨t, assumptionTreeDe_of_bodyReads hrMax, hleaves, hroot, hrootAddr⟩

/-- Direct refinement of the shipped `PureVerify.loadAssumptionTreeStore`: when
`loadAssumptionTreeStore s rootAddr` succeeds on a `ByteListOk` tree buffer stored at `rootAddr`,
that buffer is `0xE2`-framed and decodes under `Ix.AssumptionTree.getBody depth` (and under
`Ix.AssumptionTree.de` whenever its byte length is at most `AssumptionTree.maxDepth + 2`),
matching both the in-order leaf list and the Merkle root hash. -/
theorem loadAssumptionTreeStore_refines_assumptionTreeDe {s : Store} {rootAddr : DigestWords}
    {res : ParseATreeLoad}
    (hLoad : loadAssumptionTreeStore s rootAddr = res) (hOk : res.ok = true)
    (hBytesOk : ∀ raw, s.readTree rootAddr = some raw → ByteListOk raw) :
    ∃ (rawBytes body : ByteList) (t : AssumptionTree),
      s.readTree rootAddr = some rawBytes ∧
      rawBytes = .cons 226 body ∧
      assumptionTreeDepth t < byteListLen body ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = assumptionTreeLeaves t ∧
      atreeRootPure t = rootAddr ∧
      addressOfDigestWords rootAddr = atreeRootPureAddr t ∧
      (∀ depth, assumptionTreeDepth t ≤ depth →
        PrefixReadsN (AssumptionTree.getBody depth) 1 body .nil t) ∧
      (byteListLen rawBytes ≤ AssumptionTree.maxDepth + 2 →
        AssumptionTree.de (byteArrayOfByteList rawBytes) = .ok t) := by
  unfold loadAssumptionTreeStore at hLoad
  cases hrt : s.readTree rootAddr with
  | none => rw [hrt] at hLoad; subst hLoad; cases hOk
  | some rawBytes =>
    rw [hrt] at hLoad
    cases rawBytes with
    | nil => simp at hLoad; subst hLoad; cases hOk
    | cons tag body =>
      dsimp only at hLoad
      cases htag : Nat.beq tag 226 with
      | false => rw [htag] at hLoad; subst hLoad; cases hOk
      | true =>
        rw [htag] at hLoad
        have htagEq : tag = 226 := Nat.eq_of_beq_eq_true htag
        subst htagEq
        generalize hpDef : parseATreeBodyPure wireParseFuel body = p at hLoad
        cases hpOk : p.ok with
        | false => rw [hpOk] at hLoad; subst hLoad; cases hOk
        | true =>
          rw [hpOk] at hLoad
          cases hpRest : p.rest with
          | cons _ _ => rw [hpRest] at hLoad; subst hLoad; cases hOk
          | nil =>
            rw [hpRest] at hLoad
            cases hEq : digestWordsEq p.rootHash rootAddr with
            | false => rw [hEq] at hLoad; subst hLoad; cases hOk
            | true =>
              rw [hEq] at hLoad
              subst hLoad
              have hRootMatch : p.rootHash = rootAddr := (digestWordsEq_iff _ _).mp hEq
              have hRawOk : ByteListOk (.cons 226 body) := hBytesOk (.cons 226 body) hrt
              obtain ⟨t, _, hlenT, hleaves, _, hroot, hrootAddr, _, hrBody⟩ :=
                parseATreeBodyPure_refines_getBody wireParseFuel hRawOk.2 hpDef hpOk
              rw [hpRest] at hlenT hrBody
              simp only [byteListLen, Nat.add_zero] at hlenT
              refine ⟨.cons 226 body, body, t, rfl, rfl, hlenT, hleaves,
                hroot.symm.trans hRootMatch, hRootMatch ▸ hrootAddr, hrBody, ?_⟩
              intro hRawLen
              have hBodyLen : byteListLen body ≤ AssumptionTree.maxDepth + 1 := by
                simp only [byteListLen] at hRawLen; omega
              exact assumptionTreeDe_of_bodyReads (hrBody AssumptionTree.maxDepth (by omega))

/-- info: 'IxCCAiur.IxVM.WireLift.addressOfDigestWords_atreeRootPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addressOfDigestWords_atreeRootPure

/-- info: 'IxCCAiur.IxVM.WireLift.parseATreeBodyPure_refines_getBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseATreeBodyPure_refines_getBody

/-- info: 'IxCCAiur.IxVM.WireLift.parseATreePure_refines_assumptionTreeDe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseATreePure_refines_assumptionTreeDe

/-- info: 'IxCCAiur.IxVM.WireLift.parseATreePure_refines_assumptionTreeDe_of_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseATreePure_refines_assumptionTreeDe_of_len

/-- info: 'IxCCAiur.IxVM.WireLift.loadAssumptionTreeStore_refines_assumptionTreeDe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loadAssumptionTreeStore_refines_assumptionTreeDe

end IxCCAiur.IxVM.WireLift
