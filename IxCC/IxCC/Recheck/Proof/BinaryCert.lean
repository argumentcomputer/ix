import IxCC.Recheck.BinaryCert

/-!
# Round-Trip and Fail-Closed Proofs for Streamed Binary Certificates (`E9 09`)

Proves:
- `decode_encode_binaryCert`: lossless decode/encode round-trip for every
  well-formed `BinaryCert`.
- `binaryCert_ct_verified_preserved`: `ctVerified`, `targetClass`, and every
  per-function `ctVerified` bit survive binary encode/decode identically.
- Fail-closed rejection theorems: `decodeBinaryCert_bad_magic`,
  `decodeBinaryCert_bad_version`, `decodeBinaryCert_truncated_header`,
  `decodeBinaryCert_truncated_payload`, `decodeBinaryCert_trailing`, and
  `decodeBinaryCert_bad_checksum`.
-/

set_option autoImplicit false

namespace IxCC.Recheck.BinaryCert

/-! ## `ByteArray` list bridge and `HasPrefixAt` -/

private theorem data_size_eq (b : ByteArray) : b.data.size = b.size := rfl

private theorem byteArray_size_eq (buf : ByteArray) :
    buf.size = buf.data.toList.length := by
  exact Array.length_toList.symm

private theorem appendBytes_toList (a b : ByteArray) :
    (appendBytes a b).data.toList = a.data.toList ++ b.data.toList := by
  simp [appendBytes]

private theorem empty_toList : ByteArray.empty.data.toList = [] := rfl

private theorem uint8_toNat_ofNat_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  have : (UInt8.ofNat n).toNat = n % 256 := by
    simp [UInt8.toNat, UInt8.ofNat]
  rw [this, Nat.mod_eq_of_lt h]

private theorem uint64_toNat_ofNat_lt {n : Nat} (h : n < u64Limit) :
    (UInt64.ofNat n).toNat = n := by
  have : (UInt64.ofNat n).toNat = n % 2 ^ 64 := by
    simp [UInt64.toNat, UInt64.ofNat]
  rw [this, Nat.mod_eq_of_lt (by simpa [u64Limit] using h)]

/-- `bytes` contains the exact byte sequence `xs` starting at offset `pos`,
with `pos + xs.length ≤ bytes.size`. -/
def HasPrefixAt (bytes : ByteArray) (pos : Nat) : List UInt8 → Prop
  | [] => pos ≤ bytes.size
  | b :: bs => ∃ h : pos < bytes.size, bytes.data[pos]'h = b ∧ HasPrefixAt bytes (pos + 1) bs

theorem HasPrefixAt.bounds {bytes : ByteArray} {pos : Nat} {xs : List UInt8}
    (hp : HasPrefixAt bytes pos xs) : pos + xs.length ≤ bytes.size := by
  induction xs generalizing pos with
  | nil =>
    simpa [HasPrefixAt] using hp
  | cons b bs ih =>
    rcases hp with ⟨_, _, hrest⟩
    have hb := ih hrest
    simp only [List.length_cons]
    omega

theorem HasPrefixAt_append {bytes : ByteArray} {pos : Nat} {xs ys : List UInt8} :
    HasPrefixAt bytes pos (xs ++ ys) ↔
      HasPrefixAt bytes pos xs ∧ HasPrefixAt bytes (pos + xs.length) ys := by
  induction xs generalizing pos with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, HasPrefixAt]
    constructor
    · intro h
      have hb := h.bounds
      exact ⟨by omega, h⟩
    · intro ⟨_, h⟩
      exact h
  | cons b bs ih =>
    simp only [List.cons_append, HasPrefixAt, List.length_cons]
    constructor
    · rintro ⟨h, hget, hrest⟩
      obtain ⟨hxs, hys⟩ := ih.mp hrest
      refine ⟨⟨h, hget, hxs⟩, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hys
    · rintro ⟨⟨h, hget, hxs⟩, hys⟩
      refine ⟨h, hget, ih.mpr ⟨hxs, ?_⟩⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hys

theorem HasPrefixAt_of_getElem (bytes : ByteArray) (pos : Nat) (xs : List UInt8)
    (hlen : pos + xs.length ≤ bytes.size)
    (hget : ∀ (k : Nat) (hk : k < xs.length),
      bytes.data[pos + k]'(by rw [data_size_eq]; omega) = xs[k]'hk) :
    HasPrefixAt bytes pos xs := by
  induction xs generalizing pos with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hlen
    exact hlen
  | cons b bs ih =>
    simp only [List.length_cons] at hlen
    have hlt : pos < bytes.size := by omega
    refine ⟨hlt, ?_, ih (pos + 1) (by omega) ?_⟩
    · have h0 := hget 0 (by simp)
      simpa using h0
    · intro k hk
      have hk' := hget (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk'

theorem HasPrefixAt_self (bytes : ByteArray) :
    HasPrefixAt bytes 0 bytes.data.toList :=
  HasPrefixAt_of_getElem bytes 0 bytes.data.toList
    (by rw [← byteArray_size_eq]; omega)
    (fun k hk => by simp)

private theorem HasPrefixAt.getElem {bytes : ByteArray} {pos : Nat} {xs : List UInt8}
    (hp : HasPrefixAt bytes pos xs) (k : Nat) (hk : k < xs.length) :
    bytes.data[pos + k]'(by have hb := hp.bounds; rw [data_size_eq]; omega) = xs[k]'hk := by
  induction xs generalizing pos k with
  | nil => cases hk
  | cons b bs ih =>
    rcases hp with ⟨hlt, hget, hrest⟩
    cases k with
    | zero => simpa using hget
    | succ k' =>
      have hk' : k' < bs.length := by simpa using hk
      have hrec := ih hrest k' hk'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

theorem HasPrefixAt_extract {bytes : ByteArray} {pos : Nat} {xs : List UInt8}
    (hp : HasPrefixAt bytes pos xs) :
    HasPrefixAt (bytes.extract pos (pos + xs.length)) 0 xs := by
  have hb := hp.bounds
  have hsz : (bytes.extract pos (pos + xs.length)).size = xs.length := by
    rw [ByteArray.size_extract]; omega
  refine HasPrefixAt_of_getElem _ 0 xs (by omega) ?_
  intro k hk
  have hget : (bytes.extract pos (pos + xs.length)).data[0 + k]'(by rw [data_size_eq, hsz]; omega) =
      bytes.data[pos + k]'(by rw [data_size_eq]; omega) := by
    simp only [Nat.zero_add]
    exact ByteArray.getElem_extract (by omega)
  rw [hget]
  exact hp.getElem k hk

/-! ## Encoder ↔ spec list equivalence -/

theorem putNatLE_toList (k : Nat) (buf : ByteArray) (n : Nat) :
    (putNatLE k buf n).data.toList = buf.data.toList ++ natToLEBytes k n := by
  induction k generalizing buf n with
  | zero => simp [putNatLE, natToLEBytes]
  | succ k' ih =>
    simp [putNatLE, natToLEBytes, ih, List.append_assoc]

theorem putU64LE_toList (buf : ByteArray) (v : UInt64) :
    (putU64LE buf v).data.toList = buf.data.toList ++ natToLEBytes 8 v.toNat :=
  putNatLE_toList 8 buf v.toNat

theorem putCompactNat_toList (buf : ByteArray) (n : Nat) :
    (putCompactNat buf n).data.toList = buf.data.toList ++ specCompactNat n := by
  unfold putCompactNat specCompactNat
  split
  · simp
  · split
    · simp [putNatLE_toList, List.append_assoc]
    · split
      · simp [putNatLE_toList, List.append_assoc]
      · simp [putNatLE_toList, List.append_assoc]

theorem putBool_toList (buf : ByteArray) (b : Bool) :
    (putBool buf b).data.toList = buf.data.toList ++ specBool b := by
  simp [putBool, specBool]

theorem putTargetClass_toList (buf : ByteArray) (tc : TargetClass) :
    (putTargetClass buf tc).data.toList = buf.data.toList ++ specTargetClass tc := by
  simp [putTargetClass, specTargetClass]

theorem putGpr_toList (buf : ByteArray) (r : X86.GPR) :
    (putGpr buf r).data.toList = buf.data.toList ++ specGpr r := by
  simp [putGpr, specGpr]

theorem putLoc_toList (buf : ByteArray) (l : Xv.Loc) :
    (putLoc buf l).data.toList = buf.data.toList ++ specLoc l := by
  cases l with
  | reg r => simp [putLoc, specLoc]
  | slot i => simp [putLoc, specLoc, putCompactNat_toList, List.append_assoc]
  | inArg i => simp [putLoc, specLoc, putCompactNat_toList, List.append_assoc]
  | outArg i => simp [putLoc, specLoc, putCompactNat_toList, List.append_assoc]

theorem putEdit_toList (buf : ByteArray) (e : Xv.Alloc.Edit) :
    (putEdit buf e).data.toList = buf.data.toList ++ specEdit e := by
  cases e with
  | move d s => simp [putEdit, specEdit, putLoc_toList, List.append_assoc]

theorem putListBody_toList {α : Type} (putElem : ByteArray → α → ByteArray)
    (specElem : α → List UInt8)
    (hElem : ∀ buf x, (putElem buf x).data.toList = buf.data.toList ++ specElem x)
    (buf : ByteArray) (xs : List α) :
    (putListBody putElem buf xs).data.toList = buf.data.toList ++ specListBody specElem xs := by
  induction xs generalizing buf with
  | nil => simp [putListBody, specListBody]
  | cons x rest ih =>
    simp [putListBody, specListBody, ih, hElem, List.append_assoc]

theorem putListCompact_toList {α : Type} (putElem : ByteArray → α → ByteArray)
    (specElem : α → List UInt8)
    (hElem : ∀ buf x, (putElem buf x).data.toList = buf.data.toList ++ specElem x)
    (buf : ByteArray) (xs : List α) :
    (putListCompact putElem buf xs).data.toList = buf.data.toList ++ specListCompact specElem xs := by
  simp [putListCompact, specListCompact, putListBody_toList putElem specElem hElem,
    putCompactNat_toList, List.append_assoc]

theorem putListU64_toList {α : Type} (putElem : ByteArray → α → ByteArray)
    (specElem : α → List UInt8)
    (hElem : ∀ buf x, (putElem buf x).data.toList = buf.data.toList ++ specElem x)
    (buf : ByteArray) (xs : List α) :
    (putListU64 putElem buf xs).data.toList = buf.data.toList ++ specListU64 specElem xs := by
  simp [putListU64, specListU64, putListBody_toList putElem specElem hElem,
    putNatLE_toList, List.append_assoc]

theorem putOption_toList {α : Type} (putElem : ByteArray → α → ByteArray)
    (specElem : α → List UInt8)
    (hElem : ∀ buf x, (putElem buf x).data.toList = buf.data.toList ++ specElem x)
    (buf : ByteArray) (ox : Option α) :
    (putOption putElem buf ox).data.toList = buf.data.toList ++ specOption specElem ox := by
  cases ox with
  | none => simp [putOption, specOption]
  | some x => simp [putOption, specOption, hElem, List.append_assoc]

theorem putPair_toList {α β : Type} (putA : ByteArray → α → ByteArray) (putB : ByteArray → β → ByteArray)
    (specA : α → List UInt8) (specB : β → List UInt8)
    (hA : ∀ buf a, (putA buf a).data.toList = buf.data.toList ++ specA a)
    (hB : ∀ buf b, (putB buf b).data.toList = buf.data.toList ++ specB b)
    (buf : ByteArray) (p : α × β) :
    (putPair putA putB buf p).data.toList = buf.data.toList ++ specPair specA specB p := by
  simp [putPair, specPair, hA, hB, List.append_assoc]

theorem putBlockOut_toList (buf : ByteArray) (b : Xv.Alloc.BlockOut) :
    (putBlockOut buf b).data.toList = buf.data.toList ++ specBlockOut b := by
  unfold putBlockOut specBlockOut
  rw [putListCompact_toList _ _ (putPair_toList _ _ _ _ putLoc_toList
        (putListCompact_toList _ _ putCompactNat_toList))]
  rw [putListCompact_toList _ _ (putPair_toList _ _ _ _ putCompactNat_toList putEdit_toList)]
  rw [putListCompact_toList _ _ putLoc_toList]
  rw [putListCompact_toList _ _ (putListCompact_toList _ _ putLoc_toList)]
  simp [List.append_assoc]

theorem putAllocOutput_toList (buf : ByteArray) (o : Xv.Alloc.Output) :
    (putAllocOutput buf o).data.toList = buf.data.toList ++ specAllocOutput o := by
  unfold putAllocOutput specAllocOutput
  rw [putListCompact_toList _ _ putBlockOut_toList, putCompactNat_toList]
  simp [List.append_assoc]

theorem putFrameLayout_toList (buf : ByteArray) (fl : Xv.Stacking.FrameLayout) :
    (putFrameLayout buf fl).data.toList = buf.data.toList ++ specFrameLayout fl := by
  unfold putFrameLayout specFrameLayout
  rw [putCompactNat_toList]
  rw [putListCompact_toList _ _ (putPair_toList _ _ _ _ putGpr_toList putCompactNat_toList)]
  rw [putListCompact_toList _ _ putCompactNat_toList]
  rw [putCompactNat_toList]
  simp [List.append_assoc]

theorem putFuncRecordBody_toList (buf : ByteArray) (r : FuncCertRecord) :
    (putFuncRecordBody buf r).data.toList = buf.data.toList ++ specFuncRecordBody r := by
  unfold putFuncRecordBody specFuncRecordBody
  rw [putOption_toList _ _ putFrameLayout_toList]
  rw [putOption_toList _ _ putAllocOutput_toList]
  rw [putBool_toList, putBool_toList, putCompactNat_toList]
  simp [List.append_assoc]

theorem putFuncRecord_toList (buf : ByteArray) (r : FuncCertRecord) :
    (putFuncRecord buf r).data.toList = buf.data.toList ++ specFuncRecord r := by
  unfold putFuncRecord specFuncRecord
  have hrec : (putFuncRecordBody ByteArray.empty r).data.toList = specFuncRecordBody r := by
    rw [putFuncRecordBody_toList, empty_toList, List.nil_append]
  have hsize : (putFuncRecordBody ByteArray.empty r).size = (specFuncRecordBody r).length := by
    rw [byteArray_size_eq, hrec]
  rw [appendBytes_toList, putNatLE_toList, hrec, hsize, List.append_assoc]

theorem putBody_toList (buf : ByteArray) (bc : BinaryCert) :
    (putBody buf bc).data.toList = buf.data.toList ++ specBody bc := by
  unfold putBody specBody
  rw [putListCompact_toList _ _ (putListCompact_toList _ _ putCompactNat_toList)]
  rw [putListU64_toList _ _ putFuncRecord_toList]
  rw [putBool_toList, putBool_toList, putTargetClass_toList]
  simp [List.append_assoc]

/-! ## Checksum correspondence -/

theorem fnv1aRangeGo_eq_foldl {bytes : ByteArray} {idx : Nat} {xs : List UInt8}
    (hp : HasPrefixAt bytes idx xs) (acc : UInt64) :
    fnv1aRangeGo bytes idx xs.length acc = xs.foldl fnv1aStep acc := by
  induction xs generalizing idx acc with
  | nil => rfl
  | cons b bs ih =>
    rcases hp with ⟨h, hget, hrest⟩
    unfold fnv1aRangeGo
    simp only [h, ↓reduceDIte, hget]
    exact ih hrest (fnv1aStep acc b)

theorem fnv1aRange_eq_fnv1aList {bytes : ByteArray} {start : Nat} {xs : List UInt8}
    (hp : HasPrefixAt bytes start xs) :
    fnv1aRange bytes start xs.length = fnv1aList xs :=
  fnv1aRangeGo_eq_foldl hp fnvOffsetBasis

theorem encodeBinaryCert_toList (bc : BinaryCert) :
    (encodeBinaryCert bc).data.toList = specBinaryCert bc := by
  unfold encodeBinaryCert specBinaryCert
  dsimp only
  have hbody : (putBody ByteArray.empty bc).data.toList = specBody bc := by
    rw [putBody_toList, empty_toList, List.nil_append]
  have hsize : (putBody ByteArray.empty bc).size = (specBody bc).length := by
    rw [byteArray_size_eq, hbody]
  have hhash : fnv1aRange (putBody ByteArray.empty bc) 0 (putBody ByteArray.empty bc).size =
      fnv1aList (specBody bc) := by
    have hself := HasPrefixAt_self (putBody ByteArray.empty bc)
    rw [hbody] at hself
    rw [hsize]
    exact fnv1aRange_eq_fnv1aList hself
  rw [appendBytes_toList, putU64LE_toList, putNatLE_toList, appendBytes_toList, hbody, hhash, hsize]
  simp [magicTag4, ixVersion, List.append_assoc]

/-! ## Primitive round-trip lemmas -/

theorem natToLEBytes_length (k n : Nat) : (natToLEBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k' ih => simp [natToLEBytes, ih]

theorem getU8_ok {bytes : ByteArray} {pos : Nat} {b : UInt8}
    (hp : HasPrefixAt bytes pos [b]) :
    getU8 bytes pos = .ok (b, pos + 1) := by
  rcases hp with ⟨h, hget, _⟩
  simp [getU8, h, hget]

theorem getNatLE_ok (k : Nat) {bytes : ByteArray} {pos n : Nat}
    (hn : n < 256 ^ k) (hp : HasPrefixAt bytes pos (natToLEBytes k n)) :
    getNatLE k bytes pos = .ok (n, pos + k) := by
  induction k generalizing pos n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    simp [getNatLE]
  | succ k' ih =>
    simp only [natToLEBytes, HasPrefixAt] at hp
    rcases hp with ⟨hlt, hget, hrest⟩
    have hmod : n % 256 < 256 := Nat.mod_lt n (by omega)
    have hdiv : n / 256 < 256 ^ k' := by
      rw [Nat.pow_succ'] at hn
      omega
    have hlo : (UInt8.ofNat (n % 256)).toNat = n % 256 := uint8_toNat_ofNat_lt hmod
    unfold getNatLE
    simp only [getU8, hlt, ↓reduceDIte, hget, bind, Except.bind]
    rw [ih hdiv hrest]
    dsimp only
    rw [hlo]
    have hrecon : n % 256 + 256 * (n / 256) = n := by omega
    have hpos : pos + 1 + k' = pos + (k' + 1) := by omega
    rw [hrecon, hpos]

theorem getU64LE_ok {bytes : ByteArray} {pos : Nat} {v : UInt64}
    (hp : HasPrefixAt bytes pos (natToLEBytes 8 v.toNat)) :
    getU64LE bytes pos = .ok (v, pos + 8) := by
  unfold getU64LE
  have hv : v.toNat < 256 ^ 8 := v.toBitVec.isLt
  simp only [bind, Except.bind]
  rw [getNatLE_ok 8 hv hp]
  simp [UInt64.ofNat_toNat]

theorem getU64LE_nat_ok {bytes : ByteArray} {pos n : Nat}
    (hn : n < u64Limit) (hp : HasPrefixAt bytes pos (natToLEBytes 8 n)) :
    getU64LE bytes pos = .ok (UInt64.ofNat n, pos + 8) := by
  unfold getU64LE
  have hn' : n < 256 ^ 8 := by simpa [u64Limit] using hn
  simp only [bind, Except.bind]
  rw [getNatLE_ok 8 hn' hp]

theorem getCompactNat_ok {bytes : ByteArray} {pos n : Nat}
    (hn : n < u64Limit) (hp : HasPrefixAt bytes pos (specCompactNat n)) :
    getCompactNat bytes pos = .ok (n, pos + (specCompactNat n).length) := by
  unfold getCompactNat
  by_cases h1 : n < 253
  · simp only [specCompactNat, h1, ↓reduceIte] at hp ⊢
    rcases hp with ⟨hlt, hget, _⟩
    have htoNat : (UInt8.ofNat n).toNat = n := uint8_toNat_ofNat_lt (by omega)
    simp [getU8, hlt, hget, bind, Except.bind, htoNat, h1]
  · by_cases h2 : n < 2 ^ 16
    · simp only [specCompactNat, h1, h2, ↓reduceIte, HasPrefixAt] at hp ⊢
      rcases hp with ⟨hlt, hget, hrest⟩
      have h2' : n < 256 ^ 2 := by omega
      simp only [getU8, hlt, ↓reduceDIte, hget, bind, Except.bind]
      have htag : ¬ ((0xFD : UInt8).toNat < 253) := by decide
      simp only [htag, ↓reduceIte, beq_self_eq_true]
      rw [getNatLE_ok 2 h2' hrest]
      simp [h1, natToLEBytes_length, Nat.add_assoc]
    · by_cases h3 : n < 2 ^ 32
      · simp only [specCompactNat, h1, h2, h3, ↓reduceIte, HasPrefixAt] at hp ⊢
        rcases hp with ⟨hlt, hget, hrest⟩
        have h3' : n < 256 ^ 4 := by omega
        simp only [getU8, hlt, ↓reduceDIte, hget, bind, Except.bind]
        have htag1 : ¬ ((0xFE : UInt8).toNat < 253) := by decide
        have htag2 : ((0xFE : UInt8) == 0xFD) = false := by decide
        simp only [htag1, htag2, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true]
        rw [getNatLE_ok 4 h3' hrest]
        simp [h2, natToLEBytes_length, Nat.add_assoc]
      · simp only [specCompactNat, h1, h2, h3, ↓reduceIte, HasPrefixAt] at hp ⊢
        rcases hp with ⟨hlt, hget, hrest⟩
        have h4' : n < 256 ^ 8 := by simpa [u64Limit] using hn
        simp only [getU8, hlt, ↓reduceDIte, hget, bind, Except.bind]
        have htag1 : ¬ ((0xFF : UInt8).toNat < 253) := by decide
        have htag2 : ((0xFF : UInt8) == 0xFD) = false := by decide
        have htag3 : ((0xFF : UInt8) == 0xFE) = false := by decide
        simp only [htag1, htag2, htag3, ↓reduceIte, Bool.false_eq_true]
        rw [getNatLE_ok 8 h4' hrest]
        simp [h3, natToLEBytes_length, Nat.add_assoc]

theorem getBool_ok {bytes : ByteArray} {pos : Nat} {b : Bool}
    (hp : HasPrefixAt bytes pos (specBool b)) :
    getBool bytes pos = .ok (b, pos + (specBool b).length) := by
  cases b <;>
  · rcases hp with ⟨hlt, hget, _⟩
    simp [getBool, getU8, specBool, hlt, hget, bind, Except.bind]

theorem getTargetClass_ok {bytes : ByteArray} {pos : Nat} {tc : TargetClass}
    (hp : HasPrefixAt bytes pos (specTargetClass tc)) :
    getTargetClass bytes pos = .ok (tc, pos + (specTargetClass tc).length) := by
  cases tc <;>
  · rcases hp with ⟨hlt, hget, _⟩
    simp [getTargetClass, getU8, specTargetClass, TargetClass.toUInt8, TargetClass.ofUInt8?,
      hlt, hget, bind, Except.bind]

private theorem uInt8ToGpr_gprToUInt8 (r : X86.GPR) :
    uInt8ToGpr? (gprToUInt8 r) = some r := by
  cases r <;> rfl

theorem getGpr_ok {bytes : ByteArray} {pos : Nat} {r : X86.GPR}
    (hp : HasPrefixAt bytes pos (specGpr r)) :
    getGpr bytes pos = .ok (r, pos + (specGpr r).length) := by
  rcases hp with ⟨hlt, hget, _⟩
  simp [getGpr, getU8, specGpr, hlt, hget, uInt8ToGpr_gprToUInt8, bind, Except.bind]

theorem getLoc_ok {bytes : ByteArray} {pos : Nat} {l : Xv.Loc}
    (hwf : Loc.wf l) (hp : HasPrefixAt bytes pos (specLoc l)) :
    getLoc bytes pos = .ok (l, pos + (specLoc l).length) := by
  cases l with
  | reg r =>
    rcases hp with ⟨hlt, hget, _⟩
    simp [getLoc, getU8, specLoc, hlt, hget, uInt8ToGpr_gprToUInt8, bind, Except.bind]
  | slot i =>
    rcases hp with ⟨hlt, hget, hrest⟩
    have hu : uInt8ToGpr? 0x10 = none := rfl
    have hi64 : i < u64Limit := by simp only [Loc.wf, maxAllocSlots, u64Limit] at hwf ⊢; omega
    have hnotGe : ¬ (i ≥ maxAllocSlots) := by simp only [Loc.wf] at hwf; omega
    simp only [getLoc, getU8, hlt, ↓reduceDIte, hget, bind, Except.bind, hu, beq_self_eq_true, ↓reduceIte]
    rw [getCompactNat_ok hi64 hrest]
    simp only [hnotGe, ↓reduceIte, specLoc, List.length_cons, Except.ok.injEq, Prod.mk.injEq, true_and]
    omega
  | inArg i =>
    rcases hp with ⟨hlt, hget, hrest⟩
    have hu : uInt8ToGpr? 0x11 = none := rfl
    have hne : ((0x11 : UInt8) == 0x10) = false := by decide
    have hi64 : i < u64Limit := by simp only [Loc.wf, maxAllocSlots, u64Limit] at hwf ⊢; omega
    have hnotGe : ¬ (i ≥ maxAllocSlots) := by simp only [Loc.wf] at hwf; omega
    simp only [getLoc, getU8, hlt, ↓reduceDIte, hget, bind, Except.bind, hu, hne,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    rw [getCompactNat_ok hi64 hrest]
    simp only [hnotGe, ↓reduceIte, specLoc, List.length_cons, Except.ok.injEq, Prod.mk.injEq, true_and]
    omega
  | outArg i =>
    rcases hp with ⟨hlt, hget, hrest⟩
    have hu : uInt8ToGpr? 0x12 = none := rfl
    have hne1 : ((0x12 : UInt8) == 0x10) = false := by decide
    have hne2 : ((0x12 : UInt8) == 0x11) = false := by decide
    have hi64 : i < u64Limit := by simp only [Loc.wf, maxAllocSlots, u64Limit] at hwf ⊢; omega
    have hnotGe : ¬ (i ≥ maxAllocSlots) := by simp only [Loc.wf] at hwf; omega
    simp only [getLoc, getU8, hlt, ↓reduceDIte, hget, bind, Except.bind, hu, hne1, hne2,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    rw [getCompactNat_ok hi64 hrest]
    simp only [hnotGe, ↓reduceIte, specLoc, List.length_cons, Except.ok.injEq, Prod.mk.injEq, true_and]
    omega

theorem getEdit_ok {bytes : ByteArray} {pos : Nat} {e : Xv.Alloc.Edit}
    (hwf : Edit.wf e) (hp : HasPrefixAt bytes pos (specEdit e)) :
    getEdit bytes pos = .ok (e, pos + (specEdit e).length) := by
  cases e with
  | move d s =>
    obtain ⟨hd, hs⟩ := hwf
    obtain ⟨hpd, hps⟩ := HasPrefixAt_append.mp hp
    unfold getEdit
    simp only [bind, Except.bind]
    rw [getLoc_ok hd hpd]
    dsimp only
    rw [getLoc_ok hs hps]
    simp [specEdit, Nat.add_assoc]

/-! ## Combinator round-trip lemmas (`Option`, `Pair`, `List`) -/

theorem getOption_ok {α : Type} {getElem : ByteArray → Nat → Except String (α × Nat)}
    {specElem : α → List UInt8} {P : α → Prop}
    (hElem : ∀ {bytes pos x}, P x → HasPrefixAt bytes pos (specElem x) →
      getElem bytes pos = .ok (x, pos + (specElem x).length))
    {bytes : ByteArray} {pos : Nat} {ox : Option α}
    (hwf : ∀ x, ox = some x → P x)
    (hp : HasPrefixAt bytes pos (specOption specElem ox)) :
    getOption getElem bytes pos = .ok (ox, pos + (specOption specElem ox).length) := by
  cases ox with
  | none =>
    rcases hp with ⟨hlt, hget, _⟩
    simp [getOption, getU8, specOption, hlt, hget, bind, Except.bind]
  | some x =>
    rcases hp with ⟨hlt, hget, hrest⟩
    have hne : ((0x01 : UInt8) == 0x00) = false := by decide
    unfold getOption
    simp only [getU8, hlt, ↓reduceDIte, hget, bind, Except.bind, hne,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    rw [hElem (hwf x rfl) hrest]
    simp only [specOption, List.length_cons, Except.ok.injEq, Prod.mk.injEq, true_and]
    omega

theorem getPair_ok {α β : Type}
    {getA : ByteArray → Nat → Except String (α × Nat)}
    {getB : ByteArray → Nat → Except String (β × Nat)}
    {specA : α → List UInt8} {specB : β → List UInt8}
    {PA : α → Prop} {PB : β → Prop}
    (hA : ∀ {bytes pos a}, PA a → HasPrefixAt bytes pos (specA a) →
      getA bytes pos = .ok (a, pos + (specA a).length))
    (hB : ∀ {bytes pos b}, PB b → HasPrefixAt bytes pos (specB b) →
      getB bytes pos = .ok (b, pos + (specB b).length))
    {bytes : ByteArray} {pos : Nat} {p : α × β}
    (hwfA : PA p.1) (hwfB : PB p.2)
    (hp : HasPrefixAt bytes pos (specPair specA specB p)) :
    getPair getA getB bytes pos = .ok (p, pos + (specPair specA specB p).length) := by
  obtain ⟨hpA, hpB⟩ := HasPrefixAt_append.mp hp
  unfold getPair
  simp only [bind, Except.bind]
  rw [hA hwfA hpA]
  dsimp only
  rw [hB hwfB hpB]
  simp [specPair, Nat.add_assoc]

theorem specListBody_length_ge {α : Type} {specElem : α → List UInt8}
    (hpos : ∀ x, 1 ≤ (specElem x).length) (xs : List α) :
    xs.length ≤ (specListBody specElem xs).length := by
  induction xs with
  | nil => simp [specListBody]
  | cons x rest ih =>
    simp only [List.length_cons, specListBody, List.length_append]
    have hx := hpos x
    omega

theorem getListAux_ok {α : Type} {getElem : ByteArray → Nat → Except String (α × Nat)}
    {specElem : α → List UInt8} {P : α → Prop}
    (hElem : ∀ {bytes pos x}, P x → HasPrefixAt bytes pos (specElem x) →
      getElem bytes pos = .ok (x, pos + (specElem x).length))
    {bytes : ByteArray} {pos : Nat} {xs acc : List α}
    (hwf : ∀ x ∈ xs, P x)
    (hp : HasPrefixAt bytes pos (specListBody specElem xs)) :
    getListAux getElem bytes xs.length pos acc =
      .ok (acc.reverse ++ xs, pos + (specListBody specElem xs).length) := by
  induction xs generalizing pos acc with
  | nil =>
    simp [getListAux, specListBody]
  | cons x rest ih =>
    obtain ⟨hpx, hprest⟩ := HasPrefixAt_append.mp hp
    have hPx : P x := hwf x List.mem_cons_self
    have hPrest : ∀ y ∈ rest, P y := fun y hy => hwf y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, getListAux, bind, Except.bind]
    rw [hElem hPx hpx]
    dsimp only
    rw [ih hPrest hprest]
    simp [specListBody, List.append_assoc, Nat.add_assoc]

theorem getListCompact_ok {α : Type} {getElem : ByteArray → Nat → Except String (α × Nat)}
    {specElem : α → List UInt8} {P : α → Prop}
    (hElem : ∀ {bytes pos x}, P x → HasPrefixAt bytes pos (specElem x) →
      getElem bytes pos = .ok (x, pos + (specElem x).length))
    (hpos : ∀ x, 1 ≤ (specElem x).length)
    {bytes : ByteArray} {pos : Nat} {xs : List α}
    (hlen : xs.length < u64Limit)
    (hwf : ∀ x ∈ xs, P x)
    (hp : HasPrefixAt bytes pos (specListCompact specElem xs)) :
    getListCompact getElem bytes pos = .ok (xs, pos + (specListCompact specElem xs).length) := by
  obtain ⟨hplen, hpbody⟩ := HasPrefixAt_append.mp hp
  have hb := hpbody.bounds
  have hge := specListBody_length_ge hpos xs
  have hguard : ¬ (xs.length > bytes.size - (pos + (specCompactNat xs.length).length)) := by omega
  unfold getListCompact
  simp only [bind, Except.bind]
  rw [getCompactNat_ok hlen hplen]
  dsimp only
  simp only [hguard, ↓reduceIte]
  rw [getListAux_ok hElem hwf hpbody]
  simp [specListCompact, Nat.add_assoc]

theorem getListU64_ok {α : Type} {getElem : ByteArray → Nat → Except String (α × Nat)}
    {specElem : α → List UInt8} {P : α → Prop}
    (hElem : ∀ {bytes pos x}, P x → HasPrefixAt bytes pos (specElem x) →
      getElem bytes pos = .ok (x, pos + (specElem x).length))
    (hpos : ∀ x, 1 ≤ (specElem x).length)
    {bytes : ByteArray} {pos : Nat} {xs : List α}
    (hlen : xs.length < u64Limit)
    (hwf : ∀ x ∈ xs, P x)
    (hp : HasPrefixAt bytes pos (specListU64 specElem xs)) :
    getListU64 getElem bytes pos = .ok (xs, pos + (specListU64 specElem xs).length) := by
  obtain ⟨hplen, hpbody⟩ := HasPrefixAt_append.mp hp
  have hb := hpbody.bounds
  have hge := specListBody_length_ge hpos xs
  have htoNat : (UInt64.ofNat xs.length).toNat = xs.length := uint64_toNat_ofNat_lt hlen
  have hlen8 : (natToLEBytes 8 xs.length).length = 8 := natToLEBytes_length 8 xs.length
  rw [hlen8] at hpbody hb
  have hguard : ¬ (xs.length > bytes.size - (pos + 8)) := by omega
  unfold getListU64
  simp only [bind, Except.bind]
  rw [getU64LE_nat_ok hlen hplen]
  dsimp only
  simp only [htoNat, hguard, ↓reduceIte]
  rw [getListAux_ok hElem hwf hpbody]
  simp [specListU64, hlen8, Nat.add_assoc]

/-! ## Non-emptiness of element encodings (for list count guard) -/

private theorem specCompactNat_length_pos (n : Nat) : 1 ≤ (specCompactNat n).length := by
  unfold specCompactNat
  split
  · simp
  · split
    · simp [natToLEBytes_length]
    · split <;> simp [natToLEBytes_length]

private theorem specLoc_length_pos (l : Xv.Loc) : 1 ≤ (specLoc l).length := by
  cases l <;> simp [specLoc]

private theorem specGpr_length_pos (r : X86.GPR) : 1 ≤ (specGpr r).length := by
  simp [specGpr]

private theorem specListCompact_length_pos {α : Type} (specElem : α → List UInt8) (xs : List α) :
    1 ≤ (specListCompact specElem xs).length := by
  simp only [specListCompact, List.length_append]
  have h := specCompactNat_length_pos xs.length
  omega

private theorem specPair_length_pos {α β : Type} {specA : α → List UInt8} {specB : β → List UInt8}
    (hA : ∀ a, 1 ≤ (specA a).length) (p : α × β) :
    1 ≤ (specPair specA specB p).length := by
  simp only [specPair, List.length_append]
  have h := hA p.1
  omega

private theorem specBlockOut_length_pos (b : Xv.Alloc.BlockOut) : 1 ≤ (specBlockOut b).length := by
  simp only [specBlockOut, List.length_append]
  have h := specListCompact_length_pos (specListCompact specLoc) b.locs
  omega

private theorem specFuncRecord_length_pos (r : FuncCertRecord) : 1 ≤ (specFuncRecord r).length := by
  simp only [specFuncRecord, List.length_append, natToLEBytes_length]
  omega

/-! ## Backend record round-trip lemmas -/

theorem getBlockOut_ok {bytes : ByteArray} {pos : Nat} {b : Xv.Alloc.BlockOut}
    (hwf : BlockOut.wf b) (hp : HasPrefixAt bytes pos (specBlockOut b)) :
    getBlockOut bytes pos = .ok (b, pos + (specBlockOut b).length) := by
  rcases hwf with ⟨hl1, hl2, ht1, ht2, he1, he2, hc1, hc2⟩
  unfold specBlockOut at hp
  simp only [List.append_assoc] at hp
  obtain ⟨hplocs, hrest1⟩ := HasPrefixAt_append.mp hp
  obtain ⟨hpterm, hrest2⟩ := HasPrefixAt_append.mp hrest1
  obtain ⟨hpedits, hpcert⟩ := HasPrefixAt_append.mp hrest2
  unfold getBlockOut
  simp only [bind, Except.bind]
  have hlocs : getListCompact (getListCompact getLoc) bytes pos =
      .ok (b.locs, pos + (specListCompact (specListCompact specLoc) b.locs).length) :=
    getListCompact_ok
      (P := fun ls => ls.length < u64Limit ∧ ∀ l ∈ ls, Loc.wf l)
      (fun hls hpls => getListCompact_ok getLoc_ok specLoc_length_pos hls.1 hls.2 hpls)
      (specListCompact_length_pos specLoc) hl1 hl2 hplocs
  have hterm : getListCompact getLoc bytes
        (pos + (specListCompact (specListCompact specLoc) b.locs).length) =
      .ok (b.termLocs,
        pos + (specListCompact (specListCompact specLoc) b.locs).length +
          (specListCompact specLoc b.termLocs).length) :=
    getListCompact_ok getLoc_ok specLoc_length_pos ht1 ht2 hpterm
  have hedits : getListCompact (getPair getCompactNat getEdit) bytes
        (pos + (specListCompact (specListCompact specLoc) b.locs).length +
          (specListCompact specLoc b.termLocs).length) =
      .ok (b.edits,
        pos + (specListCompact (specListCompact specLoc) b.locs).length +
          (specListCompact specLoc b.termLocs).length +
          (specListCompact (specPair specCompactNat specEdit) b.edits).length) :=
    getListCompact_ok
      (P := fun e : Nat × Xv.Alloc.Edit => e.1 < u64Limit ∧ Edit.wf e.2)
      (fun he hpe => getPair_ok getCompactNat_ok getEdit_ok he.1 he.2 hpe)
      (specPair_length_pos specCompactNat_length_pos) he1 he2 hpedits
  have hcert : getListCompact (getPair getLoc (getListCompact getCompactNat)) bytes
        (pos + (specListCompact (specListCompact specLoc) b.locs).length +
          (specListCompact specLoc b.termLocs).length +
          (specListCompact (specPair specCompactNat specEdit) b.edits).length) =
      .ok (b.cert,
        pos + (specListCompact (specListCompact specLoc) b.locs).length +
          (specListCompact specLoc b.termLocs).length +
          (specListCompact (specPair specCompactNat specEdit) b.edits).length +
          (specListCompact (specPair specLoc (specListCompact specCompactNat)) b.cert).length) :=
    getListCompact_ok
      (P := fun c : Xv.Loc × List Lir.VReg => Loc.wf c.1 ∧ c.2.length < u64Limit ∧ ∀ v ∈ c.2, v < u64Limit)
      (fun hc hpc => getPair_ok getLoc_ok
        (PB := fun vs : List Lir.VReg => vs.length < u64Limit ∧ ∀ v ∈ vs, v < u64Limit)
        (fun hvs hpvs => getListCompact_ok getCompactNat_ok specCompactNat_length_pos hvs.1 hvs.2 hpvs)
        hc.1 ⟨hc.2.1, hc.2.2⟩ hpc)
      (specPair_length_pos specLoc_length_pos) hc1 hc2 hpcert
  rw [hlocs]; dsimp only
  rw [hterm]; dsimp only
  rw [hedits]; dsimp only
  rw [hcert]; dsimp only
  simp [specBlockOut, Nat.add_assoc]

theorem getAllocOutput_ok {bytes : ByteArray} {pos : Nat} {o : Xv.Alloc.Output}
    (hwf : AllocOutput.wf o) (hp : HasPrefixAt bytes pos (specAllocOutput o)) :
    getAllocOutput bytes pos = .ok (o, pos + (specAllocOutput o).length) := by
  rcases hwf with ⟨hslots, hblen, hblocks⟩
  obtain ⟨hpslots, hpblocks⟩ := HasPrefixAt_append.mp hp
  have hslots64 : o.numSlots < u64Limit := by
    simp only [maxAllocSlots, u64Limit] at hslots ⊢
    omega
  have hguard : ¬ (o.numSlots > maxAllocSlots) := by omega
  unfold getAllocOutput
  simp only [bind, Except.bind]
  rw [getCompactNat_ok hslots64 hpslots]
  dsimp only
  simp only [hguard, ↓reduceIte]
  rw [getListCompact_ok getBlockOut_ok specBlockOut_length_pos hblen hblocks hpblocks]
  simp [specAllocOutput, Nat.add_assoc]

theorem getFrameLayout_ok {bytes : ByteArray} {pos : Nat} {fl : Xv.Stacking.FrameLayout}
    (hwf : FrameLayout.wf fl) (hp : HasPrefixAt bytes pos (specFrameLayout fl)) :
    getFrameLayout bytes pos = .ok (fl, pos + (specFrameLayout fl).length) := by
  rcases hwf with ⟨hsz, hsl1, hsl2, hsv1, hsv2, hout⟩
  have hsz64 : fl.size < u64Limit := by simp only [maxFrameSize, u64Limit] at hsz ⊢; omega
  have hsl1_64 : fl.slotOff.length < u64Limit := by simp only [maxAllocSlots, u64Limit] at hsl1 ⊢; omega
  have hsl2_64 : ∀ o ∈ fl.slotOff, o < u64Limit := fun o ho => by
    have h := hsl2 o ho; simp only [maxFrameSize, u64Limit] at h ⊢; omega
  have hsv2_64 : ∀ p ∈ fl.saveOff, p.2 < u64Limit := fun p hp => by
    have h := hsv2 p hp; simp only [maxFrameSize, u64Limit] at h ⊢; omega
  have hout64 : fl.outArgs < u64Limit := by simp only [maxAllocSlots, u64Limit] at hout ⊢; omega
  have hnotSz : ¬ (fl.size > maxFrameSize) := by omega
  have hnotSlLen : ¬ (fl.slotOff.length > maxAllocSlots) := by omega
  have hnotSlAny : fl.slotOff.any (· > maxFrameSize) = false := by
    rw [List.any_eq_false]
    intro o ho
    have h := hsl2 o ho
    simp only [decide_eq_true_eq]
    omega
  have hnotSvAny : fl.saveOff.any (fun p => p.2 > maxFrameSize) = false := by
    rw [List.any_eq_false]
    intro p hp
    have h := hsv2 p hp
    simp only [decide_eq_true_eq]
    omega
  have hnotOut : ¬ (fl.outArgs > maxAllocSlots) := by omega
  unfold specFrameLayout at hp
  simp only [List.append_assoc] at hp
  obtain ⟨hpsz, hr1⟩ := HasPrefixAt_append.mp hp
  obtain ⟨hpsl, hr2⟩ := HasPrefixAt_append.mp hr1
  obtain ⟨hpsv, hpout⟩ := HasPrefixAt_append.mp hr2
  unfold getFrameLayout
  simp only [bind, Except.bind]
  rw [getCompactNat_ok hsz64 hpsz]; dsimp only
  simp only [hnotSz, ↓reduceIte]
  rw [getListCompact_ok getCompactNat_ok specCompactNat_length_pos hsl1_64 hsl2_64 hpsl]; dsimp only
  simp only [hnotSlLen, hnotSlAny, Bool.false_eq_true, ↓reduceIte]
  rw [getListCompact_ok
        (P := fun p : X86.GPR × Nat => p.2 < u64Limit)
        (fun hp2 hpp => getPair_ok (PA := fun _ => True) (fun _ hpr => getGpr_ok hpr)
          getCompactNat_ok trivial hp2 hpp)
        (specPair_length_pos specGpr_length_pos) hsv1 hsv2_64 hpsv]; dsimp only
  simp only [hnotSvAny, Bool.false_eq_true, ↓reduceIte]
  rw [getCompactNat_ok hout64 hpout]; dsimp only
  simp [hnotOut, specFrameLayout, Nat.add_assoc]

theorem getFuncRecordBody_ok {bytes : ByteArray} {pos : Nat} {r : FuncCertRecord}
    (hwf : FuncCertRecord.wf r) (hp : HasPrefixAt bytes pos (specFuncRecordBody r)) :
    getFuncRecordBody bytes pos = .ok (r, pos + (specFuncRecordBody r).length) := by
  rcases hwf with ⟨hfid, halloc, hframe, _⟩
  unfold specFuncRecordBody at hp
  simp only [List.append_assoc] at hp
  obtain ⟨hpfid, hr1⟩ := HasPrefixAt_append.mp hp
  obtain ⟨hprbp, hr2⟩ := HasPrefixAt_append.mp hr1
  obtain ⟨hpct, hr3⟩ := HasPrefixAt_append.mp hr2
  obtain ⟨hpalloc, hpframe⟩ := HasPrefixAt_append.mp hr3
  unfold getFuncRecordBody
  simp only [bind, Except.bind]
  rw [getCompactNat_ok hfid hpfid]; dsimp only
  rw [getBool_ok hprbp]; dsimp only
  rw [getBool_ok hpct]; dsimp only
  rw [getOption_ok getAllocOutput_ok halloc hpalloc]; dsimp only
  rw [getOption_ok getFrameLayout_ok hframe hpframe]; dsimp only
  simp [specFuncRecordBody, Nat.add_assoc]

theorem getFuncRecord_ok {bytes : ByteArray} {pos : Nat} {r : FuncCertRecord}
    (hwf : FuncCertRecord.wf r) (hp : HasPrefixAt bytes pos (specFuncRecord r)) :
    getFuncRecord bytes pos = .ok (r, pos + (specFuncRecord r).length) := by
  have hblen : (specFuncRecordBody r).length < u64Limit := hwf.2.2.2
  unfold specFuncRecord at hp
  obtain ⟨hplen, hpbody⟩ := HasPrefixAt_append.mp hp
  have hlen8 : (natToLEBytes 8 (specFuncRecordBody r).length).length = 8 :=
    natToLEBytes_length 8 _
  rw [hlen8] at hpbody
  have htoNat : (UInt64.ofNat (specFuncRecordBody r).length).toNat = (specFuncRecordBody r).length :=
    uint64_toNat_ofNat_lt hblen
  have hb := hpbody.bounds
  have hguard : ¬ (pos + 8 + (specFuncRecordBody r).length > bytes.size) := by omega
  have hpSlice : HasPrefixAt (bytes.extract (pos + 8) (pos + 8 + (specFuncRecordBody r).length)) 0
      (specFuncRecordBody r) := HasPrefixAt_extract hpbody
  unfold getFuncRecord
  simp only [bind, Except.bind]
  rw [getU64LE_nat_ok hblen hplen]; dsimp only
  simp only [htoNat, hguard, ↓reduceIte]
  rw [getFuncRecordBody_ok hwf hpSlice]; dsimp only
  simp [specFuncRecord, hlen8, Nat.add_assoc]

theorem getBody_ok {bytes : ByteArray} {pos : Nat} {bc : BinaryCert}
    (hwf : bc.wf) (hp : HasPrefixAt bytes pos (specBody bc)) :
    getBody bytes pos = .ok (bc, pos + (specBody bc).length) := by
  rcases hwf with ⟨hflen, hfuncs, _, holen, horder, _⟩
  unfold specBody at hp
  simp only [List.append_assoc] at hp
  obtain ⟨hptc, hr1⟩ := HasPrefixAt_append.mp hp
  obtain ⟨hpct, hr2⟩ := HasPrefixAt_append.mp hr1
  obtain ⟨hprbp, hr3⟩ := HasPrefixAt_append.mp hr2
  obtain ⟨hpfuncs, hporder⟩ := HasPrefixAt_append.mp hr3
  unfold getBody
  simp only [bind, Except.bind]
  rw [getTargetClass_ok hptc]; dsimp only
  rw [getBool_ok hpct]; dsimp only
  rw [getBool_ok hprbp]; dsimp only
  rw [getListU64_ok getFuncRecord_ok specFuncRecord_length_pos hflen hfuncs hpfuncs]; dsimp only
  rw [getListCompact_ok
        (P := fun g : List Nat => g.length < u64Limit ∧ ∀ x ∈ g, x < u64Limit)
        (fun hg hpg => getListCompact_ok getCompactNat_ok specCompactNat_length_pos hg.1 hg.2 hpg)
        (specListCompact_length_pos specCompactNat) holen horder hporder]; dsimp only
  simp [specBody, Nat.add_assoc]

/-! ## Top-level round-trip & `ctVerified` preservation theorems -/

/-- **Lossless binary certificate round-trip**: every well-formed `BinaryCert`
encodes to an `E9 09` stream and decodes back identically. -/
theorem decode_encode_binaryCert (bc : BinaryCert) (hwf : bc.wf) :
    decodeBinaryCert (encodeBinaryCert bc) = .ok bc := by
  have htoList : (encodeBinaryCert bc).data.toList = specBinaryCert bc :=
    encodeBinaryCert_toList bc
  have hself : HasPrefixAt (encodeBinaryCert bc) 0 (specBinaryCert bc) := by
    rw [← htoList]
    exact HasPrefixAt_self (encodeBinaryCert bc)
  have hsize : (encodeBinaryCert bc).size = headerSize + (specBody bc).length := by
    rw [byteArray_size_eq, htoList]
    simp [specBinaryCert, headerSize, natToLEBytes_length]
    omega
  unfold specBinaryCert at hself
  simp only [List.append_assoc] at hself
  obtain ⟨hphdr4, hrest1⟩ := HasPrefixAt_append.mp hself
  obtain ⟨hplen, hrest2⟩ := HasPrefixAt_append.mp hrest1
  obtain ⟨hphash, hpbody⟩ := HasPrefixAt_append.mp hrest2
  have hlen4 : ([0xE9, 0x09, 0x01, 0x00] : List UInt8).length = 4 := rfl
  have hlen8a : (natToLEBytes 8 (specBody bc).length).length = 8 := natToLEBytes_length 8 _
  have hlen8b : (natToLEBytes 8 (fnv1aList (specBody bc)).toNat).length = 8 := natToLEBytes_length 8 _
  simp only [Nat.zero_add, hlen4, hlen8a, hlen8b] at hplen hphash hpbody
  rcases hphdr4 with ⟨hb0, hget0, hb1, hget1, hb2, hget2, hb3, hget3, _⟩
  have hblen : (specBody bc).length < u64Limit := hwf.2.2.2.2.2
  have hcons : funcRecordsConsistent bc.allowRbp bc.ctVerified bc.functions = true := hwf.2.2.1
  have hplenToNat : (UInt64.ofNat (specBody bc).length).toNat = (specBody bc).length :=
    uint64_toNat_ofNat_lt hblen
  have hgetLen : getU64LE (encodeBinaryCert bc) 4 = .ok (UInt64.ofNat (specBody bc).length, 12) :=
    getU64LE_nat_ok hblen hplen
  have hgetHash : getU64LE (encodeBinaryCert bc) 12 = .ok (fnv1aList (specBody bc), 20) :=
    getU64LE_ok hphash
  have hhashEq : fnv1aRange (encodeBinaryCert bc) headerSize (UInt64.ofNat (specBody bc).length).toNat =
      fnv1aList (specBody bc) := by
    rw [hplenToNat]
    exact fnv1aRange_eq_fnv1aList (by simpa [headerSize] using hpbody)
  have hbodyOk : getBody (encodeBinaryCert bc) 20 = .ok (bc, 20 + (specBody bc).length) :=
    getBody_ok hwf (by simpa using hpbody)
  have hnotLt2 : ¬ ((encodeBinaryCert bc).size < 2) := by
    simp only [hsize, headerSize]; omega
  have hnotLt4 : ¬ ((encodeBinaryCert bc).size < 4) := by
    simp only [hsize, headerSize]; omega
  have hnotLtHdr : ¬ ((encodeBinaryCert bc).size < headerSize) := by omega
  have hnotLtPay : ¬ ((encodeBinaryCert bc).size < headerSize + (UInt64.ofNat (specBody bc).length).toNat) := by omega
  have hnotGtPay : ¬ ((encodeBinaryCert bc).size > headerSize + (UInt64.ofNat (specBody bc).length).toNat) := by omega
  unfold decodeBinaryCert
  simp only [hnotLt2, hnotLt4, hnotLtHdr, ↓reduceDIte, ↓reduceIte,
    hget0, hget1, hget2, hget3, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    bind, Except.bind, hgetLen, hgetHash, hnotLtPay, hnotGtPay, hhashEq, hbodyOk]
  simp [headerSize, hplenToNat, hcons]

/-- **Constant-time verification metadata preservation**: encoding and decoding
a well-formed `BinaryCert` preserves `ctVerified`, `targetClass`, and every
per-function `ctVerified` bit identically. -/
theorem binaryCert_ct_verified_preserved (bc bc' : BinaryCert) (hwf : bc.wf)
    (hdec : decodeBinaryCert (encodeBinaryCert bc) = .ok bc') :
    bc'.ctVerified = bc.ctVerified ∧
    bc'.targetClass = bc.targetClass ∧
    bc'.functions.map (·.ctVerified) = bc.functions.map (·.ctVerified) := by
  rw [decode_encode_binaryCert bc hwf] at hdec
  cases hdec
  exact ⟨rfl, rfl, rfl⟩

/-! ## Fail-closed negative rejection theorems -/

/-- Any byte stream with a non-`E9 09` magic prefix is rejected fail-closed. -/
theorem decodeBinaryCert_bad_magic (bytes : ByteArray) (hsz : 2 ≤ bytes.size)
    (hbad : bytes.data[0]'(by rw [data_size_eq]; omega) ≠ 0xE9 ∨
            bytes.data[1]'(by rw [data_size_eq]; omega) ≠ 0x09) :
    (decodeBinaryCert bytes).isOk = false := by
  have hnotLt2 : ¬ (bytes.size < 2) := by omega
  have hcond : (bytes.data[0]'(by rw [data_size_eq]; omega) != 0xE9 ||
                bytes.data[1]'(by rw [data_size_eq]; omega) != 0x09) = true := by
    rcases hbad with h0 | h1
    · simp [bne_iff_ne, h0]
    · simp [bne_iff_ne, h1]
  unfold decodeBinaryCert
  simp only [hnotLt2, ↓reduceDIte, hcond, ↓reduceIte]
  rfl

/-- Any byte stream with an unsupported version (≠ `01 00`) is rejected fail-closed. -/
theorem decodeBinaryCert_bad_version (bytes : ByteArray) (hsz : 4 ≤ bytes.size)
    (hbad : bytes.data[2]'(by rw [data_size_eq]; omega) ≠ 0x01 ∨
            bytes.data[3]'(by rw [data_size_eq]; omega) ≠ 0x00) :
    (decodeBinaryCert bytes).isOk = false := by
  have hnotLt2 : ¬ (bytes.size < 2) := by omega
  have hnotLt4 : ¬ (bytes.size < 4) := by omega
  have hcond : (bytes.data[2]'(by rw [data_size_eq]; omega) != 0x01 ||
                bytes.data[3]'(by rw [data_size_eq]; omega) != 0x00) = true := by
    rcases hbad with h2 | h3
    · simp [bne_iff_ne, h2]
    · simp [bne_iff_ne, h3]
  unfold decodeBinaryCert
  simp only [hnotLt2, ↓reduceDIte]
  split
  · rfl
  · simp [Except.isOk, Except.toBool]

/-- Any byte stream shorter than the 20-byte header is rejected fail-closed. -/
theorem decodeBinaryCert_truncated_header (bytes : ByteArray) (hsz : bytes.size < headerSize) :
    (decodeBinaryCert bytes).isOk = false := by
  unfold decodeBinaryCert
  by_cases h2 : bytes.size < 2
  · simp only [h2, ↓reduceDIte]; rfl
  · simp only [h2, ↓reduceDIte]
    split
    · rfl
    · by_cases h4 : bytes.size < 4
      · simp only [h4, ↓reduceDIte]; rfl
      · simp only [h4, ↓reduceDIte]
        split
        · rfl
        · simp [Except.isOk, Except.toBool]

/-- Any byte stream shorter than `headerSize + payloadLen` is rejected fail-closed. -/
theorem decodeBinaryCert_truncated_payload (bytes : ByteArray) (payloadLen : UInt64) (pos1 : Nat)
    (hlen : getU64LE bytes 4 = .ok (payloadLen, pos1))
    (htrunc : bytes.size < headerSize + payloadLen.toNat) :
    (decodeBinaryCert bytes).isOk = false := by
  unfold decodeBinaryCert
  by_cases h2 : bytes.size < 2
  · simp only [h2, ↓reduceDIte]; rfl
  · simp only [h2, ↓reduceDIte]
    split
    · rfl
    · by_cases h4 : bytes.size < 4
      · simp only [h4, ↓reduceDIte]; rfl
      · simp only [h4, ↓reduceDIte]
        split
        · rfl
        · by_cases hhdr : bytes.size < headerSize
          · simp only [hhdr, ↓reduceIte]; rfl
          · simp only [hhdr, ↓reduceIte, bind, Except.bind, hlen]
            cases hhash : getU64LE bytes pos1 with
            | error e => rfl
            | ok p => simp only [htrunc, ↓reduceIte]; rfl

/-- Any byte stream with extra trailing bytes past `headerSize + payloadLen` is rejected fail-closed. -/
theorem decodeBinaryCert_trailing (bytes : ByteArray) (payloadLen : UInt64) (pos1 : Nat)
    (hlen : getU64LE bytes 4 = .ok (payloadLen, pos1))
    (htrail : bytes.size > headerSize + payloadLen.toNat) :
    (decodeBinaryCert bytes).isOk = false := by
  have hnotLt : ¬ (bytes.size < headerSize + payloadLen.toNat) := by omega
  unfold decodeBinaryCert
  by_cases h2 : bytes.size < 2
  · simp only [h2, ↓reduceDIte]; rfl
  · simp only [h2, ↓reduceDIte]
    split
    · rfl
    · by_cases h4 : bytes.size < 4
      · simp only [h4, ↓reduceDIte]; rfl
      · simp only [h4, ↓reduceDIte]
        split
        · rfl
        · by_cases hhdr : bytes.size < headerSize
          · simp only [hhdr, ↓reduceIte]; rfl
          · simp only [hhdr, ↓reduceIte, bind, Except.bind, hlen]
            cases hhash : getU64LE bytes pos1 with
            | error e => rfl
            | ok p => simp only [hnotLt, htrail, ↓reduceIte]; rfl

/-- Any byte stream whose FNV-1a payload checksum disagrees with the header checksum
is rejected fail-closed. -/
theorem decodeBinaryCert_bad_checksum (bytes : ByteArray)
    (payloadLen expectedHash : UInt64) (pos1 pos2 : Nat)
    (hlen : getU64LE bytes 4 = .ok (payloadLen, pos1))
    (hhash : getU64LE bytes pos1 = .ok (expectedHash, pos2))
    (hmismatch : fnv1aRange bytes headerSize payloadLen.toNat ≠ expectedHash) :
    (decodeBinaryCert bytes).isOk = false := by
  have hne : (fnv1aRange bytes headerSize payloadLen.toNat != expectedHash) = true := by
    simp [bne_iff_ne, hmismatch]
  unfold decodeBinaryCert
  by_cases h2 : bytes.size < 2
  · simp only [h2, ↓reduceDIte]; rfl
  · simp only [h2, ↓reduceDIte]
    split
    · rfl
    · by_cases h4 : bytes.size < 4
      · simp only [h4, ↓reduceDIte]; rfl
      · simp only [h4, ↓reduceDIte]
        split
        · rfl
        · by_cases hhdr : bytes.size < headerSize
          · simp only [hhdr, ↓reduceIte]; rfl
          · simp only [hhdr, ↓reduceIte, bind, Except.bind, hlen, hhash]
            by_cases hlt : bytes.size < headerSize + payloadLen.toNat
            · simp only [hlt, ↓reduceIte]; rfl
            · by_cases hgt : bytes.size > headerSize + payloadLen.toNat
              · simp only [hlt, hgt, ↓reduceIte]; rfl
              · simp only [hlt, hgt, hne, ↓reduceIte]; rfl

/-- Any successfully decoded `BinaryCert` satisfies contiguous `funId` numbering and per-record
`allowRbp`/`ctVerified` consistency with the header. -/
theorem decodeBinaryCert_records_consistent {bytes : ByteArray} {bc : BinaryCert}
    (hok : decodeBinaryCert bytes = .ok bc) :
    funcRecordsConsistent bc.allowRbp bc.ctVerified bc.functions = true := by
  unfold decodeBinaryCert at hok
  by_cases h0 : bytes.size < 2
  · simp [h0] at hok
  · simp only [h0, ↓reduceDIte] at hok
    by_cases hmag : (bytes.data[0]'(by rw [data_size_eq]; omega) != 0xE9 ||
                     bytes.data[1]'(by rw [data_size_eq]; omega) != 0x09) = true
    · simp [hmag] at hok
    · simp only [hmag, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h2 : bytes.size < 4
      · simp [h2] at hok
      · simp only [h2, ↓reduceDIte] at hok
        by_cases hver : (bytes.data[2]'(by rw [data_size_eq]; omega) != 0x01 ||
                         bytes.data[3]'(by rw [data_size_eq]; omega) != 0x00) = true
        · simp [hver] at hok
        · simp only [hver, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hhdr : bytes.size < headerSize
          · simp [hhdr] at hok
          · simp only [hhdr, ↓reduceIte, bind, Except.bind] at hok
            cases hlen : getU64LE bytes 4 with
            | error _ => simp [hlen] at hok
            | ok p1 =>
              simp only [hlen] at hok
              cases hhash : getU64LE bytes p1.2 with
              | error _ => simp [hhash] at hok
              | ok p2 =>
                simp only [hhash] at hok
                by_cases hlt : bytes.size < headerSize + p1.1.toNat
                · simp [hlt] at hok
                · simp only [hlt, ↓reduceIte] at hok
                  by_cases hgt : bytes.size > headerSize + p1.1.toNat
                  · simp [hgt] at hok
                  · simp only [hgt, ↓reduceIte] at hok
                    by_cases hck : (fnv1aRange bytes headerSize p1.1.toNat != p2.1) = true
                    · simp [hck] at hok
                    · simp only [hck, Bool.false_eq_true, ↓reduceIte] at hok
                      cases hbody : getBody bytes p2.2 with
                      | error _ => simp [hbody] at hok
                      | ok pb =>
                        simp only [hbody] at hok
                        by_cases hend : (pb.2 != headerSize + p1.1.toNat) = true
                        · simp [hend] at hok
                        · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hok
                          by_cases hcons : (!funcRecordsConsistent pb.1.allowRbp pb.1.ctVerified pb.1.functions) = true
                          · simp [hcons] at hok
                          · simp only [hcons, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
                            subst hok
                            simpa using hcons

private theorem extractBackHalfAux_err_of_mismatch :
    ∀ {recs : List FuncCertRecord} {r : FuncCertRecord},
      r ∈ recs → (r.alloc.isNone ∨ r.frame.isNone) →
      (extractBackHalfAux recs).isOk = false
  | [], _, hr, _ => by cases hr
  | x :: xs, r, hr, hmis => by
    unfold extractBackHalfAux
    simp only [bind, Except.bind]
    rcases List.mem_cons.mp hr with rfl | hrest
    · cases hxs : extractBackHalfAux xs with
      | error _ => rfl
      | ok p =>
        cases ha : r.alloc <;> cases hf : r.frame <;> simp [ha, hf, Except.isOk, Except.toBool] at hmis ⊢
    · have ih := extractBackHalfAux_err_of_mismatch hrest hmis
      cases hxs : extractBackHalfAux xs with
      | error _ => rfl
      | ok p => simp [hxs, Except.isOk, Except.toBool] at ih

/-- `toCertBackHalf` fails closed whenever any function record is missing either `alloc` or `frame`
(preventing silent `filterMap` index misalignment). -/
theorem toCertBackHalf_rejects_mismatch (bc : BinaryCert) (base : Recheck.Cert)
    {r : FuncCertRecord} (hr : r ∈ bc.functions) (hmis : r.alloc.isNone ∨ r.frame.isNone) :
    (bc.toCertBackHalf base).isOk = false := by
  unfold BinaryCert.toCertBackHalf
  split
  · rfl
  · simp only [bind, Except.bind]
    have herr := extractBackHalfAux_err_of_mismatch hr hmis
    cases h : extractBackHalfAux bc.functions with
    | error _ => rfl
    | ok _ => simp [h, Except.isOk, Except.toBool] at herr

end IxCC.Recheck.BinaryCert
