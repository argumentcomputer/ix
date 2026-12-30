import Ix.Cert.ProgramBridge.OuterTiling2FixedRoot

set_option autoImplicit false

/-! # `BLAKE2b-512` coset-factored streaming fixed-root equivalence (`OuterTiling2FixedRootB2b512`)

Proves exact equality between `FixedRootStream.B2b512`'s 16-column slab-streamed, coset-factored
DIF NTT commitments and the unfactored reference `BLAKE2b-512` Merkle tree `fixedRootWithB2b512`
over `FixedKeygen.fixedMats sys T`:

* `fixedRootStreamedWithSalt_eq`: for every `p : StreamPar`, `salt : ByteArray`, and `ColumnsOf`,
  `fixedRootStreamedWithSalt p salt sys logRows col = fixedRootWithB2b512 salt sys T`.
* `fixedRootStreamedB2b512_eq`: empty-salt transparent specialization.
* `fixedRootZkStreamedB2b512_eq`: `lb ∈ {5, 6}`, 16-byte RFC 7693 `salt` specialization.
-/

namespace Ix.Cert.ProgramBridge.B2b512

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.P3.FixedKeygen
open Ix.Cert.ProgramBridge.FixedRootStream
open Ix.Cert.ProgramBridge.FixedRootStream.B2b512

private abbrev B2bDigest := Ix.Crypto.Blake2b512.Digest64

/-- Unfactored reference `BLAKE2b-512` Merkle hasher matching `FixedRootStream.B2b512`. -/
def b2b512Hasher (salt : ByteArray) : MerkleHasher Goldilocks B2bDigest where
  hashRows row := leafHash salt (Hashers.rowBytes row)
  compress a b := nodeCompress salt a b

/-- Unfactored reference `BLAKE2b-512` fixed-trace root with optional RFC 7693 `salt[0..16]`. -/
def fixedRootWithB2b512 {D : Type} (salt : ByteArray) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) : B2bDigest :=
  FixedKeygen.root (b2b512Hasher salt) (fixedMats sys T)

/-- Unfactored reference transparent `BLAKE2b-512` fixed-trace root (empty salt). -/
def fixedRootB2b512 {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks) : B2bDigest :=
  fixedRootWithB2b512 ByteArray.empty sys T

/-- Unfactored reference ZK `BLAKE2b-512` fixed-trace root (16-byte RFC 7693 `salt`). -/
def fixedRootZkB2b512 {D : Type} (salt : ByteArray) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) : B2bDigest :=
  fixedRootWithB2b512 salt sys T

/-! ## 16-Column Slab Streaming Equivalence to `Blake2b512.hashBlocksFrom` -/

private theorem pushBytes_eq_append (bs : ByteArray) (g : Goldilocks) :
    Goldilocks.pushBytes bs g = bs ++ Goldilocks.pushBytes ByteArray.empty g := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [Goldilocks.pushBytes, ByteArray.push, ByteArray.append, Array.toList_push,
    Array.toList_append, List.append_assoc]

private theorem pushBytes_size (bs : ByteArray) (g : Goldilocks) :
    (Goldilocks.pushBytes bs g).size = bs.size + 8 := by
  unfold Goldilocks.pushBytes
  simp only [ByteArray.size_push]

private theorem foldl_pushBytes_append (l : List Goldilocks) (acc : ByteArray) :
    l.foldl Goldilocks.pushBytes acc = acc ++ l.foldl Goldilocks.pushBytes ByteArray.empty := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Goldilocks.pushBytes acc a), ih (Goldilocks.pushBytes ByteArray.empty a),
      pushBytes_eq_append acc a, ByteArray.append_assoc]

private theorem word64_pushBytes_empty (a : Goldilocks) :
    Ix.Crypto.Blake2b512.word64 (Goldilocks.pushBytes ByteArray.empty a) 0 = a.val := by
  have heq : Goldilocks.pushBytes ByteArray.empty a =
      ByteArray.mk #[a.val.toUInt8, (a.val >>> 8).toUInt8, (a.val >>> 16).toUInt8,
        (a.val >>> 24).toUInt8, (a.val >>> 32).toUInt8, (a.val >>> 40).toUInt8,
        (a.val >>> 48).toUInt8, (a.val >>> 56).toUInt8] := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [Goldilocks.pushBytes, ByteArray.push, Array.toList_push]
  rw [heq]
  unfold Ix.Crypto.Blake2b512.word64 Ix.Crypto.Blake2b512.byteOrZero
  have hsz : (ByteArray.mk #[a.val.toUInt8, (a.val >>> 8).toUInt8, (a.val >>> 16).toUInt8,
        (a.val >>> 24).toUInt8, (a.val >>> 32).toUInt8, (a.val >>> 40).toUInt8,
        (a.val >>> 48).toUInt8, (a.val >>> 56).toUInt8]).size = 8 := rfl
  simp only [hsz, show 0 < 8 by omega, show 1 < 8 by omega, show 2 < 8 by omega,
    show 3 < 8 by omega, show 4 < 8 by omega, show 5 < 8 by omega, show 6 < 8 by omega,
    show 7 < 8 by omega, ↓reduceDIte]
  exact word64_from_bytes a.val

private theorem word64_rowBytes_eq (row : Array Goldilocks) (i : Nat) :
    Ix.Crypto.Blake2b512.word64 (Hashers.rowBytes row) (8 * i) = Hashers.wordOrZero row i := by
  have hgo : ∀ (l : List Goldilocks) (k : Nat),
      Ix.Crypto.Blake2b512.word64 (l.foldl Goldilocks.pushBytes ByteArray.empty) (8 * k) =
        if h : k < l.length then (l[k]'h).val else 0 := by
    intro l
    induction l with
    | nil =>
      intro k
      unfold Ix.Crypto.Blake2b512.word64 Ix.Crypto.Blake2b512.byteOrZero
      simp
    | cons a rest ih =>
      intro k
      have hfold : (a :: rest).foldl Goldilocks.pushBytes ByteArray.empty =
          Goldilocks.pushBytes ByteArray.empty a ++ rest.foldl Goldilocks.pushBytes ByteArray.empty := by
        simp only [List.foldl_cons]
        exact foldl_pushBytes_append rest (Goldilocks.pushBytes ByteArray.empty a)
      rw [hfold]
      have ha : (Goldilocks.pushBytes ByteArray.empty a).size = 8 := by
        simpa using pushBytes_size ByteArray.empty a
      cases k with
      | zero =>
        simp only [Nat.mul_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
        have hleft : ∀ j < 8,
            Ix.Crypto.Blake2b512.byteOrZero (Goldilocks.pushBytes ByteArray.empty a ++
              rest.foldl Goldilocks.pushBytes ByteArray.empty) j =
            Ix.Crypto.Blake2b512.byteOrZero (Goldilocks.pushBytes ByteArray.empty a) j := by
          intro j hj
          unfold Ix.Crypto.Blake2b512.byteOrZero
          have h1 : j < (Goldilocks.pushBytes ByteArray.empty a).size := by omega
          have h2 : j < (Goldilocks.pushBytes ByteArray.empty a ++
              rest.foldl Goldilocks.pushBytes ByteArray.empty).size := by
            rw [ByteArray.size_append]; omega
          rw [dif_pos h2, dif_pos h1]
          exact ByteArray.getElem_append_left h1
        have hw : Ix.Crypto.Blake2b512.word64 (Goldilocks.pushBytes ByteArray.empty a ++
              rest.foldl Goldilocks.pushBytes ByteArray.empty) 0 =
            Ix.Crypto.Blake2b512.word64 (Goldilocks.pushBytes ByteArray.empty a) 0 := by
          unfold Ix.Crypto.Blake2b512.word64
          rw [hleft 0 (by omega), hleft 1 (by omega), hleft 2 (by omega), hleft 3 (by omega),
            hleft 4 (by omega), hleft 5 (by omega), hleft 6 (by omega), hleft 7 (by omega)]
        rw [hw, word64_pushBytes_empty]
      | succ k' =>
        have hshift : ∀ j,
            Ix.Crypto.Blake2b512.byteOrZero (Goldilocks.pushBytes ByteArray.empty a ++
              rest.foldl Goldilocks.pushBytes ByteArray.empty) (8 * (k' + 1) + j) =
            Ix.Crypto.Blake2b512.byteOrZero (rest.foldl Goldilocks.pushBytes ByteArray.empty) (8 * k' + j) := by
          intro j
          unfold Ix.Crypto.Blake2b512.byteOrZero
          by_cases h : 8 * k' + j < (rest.foldl Goldilocks.pushBytes ByteArray.empty).size
          · have h' : 8 * (k' + 1) + j < (Goldilocks.pushBytes ByteArray.empty a ++
                rest.foldl Goldilocks.pushBytes ByteArray.empty).size := by
              rw [ByteArray.size_append, ha]; omega
            rw [dif_pos h', dif_pos h, ByteArray.getElem_append_right (by omega)]
            congr 1; omega
          · have h' : ¬ 8 * (k' + 1) + j < (Goldilocks.pushBytes ByteArray.empty a ++
                rest.foldl Goldilocks.pushBytes ByteArray.empty).size := by
              rw [ByteArray.size_append, ha]; omega
            rw [dif_neg h', dif_neg h]
        have hw : Ix.Crypto.Blake2b512.word64 (Goldilocks.pushBytes ByteArray.empty a ++
              rest.foldl Goldilocks.pushBytes ByteArray.empty) (8 * (k' + 1)) =
            Ix.Crypto.Blake2b512.word64 (rest.foldl Goldilocks.pushBytes ByteArray.empty) (8 * k') := by
          unfold Ix.Crypto.Blake2b512.word64
          have h0 := hshift 0; simp only [Nat.add_zero] at h0
          rw [h0, hshift 1, hshift 2, hshift 3, hshift 4, hshift 5, hshift 6, hshift 7]
        rw [hw, ih k']
        simp only [List.length_cons, List.getElem_cons_succ]
        by_cases hk : k' < rest.length
        · have hk' : k' + 1 < rest.length + 1 := by omega
          simp [hk, hk']
        · have hk' : ¬ k' + 1 < rest.length + 1 := by omega
          simp [hk, hk']
  unfold Hashers.rowBytes Hashers.wordOrZero
  have hemp : ByteArray.emptyWithCapacity (8 * row.size) = ByteArray.empty := rfl
  rw [hemp, ← Array.foldl_toList, hgo row.toList i]
  simp [Array.length_toList]

private theorem rowBytes_size (row : Array Goldilocks) :
    (Hashers.rowBytes row).size = 8 * row.size := by
  have hgo : ∀ (l : List Goldilocks) (acc : ByteArray),
      (l.foldl Goldilocks.pushBytes acc).size = acc.size + 8 * l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, ih, pushBytes_size]; omega
  unfold Hashers.rowBytes
  rw [← Array.foldl_toList, hgo]
  have hemp : (ByteArray.emptyWithCapacity (8 * row.size)).size = 0 := rfl
  simp [hemp, Array.length_toList]

private theorem slabRowBlock_eq_bytesBlock (slab : Array ByteArray) (row : Array Goldilocks)
    (slabIdx r : Nat)
    (hslab : ∀ j < 16, getWord (slab.getD j ByteArray.empty) r =
      Hashers.wordOrZero row (16 * slabIdx + j)) :
    slabRowBlock slab r = Ix.Crypto.Blake2b512.bytesBlock (Hashers.rowBytes row) (128 * slabIdx) := by
  unfold slabRowBlock Ix.Crypto.Blake2b512.bytesBlock
  have h : ∀ j < 16, getWord (slab.getD j ByteArray.empty) r =
      Ix.Crypto.Blake2b512.word64 (Hashers.rowBytes row) (128 * slabIdx + 8 * j) := by
    intro j hj
    rw [hslab j hj, ← word64_rowBytes_eq row (16 * slabIdx + j)]
    congr 1; omega
  have h0 := h 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega),
    h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega),
    h 12 (by omega), h 13 (by omega), h 14 (by omega), h 15 (by omega)]

private theorem evalSlabCols_word (parCols : Nat) (twFwd : Array ByteArray) (maxK k lb u : Nat)
    (hk : k ≤ maxK) (h32 : k + lb ≤ 32) (hmax32 : maxK ≤ 32) (q : Nat) (hq : q < 2 ^ lb)
    (hu : u = reverseBitsLen q lb) (g : List (Nat × Nat))
    (col : Nat → Nat → Array Goldilocks) (twInv : Array ByteArray)
    (cs : Array ByteArray) (hcsSz : cs.size = g.length)
    (hcsGet : ∀ i (hi : i < g.length), cs.getD i ByteArray.empty =
      colToCoeffs twInv k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val
        (TwoAdicOps.cosetShift (F := Goldilocks)).val (col (g[i]'hi).1 (g[i]'hi).2))
    (htwInv : twInv = twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK)
    (htwFwd : twFwd = twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK)
    (slabIdx r : Nat) (hr : r < 2 ^ k) (j : Nat) (hj : j < 16) :
    let step := (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val
    getWord ((evalSlabCols parCols twFwd k step cs slabIdx).getD j ByteArray.empty) r =
      Hashers.wordOrZero
        (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))
        (16 * slabIdx + j) := by
  dsimp only
  unfold evalSlabCols
  dsimp only
  rw [parMap_eq]
  have hrowSz : (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
      g (reverseBitsLen (q * 2 ^ k + r) (k + lb))).size = g.length :=
    groupRow_size ..
  by_cases hlt : 16 * slabIdx + j < g.length
  · have hj' : j < min 16 (cs.size - 16 * slabIdx) := by omega
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hj', Option.map_some, Option.getD_some]
    have hcg := hcsGet (16 * slabIdx + j) hlt
    simp only [Array.getD_eq_getD_getElem?] at hcg
    rw [hcg, htwFwd, htwInv]
    have heval := (cosetEvalCol_colToCoeffs_spec maxK k lb hk h32 hmax32
      (col (g[16 * slabIdx + j]'hlt).1 (g[16 * slabIdx + j]'hlt).2) q hq).2 r hr
    rw [← hu] at heval
    simp only [heval, Hashers.wordOrZero, hrowSz, hlt, ↓reduceDIte]
    simp [groupRow, List.getElem?_eq_getElem hlt, entryAt]
  · have hnone : ((List.range (min 16 (cs.size - 16 * slabIdx))).map
        (fun j' => cosetEvalCol twFwd k
          (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val
          (cs.getD (16 * slabIdx + j') ByteArray.empty)))[j]? = none := by
      rw [List.getElem?_eq_none_iff]; simp; omega
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, Hashers.wordOrZero, hrowSz, hlt, ↓reduceDIte]
    rw [show ((List.range (min 16 (cs.size - 16 * slabIdx))).map
        (fun j' => cosetEvalCol twFwd k
          (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val
          (cs[16 * slabIdx + j']?.getD ByteArray.empty)))[j]? = none by
      rw [List.getElem?_eq_none_iff]; simp; omega]
    simp [getWord, LittleEndian.word64, LittleEndian.byteOrZero]

private theorem cosetGroupDigestsLoop_getD (parCols : Nat) (twFwd : Array ByteArray)
    (maxK k lb u : Nat) (hk : k ≤ maxK) (h32 : k + lb ≤ 32) (hmax32 : maxK ≤ 32) (q : Nat) (hq : q < 2 ^ lb)
    (hu : u = reverseBitsLen q lb) (g : List (Nat × Nat))
    (col : Nat → Nat → Array Goldilocks) (twInv : Array ByteArray)
    (cs : Array ByteArray) (hcsSz : cs.size = g.length)
    (hcsGet : ∀ i (hi : i < g.length), cs.getD i ByteArray.empty =
      colToCoeffs twInv k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val
        (TwoAdicOps.cosetShift (F := Goldilocks)).val (col (g[i]'hi).1 (g[i]'hi).2))
    (htwInv : twInv = twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK)
    (htwFwd : twFwd = twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK)
    (hne : 0 < g.length) (r : Nat) (hr : r < 2 ^ k) :
    ∀ (rem slabIdx : Nat) (st : Array RowState64),
      slabIdx + rem = (g.length - 1) / 16 →
      let row := groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
        g (reverseBitsLen (q * 2 ^ k + r) (k + lb))
      let cur := st.getD r default
      (cosetGroupDigestsLoop parCols twFwd k
        (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val
        cs rem slabIdx st).getD r Ix.Crypto.Blake2b512.Digest64.zero =
        let (hPre, tLoPre, tHiPre) :=
          Ix.Crypto.Blake2b512.chainBlocks cur.h
            (fun i => Ix.Crypto.Blake2b512.bytesBlock (Hashers.rowBytes row) (128 * i))
            cur.tLo cur.tHi slabIdx rem
        let finalLen := 8 * (g.length - 16 * (slabIdx + rem))
        let (tLoF, tHiF) := Ix.Crypto.Blake2b512.addCounter tLoPre tHiPre finalLen.toUInt64
        Ix.Crypto.Blake2b512.compress hPre
          (Ix.Crypto.Blake2b512.bytesBlock (Hashers.rowBytes row) (128 * (slabIdx + rem)))
          tLoF tHiF true
  | 0, slabIdx, st, _ => by
    dsimp only
    unfold cosetGroupDigestsLoop finishSlab
    rw [getD_ofFn _ _ _ hr]
    have hblk := slabRowBlock_eq_bytesBlock _ _ slabIdx r
      (evalSlabCols_word parCols twFwd maxK k lb u hk h32 hmax32 q hq hu g col twInv cs hcsSz hcsGet
        htwInv htwFwd slabIdx r hr)
    rw [hblk, hcsSz]
    rfl
  | rem + 1, slabIdx, st, hsum => by
    dsimp only
    unfold cosetGroupDigestsLoop
    let slab := evalSlabCols parCols twFwd k
      (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val cs slabIdx
    let st' := absorbSlab (2 ^ k) slab st
    have ih := cosetGroupDigestsLoop_getD parCols twFwd maxK k lb u hk h32 hmax32 q hq hu g col twInv
      cs hcsSz hcsGet htwInv htwFwd hne r hr rem (slabIdx + 1) st' (by omega)
    dsimp only at ih
    have hcur : st'.getD r default =
        let cur := st.getD r default
        let (tLo, tHi) := Ix.Crypto.Blake2b512.addCounter cur.tLo cur.tHi 128
        ⟨Ix.Crypto.Blake2b512.compress cur.h
          (Ix.Crypto.Blake2b512.bytesBlock (Hashers.rowBytes
            (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
              g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))) (128 * slabIdx))
          tLo tHi false, tLo, tHi⟩ := by
      unfold st' absorbSlab
      rw [getD_ofFn _ _ _ hr]
      have hblk := slabRowBlock_eq_bytesBlock _ _ slabIdx r
        (evalSlabCols_word parCols twFwd maxK k lb u hk h32 hmax32 q hq hu g col twInv cs hcsSz hcsGet
          htwInv htwFwd slabIdx r hr)
      rw [hblk]
    rw [ih, hcur]
    simp only [Ix.Crypto.Blake2b512.chainBlocks, show slabIdx + 1 + rem = slabIdx + (rem + 1) by omega]

private theorem cosetGroupDigests_getD_b2b (p : StreamPar) (salt : ByteArray)
    (twFwd : Array ByteArray) (maxK k lb u : Nat) (hk : k ≤ maxK) (h32 : k + lb ≤ 32)
    (hmax32 : maxK ≤ 32) (q : Nat) (hq : q < 2 ^ lb) (hu : u = reverseBitsLen q lb)
    (g : List (Nat × Nat))
    (col : Nat → Nat → Array Goldilocks) (twInv : Array ByteArray)
    (cs : Array ByteArray) (hcsSz : cs.size = g.length)
    (hcsGet : ∀ i (hi : i < g.length), cs.getD i ByteArray.empty =
      colToCoeffs twInv k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val
        (TwoAdicOps.cosetShift (F := Goldilocks)).val (col (g[i]'hi).1 (g[i]'hi).2))
    (htwInv : twInv = twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK)
    (htwFwd : twFwd = twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK)
    (r : Nat) (hr : r < 2 ^ k) :
    (FixedRootStream.B2b512.cosetGroupDigests p salt twFwd k lb u cs).getD r
        Ix.Crypto.Blake2b512.Digest64.zero =
      leafHash salt (Hashers.rowBytes
        (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))) := by
  unfold FixedRootStream.B2b512.cosetGroupDigests leafHash
    Ix.Crypto.Blake2b512.hashWithInit Ix.Crypto.Blake2b512.hashBlocksFrom
  set row := groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
    g (reverseBitsLen (q * 2 ^ k + r) (k + lb))
  have hrowSz : (Hashers.rowBytes row).size = 8 * g.length := by
    rw [rowBytes_size, groupRow_size]
  by_cases hemp : cs.isEmpty = true
  · have hlen0 : g.length = 0 := by
      have : cs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hemp
      omega
    have hgnil : g = [] := List.eq_nil_of_length_eq_zero hlen0
    simp [hemp, hr, hrowSz, hgnil]
  · have hne : 0 < g.length := by
      have : cs.size ≠ 0 := by simpa [Array.isEmpty_iff_size_eq_zero] using hemp
      omega
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hnum : (cs.size + 15) / 16 - 1 = (g.length - 1) / 16 := by rw [hcsSz]; omega
    have hnum' : (8 * g.length - 1) / 128 = (g.length - 1) / 16 := by omega
    have hfin : 8 * g.length - 128 * ((g.length - 1) / 16) =
        8 * (g.length - 16 * ((g.length - 1) / 16)) := by omega
    have hloop := cosetGroupDigestsLoop_getD p.cols twFwd maxK k lb u hk h32 hmax32 q hq hu g col twInv
      cs hcsSz hcsGet htwInv htwFwd hne r hr ((g.length - 1) / 16) 0
      (Array.replicate (2 ^ k) ⟨leafInitState salt, 0, 0⟩) (by omega)
    dsimp only at hloop
    have hst0 : (Array.replicate (2 ^ k) (⟨leafInitState salt, 0, 0⟩ : RowState64)).getD r default =
        ⟨leafInitState salt, 0, 0⟩ := by
      simp [Array.getD_eq_getD_getElem?, hr]
    rw [hst0, Nat.zero_add] at hloop
    rw [hnum, hloop, hrowSz]
    rw [if_neg (by omega), hnum', hfin]

private theorem foldLevelRoot_eq_nodeFrom (H : MerkleHasher Goldilocks B2bDigest)
    (salt : ByteArray) (ms : List (RowsMatrix Goldilocks))
    (subLvls : Array (Option (Array B2bDigest))) (lb maxK q : Nat)
    (hcomp : H.compress = nodeCompress salt)
    (hhas : ∀ d ≤ maxK, lvlHas subLvls d = ms.any fun M => decide (M.logHeight = d + lb))
    (hget : ∀ d ≤ maxK, ∀ r < 2 ^ d, lvlHas subLvls d = true →
      lvlGet subLvls d r = H.hashRows (FixedKeygen.Tree.groupAt ms (d + lb) (q * 2 ^ d + r)).toArray)
    (hmax : lvlHas subLvls maxK = true) :
    ∀ (dist d r : Nat), d + dist = maxK → r < 2 ^ d →
      foldLevelRoot salt subLvls dist d r =
        FixedKeygen.Tree.nodeFrom H ms dist (d + lb) (q * 2 ^ d + r)
  | 0, d, r, hd, hr => by
    rw [Nat.add_zero] at hd; subst hd
    unfold foldLevelRoot FixedKeygen.Tree.nodeFrom
    cases hs : subLvls.getD d none with
    | none => simp [lvlHas, hs] at hmax
    | some ds =>
      have hg := hget d le_rfl r hr hmax
      simp only [lvlGet, hs, Option.getD_some] at hg
      exact hg
  | dist + 1, d, r, hd, hr => by
    have hdle : d ≤ maxK := by omega
    have eL : 2 * (q * 2 ^ d + r) = q * 2 ^ (d + 1) + 2 * r := by rw [Nat.pow_succ]; ring
    have eR : 2 * (q * 2 ^ d + r) + 1 = q * 2 ^ (d + 1) + (2 * r + 1) := by rw [Nat.pow_succ]; ring
    have hL := foldLevelRoot_eq_nodeFrom H salt ms subLvls lb maxK q hcomp hhas hget hmax
      dist (d + 1) (2 * r) (by omega) (by rw [Nat.pow_succ]; omega)
    have hR := foldLevelRoot_eq_nodeFrom H salt ms subLvls lb maxK q hcomp hhas hget hmax
      dist (d + 1) (2 * r + 1) (by omega) (by rw [Nat.pow_succ]; omega)
    unfold foldLevelRoot FixedKeygen.Tree.nodeFrom FixedKeygen.Tree.injectAt
    rw [show d + lb + 1 = (d + 1) + lb by omega, eR, eL, hL, hR, hcomp, ← hhas d hdle]
    cases hs : subLvls.getD d none with
    | none => simp [lvlHas, hs]
    | some ds =>
      have hh : lvlHas subLvls d = true := by simp [lvlHas, hs]
      have hg := hget d hdle r hr hh
      have hds : lvlGet subLvls d r = ds.getD r Ix.Crypto.Blake2b512.Digest64.zero := by
        simp [lvlGet, hs]; rfl
      rw [hds] at hg
      rw [hh]
      simp only [↓reduceIte, hg]

private theorem foldTopTreeB2b_eq_nodeFrom (H : MerkleHasher Goldilocks B2bDigest)
    (salt : ByteArray) (ms : List (RowsMatrix Goldilocks))
    (roots : Array B2bDigest) (lb maxK : Nat)
    (hcomp : H.compress = nodeCompress salt)
    (hno : ∀ h < lb, (ms.any fun M => decide (M.logHeight = h)) = false)
    (hroots : ∀ q < 2 ^ lb, roots.getD q Ix.Crypto.Blake2b512.Digest64.zero =
      FixedKeygen.Tree.nodeFrom H ms maxK lb q) :
    ∀ (dist h j : Nat), dist + h = lb → j < 2 ^ h →
      foldTopTreeB2b salt roots dist j =
        FixedKeygen.Tree.nodeFrom H ms (maxK + dist) h j
  | 0, h, j, hd, hj => by
    rw [Nat.zero_add] at hd; subst hd
    simpa [foldTopTreeB2b] using hroots j hj
  | dist + 1, h, j, hd, hj => by
    have hL := foldTopTreeB2b_eq_nodeFrom H salt ms roots lb maxK hcomp hno hroots
      dist (h + 1) (2 * j) (by omega) (by rw [Nat.pow_succ]; omega)
    have hR := foldTopTreeB2b_eq_nodeFrom H salt ms roots lb maxK hcomp hno hroots
      dist (h + 1) (2 * j + 1) (by omega) (by rw [Nat.pow_succ]; omega)
    unfold foldTopTreeB2b
    rw [show maxK + (dist + 1) = (maxK + dist) + 1 by omega]
    unfold FixedKeygen.Tree.nodeFrom FixedKeygen.Tree.injectAt
    rw [hL, hR, hno h (by omega), hcomp]
    rfl

/-! ## Public Equivalence Theorems -/

private theorem maxLogHeight_spec_of_nonempty :
    ∀ {ds : List Dimensions}, ds ≠ [] →
      (∀ d ∈ ds, d.logHeight ≤ maxLogHeight ds) ∧
      ∃ d ∈ ds, d.logHeight = maxLogHeight ds
  | [], h => absurd rfl h
  | [d], _ => ⟨fun x hx => by simp at hx; subst hx; simp [maxLogHeight],
      ⟨d, List.mem_cons_self .., by simp [maxLogHeight]⟩⟩
  | d1 :: d2 :: ds, _ => by
    have ih := maxLogHeight_spec_of_nonempty (ds := d2 :: ds) (by simp)
    have hfold : maxLogHeight (d1 :: d2 :: ds) = max d1.logHeight (maxLogHeight (d2 :: ds)) := rfl
    rw [hfold]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih.1 x hmem) (Nat.le_max_right ..)
    · by_cases hle : d1.logHeight ≤ maxLogHeight (d2 :: ds)
      · obtain ⟨d, hd, heq⟩ := ih.2
        exact ⟨d, List.mem_cons_of_mem _ hd, by omega⟩
      · exact ⟨d1, List.mem_cons_self .., by omega⟩

/-- **General `BLAKE2b-512` streamed fixed-root equivalence** (arbitrary `StreamPar`, `salt`,
and `logBlowup`). -/
theorem fixedRootStreamedWithSalt_eq {D : Type} (p : StreamPar) (salt : ByteArray)
    {sys : System Goldilocks D} {T : FixedTrace Goldilocks}
    {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
    (hc : ColumnsOf sys T logRows col) :
    fixedRootStreamedWithSalt p salt sys logRows col = fixedRootWithB2b512 salt sys T := by
  have hdims : dims (fixedMats sys T) = heightDims sys logRows :=
    dims_fixedMats_aux hc _ (fun _ hci => List.mem_range.mp hci)
  have hany : ∀ h, ((fixedMats sys T).any fun M => decide (M.logHeight = h)) =
      (List.range sys.circuits.size).any (inGroup sys logRows h) :=
    fun h => any_fixedMats_aux hc h _ (fun _ hci => List.mem_range.mp hci)
  unfold fixedRootStreamedWithSalt fixedRootWithB2b512 FixedKeygen.root
  rw [hdims]
  cases ha : (List.range sys.circuits.size).any (fun ci => !(sys.preprocessedIndices.getD ci none).isNone)
  · simp only [Bool.not_false, ↓reduceIte]
    have hnone : ∀ ci < sys.circuits.size, (sys.preprocessedIndices.getD ci none).isNone = true := by
      intro ci hci
      have h := List.any_eq_false.mp ha ci (List.mem_range.mpr hci)
      cases hpre : (sys.preprocessedIndices.getD ci none).isNone
      · rw [hpre] at h; exact absurd h (by decide)
      · rfl
    have hdm : heightDims sys logRows = [] := by
      unfold heightDims; rw [List.filterMap_eq_nil_iff]
      intro ci hci
      rw [hnone ci (List.mem_range.mp hci)]; rfl
    have hfm : fixedMats sys T = [] := by
      unfold fixedMats; rw [List.filterMap_eq_nil_iff]
      intro ci hci
      rw [hnone ci (List.mem_range.mp hci)]; rfl
    rw [hdm, hfm]; rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set lb := sys.fri.logBlowup
    set maxH := maxLogHeight (heightDims sys logRows)
    set maxK := maxH - lb
    have hneDims : heightDims sys logRows ≠ [] := by
      obtain ⟨ci, hci, hpre⟩ := List.any_eq_true.mp ha
      intro hemp
      have hfm := (List.filterMap_eq_nil_iff.mp hemp) ci hci
      cases hpr : (sys.preprocessedIndices.getD ci none).isNone
      · rw [hpr] at hfm; simp at hfm
      · rw [hpr] at hpre; simp at hpre
    obtain ⟨_, ⟨dMax, hdMaxMem, hdMaxEq⟩⟩ := maxLogHeight_spec_of_nonempty hneDims
    have hdMaxInfo : ∃ ci < sys.circuits.size,
        (sys.preprocessedIndices.getD ci none).isNone = false ∧ logRows ci + lb = maxH := by
      unfold heightDims at hdMaxMem
      obtain ⟨ci, hci, hsome⟩ := List.mem_filterMap.mp hdMaxMem
      cases hpr : (sys.preprocessedIndices.getD ci none).isNone
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
        exact ⟨ci, List.mem_range.mp hci, hpr, by dsimp only [maxH, lb]; rw [← hdMaxEq, ← hsome]⟩
      · rw [hpr] at hsome; simp at hsome
    obtain ⟨ciMax, hciMax, hpreMax, hlogMax⟩ := hdMaxInfo
    have hlbLeMaxH : lb ≤ maxH := by omega
    have hmaxKAdd : maxK + lb = maxH := by omega
    have hmaxH32 : maxH ≤ 32 := by
      have hta := hc.twoAdic ciMax hciMax hpreMax
      rw [hc.log ciMax hciMax] at hlogMax
      have h2a : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
      omega
    have hanyMax : (List.range sys.circuits.size).any (inGroup sys logRows (maxK + lb)) = true := by
      rw [List.any_eq_true]
      exact ⟨ciMax, List.mem_range.mpr hciMax, by
        rw [inGroup_of_not_isNone hpreMax, hmaxKAdd, hlogMax]; exact decide_eq_true rfl⟩
    have hnoLow : ∀ h < lb, ((fixedMats sys T).any fun M => decide (M.logHeight = h)) = false := by
      intro h hh
      rw [hany h, List.any_eq_false]
      intro ci _
      unfold inGroup
      have hne : ¬ (logRows ci + sys.fri.logBlowup = h) := by dsimp only [lb] at hh; omega
      simp [hne]
    set coeffGroups := fixedCoeffGroups p sys logRows col lb maxK
    set twFwd := twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK
    set twInv := twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK
    have hcgSpec : ∀ k ≤ maxK,
        coeffGroups.getD k none =
          if (List.range sys.circuits.size).any (inGroup sys logRows (k + lb)) then
            some ((groupCols sys logRows (k + lb)).map fun qc =>
              colToCoeffs twInv k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val
                (TwoAdicOps.cosetShift (F := Goldilocks)).val (col qc.1 qc.2)).toArray
          else none := by
      intro k hk
      unfold coeffGroups fixedCoeffGroups; dsimp only
      rw [getD_ofFn _ _ _ (by omega)]
      simp only [parMap_eq]; rfl
    have hsub : ∀ q < 2 ^ lb,
        ((FixedRootStream.parMap p.cosets (fun q => FixedRootStream.B2b512.cosetSubtreeRoot p salt lb maxK twFwd coeffGroups q)
          (List.range (2 ^ lb))).toArray).getD q Ix.Crypto.Blake2b512.Digest64.zero =
          FixedKeygen.Tree.nodeFrom (b2b512Hasher salt) (fixedMats sys T) maxK lb q := by
      intro q hq
      rw [parMap_eq]
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_range hq, Option.map_some, Option.getD_some]
      unfold FixedRootStream.B2b512.cosetSubtreeRoot; dsimp only
      set u := reverseBitsLen q lb
      set subLvls : Array (Option (Array B2bDigest)) := Array.ofFn (n := maxK + 1) fun k =>
        match coeffGroups.getD k.val none with
        | none => none
        | some coeffs => some (FixedRootStream.B2b512.cosetGroupDigests p salt twFwd k.val lb u coeffs)
      have hhasSub : ∀ d ≤ maxK, lvlHas subLvls d =
          (fixedMats sys T).any fun M => decide (M.logHeight = d + lb) := by
        intro d hd
        rw [hany (d + lb)]
        unfold lvlHas subLvls
        rw [getD_ofFn _ _ _ (by omega), hcgSpec d hd]
        cases (List.range sys.circuits.size).any (inGroup sys logRows (d + lb)) <;> rfl
      have hmaxHas : lvlHas subLvls maxK = true := by
        rw [hhasSub maxK le_rfl, hany (maxK + lb)]; exact hanyMax
      have hgetSub : ∀ d ≤ maxK, ∀ r < 2 ^ d, lvlHas subLvls d = true →
          lvlGet subLvls d r = (b2b512Hasher salt).hashRows
            (FixedKeygen.Tree.groupAt (fixedMats sys T) (d + lb) (q * 2 ^ d + r)).toArray := by
        intro d hd r hr hh
        have hg : (List.range sys.circuits.size).any (inGroup sys logRows (d + lb)) = true := by
          rw [hhasSub d hd, hany (d + lb)] at hh; exact hh
        unfold lvlGet subLvls
        rw [getD_ofFn _ _ _ (by omega), hcgSpec d hd]
        simp only [hg, ↓reduceIte, Option.getD_some]
        set g := groupCols sys logRows (d + lb)
        set cs := (g.map fun qc =>
          colToCoeffs twInv d ((fieldOfNat (2 ^ d) : Goldilocks)⁻¹).val
            (TwoAdicOps.cosetShift (F := Goldilocks)).val (col qc.1 qc.2)).toArray
        have hcsSz : cs.size = g.length := by simp [cs]
        have hcsGet : ∀ i (hi : i < g.length), cs.getD i ByteArray.empty =
            colToCoeffs twInv d ((fieldOfNat (2 ^ d) : Goldilocks)⁻¹).val
              (TwoAdicOps.cosetShift (F := Goldilocks)).val (col (g[i]'hi).1 (g[i]'hi).2) := by
          intro i hi
          simp [cs, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
            List.getElem?_eq_getElem hi]
        change (FixedRootStream.B2b512.cosetGroupDigests p salt twFwd d lb u cs).getD r
            Ix.Crypto.Blake2b512.Digest64.zero = _
        rw [cosetGroupDigests_getD_b2b p salt twFwd maxK d lb u hd (by omega) (by omega) q hq rfl g col twInv
          cs hcsSz hcsGet rfl rfl r hr]
        rw [groupAt_fixedMats 0 hc (d + lb) (q * 2 ^ d + r), Nat.add_sub_cancel]
        rfl
      have hres := foldLevelRoot_eq_nodeFrom (b2b512Hasher salt) salt (fixedMats sys T) subLvls lb maxK q
        rfl hhasSub hgetSub hmaxHas maxK 0 0 (Nat.zero_add _) (by decide)
      rw [Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hres
      exact hres
    have htop := foldTopTreeB2b_eq_nodeFrom (b2b512Hasher salt) salt (fixedMats sys T) _ lb maxK
      rfl hnoLow hsub lb 0 0 (Nat.add_zero _) (by decide)
    rw [hmaxKAdd] at htop
    exact htop

/-- **Transparent `BLAKE2b-512` streamed fixed-root equivalence** (empty salt). -/
theorem fixedRootStreamedB2b512_eq {D : Type} (p : StreamPar) {sys : System Goldilocks D}
    {T : FixedTrace Goldilocks} {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
    (hc : ColumnsOf sys T logRows col) :
    fixedRootStreamedB2b512 p sys logRows col = fixedRootB2b512 sys T :=
  fixedRootStreamedWithSalt_eq p ByteArray.empty hc

/-- **ZK `BLAKE2b-512` streamed fixed-root equivalence (`lb ∈ {5, 6}`, 16-byte RFC 7693 `salt`).** -/
theorem fixedRootZkStreamedB2b512_eq {D : Type} (p : StreamPar) (salt : ByteArray)
    {sys : System Goldilocks D} {T : FixedTrace Goldilocks}
    {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
    (hc : ColumnsOf sys T logRows col)
    {d : B2bDigest} (hok : fixedRootZkStreamedB2b512 p salt sys logRows col = .ok d) :
    (sys.fri.logBlowup = 5 ∨ sys.fri.logBlowup = 6) ∧ salt.size = 16 ∧
      d = fixedRootZkB2b512 salt sys T := by
  obtain ⟨hlb, hs, hd⟩ := (fixedRootZkStreamedB2b512_ok_iff p salt sys logRows col d).mp hok
  exact ⟨hlb, hs, hd.trans (fixedRootStreamedWithSalt_eq p salt hc)⟩

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.ProgramBridge.B2b512.fixedRootStreamedWithSalt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootStreamedWithSalt_eq

/-- info: 'Ix.Cert.ProgramBridge.B2b512.fixedRootStreamedB2b512_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootStreamedB2b512_eq

/-- info: 'Ix.Cert.ProgramBridge.B2b512.fixedRootZkStreamedB2b512_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootZkStreamedB2b512_eq

end Ix.Cert.ProgramBridge.B2b512
