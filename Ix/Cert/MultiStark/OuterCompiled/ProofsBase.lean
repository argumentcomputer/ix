import Ix.Cert.MultiStark.OuterCompiled.Defs

/-! # Compiled Outer Verifier Base Proofs (`Ix.Cert.MultiStark.OuterCompiled.ProofsBase`)

Exact equivalence lemmas for structural-recursion arithmetic and byte helpers, `F32`/`E32`
field arithmetic, pure-`UInt32` BLAKE3 hashing, `v6` single-proof challenger operations, and
the conversion embeddings (`ofG`, `ofE`, `ofKey`, `ofSystem`, `ofProof`, etc.). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

section Proofs

/-! ### 10.1 Basic Arithmetic, `ByteArray`, and `Array` Helpers -/

private theorem natLog2Fuel_eq : ∀ (fuel x acc : Nat), x < 2 ^ fuel →
    natLog2Fuel fuel x acc = Nat.log2 x + acc
  | 0, x, acc, hx => by
    have hx0 : x = 0 := by omega
    subst hx0
    have h0 : Nat.log2 0 = 0 := by decide
    simp [natLog2Fuel, h0]
  | fuel + 1, x, acc, hx => by
    unfold natLog2Fuel
    by_cases hle : x ≤ 1
    · simp only [hle, ↓reduceIte]
      have hlog : Nat.log2 x = 0 := by
        cases x with
        | zero => decide
        | succ n =>
          have hn : n = 0 := by omega
          subst hn; decide
      omega
    · simp only [hle, ↓reduceIte]
      have hge : 2 ≤ x := by omega
      have hlt : x / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
        omega
      rw [natLog2Fuel_eq fuel (x / 2) (acc + 1) hlt]
      have hxlog : x.log2 = (x / 2).log2 + 1 := by
        rw [Nat.log2_def]; simp only [hge, ↓reduceIte]
      omega

theorem natLog2_eq {n : Nat} (hn : n < 2 ^ 64) : natLog2 n = Nat.log2 n := by
  unfold natLog2
  rw [natLog2Fuel_eq 64 n 0 hn, Nat.add_zero]

private theorem two_pow_unique {a b n : Nat} (ha1 : n ≤ 2 ^ a) (ha2 : 2 ^ a < 2 * n)
    (hb1 : n ≤ 2 ^ b) (hb2 : 2 ^ b < 2 * n) : 2 ^ a = 2 ^ b := by
  by_cases h : a = b
  · rw [h]
  · exfalso
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hlt
      rw [Nat.pow_succ] at this; omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hgt
      rw [Nat.pow_succ] at this; omega

private theorem nextPow2Fuel_spec :
    ∀ (fuel n k : Nat),
      n ≤ 2 ^ k * 2 ^ fuel →
      (k = 0 ∨ 2 ^ (k - 1) < n) →
      ∃ m, nextPow2Fuel fuel n (2 ^ k) = 2 ^ m ∧ n ≤ 2 ^ m ∧ (m = 0 ∨ 2 ^ (m - 1) < n)
  | 0, n, k, hle, hprev => by
    simp only [Nat.pow_zero, Nat.mul_one] at hle
    exact ⟨k, rfl, hle, hprev⟩
  | fuel + 1, n, k, hle, hprev => by
    unfold nextPow2Fuel
    by_cases hnk : n ≤ 2 ^ k
    · simp only [hnk, ↓reduceIte]
      exact ⟨k, rfl, hnk, hprev⟩
    · simp only [hnk, ↓reduceIte]
      have hpow : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
      rw [hpow]
      have hle' : n ≤ 2 ^ (k + 1) * 2 ^ fuel := by
        rw [Nat.pow_succ, ← Nat.mul_assoc] at hle
        rw [Nat.pow_succ]
        have : 2 ^ k * 2 ^ fuel * 2 = 2 ^ k * 2 * 2 ^ fuel := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ fuel) 2, ← Nat.mul_assoc]
        omega
      exact nextPow2Fuel_spec fuel n (k + 1) hle' (Or.inr (by simpa using Nat.lt_of_not_ge hnk))

theorem nextPow2_eq {n : Nat} (hn : n ≤ 2 ^ 64) : nextPow2 n = Nat.nextPowerOfTwo n := by
  by_cases hn0 : n ≤ 1
  · cases n with
    | zero =>
      have h1 : nextPow2 0 = 1 := rfl
      have hle : Nat.nextPowerOfTwo 0 ≤ 1 := Nat.nextPowerOfTwo_le (by omega) ⟨0, rfl⟩
      obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo 0
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      have h1 : nextPow2 1 = 1 := rfl
      have h2 : Nat.nextPowerOfTwo 1 = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
      rw [h1, h2]
  · have hpos : 1 < n := by omega
    obtain ⟨m, hmEq, hmLe, hmPrev⟩ :=
      nextPow2Fuel_spec 64 n 0 (by simpa using hn) (Or.inl rfl)
    have hnpEq : nextPow2 n = 2 ^ m := hmEq
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hmLe; omega
    have hmLt : 2 ^ m < 2 * n := by
      rcases hmPrev with rfl | hlt
      · exact absurd rfl hm0
      · have : m = (m - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
    obtain ⟨j, hjEq⟩ := Nat.isPowerOfTwo_nextPowerOfTwo n
    have hjLe : n ≤ 2 ^ j := hjEq ▸ Nat.le_nextPowerOfTwo n
    have hjLeM : 2 ^ j ≤ 2 ^ m := hjEq ▸ Nat.nextPowerOfTwo_le hmLe ⟨m, rfl⟩
    have hjLt : 2 ^ j < 2 * n := by omega
    rw [hnpEq, hjEq]
    exact two_pow_unique hmLe hmLt hjLe hjLt

private theorem appendBytesLoop_data (b : ByteArray) :
    ∀ (rem i : Nat) (acc : ByteArray), i + rem ≤ b.size →
      (appendBytesLoop b i rem acc).data.toList = acc.data.toList ++ (b.data.toList.drop i).take rem
  | 0, _, acc, _ => by simp [appendBytesLoop]
  | rem + 1, i, acc, h => by
    unfold appendBytesLoop
    have hi : i < b.data.size := by simp only [ByteArray.size] at h; omega
    have hiL : i < b.data.toList.length := by simpa using hi
    rw [appendBytesLoop_data b rem (i + 1) _ (by omega)]
    rw [List.drop_eq_getElem_cons hiL, List.take_succ_cons]
    simp only [ByteArray.push, Array.toList_push, Array.getD, hi, ↓reduceDIte,
      Array.getElem_toList, List.append_assoc, List.singleton_append]
    rfl

private theorem appendBytes_eq (a b : ByteArray) : appendBytes a b = a ++ b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  unfold appendBytes
  have h1 := appendBytesLoop_data b b.size 0 a (by omega)
  have hsz : b.size = b.data.toList.length := Array.length_toList.symm
  rw [List.drop_zero, hsz, List.take_length] at h1
  rw [ByteArray.toList_data_append, hsz]
  exact h1

theorem listGetDNat_eq : ∀ (xs : List Nat) (i d : Nat), listGetDNat xs i d = xs.getD i d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, d => listGetDNat_eq xs n d

theorem listGetDMatShapes_eq :
    ∀ (xs : List (List MatrixShape)) (i : Nat) (d : List MatrixShape),
      listGetDMatShapes xs i d = xs.getD i d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, d => listGetDMatShapes_eq xs n d

theorem listGetDE32Arr_eq :
    ∀ (xs : List (Array E32)) (i : Nat) (d : Array E32),
      listGetDE32Arr xs i d = xs.getD i d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, d => listGetDE32Arr_eq xs n d

private theorem arrayToListRev_aux {α : Type} (loop : Array α → Nat → List α → List α)
    (h0 : ∀ xs acc, loop xs 0 acc = acc)
    (hs : ∀ xs rem acc, loop xs (rem + 1) acc =
      if h : rem < xs.size then loop xs rem (xs[rem] :: acc) else loop xs rem acc)
    (xs : Array α) : ∀ (rem : Nat) (acc : List α), rem ≤ xs.size →
      loop xs rem acc = xs.toList.take rem ++ acc
  | 0, acc, _ => by rw [h0]; simp
  | rem + 1, acc, hle => by
    rw [hs]
    have hr : rem < xs.size := by omega
    have hrL : rem < xs.toList.length := by simpa using hr
    simp only [hr, ↓reduceDIte]
    rw [arrayToListRev_aux loop h0 hs xs rem _ (by omega), List.take_succ_eq_append_getElem hrL]
    simp [List.append_assoc]

theorem arrayToListDims_eq (xs : Array Dimensions) : arrayToListDims xs = xs.toList := by
  unfold arrayToListDims
  rw [arrayToListRev_aux arrayToListDimsRev (fun _ _ => rfl) (fun _ _ _ => rfl) xs xs.size [] (Nat.le_refl _)]
  simp [← Array.length_toList]

theorem arrayToListDigest_eq (xs : Array Digest) : arrayToListDigest xs = xs.toList := by
  unfold arrayToListDigest
  rw [arrayToListRev_aux arrayToListDigestRev (fun _ _ => rfl) (fun _ _ _ => rfl) xs xs.size [] (Nat.le_refl _)]
  simp [← Array.length_toList]

theorem arrayToListF32Rows_eq (xs : Array (Array F32)) : arrayToListF32Rows xs = xs.toList := by
  unfold arrayToListF32Rows
  rw [arrayToListRev_aux arrayToListF32RowsRev (fun _ _ => rfl) (fun _ _ _ => rfl) xs xs.size [] (Nat.le_refl _)]
  simp [← Array.length_toList]

theorem arrayToListE32Rows_eq (xs : Array (Array E32)) : arrayToListE32Rows xs = xs.toList := by
  unfold arrayToListE32Rows
  rw [arrayToListRev_aux arrayToListE32RowsRev (fun _ _ => rfl) (fun _ _ _ => rfl) xs xs.size [] (Nat.le_refl _)]
  simp [← Array.length_toList]

private theorem bytesEqLoop_eq (a b : ByteArray) :
    ∀ (rem i : Nat), i + rem ≤ a.size → i + rem ≤ b.size →
      (bytesEqLoop a b i rem = true ↔
        ∀ k, i ≤ k → k < i + rem → a.data[k]? = b.data[k]?)
  | 0, i, _, _ => by
    simp only [bytesEqLoop, true_iff]
    intro k h1 h2; omega
  | rem + 1, i, ha, hb => by
    unfold bytesEqLoop
    have hi1 : i < a.size := by omega
    have hi2 : i < b.size := by omega
    simp only [hi1, hi2, ↓reduceDIte]
    have hget1 : a.data[i]? = some (a.get i hi1) := by
      simp [ByteArray.get, Array.getElem?_eq_getElem hi1]
    have hget2 : b.data[i]? = some (b.get i hi2) := by
      simp [ByteArray.get, Array.getElem?_eq_getElem hi2]
    by_cases heq : a.get i hi1 == b.get i hi2
    · simp only [heq, ↓reduceIte]
      rw [bytesEqLoop_eq a b rem (i + 1) (by omega) (by omega)]
      have heqv : a.get i hi1 = b.get i hi2 := beq_iff_eq.mp heq
      constructor
      · intro h k h1 h2
        by_cases hki : k = i
        · subst hki; rw [hget1, hget2, heqv]
        · exact h k (by omega) (by omega)
      · intro h k h1 h2; exact h k (by omega) (by omega)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have hi := hall i (Nat.le_refl _) (by omega)
      rw [hget1, hget2, Option.some.injEq] at hi
      exact heq (beq_iff_eq.mpr hi)

theorem bytesEq_eq (a b : ByteArray) :
    bytesEq a b = (a.data.toList == b.data.toList) := by
  apply Bool.eq_iff_iff.mpr
  unfold bytesEq
  by_cases hsz : a.size == b.size
  · simp only [hsz, ↓reduceIte, beq_iff_eq]
    have hsz' : a.size = b.size := beq_iff_eq.mp hsz
    rw [bytesEqLoop_eq a b a.size 0 (by omega) (by omega)]
    constructor
    · intro h
      apply List.ext_getElem
      · change a.size = b.size; exact hsz'
      · intro k hk1 hk2
        have hka : k < a.data.size := by simpa [Array.length_toList] using hk1
        have hkb : k < b.data.size := by simpa [Array.length_toList] using hk2
        have hk := h k (Nat.zero_le _) (by change k < 0 + a.data.size; omega)
        rw [Array.getElem?_eq_getElem hka, Array.getElem?_eq_getElem hkb, Option.some.injEq] at hk
        exact hk
    · intro hlist k _ hk
      have hka : k < a.data.size := by rw [Nat.zero_add] at hk; exact hk
      have hkb : k < b.data.size := by
        have : a.data.size = b.data.size := hsz'
        omega
      rw [Array.getElem?_eq_getElem hka, Array.getElem?_eq_getElem hkb, Option.some.injEq]
      have hget := congrArg (fun l => l[k]?) hlist
      rw [Array.getElem?_toList, Array.getElem?_toList,
        Array.getElem?_eq_getElem hka, Array.getElem?_eq_getElem hkb, Option.some.injEq] at hget
      exact hget
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, false_iff]
    intro hlist
    have hlen := congrArg List.length hlist
    simp only [Array.length_toList] at hlen
    exact hsz (beq_iff_eq.mpr hlen)

private theorem byteAt_eq_byteOrZero (b : ByteArray) (i : Nat) :
    byteAt b i = LittleEndian.byteOrZero b i := rfl

private theorem word32At_eq (b : ByteArray) (i : Nat) :
    word32At b i = LittleEndian.word32 b i := rfl

theorem pushU8_toList (buf : ByteArray) (n : Nat) :
    (pushU8 buf n).data.toList = buf.data.toList ++ [UInt8.ofNat n] := by
  simp [pushU8, ByteArray.push]

private theorem pushU16_toList (buf : ByteArray) (n : Nat) :
    (pushU16 buf n).data.toList = buf.data.toList ++ [UInt8.ofNat n, UInt8.ofNat (n / 256)] := by
  simp [pushU16, ByteArray.push, List.append_assoc]

private theorem pushU32W_toList (buf : ByteArray) (w : UInt32) :
    (pushU32W buf w).data.toList =
      buf.data.toList ++ [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
  simp [pushU32W, ByteArray.push, List.append_assoc]

private theorem uint8_ofNat_toNat_eq (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.ofNat, UInt8.toNat_ofNat]

theorem uint32_ofNat_toNat_eq (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 := by
  simp [UInt32.ofNat, UInt32.toNat_ofNat]

theorem uint64_ofNat_toNat_eq (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 := by
  simp [UInt64.ofNat, UInt64.toNat_ofNat]

private theorem uint8_ofNat_uint32_shift (n k : Nat) (hk : k + 8 ≤ 32) :
    (UInt32.ofNat n >>> UInt32.ofNat k).toUInt8 = UInt8.ofNat (n / 2 ^ k) := by
  apply UInt8.toNat_inj.mp
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : (UInt32.ofNat n >>> UInt32.ofNat k).toNat = (n % 2 ^ 32) / 2 ^ k := by
    rw [UInt32.toNat_shiftRight, uint32_ofNat_toNat_eq, hk32, Nat.shiftRight_eq_div_pow]
  rw [UInt32.toNat_toUInt8, h1, uint8_ofNat_toNat_eq]
  have hpow : 2 ^ 32 = 2 ^ k * (256 * 2 ^ (24 - k)) := by
    have : (256 : Nat) = 2 ^ 8 := rfl
    rw [this, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem uint8_ofNat_u32_0 (n : Nat) : (UInt32.ofNat n).toUInt8 = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, uint32_ofNat_toNat_eq, uint8_ofNat_toNat_eq]
  have : (2 ^ 32 : Nat) = 256 * 2 ^ 24 := by decide
  rw [this, Nat.mod_mul_right_mod]

private theorem uint8_ofNat_u32_8 (n : Nat) : (UInt32.ofNat n >>> 8).toUInt8 = UInt8.ofNat (n / 256) :=
  uint8_ofNat_uint32_shift n 8 (by omega)

private theorem uint8_ofNat_u32_16 (n : Nat) : (UInt32.ofNat n >>> 16).toUInt8 = UInt8.ofNat (n / 65536) :=
  uint8_ofNat_uint32_shift n 16 (by omega)

private theorem uint8_ofNat_u32_24 (n : Nat) : (UInt32.ofNat n >>> 24).toUInt8 = UInt8.ofNat (n / 16777216) :=
  uint8_ofNat_uint32_shift n 24 (by omega)

private theorem encLE_4 (n : Nat) :
    encLE 4 n = [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216)] := by
  simp only [encLE, Nat.div_div_eq_div_mul]

private theorem encLE_8 (n : Nat) :
    encLE 8 n =
      [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216),
       UInt8.ofNat (n / 2 ^ 32), UInt8.ofNat (n / 2 ^ 40), UInt8.ofNat (n / 2 ^ 48), UInt8.ofNat (n / 2 ^ 56)] := by
  simp only [encLE, Nat.div_div_eq_div_mul]

theorem pushU32_toList (buf : ByteArray) (n : Nat) :
    (pushU32 buf n).data.toList = buf.data.toList ++ encU32 n := by
  unfold pushU32 encU32
  rw [pushU32W_toList, encLE_4, uint8_ofNat_u32_0, uint8_ofNat_u32_8, uint8_ofNat_u32_16, uint8_ofNat_u32_24]

theorem pushU64Nat_toList (buf : ByteArray) (n : Nat) :
    (pushU64Nat buf n).data.toList = buf.data.toList ++ encU64 n := by
  unfold pushU64Nat encU64
  rw [pushU32W_toList, pushU32W_toList, List.append_assoc, encLE_8]
  rw [uint8_ofNat_u32_0, uint8_ofNat_u32_8, uint8_ofNat_u32_16, uint8_ofNat_u32_24]
  rw [uint8_ofNat_u32_0, uint8_ofNat_u32_8, uint8_ofNat_u32_16, uint8_ofNat_u32_24]
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, List.cons_append, List.nil_append]

theorem digestBeq_eq (a b : Digest) : digestBeq a b = (a == b) := by
  cases a; cases b
  unfold digestBeq
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, Digest.mk.injEq]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

theorem emptyWithCapacity_eq_empty (c : Nat) :
    ByteArray.emptyWithCapacity c = ByteArray.empty := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [ByteArray.emptyWithCapacity, ByteArray.empty]

private theorem pushU32W_eq_pushU32 (buf : ByteArray) (w : UInt32) :
    pushU32W buf w = pushU32 buf w.toNat := by
  unfold pushU32
  have hw : UInt32.ofNat w.toNat = w := UInt32.ofNat_toNat
  rw [hw]

theorem pushDigest_toList (buf : ByteArray) (d : Digest) :
    (pushDigest buf d).data.toList = buf.data.toList ++ encDigest d := by
  unfold pushDigest encDigest
  simp only [pushU32W_eq_pushU32, pushU32_toList, List.append_assoc]

theorem digestToBytes_eq (d : Digest) : digestToBytes d = d.toBytes := rfl

private theorem repBoolLoop_toList : ∀ (n : Nat) (v : Bool) (acc : Array Bool),
    (repBoolLoop n v acc).toList = acc.toList ++ List.replicate n v
  | 0, _, acc => by simp [repBoolLoop]
  | n + 1, v, acc => by
    simp only [repBoolLoop, repBoolLoop_toList, Array.toList_push, List.replicate_succ,
      List.append_assoc, List.singleton_append]

theorem replicateBool_eq (n : Nat) (v : Bool) :
    replicateBool n v = Array.replicate n v := by
  apply Array.toList_inj.mp
  simp [replicateBool, repBoolLoop_toList, Array.emptyWithCapacity]

theorem array_getD_lt {α : Type} (a : Array α) {i : Nat} (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  unfold Array.getD; simp only [h, ↓reduceDIte]; rfl

theorem array_getD_ge {α : Type} (a : Array α) {i : Nat} (d : α) (h : ¬ (i < a.size)) :
    a.getD i d = d := by
  unfold Array.getD; simp only [h, ↓reduceDIte]

/-! ### 10.2 `F32` ↔ `Goldilocks` and `E32` ↔ `GoldilocksExt3` -/

def ofG (a : Goldilocks) : F32 :=
  ⟨a.val⟩

def ofE (e : GoldilocksExt3) : E32 :=
  ⟨ofG e.c0, ofG e.c1, ofG e.c2⟩

private def packU64 (a : F32) : UInt64 :=
  a.lo.toUInt64 ||| (a.hi.toUInt64 <<< 32)

private theorem nat_or_shiftLeft_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · have hnot : ¬ (k ≤ i) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hd : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      have hm : k - i = (k - i - 1) + 1 := by omega
      calc 2 ^ (k - i) = 2 ^ ((k - i - 1) + 1) := congrArg (2 ^ ·) hm
        _ = 2 * 2 ^ (k - i - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : b * 2 ^ k = 2 ^ i * (2 * (b * 2 ^ (k - i - 1))) := by
      rw [hd, h2]
      have h1 : b * (2 ^ i * (2 * 2 ^ (k - i - 1))) = 2 ^ i * (b * (2 * 2 ^ (k - i - 1))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc]
      have h2' : b * (2 * 2 ^ (k - i - 1)) = 2 * (b * 2 ^ (k - i - 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      rw [h1, h2']
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    simp [Nat.add_mul_mod_self_left]
  · have hge : k ≤ i := by omega
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
    simp only [ha0, hge, decide_true, Bool.true_and, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hd : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hd, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt ha, Nat.zero_add]

theorem u64_pack_toNat (lo hi : UInt32) :
    (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
  have hlo : lo.toNat < 2 ^ 32 := lo.toNat_lt
  have hhi : hi.toNat < 2 ^ 32 := hi.toNat_lt
  have hsh : (hi.toUInt64 <<< 32).toNat = hi.toNat <<< 32 := by
    rw [UInt64.toNat_shiftLeft]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, UInt32.toNat_toUInt64, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_or, UInt32.toNat_toUInt64, hsh]
  exact nat_or_shiftLeft_eq_add lo.toNat hi.toNat 32 hlo

private theorem packU64_ofG (a : Goldilocks) : packU64 (ofG a) = a.val := by
  apply UInt64.toNat_inj.mp
  unfold packU64 ofG F32.lo F32.hi
  rw [u64_pack_toNat]
  have h1 : a.val.toUInt32.toNat = a.val.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 a.val
  have h2 : (a.val >>> 32).toUInt32.toNat = a.val.toNat / 2 ^ 32 := by
    have hv := a.val.toNat_lt
    have hsh : (a.val >>> 32).toNat = a.val.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]
      have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
      rw [h32, Nat.shiftRight_eq_div_pow]
    rw [UInt64.toNat_toUInt32, hsh]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  have := Nat.div_add_mod a.val.toNat (2 ^ 32)
  omega

private theorem ofG_inj {a b : Goldilocks} (h : ofG a = ofG b) : a = b := by
  apply Goldilocks.ext
  rw [← packU64_ofG a, ← packU64_ofG b, h]

private theorem goldilocks_zero_val : Goldilocks.zero.val = 0 := by
  unfold Goldilocks.zero Goldilocks.ofUInt64
  have h : (0 : UInt64) < 0xFFFFFFFF00000001 := by decide
  simp [h]

private theorem goldilocks_one_val : Goldilocks.one.val = 1 := by
  unfold Goldilocks.one Goldilocks.ofUInt64
  have h : (1 : UInt64) < 0xFFFFFFFF00000001 := by decide
  simp [h]

private theorem goldilocks_generator_val : Goldilocks.generator.val = 7 := by
  unfold Goldilocks.generator Goldilocks.ofUInt64
  have h : (7 : UInt64) < 0xFFFFFFFF00000001 := by decide
  simp [h]

theorem ofG_zero : ofG Goldilocks.zero = F32.zero := by
  unfold ofG F32.zero; rw [goldilocks_zero_val]

theorem ofG_one : ofG Goldilocks.one = F32.one := by
  unfold ofG F32.one; rw [goldilocks_one_val]

theorem ofG_generator : ofG Goldilocks.generator = F32.generator := by
  unfold ofG F32.generator; rw [goldilocks_generator_val]

private theorem p64_eq : ((0 : UInt64) - (0xFFFFFFFF : UInt64)) = (0xFFFFFFFF00000001 : UInt64) := by
  decide

theorem F32.beq_ofG (a b : Goldilocks) : F32.beq (ofG a) (ofG b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [F32.beq, ofG, beq_iff_eq]
  constructor
  · intro h; exact Goldilocks.ext h
  · intro h; subst h; rfl

private theorem F32.ofU64_eq (x : UInt64) : F32.ofU64 x = ofG (Goldilocks.ofUInt64 x) := by
  unfold F32.ofU64 Goldilocks.ofUInt64 ofG
  dsimp only
  rw [p64_eq]
  by_cases h : x < 0xFFFFFFFF00000001
  · simp [h]
  · simp [h]

theorem F32.ofCanonical?_eq (lo hi : UInt32) :
    F32.ofCanonical? lo hi =
      (Goldilocks.ofCanonical? (lo.toUInt64 ||| (hi.toUInt64 <<< 32))).map ofG := by
  unfold F32.ofCanonical? Goldilocks.ofCanonical?
  have hpack := u64_pack_toNat lo hi
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  have hlt_iff : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) < (0xFFFFFFFF00000001 : UInt64) ↔
      !(hi == 0xFFFFFFFF && lo != 0) := by
    rw [UInt64.lt_iff_toNat_lt, hpack]
    have hp : (0xFFFFFFFF00000001 : UInt64).toNat = 0xFFFFFFFF00000001 := rfl
    have hff : (hi == 0xFFFFFFFF) = (hi.toNat == 4294967295) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, ← UInt32.toNat_inj]
      rfl
    have hz : (lo != 0) = (lo.toNat != 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq, ← UInt32.toNat_inj]
      rfl
    rw [hp, hff, hz]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      bne_eq_false_iff_eq]
    omega
  by_cases hc : (hi == 0xFFFFFFFF && lo != 0) = true
  · have hnot : ¬ ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) < 0xFFFFFFFF00000001) := by
      rw [hlt_iff, hc]; decide
    simp [hc, hnot]
  · have hlt : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) < 0xFFFFFFFF00000001 := by
      rw [hlt_iff]; simp [hc]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, Option.map_some, Option.some.injEq]
    rfl

private theorem F32.add_ofG (a b : Goldilocks) :
    F32.add (ofG a) (ofG b) = ofG (a.add b) := by
  have h1 : F32.add (ofG a) (ofG b) =
      F32.ofU64 (if (0xFFFFFFFF00000001 : UInt64) - b.val ≤ a.val
        then a.val - (0xFFFFFFFF00000001 - b.val) else a.val + b.val) := by
    unfold F32.add ofG
    dsimp only
    rw [p64_eq]
  have h2 : a.add b =
      if (0xFFFFFFFF00000001 : UInt64) - b.val ≤ a.val
        then Goldilocks.ofUInt64 (a.val - (0xFFFFFFFF00000001 - b.val))
        else Goldilocks.ofUInt64 (a.val + b.val) := rfl
  rw [h1, h2]
  by_cases hc : (0xFFFFFFFF00000001 : UInt64) - b.val ≤ a.val
  · simp only [hc, ↓reduceIte]; exact F32.ofU64_eq (a.val - (0xFFFFFFFF00000001 - b.val))
  · simp only [hc, ↓reduceIte]; exact F32.ofU64_eq (a.val + b.val)

theorem F32.sub_ofG (a b : Goldilocks) :
    F32.sub (ofG a) (ofG b) = ofG (a.sub b) := by
  unfold F32.sub Goldilocks.sub
  dsimp only [ofG]
  rw [p64_eq]
  by_cases h : b.val ≤ a.val
  · simp only [h, ↓reduceIte]; exact F32.ofU64_eq _
  · simp only [h, ↓reduceIte]; exact F32.ofU64_eq _

theorem F32.neg_ofG (a : Goldilocks) :
    F32.neg (ofG a) = ofG a.neg := by
  unfold F32.neg Goldilocks.neg
  dsimp only [ofG]
  rw [p64_eq]
  exact F32.ofU64_eq _

private theorem u64_lo_eq (x : UInt64) : x.toUInt32.toUInt64 = x &&& (0xFFFFFFFF : UInt64) := by
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_and]
  have heps : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  rw [heps, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_hi_eq (x : UInt64) : (x >>> 32).toUInt32.toUInt64 = x >>> 32 := by
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  have hx := x.toNat_lt
  have hsh : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftRight_eq_div_pow]
  rw [hsh]; exact Nat.mod_eq_of_lt (by omega)

theorem F32.mul_ofG (a b : Goldilocks) :
    F32.mul (ofG a) (ofG b) = ofG (a.mul b) := by
  unfold F32.mul Goldilocks.mul Goldilocks.reduce128 Goldilocks.mulHigh
  dsimp only [ofG]
  exact F32.ofU64_eq _

/-- Tail-recursive Fibonacci pair for Lamé's bound on Euclidean inversion steps. -/
private def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => let (a, b) := fibPair n; (b, a + b)

private def fib (n : Nat) : Nat := (fibPair n).1

private theorem fib_succ_succ (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := by
  simp only [fib, fibPair]
  omega

/-- Contrapositive Lamé's theorem: if `F32.invLoop` differs from `Goldilocks.invLoop`
after `fuel` steps with `r1 < r0`, then `fib (fuel + 1) ≤ r1` and `fib (fuel + 2) ≤ r0`. -/
private theorem invLoop_lame :
    ∀ (fuel : Nat) (r0 r1 t0 t1 : UInt64) (odd : Bool),
      r1.toNat < r0.toNat →
      F32.invLoop fuel r0 r1 t0 t1 odd ≠ ofG (Goldilocks.invLoop r0 r1 t0 t1 odd) →
      fib (fuel + 1) ≤ r1.toNat ∧ fib (fuel + 2) ≤ r0.toNat
  | 0, r0, r1, t0, t1, odd, hlt, hne => by
    have hr1 : r1.toNat ≠ 0 := by
      intro hz
      have hr10 : r1 = 0 := UInt64.toNat_inj.mp hz
      subst hr10
      apply hne
      unfold F32.invLoop
      rw [Goldilocks.invLoop.eq_def]
      have hle : (0 : UInt64) ≤ 1 := by decide
      have hne1 : (0 : UInt64) ≠ 1 := by decide
      simp only [hle, hne1, ↓reduceDIte, ↓reduceIte]
      exact ofG_zero.symm
    change fib 1 ≤ r1.toNat ∧ fib 2 ≤ r0.toNat
    have h1 : fib 1 = 1 := rfl
    have h2 : fib 2 = 1 := rfl
    omega
  | fuel + 1, r0, r1, t0, t1, odd, hlt, hne => by
    unfold F32.invLoop at hne
    rw [Goldilocks.invLoop.eq_def] at hne
    dsimp only at hne
    rw [p64_eq] at hne
    by_cases hle : r1 ≤ 1
    · exfalso
      apply hne
      simp only [hle, ↓reduceIte, ↓reduceDIte]
      by_cases h1 : r1 = 1
      · subst h1
        have hb1 : ((1 : UInt64) == 1) = true := by decide
        simp only [hb1, ↓reduceIte]
        cases odd
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact F32.ofU64_eq t1
        · simp only [↓reduceIte]; exact F32.ofU64_eq (0xFFFFFFFF00000001 - t1)
      · have hb : (r1 == 1) = false := beq_false_of_ne h1
        simp only [hb, Bool.false_eq_true, h1, ↓reduceIte]
        exact ofG_zero.symm
    · simp only [hle, ↓reduceIte, ↓reduceDIte] at hne
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hr1_gt1 : 1 < r1.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hle; omega
      have hmod_lt : (r0 % r1).toNat < r1.toNat := by
        rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by omega)
      have ⟨ih1, ih2⟩ := invLoop_lame fuel r1 (r0 % r1) t1 (t0 + r0 / r1 * t1) (!odd) hmod_lt hne
      have hdm : r0.toNat = r1.toNat * (r0.toNat / r1.toNat) + r0.toNat % r1.toNat :=
        (Nat.div_add_mod r0.toNat r1.toNat).symm
      have hq : 1 ≤ r0.toNat / r1.toNat := Nat.div_pos (by omega) (by omega)
      have hmod_eq : (r0 % r1).toNat = r0.toNat % r1.toNat := UInt64.toNat_mod r0 r1
      have hmul : r1.toNat ≤ r1.toNat * (r0.toNat / r1.toNat) := Nat.le_mul_of_pos_right _ (by omega)
      have hfib : fib (fuel + 3) = fib (fuel + 2) + fib (fuel + 1) := fib_succ_succ (fuel + 1)
      change fib (fuel + 2) ≤ r1.toNat ∧ fib (fuel + 3) ≤ r0.toNat
      omega

private theorem fib_130_gt : 2 ^ 64 < fib 130 := by decide

theorem F32.inv_ofG (a : Goldilocks) : F32.inv (ofG a) = ofG a.inv := by
  unfold F32.inv Goldilocks.inv ofG
  dsimp only
  rw [p64_eq]
  by_cases heq : F32.invLoop 128 0xFFFFFFFF00000001 a.val 0 1 false =
      ofG (Goldilocks.invLoop 0xFFFFFFFF00000001 a.val 0 1 false)
  · exact heq
  · exfalso
    have hlt : a.val.toNat < (0xFFFFFFFF00000001 : UInt64).toNat :=
      UInt64.lt_iff_toNat_lt.mp a.canonical
    have ⟨_, hbig⟩ := invLoop_lame 128 0xFFFFFFFF00000001 a.val 0 1 false hlt heq
    have hbig' : fib 130 ≤ (0xFFFFFFFF00000001 : UInt64).toNat := hbig
    have h130 := fib_130_gt
    have hp : (0xFFFFFFFF00000001 : UInt64).toNat < 2 ^ 64 := by decide
    omega

private theorem u64_lo_shift_byte (w : UInt64) (k : Nat) (hk : k + 8 ≤ 32) :
    (w.toUInt32 >>> UInt32.ofNat k).toUInt8 = (w >>> UInt64.ofNat k).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hk64 : (UInt64.ofNat k).toNat % 64 = k := by
    rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : (w.toUInt32 >>> UInt32.ofNat k).toNat = (w.toNat % 2 ^ 32) / 2 ^ k := by
    rw [UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, hk32, Nat.shiftRight_eq_div_pow]
  have h2 : (w >>> UInt64.ofNat k).toNat = w.toNat / 2 ^ k := by
    rw [UInt64.toNat_shiftRight, hk64, Nat.shiftRight_eq_div_pow]
  rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, h1, h2]
  have hpow : 2 ^ 32 = 2 ^ k * (256 * 2 ^ (24 - k)) := by
    have : (256 : Nat) = 2 ^ 8 := rfl
    rw [this, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem u64_hi_shift_byte (w : UInt64) (k : Nat) (hk : k + 8 ≤ 32) :
    ((w >>> 32).toUInt32 >>> UInt32.ofNat k).toUInt8 = (w >>> UInt64.ofNat (32 + k)).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have hw := w.toNat_lt
  have h32 : (w >>> 32).toNat = w.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]
    have : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [this, Nat.shiftRight_eq_div_pow]
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hk64 : (UInt64.ofNat (32 + k)).toNat % 64 = 32 + k := by
    rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : ((w >>> 32).toUInt32 >>> UInt32.ofNat k).toNat = (w.toNat / 2 ^ 32) / 2 ^ k := by
    rw [UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, h32, Nat.mod_eq_of_lt (by omega),
      hk32, Nat.shiftRight_eq_div_pow]
  have h2 : (w >>> UInt64.ofNat (32 + k)).toNat = w.toNat / 2 ^ (32 + k) := by
    rw [UInt64.toNat_shiftRight, hk64, Nat.shiftRight_eq_div_pow]
  rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, h1, h2, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem F32.pushBytes_ofG (buf : ByteArray) (a : Goldilocks) :
    F32.pushBytes buf (ofG a) = a.pushBytes buf := by
  unfold F32.pushBytes F32.lo F32.hi Goldilocks.pushBytes pushU32W ofG
  dsimp only
  have h0 : a.val.toUInt32.toUInt8 = a.val.toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt32, UInt64.toNat_toUInt8]
    have : (2 ^ 32 : Nat) = 2 ^ 8 * 2 ^ 24 := by decide
    rw [this, Nat.mod_mul_right_mod]
  have h1 : (a.val.toUInt32 >>> 8).toUInt8 = (a.val >>> 8).toUInt8 := u64_lo_shift_byte a.val 8 (by omega)
  have h2 : (a.val.toUInt32 >>> 16).toUInt8 = (a.val >>> 16).toUInt8 := u64_lo_shift_byte a.val 16 (by omega)
  have h3 : (a.val.toUInt32 >>> 24).toUInt8 = (a.val >>> 24).toUInt8 := u64_lo_shift_byte a.val 24 (by omega)
  have h4 : (a.val >>> 32).toUInt32.toUInt8 = (a.val >>> 32).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt32, UInt64.toNat_toUInt8]
    have : (2 ^ 32 : Nat) = 2 ^ 8 * 2 ^ 24 := by decide
    rw [this, Nat.mod_mul_right_mod]
  have h5 : ((a.val >>> 32).toUInt32 >>> 8).toUInt8 = (a.val >>> 40).toUInt8 := u64_hi_shift_byte a.val 8 (by omega)
  have h6 : ((a.val >>> 32).toUInt32 >>> 16).toUInt8 = (a.val >>> 48).toUInt8 := u64_hi_shift_byte a.val 16 (by omega)
  have h7 : ((a.val >>> 32).toUInt32 >>> 24).toUInt8 = (a.val >>> 56).toUInt8 := u64_hi_shift_byte a.val 24 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem F32.twoAdicGenerator_eq (k : Nat) :
    F32.twoAdicGenerator k = ofG (Goldilocks.twoAdicGenerator k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
  | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 =>
    unfold F32.twoAdicGenerator Goldilocks.twoAdicGenerator Goldilocks.ofUInt64 ofG
    decide
  | n + 33 =>
    unfold F32.twoAdicGenerator Goldilocks.twoAdicGenerator
    have hsz : Goldilocks.twoAdicGenerators.size = 33 := rfl
    have hnone : Goldilocks.twoAdicGenerators[n + 33]? = none :=
      Array.getElem?_eq_none (by omega)
    rw [hnone]; exact ofG_zero.symm

private theorem F32.powBits_ofG (x : Goldilocks) :
    ∀ (bits n : Nat), F32.powBits (ofG x) bits n = ofG (fieldPowBits x bits n)
  | 0, _ => by unfold F32.powBits fieldPowBits; exact ofG_one.symm
  | bits + 1, n => by
    unfold F32.powBits fieldPowBits
    dsimp only
    rw [F32.powBits_ofG x bits (n / 2)]
    by_cases h : n % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]; exact F32.mul_ofG _ _
    · have hb : (n % 2 == 0) = false := beq_false_of_ne h
      simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
      rw [F32.mul_ofG, F32.mul_ofG]; rfl

theorem F32.pow_ofG (x : Goldilocks) {n : Nat} (hn : n < 2 ^ 64) :
    F32.pow (ofG x) n = ofG (fieldPow x n) := by
  unfold F32.pow fieldPow
  rw [natLog2_eq hn]
  exact F32.powBits_ofG x _ n

private theorem F32.ofNatBits_eq :
    ∀ (bits n : Nat), F32.ofNatBits bits n = ofG (fieldOfNatBits (F := Goldilocks) bits n)
  | 0, _ => by unfold F32.ofNatBits fieldOfNatBits; exact ofG_zero.symm
  | bits + 1, n => by
    unfold F32.ofNatBits fieldOfNatBits
    dsimp only
    rw [F32.ofNatBits_eq bits (n / 2)]
    by_cases h : n % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]; exact F32.add_ofG _ _
    · have hb : (n % 2 == 0) = false := beq_false_of_ne h
      simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
      rw [F32.add_ofG, ← ofG_one, F32.add_ofG]; rfl

theorem F32.ofNat_eq {n : Nat} (hn : n < 2 ^ 64) :
    F32.ofNat n = ofG (fieldOfNat (F := Goldilocks) n) := by
  unfold F32.ofNat fieldOfNat
  rw [natLog2_eq hn]
  exact F32.ofNatBits_eq _ n

theorem ofE_zero : ofE GoldilocksExt3.zero = E32.zero := by
  unfold ofE E32.zero GoldilocksExt3.zero; simp only [ofG_zero]

theorem ofE_one : ofE GoldilocksExt3.one = E32.one := by
  unfold ofE E32.one GoldilocksExt3.one; simp only [ofG_one, ofG_zero]

theorem E32.beq_ofE (a b : GoldilocksExt3) : E32.beq (ofE a) (ofE b) = (a == b) := by
  cases a; cases b
  unfold E32.beq ofE
  rw [F32.beq_ofG, F32.beq_ofG, F32.beq_ofG]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, GoldilocksExt3.mk.injEq]
  constructor
  · intro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, h2⟩
  · intro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, h2⟩

theorem E32.embed_ofG (a : Goldilocks) : E32.embed (ofG a) = ofE (GoldilocksExt3.embed a) := by
  unfold E32.embed ofE GoldilocksExt3.embed; simp only [ofG_zero]

theorem E32.add_ofE (a b : GoldilocksExt3) : E32.add (ofE a) (ofE b) = ofE (a.add b) := by
  unfold E32.add GoldilocksExt3.add ofE; simp only [F32.add_ofG]

theorem E32.sub_ofE (a b : GoldilocksExt3) : E32.sub (ofE a) (ofE b) = ofE (a.sub b) := by
  unfold E32.sub GoldilocksExt3.sub ofE; simp only [F32.sub_ofG]

theorem E32.neg_ofE (a : GoldilocksExt3) : E32.neg (ofE a) = ofE a.neg := by
  unfold E32.neg GoldilocksExt3.neg ofE; simp only [F32.neg_ofG]

theorem E32.mul_ofE (a b : GoldilocksExt3) : E32.mul (ofE a) (ofE b) = ofE (a.mul b) := by
  unfold E32.mul GoldilocksExt3.mul ofE
  simp only [F32.mul_ofG, F32.add_ofG, F32.sub_ofG]

private theorem E32.adjugate_ofE (a : GoldilocksExt3) :
    E32.adjugate (ofE a) = ofE a.adjugate := by
  unfold E32.adjugate GoldilocksExt3.adjugate ofE
  simp only [F32.mul_ofG, F32.add_ofG, F32.sub_ofG]

theorem E32.inv_ofE (a : GoldilocksExt3) : E32.inv (ofE a) = ofE a.inv := by
  unfold E32.inv GoldilocksExt3.inv GoldilocksExt3.inv?
  dsimp only
  rw [E32.adjugate_ofE]
  simp only [ofE, F32.mul_ofG, F32.add_ofG, ← ofG_zero, F32.beq_ofG]
  split
  · exact ofE_zero.symm
  · simp only [Option.getD_some, F32.inv_ofG, F32.mul_ofG]

private theorem E32.pushBytes_ofE (buf : ByteArray) (a : GoldilocksExt3) :
    E32.pushBytes buf (ofE a) = a.pushBytes buf := by
  unfold E32.pushBytes GoldilocksExt3.pushBytes ofE
  simp only [F32.pushBytes_ofG]

theorem E32.powTwo_ofE (x : GoldilocksExt3) :
    ∀ k : Nat, E32.powTwo (ofE x) k = ofE (fieldPowTwo x k)
  | 0 => rfl
  | k + 1 => by
    unfold E32.powTwo fieldPowTwo
    dsimp only
    rw [E32.powTwo_ofE x k]
    exact E32.mul_ofE _ _

def ofNode : Node Goldilocks → Node F32
  | .const a => .const (ofG a)
  | .var c => .var c
  | .pub i => .pub i
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

def ofGraph (g : Graph Goldilocks) : Graph F32 where
  nodes := g.nodes.map ofNode
  zeros := g.zeros
  lookups := g.lookups

def ofKeyCircuit (c : KeyCircuit) : KeyCircuit32 where
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  maxConstraintDegree := c.maxConstraintDegree
  lookupGroupSize := c.lookupGroupSize
  lookupPrefixLen := c.lookupPrefixLen
  graph := ofGraph c.graph

def ofKey (k : Key) : Key32 where
  vkDigest := k.vkDigest
  params := k.params
  circuits := k.circuits.map ofKeyCircuit
  preprocessedCommit := k.preprocessedCommit
  preprocessedIndices := k.preprocessedIndices

def ofCircuit (c : Circuit Goldilocks) : Circuit F32 where
  graph := ofGraph c.graph
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  stage2Width := c.stage2Width
  lookupGroupSize := c.lookupGroupSize
  constraintCount := c.constraintCount
  maxConstraintDegree := c.maxConstraintDegree

def ofSystem (s : System Goldilocks Digest) : System F32 Digest where
  circuits := s.circuits.map ofCircuit
  preprocessedCommit := s.preprocessedCommit
  preprocessedIndices := s.preprocessedIndices
  fri := s.fri
  maxLogDegree := s.maxLogDegree

def KeySmall (k : Key) : Prop :=
  ∀ c ∈ k.circuits.toList, c.maxConstraintDegree < 2 ^ 16 ∧ c.preprocessedHeight < 2 ^ 32

theorem keyCircuit32_quotientDegree_eq (c : KeyCircuit) (hsmall : c.maxConstraintDegree < 2 ^ 16) :
    (ofKeyCircuit c).quotientDegree = c.quotientDegree := by
  unfold KeyCircuit32.quotientDegree KeyCircuit.quotientDegree
  dsimp only [ofKeyCircuit]
  exact nextPow2_eq (by omega)

def ofMatF (m : Array (Array Goldilocks)) : MatF32 :=
  ⟨m.map (Array.map ofG)⟩

def ofMatE (m : Array (Array GoldilocksExt3)) : MatE32 :=
  ⟨m.map (Array.map ofE)⟩

def ofBatchOpening (b : BatchOpening Goldilocks (PrunedPaths Digest)) :
    BatchOpening32 where
  openedValues := b.openedValues.map ofMatF
  openingProof := b.openingProof

def ofCommitPhaseStep (s : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)) :
    CommitPhaseStep E32 (PrunedPaths Digest) where
  logArity := s.logArity
  siblingValues := s.siblingValues.map (Array.map ofE)
  openingProof := s.openingProof

def ofFriProof (f : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    FriProof32 where
  commitPhaseCommits := f.commitPhaseCommits
  commitPowWitnesses := f.commitPowWitnesses.map ofG
  inputOpenings := f.inputOpenings.map ofBatchOpening
  commitPhaseOpenings := f.commitPhaseOpenings.map ofCommitPhaseStep
  finalPoly := f.finalPoly.map ofE
  queryPowWitness := ofG f.queryPowWitness

def ofProof (p : ShardProof) : ShardProof32 where
  active := p.active
  stage1Commit := p.stage1Commit
  stage2Commit := p.stage2Commit
  quotientCommit := p.quotientCommit
  intermediateAccumulators := p.intermediateAccumulators.map ofE
  logDegrees := p.logDegrees
  quotientOpened := p.quotientOpened.map ofMatE
  preprocessedOpened := p.preprocessedOpened.map ofMatE
  stage1Opened := p.stage1Opened.map ofMatE
  stage2Opened := p.stage2Opened.map ofMatE
  openingProof := ofFriProof p.openingProof

/-! ### 10.3 BLAKE3 `B3` ↔ `Cryptix.CertiFRI.P3.Blake3` & `DomainSep` -/

private def toB3Node (n : Blake3.Node) : B3Node where
  cv := n.cv
  block := n.block
  counterLo := n.counter.toUInt32
  counterHi := (n.counter >>> 32).toUInt32
  blockLen := n.blockLen
  flags := n.flags

private theorem b3Compress_eq (cv : Digest) (m : Blake3.Block) (c : UInt64) (bl fl : UInt32) :
    b3Compress cv m c.toUInt32 (c >>> 32).toUInt32 bl fl = Blake3.compress cv m c bl fl := rfl

private theorem b3ChainingValue_eq (n : Blake3.Node) :
    b3ChainingValue (toB3Node n) = n.chainingValue := rfl

private theorem b3RootDigest_eq (n : Blake3.Node) :
    b3RootDigest (toB3Node n) = n.rootDigest := rfl

private theorem b3ParentNode_eq (key : Digest) (flags : UInt32) (l r : Digest) :
    b3ParentNode key flags l r = toB3Node (Blake3.parentNodeWith key flags l r) := by
  unfold b3ParentNode toB3Node Blake3.parentNodeWith
  have hlo : (0 : UInt64).toUInt32 = 0 := by decide
  have hhi : ((0 : UInt64) >>> 32).toUInt32 = 0 := by decide
  have hfp : Blake3.flagParent = 4 := rfl
  rw [hlo, hhi, hfp]

private theorem nat_toUInt64_lo (chunk : Nat) :
    chunk.toUInt64.toUInt32 = chunk.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32]
  change (UInt64.ofNat chunk).toNat % 2 ^ 32 = (UInt32.ofNat chunk).toNat
  rw [uint64_ofNat_toNat_eq, uint32_ofNat_toNat_eq]
  have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [hpow, Nat.mod_mul_right_mod]

private theorem nat_toUInt64_hi (chunk : Nat) :
    (chunk.toUInt64 >>> 32).toUInt32 = (chunk >>> 32).toUInt32 := by
  apply UInt32.toNat_inj.mp
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow]
  change (UInt64.ofNat chunk).toNat / 2 ^ 32 % 2 ^ 32 = (UInt32.ofNat (chunk >>> 32)).toNat
  rw [uint64_ofNat_toNat_eq, uint32_ofNat_toNat_eq, Nat.shiftRight_eq_div_pow]
  have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod]

private theorem b3ChainBlocks_eq (flags : UInt32) (src : B3Src) (blockFn : Nat → Blake3.Block)
    (hblk : ∀ i, b3BlockOf src i = blockFn i) (first : Nat) (c : UInt64) :
    ∀ (count j : Nat) (cv : Digest),
      b3ChainBlocks flags src first c.toUInt32 (c >>> 32).toUInt32 count j cv =
        Blake3.chainBlocksWith flags blockFn first c count j cv
  | 0, _, _ => rfl
  | count + 1, j, cv => by
    unfold b3ChainBlocks Blake3.chainBlocksWith
    rw [hblk, b3Compress_eq]
    by_cases h0 : j = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte]
      exact b3ChainBlocks_eq flags src blockFn hblk first c count 1 _
    · have hf : (j == 0) = false := beq_false_of_ne h0
      simp only [h0, hf, Bool.false_eq_true, ↓reduceIte]
      exact b3ChainBlocks_eq flags src blockFn hblk first c count (j + 1) _

private theorem b3ChunkNode_eq (key : Digest) (flags : UInt32) (len : Nat) (src : B3Src)
    (blockFn : Nat → Blake3.Block) (hblk : ∀ i, b3BlockOf src i = blockFn i) (chunk : Nat) :
    b3ChunkNode key flags len src chunk = toB3Node (Blake3.chunkNodeWith key flags len blockFn chunk) := by
  unfold b3ChunkNode Blake3.chunkNodeWith toB3Node
  dsimp only
  simp only [← nat_toUInt64_lo chunk, ← nat_toUInt64_hi chunk,
    b3ChainBlocks_eq flags src blockFn hblk, hblk]
  congr 1
  by_cases hb : max 1 ((min 1024 (len - 1024 * chunk) + 63) / 64) = 1
  · simp only [hb, beq_self_eq_true, ↓reduceIte]; rfl
  · have hbf : (max 1 ((min 1024 (len - 1024 * chunk) + 63) / 64) == 1) = false := beq_false_of_ne hb
    simp only [hb, hbf, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem b3PushChunk_eq (key : Digest) (flags : UInt32) :
    ∀ (stack : List Digest) (cv : Digest) (total : Nat),
      b3PushChunk key flags stack cv total = Blake3.pushChunkWith key flags stack cv total
  | [], _, _ => rfl
  | top :: stack, cv, total => by
    unfold b3PushChunk Blake3.pushChunkWith
    by_cases h : total % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte, b3ParentNode_eq, b3ChainingValue_eq]
      exact b3PushChunk_eq key flags stack _ _
    · have hf : (total % 2 == 0) = false := beq_false_of_ne h
      simp [h, hf]

private theorem b3PushChunks_eq (key : Digest) (flags : UInt32) (len : Nat) (src : B3Src)
    (blockFn : Nat → Blake3.Block) (hblk : ∀ i, b3BlockOf src i = blockFn i) :
    ∀ (count chunk : Nat) (stack : List Digest),
      b3PushChunks key flags len src count chunk stack =
        Blake3.pushChunksWith key flags len blockFn count chunk stack
  | 0, _, _ => rfl
  | count + 1, chunk, stack => by
    unfold b3PushChunks Blake3.pushChunksWith
    rw [b3ChunkNode_eq key flags len src blockFn hblk, b3ChainingValue_eq, b3PushChunk_eq]
    exact b3PushChunks_eq key flags len src blockFn hblk count (chunk + 1) _

private theorem b3Finish_eq (key : Digest) (flags : UInt32) :
    ∀ (stack : List Digest) (node : Blake3.Node),
      b3Finish key flags stack (toB3Node node) = toB3Node (Blake3.finishNodeWith key flags stack node)
  | [], _ => rfl
  | top :: stack, node => by
    unfold b3Finish Blake3.finishNodeWith
    rw [b3ChainingValue_eq, b3ParentNode_eq]
    exact b3Finish_eq key flags stack _

theorem b3HashWith_eq (key : Digest) (flags : UInt32) (len : Nat) (src : B3Src)
    (blockFn : Nat → Blake3.Block) (hblk : ∀ i, b3BlockOf src i = blockFn i) :
    b3HashWith key flags len src = Blake3.hashBlocksWith key flags len blockFn := by
  unfold b3HashWith Blake3.hashBlocksWith Blake3.rootNodeWith
  dsimp only
  rw [b3PushChunks_eq key flags len src blockFn hblk,
    b3ChunkNode_eq key flags len src blockFn hblk,
    b3Finish_eq, b3RootDigest_eq]

theorem b3BlockOf_bytes (bs : ByteArray) (i : Nat) :
    b3BlockOf (.bytes bs) i = Blake3.bytesBlock bs i := by
  unfold b3BlockOf Blake3.bytesBlock
  rfl

private theorem b3F32Word_map (row : Array Goldilocks) (i : Nat) :
    b3F32Word (row.map ofG) i = ⟨Hashers.wordOrZero row i⟩ := by
  unfold b3F32Word Hashers.wordOrZero
  simp only [Array.size_map]
  split
  · next h => simp [Array.getElem_map, ofG]
  · rfl

private theorem b3BlockOf_f32Row (row : Array Goldilocks) (i : Nat) :
    b3BlockOf (.f32Row (row.map ofG)) i = Hashers.rowBlock row i := by
  unfold b3BlockOf Hashers.rowBlock Hashers.wordsBlock
  simp only [b3F32Word_map, F32.lo, F32.hi]

private theorem b3E32Word_map (row : Array GoldilocksExt3) (k : Nat) :
    b3E32Word (row.map ofE) k = ⟨Hashers.ext3WordOrZero row k⟩ := by
  unfold b3E32Word Hashers.ext3WordOrZero
  dsimp only
  simp only [Array.size_map]
  split
  · next h =>
    simp only [Array.getElem_map, Array.getElem?_eq_getElem h, Option.getD_some, ofE]
    cases k % 3 with
    | zero => rfl
    | succ m => cases m <;> rfl
  · next h =>
    have hnone : row[k / 3]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt h)
    simp only [hnone, Option.getD_none]
    have hd0 : (default : GoldilocksExt3).c0.val = 0 := goldilocks_zero_val
    have hd1 : (default : GoldilocksExt3).c1.val = 0 := goldilocks_zero_val
    have hd2 : (default : GoldilocksExt3).c2.val = 0 := goldilocks_zero_val
    cases k % 3 with
    | zero => rw [hd0]; rfl
    | succ m => cases m with
      | zero => rw [hd1]; rfl
      | succ _ => rw [hd2]; rfl

private theorem b3BlockOf_e32Row (row : Array GoldilocksExt3) (i : Nat) :
    b3BlockOf (.e32Row (row.map ofE)) i = Hashers.ext3RowBlock row i := by
  unfold b3BlockOf Hashers.ext3RowBlock Hashers.wordsBlock
  simp only [b3E32Word_map, F32.lo, F32.hi]

theorem b3CompressMerklePair_eq (l r : Digest) :
    b3CompressMerklePair l r = Blake3.deriveKeyPair v6MerkleCompressKey l r := by
  have hfl : Blake3.flagChunkStart ||| Blake3.flagChunkEnd ||| Blake3.flagRoot ||| Blake3.flagDeriveKeyMaterial = 75 := by
    decide
  have hlo : (0 : UInt64).toUInt32 = 0 := by decide
  have hhi : ((0 : UInt64) >>> 32).toUInt32 = 0 := by decide
  unfold b3CompressMerklePair Blake3.deriveKeyPair
  rw [hfl, ← b3Compress_eq, hlo, hhi]

theorem b3HashVk_eq (bs : ByteArray) :
    b3HashVk bs = Blake3Domain.verifyingKey.hash bs := by
  unfold b3HashVk Blake3Domain.hash
  exact b3HashWith_eq v6VkKey 64 bs.size (.bytes bs) (Blake3.bytesBlock bs) (b3BlockOf_bytes bs)

private theorem b3HashTranscriptSingle_eq (bs : ByteArray) :
    b3HashTranscriptSingle bs = blake3Transcript .v6Single bs := by
  unfold b3HashTranscriptSingle blake3Transcript Blake3.deriveKeyWithKey Blake3.deriveKeyBlocks
  rw [digestToBytes_eq]
  exact congrArg Digest.toBytes
    (b3HashWith_eq v6TranscriptSingleKey 64 bs.size (.bytes bs) (Blake3.bytesBlock bs) (b3BlockOf_bytes bs))

theorem b3HashLeafF32_eq (row : Array Goldilocks) :
    b3HashLeafF32 (row.map ofG) = (baseHasherSep .v6Batch).hashRows row := by
  unfold b3HashLeafF32 baseHasherSep Blake3.deriveKeyBlocks
  simp only [Array.size_map]
  exact b3HashWith_eq v6MerkleLeafKey 64 (8 * row.size) (.f32Row (row.map ofG))
    (Hashers.rowBlock row) (b3BlockOf_f32Row row)

theorem b3HashLeafE32_eq (row : Array GoldilocksExt3) :
    b3HashLeafE32 (row.map ofE) = (ext3HasherSep .v6Batch).hashRows row := by
  unfold b3HashLeafE32 ext3HasherSep Blake3.deriveKeyBlocks
  simp only [Array.size_map]
  exact b3HashWith_eq v6MerkleLeafKey 64 (24 * row.size) (.e32Row (row.map ofE))
    (Hashers.ext3RowBlock row) (b3BlockOf_e32Row row)

/-! ### 10.4 Monomorphic `v6` Single-Proof BLAKE3 Challenger -/

private theorem v6SeedPrefix_eq : v6SeedPrefix = "multi-stark/v6".toUTF8 := by
  apply ByteArray.ext
  decide

private theorem byteArray_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList :=
  ByteArray.toList_data_append

theorem v6Seed32_eq (p : KeyParams) : v6Seed32 p = v6Seed p := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  unfold v6Seed32 v6Seed
  dsimp only
  rw [v6SeedPrefix_eq]
  cases hp : p.stage1Pinning
  · simp only [Bool.false_eq_true, ↓reduceIte, pushU64Nat_toList, byteArray_append_toList,
      List.append_assoc, List.append_nil]
  · simp only [↓reduceIte, pushU64Nat_toList, byteArray_append_toList, List.append_assoc]

private theorem chalObserveBytes_eq (s : ChallengerState) (bs : ByteArray) :
    chalObserveBytes s bs = s.observeBytes bs := by
  unfold chalObserveBytes ChallengerState.observeBytes
  rw [appendBytes_eq]

theorem chalObserveBase_eq (s : ChallengerState) (a : Goldilocks) :
    chalObserveBase s (ofG a) = challenger3V6Single.observe s (.base a) := by
  unfold chalObserveBase challenger3V6Single challenger3Sep challenger3With ChallengerState.observe3
  dsimp only
  rw [chalObserveBytes_eq, F32.pushBytes_ofG, emptyWithCapacity_eq_empty]

theorem chalObserveExt_eq (s : ChallengerState) (e : GoldilocksExt3) :
    chalObserveExt s (ofE e) = challenger3V6Single.observe s (.ext e) := by
  unfold chalObserveExt challenger3V6Single challenger3Sep challenger3With ChallengerState.observe3
  dsimp only
  rw [chalObserveBytes_eq, E32.pushBytes_ofE, emptyWithCapacity_eq_empty]

theorem chalObserveDigest_eq (s : ChallengerState) (d : Digest) :
    chalObserveDigest s d = challenger3V6Single.observe s (.digest d) := by
  unfold chalObserveDigest challenger3V6Single challenger3Sep challenger3With ChallengerState.observe3
  dsimp only
  rw [chalObserveBytes_eq, digestToBytes_eq]

theorem chalObserveNat_eq (s : ChallengerState) {n : Nat} (hn : n < 2 ^ 64) :
    chalObserveNat s n = challenger3V6Single.observe s (Cryptix.CertiFRI.Stark.observeNat n) := by
  unfold chalObserveNat Cryptix.CertiFRI.Stark.observeNat
  rw [F32.ofNat_eq hn, chalObserveBase_eq]

private theorem bytesRevToListLoop_eq (b : ByteArray) :
    ∀ (rem i : Nat) (acc : List UInt8), i + rem = b.size →
      bytesRevToListLoop b i rem acc = (b.data.toList.drop i).reverse ++ acc
  | 0, i, acc, h => by
    have hge : b.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_eq h.symm
    simp [bytesRevToListLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold bytesRevToListLoop
    have hi : i < b.size := by omega
    simp only [hi, ↓reduceDIte]
    rw [bytesRevToListLoop_eq b rem (i + 1) _ (by omega)]
    have hdrop : b.data.toList.drop i = b.get i hi :: b.data.toList.drop (i + 1) := by
      have hi' : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
      rw [List.drop_eq_getElem_cons hi']
      rfl
    rw [hdrop, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem byteArray_toList_eq_data (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList
  have hloop : ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro i
    induction hrem : b.size - i generalizing i with
    | zero =>
      intro r
      unfold ByteArray.toList.loop
      have hge : ¬ (i < b.size) := by omega
      have hle : b.data.toList.length ≤ i := by
        rw [Array.length_toList]; change b.size ≤ i; omega
      simp [hge, List.drop_eq_nil_of_le hle]
    | succ rem ih =>
      intro r
      unfold ByteArray.toList.loop
      have hi : i < b.size := by omega
      simp only [hi, ↓reduceIte]
      rw [ih (i + 1) (by omega) (b.get! i :: r)]
      have hi' : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
      have hget : b.get! i = b.data.toList[i]'hi' := by
        simp [ByteArray.get!, hi]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
        ← List.drop_eq_getElem_cons hi']
  simpa using hloop 0 []

private theorem chalSampleByte_eq (s : ChallengerState) :
    chalSampleByte s = ChallengerState.sampleByte (blake3Transcript .v6Single) s := by
  unfold chalSampleByte ChallengerState.sampleByte
  cases hs : s.output with
  | cons b out => rfl
  | nil =>
    dsimp only
    rw [b3HashTranscriptSingle_eq]
    rw [bytesRevToListLoop_eq _ _ 0 [] (Nat.zero_add _)]
    simp only [List.drop_zero, List.append_nil, byteArray_toList_eq_data]
    cases (blake3Transcript .v6Single s.input).data.toList.reverse <;> rfl

theorem u32_combine4_toNat (x0 x1 x2 x3 : UInt8) :
    (x0.toUInt32 ||| (x1.toUInt32 <<< 8) ||| (x2.toUInt32 <<< 16) ||| (x3.toUInt32 <<< 24)).toNat =
      x0.toNat + 256 * x1.toNat + 65536 * x2.toNat + 16777216 * x3.toNat := by
  have hx0 := x0.toNat_lt; have hx1 := x1.toNat_lt; have hx2 := x2.toNat_lt; have hx3 := x3.toNat_lt
  have s8 : (x1.toUInt32 <<< 8).toNat = x1.toNat <<< 8 := by
    rw [UInt32.toNat_shiftLeft]
    have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
    rw [h8, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s16 : (x2.toUInt32 <<< 16).toNat = x2.toNat <<< 16 := by
    rw [UInt32.toNat_shiftLeft]
    have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
    rw [h16, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s24 : (x3.toUInt32 <<< 24).toNat = x3.toNat <<< 24 := by
    rw [UInt32.toNat_shiftLeft]
    have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
    rw [h24, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, UInt8.toNat_toUInt32, s8, s16, s24]
  rw [nat_or_shiftLeft_eq_add x0.toNat x1.toNat 8 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ x2.toNat 16 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ x3.toNat 24 (by omega)]
  omega

private theorem u64_or_shift_combine (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let lo : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    let hi : UInt32 := b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)
    lo.toUInt64 ||| (hi.toUInt64 <<< 32) =
      ((((((((((0 : UInt64) ||| (b0.toUInt64 <<< 0)) ||| (b1.toUInt64 <<< 8)) ||| (b2.toUInt64 <<< 16)) |||
        (b3.toUInt64 <<< 24)) ||| (b4.toUInt64 <<< 32)) ||| (b5.toUInt64 <<< 40)) |||
        (b6.toUInt64 <<< 48)) ||| (b7.toUInt64 <<< 56))) := by
  intro lo hi
  apply UInt64.toNat_inj.mp
  rw [u64_pack_toNat, u32_combine4_toNat b0 b1 b2 b3, u32_combine4_toNat b4 b5 b6 b7]
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  have hsh64 : ∀ (x : UInt8) (k : Nat), k ≤ 56 → (x.toUInt64 <<< UInt64.ofNat k).toNat = x.toNat <<< k := by
    intro x k hk
    have hx := x.toNat_lt
    rw [UInt64.toNat_shiftLeft]
    have hk64 : (UInt64.ofNat k).toNat % 64 = k := by
      rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hk64, UInt8.toNat_toUInt64, Nat.shiftLeft_eq]
    have hle : x.toNat * 2 ^ k < 2 ^ 64 := by
      have : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hk
      have : x.toNat * 2 ^ k ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) this
      omega
    exact Nat.mod_eq_of_lt hle
  simp only [UInt64.toNat_or]
  have s0 : (b0.toUInt64 <<< 0).toNat = b0.toNat <<< 0 := hsh64 b0 0 (by omega)
  have s8 : (b1.toUInt64 <<< 8).toNat = b1.toNat <<< 8 := hsh64 b1 8 (by omega)
  have s16 : (b2.toUInt64 <<< 16).toNat = b2.toNat <<< 16 := hsh64 b2 16 (by omega)
  have s24 : (b3.toUInt64 <<< 24).toNat = b3.toNat <<< 24 := hsh64 b3 24 (by omega)
  have s32 : (b4.toUInt64 <<< 32).toNat = b4.toNat <<< 32 := hsh64 b4 32 (by omega)
  have s40 : (b5.toUInt64 <<< 40).toNat = b5.toNat <<< 40 := hsh64 b5 40 (by omega)
  have s48 : (b6.toUInt64 <<< 48).toNat = b6.toNat <<< 48 := hsh64 b6 48 (by omega)
  have s56 : (b7.toUInt64 <<< 56).toNat = b7.toNat <<< 56 := hsh64 b7 56 (by omega)
  rw [s0, s8, s16, s24, s32, s40, s48, s56]
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [hz, Nat.zero_or, Nat.shiftLeft_zero]
  rw [nat_or_shiftLeft_eq_add b0.toNat b1.toNat 8 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b2.toNat 16 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b3.toNat 24 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b4.toNat 32 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b5.toNat 40 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b6.toNat 48 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b7.toNat 56 (by omega)]
  omega

private theorem chalSampleWord_eq (s : ChallengerState) :
    let sw := chalSampleWord s
    let sp := ChallengerState.sampleWord (blake3Transcript .v6Single) s
    (sw.lo.toUInt64 ||| (sw.hi.toUInt64 <<< 32)) = sp.1 ∧ sw.st = sp.2 := by
  simp only [chalSampleWord, chalSampleU32, ChallengerState.sampleWord, ChallengerState.sampleBytes,
    chalSampleByte_eq]
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s = p0
  rcases p0 with ⟨b0, s1⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s1 = p1
  rcases p1 with ⟨b1, s2⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s2 = p2
  rcases p2 with ⟨b2, s3⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s3 = p3
  rcases p3 with ⟨b3, s4⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s4 = p4
  rcases p4 with ⟨b4, s5⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s5 = p5
  rcases p5 with ⟨b5, s6⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s6 = p6
  rcases p6 with ⟨b6, s7⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s7 = p7
  rcases p7 with ⟨b7, s8⟩
  exact ⟨u64_or_shift_combine b0 b1 b2 b3 b4 b5 b6 b7, trivial⟩

private theorem chalSampleBaseLoop_eq :
    ∀ (fuel : Nat) (s : ChallengerState),
      chalSampleBaseLoop fuel s =
        (ChallengerState.sampleBaseWith (blake3Transcript .v6Single) fuel s).map
          fun (a, s') => (ofG a, s')
  | 0, _ => rfl
  | fuel + 1, s => by
    unfold chalSampleBaseLoop ChallengerState.sampleBaseWith
    by_cases he : s.exhausted
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have ⟨hw, hst⟩ := chalSampleWord_eq s
      rw [F32.ofCanonical?_eq, hw, hst]
      cases Goldilocks.ofCanonical? (ChallengerState.sampleWord (blake3Transcript .v6Single) s).1 with
      | some a => rfl
      | none => exact chalSampleBaseLoop_eq fuel _

theorem chalSampleExt3_eq (s : ChallengerState) :
    let (e, s') := chalSampleExt3 s
    let (eSpec, sSpec) := challenger3V6Single.sampleExt s
    e = ofE eSpec ∧ s' = sSpec := by
  unfold chalSampleExt3 challenger3V6Single challenger3Sep challenger3With
    ChallengerState.sampleExt3 ChallengerState.sampleExt3? ChallengerState.sampleBase
    ChallengerState.rejectionFuel
  dsimp only
  rw [chalSampleBaseLoop_eq]
  cases ChallengerState.sampleBaseWith (blake3Transcript .v6Single) 256 s with
  | none => exact ⟨ofE_zero.symm, rfl⟩
  | some p0 =>
    rcases p0 with ⟨c0, s1⟩
    simp only [Option.map_some]
    rw [chalSampleBaseLoop_eq]
    cases ChallengerState.sampleBaseWith (blake3Transcript .v6Single) 256 s1 with
    | none => exact ⟨ofE_zero.symm, rfl⟩
    | some p1 =>
      rcases p1 with ⟨c1, s2⟩
      simp only [Option.map_some]
      rw [chalSampleBaseLoop_eq]
      cases ChallengerState.sampleBaseWith (blake3Transcript .v6Single) 256 s2 with
      | none => exact ⟨ofE_zero.symm, rfl⟩
      | some p2 =>
        rcases p2 with ⟨c2, s3⟩
        exact ⟨rfl, rfl⟩

private theorem u32_mask_toNat (w : UInt32) {k : Nat} (hk : k < 32) :
    (w &&& (((1 : UInt32) <<< k.toUInt32) - 1)).toNat = w.toNat % 2 ^ k := by
  have hk32 : k.toUInt32.toNat % 32 = k := by
    have : k.toUInt32.toNat = k % 2 ^ 32 := uint32_ofNat_toNat_eq k
    rw [this, Nat.mod_eq_of_lt (a := k) (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt hk]
  have hsh : ((1 : UInt32) <<< k.toUInt32).toNat = 2 ^ k := by
    rw [UInt32.toNat_shiftLeft, hk32]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)
  have hsub : (((1 : UInt32) <<< k.toUInt32) - 1).toNat = 2 ^ k - 1 := by
    have hle : (1 : UInt32) ≤ (1 : UInt32) <<< k.toUInt32 := by
      rw [UInt32.le_iff_toNat_le, hsh]; exact Nat.two_pow_pos k
    rw [UInt32.toNat_sub_of_le _ _ hle, hsh]; rfl
  rw [UInt32.toNat_and, hsub, Nat.and_two_pow_sub_one_eq_mod]

private theorem chalSampleBits_eq (s : ChallengerState) (bits : Nat) :
    chalSampleBits s bits = challenger3V6Single.sampleBits s bits := by
  unfold chalSampleBits challenger3V6Single challenger3Sep challenger3With ChallengerState.sampleBits
  dsimp only
  have ⟨hw, hst⟩ := chalSampleWord_eq s
  have hpack := u64_pack_toNat (chalSampleWord s).lo (chalSampleWord s).hi
  have hlo := (chalSampleWord s).lo.toNat_lt
  have hhi := (chalSampleWord s).hi.toNat_lt
  have hsp : (ChallengerState.sampleWord (blake3Transcript .v6Single) s).1.toNat =
      (chalSampleWord s).lo.toNat + (chalSampleWord s).hi.toNat * 2 ^ 32 := by
    rw [← hw, hpack]
  rw [hst, hsp]
  congr 1
  by_cases h0 : bits = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mod_one]
  · have h0f : (bits == 0) = false := beq_false_of_ne h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt32 : bits < 32
    · simp only [hlt32, ↓reduceIte, u32_mask_toNat _ hlt32]
      have hpow : 2 ^ 32 = 2 ^ bits * 2 ^ (32 - bits) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (chalSampleWord s).hi.toNat (2 ^ bits), Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
    · simp only [hlt32, ↓reduceIte]
      by_cases h32 : bits = 32
      · subst h32; simp only [beq_self_eq_true, ↓reduceIte]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
      · have h32f : (bits == 32) = false := beq_false_of_ne h32
        simp only [h32f, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt64 : bits < 64
        · simp only [hlt64, ↓reduceIte, u32_mask_toNat _ (by omega : bits - 32 < 32)]
          have hpow : 2 ^ bits = 2 ^ 32 * 2 ^ (bits - 32) := by rw [← Nat.pow_add]; congr 1; omega
          have h42 : (4294967296 : Nat) = 2 ^ 32 := rfl
          rw [h42, hpow]
          have hrem : ((chalSampleWord s).lo.toNat + (chalSampleWord s).hi.toNat * 2 ^ 32) %
              (2 ^ 32 * 2 ^ (bits - 32)) =
              (chalSampleWord s).lo.toNat + ((chalSampleWord s).hi.toNat % 2 ^ (bits - 32)) * 2 ^ 32 := by
            have hq := Nat.div_add_mod (chalSampleWord s).hi.toNat (2 ^ (bits - 32))
            have hm := Nat.mod_lt (chalSampleWord s).hi.toNat (Nat.two_pow_pos (bits - 32))
            have hrewrite : (chalSampleWord s).lo.toNat + (chalSampleWord s).hi.toNat * 2 ^ 32 =
                ((chalSampleWord s).lo.toNat + ((chalSampleWord s).hi.toNat % 2 ^ (bits - 32)) * 2 ^ 32) +
                (2 ^ 32 * 2 ^ (bits - 32)) * ((chalSampleWord s).hi.toNat / 2 ^ (bits - 32)) := by
              have hmul : (chalSampleWord s).hi.toNat * 2 ^ 32 =
                  ((chalSampleWord s).hi.toNat % 2 ^ (bits - 32)) * 2 ^ 32 +
                  (2 ^ 32 * 2 ^ (bits - 32)) * ((chalSampleWord s).hi.toNat / 2 ^ (bits - 32)) := by
                have h1 := congrArg (· * 2 ^ 32) hq
                rw [Nat.add_mul] at h1
                have h2 : 2 ^ (bits - 32) * ((chalSampleWord s).hi.toNat / 2 ^ (bits - 32)) * 2 ^ 32 =
                    (2 ^ 32 * 2 ^ (bits - 32)) * ((chalSampleWord s).hi.toNat / 2 ^ (bits - 32)) := by
                  rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ (bits - 32)) (2 ^ 32)]
                rw [h2, Nat.add_comm] at h1
                exact h1.symm
              omega
            rw [hrewrite, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
            have hle : ((chalSampleWord s).hi.toNat % 2 ^ (bits - 32) + 1) * 2 ^ 32 ≤
                2 ^ (bits - 32) * 2 ^ 32 := Nat.mul_le_mul_right _ hm
            have : 2 ^ 32 * 2 ^ (bits - 32) = 2 ^ (bits - 32) * 2 ^ 32 := Nat.mul_comm _ _
            omega
          rw [hrem, Nat.mul_comm (2 ^ 32)]
        · simp only [hlt64, ↓reduceIte]
          have hge64 : 64 ≤ bits := by omega
          have hpow : 2 ^ 64 ≤ 2 ^ bits := Nat.pow_le_pow_right (by omega) hge64
          have h42 : (4294967296 : Nat) = 2 ^ 32 := rfl
          rw [h42, Nat.mul_comm (2 ^ 32), Nat.mod_eq_of_lt (by omega)]

theorem chalCheckWitness_eq (s : ChallengerState) (bits : Nat) (w : Goldilocks) :
    chalCheckWitness s bits (ofG w) = challenger3V6Single.checkWitness s bits w := by
  unfold chalCheckWitness Challenger.checkWitness
  have hok : ∀ st : ChallengerState, challenger3V6Single.ok st = !st.exhausted := fun _ => rfl
  rw [hok s]
  by_cases hex : s.exhausted
  · simp [hex]
  · simp only [hex, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : bits = 0
    · subst h0; simp
    · have h0f : (bits == 0) = false := beq_false_of_ne h0
      simp only [h0, h0f, Bool.false_eq_true, ↓reduceIte]
      rw [chalObserveBase_eq, chalSampleBits_eq, hok]

theorem chalSampleIndices_eq (bits : Nat) :
    ∀ (count : Nat) (s : ChallengerState) (acc : Array Nat),
      (chalSampleIndices bits count s acc).toList =
        acc.toList ++ challenger3V6Single.sampleIndices bits count s
  | 0, _, acc => by simp [chalSampleIndices, Challenger.sampleIndices]
  | count + 1, s, acc => by
    unfold chalSampleIndices Challenger.sampleIndices
    rw [chalSampleBits_eq]
    rw [chalSampleIndices_eq bits count _ _]
    simp [Array.toList_push, List.append_assoc]


end Proofs

end Ix.Cert.MultiStark.OuterCompiled
