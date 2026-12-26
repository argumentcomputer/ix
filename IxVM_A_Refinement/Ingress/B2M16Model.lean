import Cryptix.CertiBlake2b
import Cryptix.B2M16
import Ix.Address.Pure

/-! # Pure `Cryptix.B2M16` tree & binary merge-stack model (`IxVM_A_Refinement.Ingress.B2M16Model`)

Standalone pure Lean model of `Cryptix.B2M16` (`BLAKE2b-512` 16 KiB streaming Merkle tree)
with zero circuit, `IxVM_A`, `IxCC*`, or `MultiStark*` dependencies:

* `leafInit64`, `nodeInit64` and exact equivalences `leafInit64_eq`, `nodeInit64_eq` to
  `Cryptix.CertiBlake2b.initState512` on `leafSalt` / `nodeSalt` and `DomainTag.ixB2mLeaf` /
  `DomainTag.ixB2mNode`;
* `b2m16TreeDigest`, `b2m16NodeTree`, `hashSubtree_fst_eq_b2m16TreeDigest`,
  `root_eq_b2m16NodeTree`;
* `leftSplit_pow2_add`, `leftSplit_pow64_add`, `b2m16NodeTree_one`,
  `b2m16NodeTree_split_lt64`, `b2m16NodeTree_split_64`;
* `finalizeStack64D`, `Full64Rep`, `BinStackRep`, `StackRep64`, `StackRep64_zero`,
  `StackRep64_finalize`.
-/

set_option autoImplicit false

namespace IxVM.Refinement.Ingress

open Cryptix.CertiBlake2b
open Cryptix.B2M16

/-! ## Domain-separated `IxB2mLeaf` & `IxB2mNode` initializers -/

/-- Exact RFC 7693 initial chaining value for `IxB2mLeaf` (`personal = "ix/b2m/leaf/v1\0\0"`,
`salt = idx_u64_le || len_u32_le || is_root_u32_le`). -/
def leafInit64 (idx : UInt64) (len : UInt32) (isRoot : Bool) : Digest64 :=
  ⟨0x6a09e667f2bdc948,
   0xbb67ae8584caa73b,
   0x3c6ef372fe94f82b,
   0xa54ff53a5f1d36f1,
   0x510e527fade682d1 ^^^ idx,
   0x9b05688c2b3e6c1f ^^^ (len.toNat.toUInt64 + if isRoot then 4294967296 else 0),
   0x73acb499996ec502,
   0x5be0fc6f3c18401c⟩

/-- Exact RFC 7693 initial chaining value for `IxB2mNode` (`personal = "ix/b2m/node/v1\0\0"`,
`salt = is_root_u32_le || 0u96`). -/
def nodeInit64 (isRoot : Bool) : Digest64 :=
  ⟨0x6a09e667f2bdc948,
   0xbb67ae8584caa73b,
   0x3c6ef372fe94f82b,
   0xa54ff53a5f1d36f1,
   if isRoot then 0x510e527fade682d0 else 0x510e527fade682d1,
   0x9b05688c2b3e6c1f,
   0x71acb499996ec502,
   0x5be0fc6f3c1b4516⟩

private theorem nat_or_shift_eq (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.shiftLeft_eq]
  by_cases hi : i < k
  · have hlow : (b * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [show ¬ k ≤ i by omega]
    have hadd : (a + b * 2 ^ k).testBit i = a.testBit i := by
      have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
        rw [hk, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have hge : 1 ≤ k - i := by omega
      have heven : 2 ∣ 2 ^ (k - i) :=
        Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 hge)
      obtain ⟨m, hm⟩ := heven
      have h1 : (a + b * 2 ^ k).testBit i = ((a + b * 2 ^ k) / 2 ^ i).testBit 0 := by
        rw [Nat.testBit_div_two_pow, Nat.zero_add]
      have h2 : a.testBit i = (a / 2 ^ i).testBit 0 := by
        rw [Nat.testBit_div_two_pow, Nat.zero_add]
      rw [h1, h2, Nat.testBit_zero, Nat.testBit_zero, hdiv, hm, ← Nat.mul_assoc,
        Nat.mul_comm b 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hlow, Bool.or_false, hadd]
  · have hlow : a.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.mul_comm b (2 ^ k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    have h1 : (a + b * 2 ^ k).testBit i = ((a + b * 2 ^ k) / 2 ^ k).testBit (i - k) := by
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [hlow, Bool.false_or, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul]
    simp only [show k ≤ i by omega, decide_true, Bool.true_and]
    rw [Nat.mul_comm (2 ^ k) b, h1, hdiv]

theorem word64_toNat_eq_b2m (bytes : ByteArray) (i : Nat) :
    (word64 bytes i).toNat =
      (byteOrZero bytes i).toNat +
        256 * ((byteOrZero bytes (i + 1)).toNat +
          256 * ((byteOrZero bytes (i + 2)).toNat +
            256 * ((byteOrZero bytes (i + 3)).toNat +
              256 * ((byteOrZero bytes (i + 4)).toNat +
                256 * ((byteOrZero bytes (i + 5)).toNat +
                  256 * ((byteOrZero bytes (i + 6)).toNat +
                    256 * (byteOrZero bytes (i + 7)).toNat)))))) := by
  unfold word64
  have hb0 := (byteOrZero bytes i).toNat_lt
  have hb1 := (byteOrZero bytes (i + 1)).toNat_lt
  have hb2 := (byteOrZero bytes (i + 2)).toNat_lt
  have hb3 := (byteOrZero bytes (i + 3)).toNat_lt
  have hb4 := (byteOrZero bytes (i + 4)).toNat_lt
  have hb5 := (byteOrZero bytes (i + 5)).toNat_lt
  have hb6 := (byteOrZero bytes (i + 6)).toNat_lt
  have hb7 := (byteOrZero bytes (i + 7)).toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    show (8 : UInt64).toNat % 64 = 8 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (24 : UInt64).toNat % 64 = 24 from rfl,
    show (32 : UInt64).toNat % 64 = 32 from rfl,
    show (40 : UInt64).toNat % 64 = 40 from rfl,
    show (48 : UInt64).toNat % 64 = 48 from rfl,
    show (56 : UInt64).toNat % 64 = 56 from rfl]
  have hs : ∀ (x sh : Nat), x < 256 → sh ≤ 56 → (x <<< sh) % 2 ^ 64 = x <<< sh :=
    fun x sh hx hsh => by
      rw [Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos sh))
        (by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hs _ 8 hb1 (by omega), hs _ 16 hb2 (by omega), hs _ 24 hb3 (by omega),
      hs _ 32 hb4 (by omega), hs _ 40 hb5 (by omega), hs _ 48 hb6 (by omega),
      hs _ 56 hb7 (by omega)]
  rw [nat_or_shift_eq _ _ 8 (by omega),
      nat_or_shift_eq _ _ 16 (by omega),
      nat_or_shift_eq _ _ 24 (by omega),
      nat_or_shift_eq _ _ 32 (by omega),
      nat_or_shift_eq _ _ 40 (by omega),
      nat_or_shift_eq _ _ 48 (by omega),
      nat_or_shift_eq _ _ 56 (by omega)]
  omega

private theorem u64_byte_shift (w : UInt64) (sh : Nat) (hsh : sh < 64) :
    ((w >>> UInt64.ofNat sh).toUInt8).toNat = (w.toNat / 2 ^ sh) % 256 := by
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have h1 : (UInt64.ofNat sh).toNat % 64 = sh := by
    simp only [UInt64.toNat_ofNat']
    have hlt64 : sh < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hsh]
  rw [h1, Nat.shiftRight_eq_div_pow]

private theorem u32_byte_shift (w : UInt32) (sh : Nat) (hsh : sh < 32) :
    ((w >>> UInt32.ofNat sh).toUInt8).toNat = (w.toNat / 2 ^ sh) % 256 := by
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
  have h1 : (UInt32.ofNat sh).toNat % 32 = sh := by
    simp only [UInt32.toNat_ofNat']
    have hlt32 : sh < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hsh]
  rw [h1, Nat.shiftRight_eq_div_pow]

theorem byteOrZero_mk_b2m (ls : List UInt8) (i : Nat) :
    byteOrZero ⟨ls.toArray⟩ i = ls[i]?.getD 0 := by
  unfold byteOrZero
  have hsz : (⟨ls.toArray⟩ : ByteArray).size = ls.length := by
    simp [ByteArray.size]
  by_cases hi : i < ls.length
  · have hba : i < (⟨ls.toArray⟩ : ByteArray).size := by rw [hsz]; exact hi
    simp only [hba, ↓reduceDIte, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  · have hba : ¬ i < (⟨ls.toArray⟩ : ByteArray).size := by rw [hsz]; exact hi
    simp only [hba, ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]

private theorem leafSalt_eq_array (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    leafSalt idx len isRoot =
      ⟨#[idx.toUInt8, (idx >>> 8).toUInt8, (idx >>> 16).toUInt8, (idx >>> 24).toUInt8,
         (idx >>> 32).toUInt8, (idx >>> 40).toUInt8, (idx >>> 48).toUInt8, (idx >>> 56).toUInt8,
         len.toUInt8, (len >>> 8).toUInt8, (len >>> 16).toUInt8, (len >>> 24).toUInt8,
         (if isRoot then (1 : UInt8) else 0), 0, 0, 0]⟩ := by
  have he : ByteArray.emptyWithCapacity 16 = ⟨#[]⟩ := by decide
  cases isRoot <;> simp [leafSalt, pushWord64, pushWord32, he, ByteArray.push]

/-- Exact equivalence of `leafInit64` to `initState512 (leafSalt ...) DomainTag.ixB2mLeaf.personal`. -/
theorem leafInit64_eq (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    leafInit64 idx len isRoot =
      initState512 (leafSalt idx len isRoot) DomainTag.ixB2mLeaf.personal := by
  have hSalt0 : word64 (leafSalt idx len isRoot) 0 = idx := by
    apply UInt64.toNat_inj.mp
    rw [word64_toNat_eq_b2m, leafSalt_eq_array]
    simp only [byteOrZero_mk_b2m, Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    change idx.toUInt8.toNat + 256 * ((idx >>> UInt64.ofNat 8).toUInt8.toNat +
      256 * ((idx >>> UInt64.ofNat 16).toUInt8.toNat + 256 * ((idx >>> UInt64.ofNat 24).toUInt8.toNat +
      256 * ((idx >>> UInt64.ofNat 32).toUInt8.toNat + 256 * ((idx >>> UInt64.ofNat 40).toUInt8.toNat +
      256 * ((idx >>> UInt64.ofNat 48).toUInt8.toNat + 256 * (idx >>> UInt64.ofNat 56).toUInt8.toNat)))))) = idx.toNat
    rw [UInt64.toNat_toUInt8, u64_byte_shift idx 8 (by omega), u64_byte_shift idx 16 (by omega),
        u64_byte_shift idx 24 (by omega), u64_byte_shift idx 32 (by omega),
        u64_byte_shift idx 40 (by omega), u64_byte_shift idx 48 (by omega),
        u64_byte_shift idx 56 (by omega)]
    have hidx := idx.toNat_lt
    omega
  have hSalt8 : word64 (leafSalt idx len isRoot) 8 =
      len.toNat.toUInt64 + if isRoot then 4294967296 else 0 := by
    apply UInt64.toNat_inj.mp
    rw [word64_toNat_eq_b2m, leafSalt_eq_array]
    simp only [byteOrZero_mk_b2m, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    change len.toUInt8.toNat + 256 * ((len >>> UInt32.ofNat 8).toUInt8.toNat +
      256 * ((len >>> UInt32.ofNat 16).toUInt8.toNat + 256 * ((len >>> UInt32.ofNat 24).toUInt8.toNat +
      256 * ((if isRoot then (1 : UInt8) else 0).toNat + 256 * (0 + 256 * (0 + 256 * 0)))))) =
      (len.toNat.toUInt64 + if isRoot then 4294967296 else 0).toNat
    rw [UInt32.toNat_toUInt8, u32_byte_shift len 8 (by omega), u32_byte_shift len 16 (by omega),
        u32_byte_shift len 24 (by omega)]
    have hlen : len.toNat < 2 ^ 32 := len.toNat_lt
    have hrhs : (len.toNat.toUInt64 + if isRoot then (4294967296 : UInt64) else 0).toNat =
        len.toNat + if isRoot then 4294967296 else 0 := by
      have hl64 : len.toNat.toUInt64.toNat = len.toNat := by
        simp only [Nat.toUInt64, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      cases isRoot
      · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, hl64,
          show (0 : UInt64).toNat = 0 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      · simp only [↓reduceIte, UInt64.toNat_add, hl64,
          show (4294967296 : UInt64).toNat = 4294967296 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hrhs]
    cases isRoot
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : UInt8).toNat = 0 from rfl]
      omega
    · simp only [↓reduceIte, show (1 : UInt8).toNat = 1 from rfl]
      omega
  have hw0 : iv.w0 ^^^ ((0x01010000 : UInt64) ||| ((0 : UInt8).toUInt64 <<< 8) ||| (64 : UInt8).toUInt64) =
      0x6a09e667f2bdc948 := by decide
  have hw6 : iv.w6 ^^^ word64 DomainTag.ixB2mLeaf.personal 0 = 0x73acb499996ec502 := by decide
  have hw7 : iv.w7 ^^^ word64 DomainTag.ixB2mLeaf.personal 8 = 0x5be0fc6f3c18401c := by decide
  unfold leafInit64 initState512 initState
  dsimp only
  rw [hw0, hw6, hw7, hSalt0, hSalt8]
  rfl

/-- Exact equivalence of `nodeInit64` to `initState512 (nodeSalt ...) DomainTag.ixB2mNode.personal`. -/
theorem nodeInit64_eq (isRoot : Bool) :
    nodeInit64 isRoot =
      initState512 (nodeSalt isRoot) DomainTag.ixB2mNode.personal := by
  cases isRoot <;> decide

/-! ## Outboard-free `B2M16` subtree specification & `leftSplit` properties -/

/-- Outboard-free pure `Digest64` tree root of `bytes`'s chunks `[startChunk .. startChunk + count)`. -/
def b2m16TreeDigest (bytes : ByteArray) (startChunk count : Nat) (isRoot : Bool) :
    Nat → Digest64
  | 0 => Digest64.zero
  | fuel + 1 =>
    if count ≤ 1 then
      let start := startChunk * chunkSize
      let len := chunkLen bytes.size startChunk
      hashLeaf (bytes.extract start (start + len)) startChunk.toUInt64 isRoot
    else
      let split := leftSplit count
      let leftCv := b2m16TreeDigest bytes startChunk split false fuel
      let rightCv := b2m16TreeDigest bytes (startChunk + split) (count - split) false fuel
      hashNode leftCv rightCv isRoot

/-- Canonical `B2M16` subtree root over `[startChunk .. startChunk + count)` with full fuel. -/
def b2m16NodeTree (bytes : ByteArray) (startChunk count : Nat) (isRoot : Bool) : Digest64 :=
  b2m16TreeDigest bytes startChunk count isRoot (count + 1)

theorem hashSubtree_fst_eq_b2m16TreeDigest (bytes : ByteArray) :
    ∀ (fuel startChunk count : Nat) (isRoot : Bool) (outboard : ByteArray),
      (hashSubtree bytes startChunk count isRoot outboard fuel).1 =
        b2m16TreeDigest bytes startChunk count isRoot fuel
  | 0, _, _, _, _ => rfl
  | fuel + 1, startChunk, count, isRoot, outboard => by
    unfold hashSubtree b2m16TreeDigest
    split
    · rfl
    · dsimp only
      rw [← hashSubtree_fst_eq_b2m16TreeDigest bytes fuel startChunk (leftSplit count) false,
          ← hashSubtree_fst_eq_b2m16TreeDigest bytes fuel (startChunk + leftSplit count)
              (count - leftSplit count) false]

theorem root_eq_b2m16NodeTree (bytes : ByteArray) :
    Cryptix.B2M16.root bytes = b2m16NodeTree bytes 0 (chunkCount bytes.size) true := by
  unfold Cryptix.B2M16.root hashAndOutboard b2m16NodeTree
  exact hashSubtree_fst_eq_b2m16TreeDigest bytes (chunkCount bytes.size + 1) 0
    (chunkCount bytes.size) true _

private theorem largestPow2LtAux_pos (fuel p n : Nat) (hp : 0 < p) :
    0 < largestPow2LtAux fuel p n := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    unfold largestPow2LtAux
    split
    · exact ih (p * 2) (by omega)
    · exact hp

private theorem largestPow2LtAux_lt (fuel p n : Nat) (hpn : p < n) :
    largestPow2LtAux fuel p n < n := by
  induction fuel generalizing p with
  | zero => exact hpn
  | succ fuel ih =>
    unfold largestPow2LtAux
    split
    · next h => exact ih (p * 2) h
    · exact hpn

private theorem leftSplit_pos {n : Nat} (hn : 2 ≤ n) : 0 < leftSplit n := by
  unfold leftSplit
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
  exact largestPow2LtAux_pos 64 1 n (by omega)

private theorem leftSplit_lt {n : Nat} (hn : 2 ≤ n) : leftSplit n < n := by
  unfold leftSplit
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
  exact largestPow2LtAux_lt 64 1 n (by omega)

private theorem largestPow2LtAux_exact :
    ∀ (fuel a k r : Nat), a ≤ k → k < a + fuel → 1 ≤ r → r ≤ 2 ^ k →
      largestPow2LtAux fuel (2 ^ a) (2 ^ k + r) = 2 ^ k
  | 0, a, k, _, hak, hlt, _, _ => by omega
  | fuel + 1, a, k, r, hak, hlt, hr1, hr2 => by
    unfold largestPow2LtAux
    by_cases hEq : a = k
    · subst hEq
      have hnot : ¬ (2 ^ a * 2 < 2 ^ a + r) := by omega
      simp only [hnot, ↓reduceIte]
    · have hpow : 2 ^ (a + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hstep : 2 ^ a * 2 < 2 ^ k + r := by
        rw [← Nat.pow_succ]; omega
      simp only [hstep, ↓reduceIte]
      rw [← Nat.pow_succ]
      exact largestPow2LtAux_exact fuel (a + 1) k r (by omega) (by omega) hr1 hr2

private theorem largestPow2LtAux_cap :
    ∀ (fuel a r : Nat), 1 ≤ r →
      largestPow2LtAux fuel (2 ^ a) (2 ^ (a + fuel) + r) = 2 ^ (a + fuel)
  | 0, _, _, _ => rfl
  | fuel + 1, a, r, hr => by
    unfold largestPow2LtAux
    have hpow : 2 ^ (a + 1) ≤ 2 ^ (a + (fuel + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : 2 ^ a * 2 < 2 ^ (a + (fuel + 1)) + r := by
      rw [← Nat.pow_succ]; omega
    simp only [hstep, ↓reduceIte]
    rw [← Nat.pow_succ, show a + (fuel + 1) = (a + 1) + fuel by omega]
    exact largestPow2LtAux_cap fuel (a + 1) r hr

/-- Exact `leftSplit` characterization below height 64: `leftSplit (2^k + r) = 2^k` for `k < 64, 1 ≤ r ≤ 2^k`. -/
theorem leftSplit_pow2_add {k r : Nat} (hk : k < 64) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ k) :
    leftSplit (2 ^ k + r) = 2 ^ k := by
  unfold leftSplit
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  simp only [show ¬ 2 ^ k + r ≤ 1 by omega, ↓reduceIte]
  simpa using largestPow2LtAux_exact 64 0 k r (by omega) (by omega) hr1 hr2

/-- Exact `leftSplit` characterization at the 64-bit cap: `leftSplit (2^64 + r) = 2^64` for all `r ≥ 1`. -/
theorem leftSplit_pow64_add {r : Nat} (hr : 1 ≤ r) :
    leftSplit (2 ^ 64 + r) = 2 ^ 64 := by
  unfold leftSplit
  simp only [show ¬ 2 ^ 64 + r ≤ 1 by omega, ↓reduceIte]
  simpa using largestPow2LtAux_cap 64 0 r hr

private theorem b2m16TreeDigest_fuel_indep (bytes : ByteArray) :
    ∀ (count fuel1 fuel2 startChunk : Nat) (isRoot : Bool),
      1 ≤ count → count ≤ fuel1 → count ≤ fuel2 →
      b2m16TreeDigest bytes startChunk count isRoot fuel1 =
        b2m16TreeDigest bytes startChunk count isRoot fuel2 := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    intro fuel1 fuel2 startChunk isRoot h1 hf1 hf2
    cases fuel1 with
    | zero => omega
    | succ f1 =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        unfold b2m16TreeDigest
        by_cases hle : count ≤ 1
        · simp only [hle, ↓reduceIte]
        · simp only [hle, ↓reduceIte]
          have hge2 : 2 ≤ count := by omega
          have hsp_pos := leftSplit_pos hge2
          have hsp_lt := leftSplit_lt hge2
          have hL := ih (leftSplit count) hsp_lt f1 f2 startChunk false hsp_pos (by omega) (by omega)
          have hR := ih (count - leftSplit count) (by omega) f1 f2 (startChunk + leftSplit count)
            false (by omega) (by omega) (by omega)
          rw [hL, hR]

/-- Single-chunk simplification of `b2m16NodeTree`. -/
theorem b2m16NodeTree_one (bytes : ByteArray) (startChunk : Nat) (isRoot : Bool) :
    b2m16NodeTree bytes startChunk 1 isRoot =
      hashLeaf (bytes.extract (startChunk * chunkSize)
        (startChunk * chunkSize + chunkLen bytes.size startChunk)) startChunk.toUInt64 isRoot := by
  unfold b2m16NodeTree b2m16TreeDigest
  simp only [Nat.le_refl, ↓reduceIte]

/-- Tree split composition below height 64: for `k < 64` and `1 ≤ r ≤ 2^k`,
`b2m16NodeTree` splits cleanly at `2^k`. -/
theorem b2m16NodeTree_split_lt64 (bytes : ByteArray) (s k r : Nat) (isRoot : Bool)
    (hk : k < 64) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ k) :
    b2m16NodeTree bytes s (2 ^ k + r) isRoot =
      hashNode (b2m16NodeTree bytes s (2 ^ k) false)
               (b2m16NodeTree bytes (s + 2 ^ k) r false) isRoot := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hgt1 : ¬ 2 ^ k + r ≤ 1 := by omega
  unfold b2m16NodeTree
  rw [b2m16TreeDigest]
  simp only [hgt1, ↓reduceIte, leftSplit_pow2_add hk hr1 hr2, Nat.add_sub_cancel_left]
  rw [b2m16TreeDigest_fuel_indep bytes (2 ^ k) (2 ^ k + r) (2 ^ k + 1) s false
        hpos (by omega) (by omega),
      b2m16TreeDigest_fuel_indep bytes r (2 ^ k + r) (r + 1) (s + 2 ^ k) false
        hr1 (by omega) (by omega)]

/-- Tree split composition at the height-64 cap: for any `r ≥ 1`,
`b2m16NodeTree` splits cleanly at `2^64`. -/
theorem b2m16NodeTree_split_64 (bytes : ByteArray) (s r : Nat) (isRoot : Bool) (hr1 : 1 ≤ r) :
    b2m16NodeTree bytes s (2 ^ 64 + r) isRoot =
      hashNode (b2m16NodeTree bytes s (2 ^ 64) false)
               (b2m16NodeTree bytes (s + 2 ^ 64) r false) isRoot := by
  have hgt1 : ¬ 2 ^ 64 + r ≤ 1 := by omega
  unfold b2m16NodeTree
  rw [b2m16TreeDigest]
  simp only [hgt1, ↓reduceIte, leftSplit_pow64_add hr1, Nat.add_sub_cancel_left]
  rw [b2m16TreeDigest_fuel_indep bytes (2 ^ 64) (2 ^ 64 + r) (2 ^ 64 + 1) s false
        (by omega) (by omega) (by omega),
      b2m16TreeDigest_fuel_indep bytes r (2 ^ 64 + r) (r + 1) (s + 2 ^ 64) false
        hr1 (by omega) (by omega)]

/-! ## Binary merge-stack invariants & finalization -/

/-- Fold a non-empty CV stack right-to-left with `rightCV`, applying `isRoot = true`
strictly on the final (bottom-most) parent merge. -/
def finalizeStack64D (rightCV left : Digest64) : List Digest64 → Digest64
  | [] => hashNode left rightCV true
  | next :: rest => finalizeStack64D (hashNode left rightCV false) next rest

/-- Bottom stack invariant: `stack` holds exact `q` full `2^64`-chunk trees for
`[0 .. q * 2^64)` ordered top = newest (`q - 1`) to bottom = oldest (`0`). -/
def Full64Rep (bytes : ByteArray) : Nat → List Digest64 → Prop
  | 0, stack => stack = []
  | q + 1, stack =>
    ∃ cv rest, stack = cv :: rest ∧
      cv = b2m16NodeTree bytes (q * 2 ^ 64) (2 ^ 64) false ∧
      Full64Rep bytes q rest

/-- Top binary-tree stack invariant over `[base .. base + r * 2^k)` (`k ≤ 64`, `r < 2^(64 - k)`). -/
def BinStackRep (bytes : ByteArray) (base : Nat) : Nat → Nat → List Digest64 → Prop
  | k, r, stack =>
    if _h0 : r = 0 then
      stack = []
    else if r % 2 = 0 then
      BinStackRep bytes base (k + 1) (r / 2) stack
    else
      ∃ cv rest,
        stack = cv :: rest ∧
        cv = b2m16NodeTree bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false ∧
        BinStackRep bytes base (k + 1) (r / 2) rest
termination_by _ r _ => r
decreasing_by all_goals omega

/-- Full unconditional stack invariant for `t` completed chunks (`t = q * 2^64 + r`, `r < 2^64`). -/
def StackRep64 (bytes : ByteArray) (t : Nat) (stack : List Digest64) : Prop :=
  ∃ top bot, stack = top ++ bot ∧
    BinStackRep bytes ((t / 2 ^ 64) * 2 ^ 64) 0 (t % 2 ^ 64) top ∧
    Full64Rep bytes (t / 2 ^ 64) bot

theorem StackRep64_zero (bytes : ByteArray) : StackRep64 bytes 0 [] := by
  refine ⟨[], [], rfl, ?_, rfl⟩
  rw [BinStackRep.eq_def]
  simp

private theorem Full64Rep_finalize (bytes : ByteArray) :
    ∀ (q : Nat) (bot : List Digest64) (rightCount : Nat),
      Full64Rep bytes q bot → 1 ≤ rightCount →
      match bot with
      | [] => q = 0
      | left :: rest =>
        finalizeStack64D (b2m16NodeTree bytes (q * 2 ^ 64) rightCount false) left rest =
          b2m16NodeTree bytes 0 (q * 2 ^ 64 + rightCount) true
  | 0, bot, _, hbot, _ => by
    unfold Full64Rep at hbot; subst hbot; rfl
  | q + 1, bot, rightCount, hbot, hr => by
    obtain ⟨cv, rest, rfl, rfl, hrest⟩ := hbot
    dsimp only
    cases rest with
    | nil =>
      cases q with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, finalizeStack64D]
        exact (b2m16NodeTree_split_64 bytes 0 rightCount true hr).symm
      | succ q' =>
        obtain ⟨_, _, hne, _, _⟩ := hrest
        cases hne
    | cons next rest' =>
      simp only [finalizeStack64D]
      have hmerge :
          hashNode (b2m16NodeTree bytes (q * 2 ^ 64) (2 ^ 64) false)
            (b2m16NodeTree bytes ((q + 1) * 2 ^ 64) rightCount false) false =
          b2m16NodeTree bytes (q * 2 ^ 64) (2 ^ 64 + rightCount) false := by
        rw [show (q + 1) * 2 ^ 64 = q * 2 ^ 64 + 2 ^ 64 by rw [Nat.succ_mul]]
        exact (b2m16NodeTree_split_64 bytes (q * 2 ^ 64) rightCount false hr).symm
      rw [hmerge]
      have ih := Full64Rep_finalize bytes q (next :: rest') (2 ^ 64 + rightCount) hrest (by omega)
      dsimp only at ih
      rw [ih, show q * 2 ^ 64 + (2 ^ 64 + rightCount) = (q + 1) * 2 ^ 64 + rightCount by
        rw [Nat.succ_mul]; omega]

private theorem BinStackRep_finalize (bytes : ByteArray) (base : Nat) :
    ∀ (k r : Nat) (top bot : List Digest64) (rightCount : Nat),
      k ≤ 64 → r < 2 ^ (64 - k) →
      BinStackRep bytes base k r top →
      1 ≤ rightCount → rightCount ≤ 2 ^ k →
      match top ++ bot with
      | [] => r = 0 ∧ bot = []
      | left :: rest =>
        match bot with
        | [] =>
          finalizeStack64D (b2m16NodeTree bytes (base + r * 2 ^ k) rightCount false) left rest =
            b2m16NodeTree bytes base (r * 2 ^ k + rightCount) true
        | bHead :: bTail =>
          finalizeStack64D (b2m16NodeTree bytes (base + r * 2 ^ k) rightCount false) left rest =
            finalizeStack64D (b2m16NodeTree bytes base (r * 2 ^ k + rightCount) false) bHead bTail
  | k, r, top, bot, rightCount, hk, hr, hbin, hr1, hr2 => by
    by_cases h0 : r = 0
    · subst h0
      rw [BinStackRep.eq_def] at hbin
      simp only [↓reduceDIte] at hbin
      subst hbin
      cases bot with
      | nil => exact ⟨rfl, rfl⟩
      | cons bHead bTail => simp
    · have hkLt : k < 64 := by
        by_cases h64 : k = 64
        · subst h64; simp at hr; omega
        · omega
      by_cases he : r % 2 = 0
      · rw [BinStackRep.eq_def] at hbin
        simp only [h0, ↓reduceDIte, he, ↓reduceIte] at hbin
        have hrHalf : r / 2 < 2 ^ (64 - (k + 1)) := by
          have : 64 - k = (64 - (k + 1)) + 1 := by omega
          rw [this, Nat.pow_succ] at hr; omega
        have hrEq : (r / 2) * 2 ^ (k + 1) = r * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]; congr 1; omega
        have ih := BinStackRep_finalize bytes base (k + 1) (r / 2) top bot rightCount
          (by omega) hrHalf hbin hr1 (by rw [Nat.pow_succ]; omega)
        rw [hrEq] at ih
        generalize htb : top ++ bot = s at ih ⊢
        cases s with
        | nil => exact absurd ih.1 (by omega)
        | cons left rest => exact ih
      · rw [BinStackRep.eq_def] at hbin
        simp only [h0, ↓reduceDIte, he, ↓reduceIte] at hbin
        obtain ⟨cv, rest, rfl, rfl, hrest⟩ := hbin
        have hstartEq : base + (r - 1) * 2 ^ k + 2 ^ k = base + r * 2 ^ k := by
          cases r with
          | zero => omega
          | succ r' => simp [Nat.succ_mul]; omega
        have hrHalf : r / 2 < 2 ^ (64 - (k + 1)) := by
          have : 64 - k = (64 - (k + 1)) + 1 := by omega
          rw [this, Nat.pow_succ] at hr; omega
        have hrEq : (r / 2) * 2 ^ (k + 1) = (r - 1) * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]; congr 1; omega
        simp only [List.cons_append]
        cases hrb : rest ++ bot with
        | nil =>
          have hnil := List.append_eq_nil_iff.mp hrb
          obtain ⟨rfl, rfl⟩ := hnil
          have hr1Eq : r = 1 := by
            by_cases h1 : r = 1
            · exact h1
            · have ih := BinStackRep_finalize bytes base (k + 1) (r / 2) [] [] (2 ^ k + rightCount)
                (by omega) hrHalf hrest (by omega) (by rw [Nat.pow_succ]; omega)
              simp at ih; omega
          subst hr1Eq
          simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul, finalizeStack64D]
          exact (b2m16NodeTree_split_lt64 bytes base k rightCount true hkLt hr1 hr2).symm
        | cons next rem =>
          simp only [finalizeStack64D]
          have hmerge :
              hashNode (b2m16NodeTree bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false)
                (b2m16NodeTree bytes (base + r * 2 ^ k) rightCount false) false =
              b2m16NodeTree bytes (base + (r / 2) * 2 ^ (k + 1)) (2 ^ k + rightCount) false := by
            rw [← hstartEq, ← hrEq]
            exact (b2m16NodeTree_split_lt64 bytes (base + (r / 2) * 2 ^ (k + 1)) k rightCount false
              hkLt hr1 hr2).symm
          rw [hmerge]
          have ih := BinStackRep_finalize bytes base (k + 1) (r / 2) rest bot (2 ^ k + rightCount)
            (by omega) hrHalf hrest (by omega) (by rw [Nat.pow_succ]; omega)
          rw [hrb] at ih
          have hcnt : (r / 2) * 2 ^ (k + 1) + (2 ^ k + rightCount) = r * 2 ^ k + rightCount := by
            rw [hrEq]
            cases r with
            | zero => omega
            | succ r' => simp [Nat.succ_mul]; omega
          rw [hcnt] at ih
          exact ih
termination_by _ r _ _ _ => r
decreasing_by all_goals omega

/-- Finalizing a valid `StackRep64` with the last chunk `t` produces
`b2m16NodeTree bytes 0 (t + 1) true`. -/
theorem StackRep64_finalize (bytes : ByteArray) (t : Nat) :
    ∀ (stack : List Digest64), StackRep64 bytes t stack →
    match stack with
    | [] => t = 0
    | left :: rest =>
      finalizeStack64D (b2m16NodeTree bytes t 1 false) left rest =
        b2m16NodeTree bytes 0 (t + 1) true
  | [], h => by
    obtain ⟨top, bot, hst, hbin, hbot⟩ := h
    have htr : (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64) = t := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hlt64 : t % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt t (Nat.two_pow_pos 64)
    have hb := BinStackRep_finalize bytes ((t / 2 ^ 64) * 2 ^ 64) 0 (t % 2 ^ 64) top bot 1
      (by omega) (by simpa using hlt64) hbin (by omega) (by decide)
    rw [Nat.pow_zero, Nat.mul_one, htr, ← hst] at hb
    obtain ⟨hr0, rfl⟩ := hb
    cases hq : t / 2 ^ 64 with
    | zero => rw [hq, Nat.zero_mul, Nat.zero_add] at htr; omega
    | succ q' => rw [hq] at hbot; obtain ⟨_, _, hne, _, _⟩ := hbot; cases hne
  | left :: rest, h => by
    dsimp only
    obtain ⟨top, bot, hst, hbin, hbot⟩ := h
    have htr : (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64) = t := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hlt64 : t % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt t (Nat.two_pow_pos 64)
    have hb := BinStackRep_finalize bytes ((t / 2 ^ 64) * 2 ^ 64) 0 (t % 2 ^ 64) top bot 1
      (by omega) (by simpa using hlt64) hbin (by omega) (by decide)
    rw [Nat.pow_zero, Nat.mul_one, htr, ← hst] at hb
    dsimp only at hb
    cases bot with
    | nil =>
      dsimp only at hb
      cases hq : t / 2 ^ 64 with
      | zero => rw [hq, Nat.zero_mul] at hb htr; rw [Nat.zero_add] at htr; rw [hb, htr]
      | succ q' => rw [hq] at hbot; obtain ⟨_, _, hne, _, _⟩ := hbot; cases hne
    | cons bHead bTail =>
      dsimp only at hb
      have hf := Full64Rep_finalize bytes (t / 2 ^ 64) (bHead :: bTail) (t % 2 ^ 64 + 1) hbot (by omega)
      dsimp only at hf
      rw [hb, hf, show (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64 + 1) = t + 1 by omega]

end IxVM.Refinement.Ingress
