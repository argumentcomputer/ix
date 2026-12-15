import IxMP.Hash.Sha2

/-!
# Correctness & Merkle-Damgård Collision Reduction Proofs (`IxMP.Hash.Sha2Proof`)

Proves exact output/padding lengths, big-endian word/state serialization injectivity,
FIPS 180-4 Merkle-Damgård padding injectivity (`sha256Pad_injective`, `sha512Pad_injective`),
and full strengthened Merkle-Damgård compression collision reductions
(`sha256_collision_reduction`, `sha512_collision_reduction`) for `IxMP.Hash.Sha2`.
-/

set_option autoImplicit false

namespace IxMP.Hash.Sha2

/-! ## ByteArray & Big-Endian Word Injectivity Helpers -/

private def decEqByteArray (a b : ByteArray) : Decidable (a = b) :=
  match decEq a.data b.data with
  | isTrue h => isTrue (ByteArray.ext h)
  | isFalse h => isFalse fun heq => h (congrArg ByteArray.data heq)

local instance : DecidableEq ByteArray := decEqByteArray

private theorem lt_data_size {a : ByteArray} {i : Nat} (h : i < a.size) : i < a.data.size := by
  rwa [ByteArray.size] at h

private theorem le_of_mod_zero_pos {a b : Nat} (hm : a % b = 0) (hp : 0 < a) : b ≤ a :=
  Nat.le_of_dvd hp (Nat.dvd_of_mod_eq_zero hm)

private theorem div_mul_of_mod_zero {a b : Nat} (hm : a % b = 0) : a / b * b = a :=
  Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)

private theorem byteArray_ext_get {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ (i : Nat) (hi : i < a.size),
      a.data[i]'(lt_data_size hi) = b.data[i]'(lt_data_size (hsz ▸ hi))) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  have hsz' : da.size = db.size := by simpa only [ByteArray.size] using hsz
  exact Array.ext hsz' (fun i hi1 _ => h i (by simpa only [ByteArray.size] using hi1))

private theorem byteArray_get_eq_of_eq {a b : ByteArray} (heq : a = b)
    (i : Nat) (ha : i < a.size) (hb : i < b.size) :
    a.data[i]'(lt_data_size ha) = b.data[i]'(lt_data_size hb) := by
  subst heq; rfl

private theorem nat_eq_of_be_bytes :
    ∀ (n a b : Nat), a < 256 ^ n → b < 256 ^ n →
      (∀ k < n, (a / 256 ^ (n - 1 - k)) % 256 = (b / 256 ^ (n - 1 - k)) % 256) →
      a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have hmod : a % 256 = b % 256 := by
      have hn := h n (Nat.lt_succ_self n)
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hn
      exact hn
    have hdiv : a / 256 = b / 256 := by
      apply nat_eq_of_be_bytes n (a / 256) (b / 256)
        (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at ha; omega))
        (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hb; omega))
      intro k hk
      have hk' := h k (Nat.lt_succ_of_lt hk)
      have heq : 256 ^ (n + 1 - 1 - k) = 256 * 256 ^ (n - 1 - k) := by
        have hsub : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
        rw [hsub, Nat.pow_succ']
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← heq]
      exact hk'
    omega

private theorem pow2_mul8 (m : Nat) : 2 ^ (m * 8) = 256 ^ m := by
  rw [Nat.mul_comm, Nat.pow_mul]

private theorem u32BeByte_toNat (v : UInt32) (k : Nat) (hk : k < 4) :
    (u32BeByte v k).toNat = (v.toNat / 256 ^ (3 - k)) % 256 := by
  unfold u32BeByte
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hs : (((3 - k) * 8).toUInt32).toNat % 32 = (3 - k) * 8 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  rw [hs, pow2_mul8]

private theorem u32_eq_of_u32BeByte (a b : UInt32)
    (h : ∀ k < 4, u32BeByte a k = u32BeByte b k) : a = b := by
  apply UInt32.toNat_inj.mp
  apply nat_eq_of_be_bytes 4 a.toNat b.toNat a.toBitVec.isLt b.toBitVec.isLt
  intro k hk
  have hnat := congrArg UInt8.toNat (h k hk)
  rwa [u32BeByte_toNat a k hk, u32BeByte_toNat b k hk] at hnat

private theorem u64BeByte_toNat (v : UInt64) (k : Nat) (hk : k < 8) :
    (u64BeByte v k).toNat = (v.toNat / 256 ^ (7 - k)) % 256 := by
  unfold u64BeByte
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hs : (((7 - k) * 8).toUInt64).toNat % 64 = (7 - k) * 8 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hs, pow2_mul8]

private theorem u64_eq_of_u64BeByte (a b : UInt64)
    (h : ∀ k < 8, u64BeByte a k = u64BeByte b k) : a = b := by
  apply UInt64.toNat_inj.mp
  apply nat_eq_of_be_bytes 8 a.toNat b.toNat a.toBitVec.isLt b.toBitVec.isLt
  intro k hk
  have hnat := congrArg UInt8.toNat (h k hk)
  rwa [u64BeByte_toNat a k hk, u64BeByte_toNat b k hk] at hnat

/-! ## Exact Output & Padding Lengths -/

theorem sha256Encode_size (st : Sha256State) : (sha256Encode st).size = 32 := by
  unfold sha256Encode; exact Array.size_ofFn

theorem sha512Encode_size (st : Sha512State) : (sha512Encode st).size = 64 := by
  unfold sha512Encode; exact Array.size_ofFn

theorem sha256_size (msg : ByteArray) : (sha256 msg).size = 32 :=
  sha256Encode_size _

theorem sha512_size (msg : ByteArray) : (sha512 msg).size = 64 :=
  sha512Encode_size _

theorem hmacSha256_size (key msg : ByteArray) : (hmacSha256 key msg).size = 32 :=
  sha256_size _

theorem hmacSha512_size (key msg : ByteArray) : (hmacSha512 key msg).size = 64 :=
  sha512_size _

theorem sha256Pad_size (msg : ByteArray) : (sha256Pad msg).size = sha256PadLen msg.size := by
  unfold sha256Pad; exact Array.size_ofFn

theorem sha256PadLen_props (len : Nat) :
    sha256PadLen len % 64 = 0 ∧ 0 < sha256PadLen len ∧ len + 9 ≤ sha256PadLen len := by
  unfold sha256PadLen
  dsimp only
  split <;> rename_i h
  · have h0 : (len + 9) % 64 = 0 := beq_iff_eq.mp h
    omega
  · have hne : (len + 9) % 64 ≠ 0 := fun heq => h (beq_iff_eq.mpr heq)
    have hlt : (len + 9) % 64 < 64 := Nat.mod_lt _ (by decide)
    omega

theorem sha256Pad_size_mod (msg : ByteArray) :
    (sha256Pad msg).size % 64 = 0 ∧ 0 < (sha256Pad msg).size := by
  rw [sha256Pad_size]
  have h := sha256PadLen_props msg.size
  exact ⟨h.1, h.2.1⟩

theorem sha512Pad_size (msg : ByteArray) : (sha512Pad msg).size = sha512PadLen msg.size := by
  unfold sha512Pad; exact Array.size_ofFn

theorem sha512PadLen_props (len : Nat) :
    sha512PadLen len % 128 = 0 ∧ 0 < sha512PadLen len ∧ len + 17 ≤ sha512PadLen len := by
  unfold sha512PadLen
  dsimp only
  split <;> rename_i h
  · have h0 : (len + 17) % 128 = 0 := beq_iff_eq.mp h
    omega
  · have hne : (len + 17) % 128 ≠ 0 := fun heq => h (beq_iff_eq.mpr heq)
    have hlt : (len + 17) % 128 < 128 := Nat.mod_lt _ (by decide)
    omega

theorem sha512Pad_size_mod (msg : ByteArray) :
    (sha512Pad msg).size % 128 = 0 ∧ 0 < (sha512Pad msg).size := by
  rw [sha512Pad_size]
  have h := sha512PadLen_props msg.size
  exact ⟨h.1, h.2.1⟩

/-! ## Digest Serialization Injectivity -/

private theorem sha256Encode_word_eq (s1 s2 : Sha256State)
    (heq : sha256Encode s1 = sha256Encode s2) (wIdx : Nat) (hw : wIdx < 8) :
    (match wIdx with
      | 0 => s1.h0 | 1 => s1.h1 | 2 => s1.h2 | 3 => s1.h3
      | 4 => s1.h4 | 5 => s1.h5 | 6 => s1.h6 | _ => s1.h7) =
    (match wIdx with
      | 0 => s2.h0 | 1 => s2.h1 | 2 => s2.h2 | 3 => s2.h3
      | 4 => s2.h4 | 5 => s2.h5 | 6 => s2.h6 | _ => s2.h7) := by
  apply u32_eq_of_u32BeByte
  intro k hk
  have hb := byteArray_get_eq_of_eq heq (4 * wIdx + k)
    (by rw [sha256Encode_size]; omega) (by rw [sha256Encode_size]; omega)
  unfold sha256Encode at hb
  simp only [Array.getElem_ofFn] at hb
  have hdiv : (4 * wIdx + k) / 4 = wIdx := by omega
  have hmod : (4 * wIdx + k) % 4 = k := by omega
  rw [hdiv, hmod] at hb
  rcases (show wIdx = 0 ∨ wIdx = 1 ∨ wIdx = 2 ∨ wIdx = 3 ∨
      wIdx = 4 ∨ wIdx = 5 ∨ wIdx = 6 ∨ wIdx = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hb

theorem sha256Encode_injective (s1 s2 : Sha256State) :
    sha256Encode s1 = sha256Encode s2 → s1 = s2 := by
  intro heq; cases s1; cases s2; congr 1
  · exact sha256Encode_word_eq _ _ heq 0 (by decide)
  · exact sha256Encode_word_eq _ _ heq 1 (by decide)
  · exact sha256Encode_word_eq _ _ heq 2 (by decide)
  · exact sha256Encode_word_eq _ _ heq 3 (by decide)
  · exact sha256Encode_word_eq _ _ heq 4 (by decide)
  · exact sha256Encode_word_eq _ _ heq 5 (by decide)
  · exact sha256Encode_word_eq _ _ heq 6 (by decide)
  · exact sha256Encode_word_eq _ _ heq 7 (by decide)

private theorem sha512Encode_word_eq (s1 s2 : Sha512State)
    (heq : sha512Encode s1 = sha512Encode s2) (wIdx : Nat) (hw : wIdx < 8) :
    (match wIdx with
      | 0 => s1.h0 | 1 => s1.h1 | 2 => s1.h2 | 3 => s1.h3
      | 4 => s1.h4 | 5 => s1.h5 | 6 => s1.h6 | _ => s1.h7) =
    (match wIdx with
      | 0 => s2.h0 | 1 => s2.h1 | 2 => s2.h2 | 3 => s2.h3
      | 4 => s2.h4 | 5 => s2.h5 | 6 => s2.h6 | _ => s2.h7) := by
  apply u64_eq_of_u64BeByte
  intro k hk
  have hb := byteArray_get_eq_of_eq heq (8 * wIdx + k)
    (by rw [sha512Encode_size]; omega) (by rw [sha512Encode_size]; omega)
  unfold sha512Encode at hb; simp only [Array.getElem_ofFn] at hb
  have hdiv : (8 * wIdx + k) / 8 = wIdx := by omega
  have hmod : (8 * wIdx + k) % 8 = k := by omega
  rw [hdiv, hmod] at hb
  rcases (show wIdx = 0 ∨ wIdx = 1 ∨ wIdx = 2 ∨ wIdx = 3 ∨
      wIdx = 4 ∨ wIdx = 5 ∨ wIdx = 6 ∨ wIdx = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hb

theorem sha512Encode_injective (s1 s2 : Sha512State) :
    sha512Encode s1 = sha512Encode s2 → s1 = s2 := by
  intro heq; cases s1; cases s2; congr 1
  · exact sha512Encode_word_eq _ _ heq 0 (by decide)
  · exact sha512Encode_word_eq _ _ heq 1 (by decide)
  · exact sha512Encode_word_eq _ _ heq 2 (by decide)
  · exact sha512Encode_word_eq _ _ heq 3 (by decide)
  · exact sha512Encode_word_eq _ _ heq 4 (by decide)
  · exact sha512Encode_word_eq _ _ heq 5 (by decide)
  · exact sha512Encode_word_eq _ _ heq 6 (by decide)
  · exact sha512Encode_word_eq _ _ heq 7 (by decide)

/-! ## Block Splitting (`splitBlocks`) Properties -/

theorem extractBlock_size (blockSize : Nat) (bs : ByteArray) (off : Nat) :
    (extractBlock blockSize bs off).size = blockSize := by
  unfold extractBlock; exact Array.size_ofFn

theorem splitBlocks_length (blockSize : Nat) (bs : ByteArray) :
    (splitBlocks blockSize bs).length = bs.size / blockSize := by
  unfold splitBlocks
  rw [List.length_map, List.length_range]

theorem splitBlocks_ne_nil {blockSize : Nat} {bs : ByteArray}
    (hb : 0 < blockSize) (hpos : 0 < bs.size) (hmod : bs.size % blockSize = 0) :
    splitBlocks blockSize bs ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  rw [splitBlocks_length, List.length_nil] at hlen
  have hge : blockSize ≤ bs.size := le_of_mod_zero_pos hmod hpos
  have hdiv : 0 < bs.size / blockSize := Nat.div_pos hge hb
  omega

private theorem splitBlocks_getElem_byte {blockSize : Nat} {bs : ByteArray}
    (b i : Nat) (hb : b < bs.size / blockSize) (hi : i < blockSize)
    (hmod : bs.size % blockSize = 0) :
    ((splitBlocks blockSize bs)[b]'(by rw [splitBlocks_length]; exact hb)).data[i]'(lt_data_size (by
      unfold splitBlocks; rw [List.getElem_map, extractBlock_size]; exact hi)) =
    bs.data[b * blockSize + i]'(lt_data_size (by
      have hmul := div_mul_of_mod_zero hmod
      have hle : (b + 1) * blockSize ≤ bs.size / blockSize * blockSize :=
        Nat.mul_le_mul_right blockSize (Nat.succ_le_of_lt hb)
      rw [Nat.add_mul, Nat.one_mul, hmul] at hle
      omega)) := by
  unfold splitBlocks
  simp only [List.getElem_map, List.getElem_range]
  unfold extractBlock
  simp only [Array.getElem_ofFn]
  have hlt : b * blockSize + i < bs.size := by
    have hmul := div_mul_of_mod_zero hmod
    have hle : (b + 1) * blockSize ≤ bs.size / blockSize * blockSize :=
      Nat.mul_le_mul_right blockSize (Nat.succ_le_of_lt hb)
    rw [Nat.add_mul, Nat.one_mul, hmul] at hle
    omega
  rw [dite_eq_left hlt]

theorem splitBlocks_injective {blockSize : Nat} {bs1 bs2 : ByteArray}
    (hb : 0 < blockSize) (h1 : bs1.size % blockSize = 0) (h2 : bs2.size % blockSize = 0)
    (heq : splitBlocks blockSize bs1 = splitBlocks blockSize bs2) :
    bs1 = bs2 := by
  have hlenEq : bs1.size / blockSize = bs2.size / blockSize := by
    have h := congrArg List.length heq
    rwa [splitBlocks_length, splitBlocks_length] at h
  have hszEq : bs1.size = bs2.size := by
    rw [← div_mul_of_mod_zero h1, ← div_mul_of_mod_zero h2, hlenEq]
  apply byteArray_ext_get hszEq
  intro idx hidx
  have hbIdx : idx / blockSize < bs1.size / blockSize := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm, div_mul_of_mod_zero h1]
    exact hidx
  have hiIdx : idx % blockSize < blockSize := Nat.mod_lt idx hb
  have hblkEq : (splitBlocks blockSize bs1)[idx / blockSize]'(by
        rw [splitBlocks_length]; exact hbIdx) =
      (splitBlocks blockSize bs2)[idx / blockSize]'(by
        rw [splitBlocks_length, ← hlenEq]; exact hbIdx) := by
    simp only [heq]
  have hbyte := byteArray_get_eq_of_eq hblkEq (idx % blockSize)
    (by unfold splitBlocks; rw [List.getElem_map, extractBlock_size]; exact hiIdx)
    (by unfold splitBlocks; rw [List.getElem_map, extractBlock_size]; exact hiIdx)
  rw [splitBlocks_getElem_byte (idx / blockSize) (idx % blockSize) hbIdx hiIdx h1,
    splitBlocks_getElem_byte (idx / blockSize) (idx % blockSize)
      (by omega) hiIdx h2] at hbyte
  have hrecon : idx / blockSize * blockSize + idx % blockSize = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx blockSize
  simpa only [hrecon] using hbyte

private theorem splitBlocks_getLast_byte {blockSize : Nat} {bs : ByteArray}
    (hb : 0 < blockSize) (hpos : 0 < bs.size) (hmod : bs.size % blockSize = 0)
    (hne : splitBlocks blockSize bs ≠ []) (i : Nat) (hi : i < blockSize) :
    ((splitBlocks blockSize bs).getLast hne).data[i]'(lt_data_size (by
      rw [List.getLast_eq_getElem]
      unfold splitBlocks; rw [List.getElem_map, extractBlock_size]; exact hi)) =
    bs.data[bs.size - blockSize + i]'(lt_data_size (by
      have := le_of_mod_zero_pos hmod hpos
      omega)) := by
  have hge := le_of_mod_zero_pos hmod hpos
  have hdivPos : 0 < bs.size / blockSize := Nat.div_pos hge hb
  have hlastIdx : (splitBlocks blockSize bs).length - 1 < bs.size / blockSize := by
    rw [splitBlocks_length]; omega
  have hget : ((splitBlocks blockSize bs).getLast hne).data[i]'(lt_data_size (by
      rw [List.getLast_eq_getElem]
      unfold splitBlocks; rw [List.getElem_map, extractBlock_size]; exact hi)) =
      ((splitBlocks blockSize bs)[(splitBlocks blockSize bs).length - 1]'(by
        rw [splitBlocks_length]; omega)).data[i]'(lt_data_size (by
        unfold splitBlocks; rw [List.getElem_map, extractBlock_size]; exact hi)) := by
    simp only [List.getLast_eq_getElem]
  rw [hget, splitBlocks_getElem_byte _ i hlastIdx hi hmod]
  have hoff : ((splitBlocks blockSize bs).length - 1) * blockSize = bs.size - blockSize := by
    rw [splitBlocks_length, Nat.sub_mul, Nat.one_mul, div_mul_of_mod_zero hmod]
  simp only [hoff]

/-! ## Merkle-Damgård Strengthening (Padding Injectivity) -/

private theorem pad_size_eq_of_last8 {pad : ByteArray → ByteArray}
    (hge : ∀ m, m.size + 9 ≤ (pad m).size)
    (hlast8 : ∀ (m : ByteArray) (k : Nat) (_hk : k < 8),
      (pad m).data[(pad m).size - 8 + k]'(lt_data_size (by have := hge m; omega)) =
      u64BeByte (UInt64.ofNat (m.size * 8)) k)
    {m1 m2 : ByteArray} (h1 : m1.size < 2 ^ 61) (h2 : m2.size < 2 ^ 61)
    (heq : ∀ (k : Nat) (_hk : k < 8),
      (pad m1).data[(pad m1).size - 8 + k]'(lt_data_size (by have := hge m1; omega)) =
      (pad m2).data[(pad m2).size - 8 + k]'(lt_data_size (by have := hge m2; omega))) :
    m1.size = m2.size := by
  have hu : UInt64.ofNat (m1.size * 8) = UInt64.ofNat (m2.size * 8) := by
    apply u64_eq_of_u64BeByte
    intro k hk
    have hb := heq k hk
    rwa [hlast8 m1 k hk, hlast8 m2 k hk] at hb
  have hnat := congrArg UInt64.toNat hu
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : m1.size * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : m2.size * 8 < 2 ^ 64)] at hnat
  omega

private theorem pad_injective_aux {pad : ByteArray → ByteArray}
    (hge : ∀ m, m.size + 9 ≤ (pad m).size)
    (hpref : ∀ (m : ByteArray) (i : Nat) (hi : i < m.size),
      (pad m).data[i]'(lt_data_size (by have := hge m; omega)) = m.data[i]'(lt_data_size hi))
    (hlast8 : ∀ (m : ByteArray) (k : Nat) (_hk : k < 8),
      (pad m).data[(pad m).size - 8 + k]'(lt_data_size (by have := hge m; omega)) =
      u64BeByte (UInt64.ofNat (m.size * 8)) k)
    (m1 m2 : ByteArray) (h1 : m1.size < 2 ^ 61) (h2 : m2.size < 2 ^ 61)
    (heq : pad m1 = pad m2) : m1 = m2 := by
  have hszPad : (pad m1).size = (pad m2).size := congrArg ByteArray.size heq
  have hsz : m1.size = m2.size := by
    apply pad_size_eq_of_last8 hge hlast8 h1 h2
    intro k hk
    have hb := byteArray_get_eq_of_eq heq ((pad m1).size - 8 + k)
      (by have := hge m1; omega) (by have := hge m2; rw [← hszPad]; omega)
    simpa only [hszPad] using hb
  apply byteArray_ext_get hsz
  intro i hi
  have hb := byteArray_get_eq_of_eq heq i (by have := hge m1; omega) (by have := hge m2; omega)
  rwa [hpref m1 i hi, hpref m2 i (hsz ▸ hi)] at hb

private theorem sha256Pad_ge (m : ByteArray) : m.size + 9 ≤ (sha256Pad m).size := by
  rw [sha256Pad_size]; exact (sha256PadLen_props m.size).2.2

private theorem sha256Pad_pref (m : ByteArray) (i : Nat) (hi : i < m.size) :
    (sha256Pad m).data[i]'(lt_data_size (by have := sha256Pad_ge m; omega)) =
      m.data[i]'(lt_data_size hi) := by
  unfold sha256Pad; simp only [Array.getElem_ofFn]; rw [dite_eq_left hi]

private theorem sha256Pad_last8_byte (msg : ByteArray) (k : Nat) (_hk : k < 8) :
    (sha256Pad msg).data[(sha256Pad msg).size - 8 + k]'(lt_data_size (by
      have := sha256Pad_ge msg; omega)) =
    u64BeByte (UInt64.ofNat (msg.size * 8)) k := by
  have hge := (sha256PadLen_props msg.size).2.2
  unfold sha256Pad; simp only [Array.getElem_ofFn, ByteArray.size, Array.size_ofFn]
  have h1 : ¬ (sha256PadLen msg.size - 8 + k < msg.size) := by omega
  have h2 : (sha256PadLen msg.size - 8 + k == msg.size) = false := beq_false_of_ne (by omega)
  have h3 : ¬ (sha256PadLen msg.size - 8 + k < sha256PadLen msg.size - 8) := by omega
  have hsub : sha256PadLen msg.size - 8 + k - (sha256PadLen msg.size - 8) = k := by omega
  simp only [ByteArray.size] at h1 h2 h3 hsub
  rw [dite_eq_right h1, ite_eq_right (by rw [h2]; decide), ite_eq_right h3, hsub]

/-- **FIPS 180-4 SHA-256 Merkle-Damgård strengthening**: `sha256Pad` is injective on all
messages shorter than `2^61` bytes (`2^64` bits). -/
theorem sha256Pad_injective (m1 m2 : ByteArray)
    (h1 : m1.size < 2 ^ 61) (h2 : m2.size < 2 ^ 61)
    (heq : sha256Pad m1 = sha256Pad m2) : m1 = m2 :=
  pad_injective_aux sha256Pad_ge sha256Pad_pref sha256Pad_last8_byte m1 m2 h1 h2 heq

private theorem sha512Pad_ge (m : ByteArray) : m.size + 9 ≤ (sha512Pad m).size := by
  rw [sha512Pad_size]; have := (sha512PadLen_props m.size).2.2; omega

private theorem sha512Pad_pref (m : ByteArray) (i : Nat) (hi : i < m.size) :
    (sha512Pad m).data[i]'(lt_data_size (by have := sha512Pad_ge m; omega)) =
      m.data[i]'(lt_data_size hi) := by
  unfold sha512Pad; simp only [Array.getElem_ofFn]; rw [dite_eq_left hi]

private theorem sha512Pad_last8_byte (msg : ByteArray) (k : Nat) (_hk : k < 8) :
    (sha512Pad msg).data[(sha512Pad msg).size - 8 + k]'(lt_data_size (by
      have := sha512Pad_ge msg; omega)) =
    u64BeByte (UInt64.ofNat (msg.size * 8)) k := by
  have hge := (sha512PadLen_props msg.size).2.2
  unfold sha512Pad; simp only [Array.getElem_ofFn, ByteArray.size, Array.size_ofFn]
  have h1 : ¬ (sha512PadLen msg.size - 8 + k < msg.size) := by omega
  have h2 : (sha512PadLen msg.size - 8 + k == msg.size) = false := beq_false_of_ne (by omega)
  have h3 : ¬ (sha512PadLen msg.size - 8 + k < sha512PadLen msg.size - 16) := by omega
  have h4 : ¬ (sha512PadLen msg.size - 8 + k < sha512PadLen msg.size - 8) := by omega
  have hsub : sha512PadLen msg.size - 8 + k - (sha512PadLen msg.size - 8) = k := by omega
  simp only [ByteArray.size] at h1 h2 h3 h4 hsub
  rw [dite_eq_right h1, ite_eq_right (by rw [h2]; decide), ite_eq_right h3, ite_eq_right h4, hsub]

/-- **FIPS 180-4 SHA-512 Merkle-Damgård strengthening**: `sha512Pad` is injective on all
messages shorter than `2^61` bytes. -/
theorem sha512Pad_injective (m1 m2 : ByteArray)
    (h1 : m1.size < 2 ^ 61) (h2 : m2.size < 2 ^ 61)
    (heq : sha512Pad m1 = sha512Pad m2) : m1 = m2 :=
  pad_injective_aux sha512Pad_ge sha512Pad_pref sha512Pad_last8_byte m1 m2 h1 h2 heq

/-! ## Strengthened Merkle-Damgård Compression Collision Reduction -/

/-- A collision in the SHA-256 block compression function `sha256CompressBlock`. -/
def Sha256BlockCollision : Prop :=
  ∃ s1 b1 s2 b2, (s1, b1) ≠ (s2, b2) ∧ sha256CompressBlock s1 b1 = sha256CompressBlock s2 b2

/-- A collision in the SHA-512 block compression function `sha512CompressBlock`. -/
def Sha512BlockCollision : Prop :=
  ∃ s1 b1 s2 b2, (s1, b1) ≠ (s2, b2) ∧ sha512CompressBlock s1 b1 = sha512CompressBlock s2 b2

private theorem list_snoc {α : Type} :
    ∀ (l : List α) (h : l ≠ []), ∃ p, l = p ++ [l.getLast h]
  | [], h => False.elim (h rfl)
  | [_], _ => ⟨[], rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨p, hp⟩ := list_snoc (y :: rest) (List.cons_ne_nil y rest)
    refine ⟨x :: p, ?_⟩
    simp only [List.cons_append, List.getLast_cons (List.cons_ne_nil y rest)]
    exact congrArg (x :: ·) hp

private theorem merkleDamgard_equal_len {S B : Type} [DecidableEq S] [DecidableEq B]
    (compress : S → B → S) (init : S) :
    ∀ (n : Nat) (bs1 bs2 : List B),
      bs1.length = n → bs2.length = n → bs1 ≠ bs2 →
      bs1.foldl compress init = bs2.foldl compress init →
      ∃ s1 b1 s2 b2, (s1, b1) ≠ (s2, b2) ∧ compress s1 b1 = compress s2 b2
  | 0, bs1, bs2, h1, h2, hne, _ => by
    have hb1 : bs1 = [] := List.eq_nil_of_length_eq_zero h1
    have hb2 : bs2 = [] := List.eq_nil_of_length_eq_zero h2
    exact False.elim (hne (hb1.trans hb2.symm))
  | n + 1, bs1, bs2, h1, h2, hne, hcol => by
    have hne1 : bs1 ≠ [] := fun h => by rw [h] at h1; simp at h1
    have hne2 : bs2 ≠ [] := fun h => by rw [h] at h2; simp at h2
    obtain ⟨p1, hp1⟩ := list_snoc bs1 hne1
    obtain ⟨p2, hp2⟩ := list_snoc bs2 hne2
    rw [hp1, hp2, List.foldl_append, List.foldl_append] at hcol
    simp only [List.foldl_cons, List.foldl_nil] at hcol
    by_cases hpair :
        (p1.foldl compress init, bs1.getLast hne1) =
        (p2.foldl compress init, bs2.getLast hne2)
    · have ⟨hprev, hlast⟩ := Prod.mk.inj hpair
      have hpNe : p1 ≠ p2 := fun hp => by
        apply hne; rw [hp1, hp2, hp, hlast]
      have hp1Len : p1.length = n := by
        have h := congrArg List.length hp1
        simp only [List.length_append, List.length_singleton] at h; omega
      have hp2Len : p2.length = n := by
        have h := congrArg List.length hp2
        simp only [List.length_append, List.length_singleton] at h; omega
      exact merkleDamgard_equal_len compress init n p1 p2 hp1Len hp2Len hpNe hprev
    · exact ⟨_, _, _, _, hpair, hcol⟩

/-- **Abstract Strengthened Merkle-Damgård Theorem (Merkle 1989 / Damgård 1989)**: if two
distinct non-empty block sequences collide under `List.foldl compress init`, and differing lengths
imply differing last blocks (length strengthening), then `compress` has an explicit collision. -/
theorem merkleDamgard_strengthened {S B : Type} [DecidableEq S] [DecidableEq B]
    (compress : S → B → S) (init : S)
    (bs1 bs2 : List B) (h1 : bs1 ≠ []) (h2 : bs2 ≠ [])
    (hne : bs1 ≠ bs2)
    (hstr : bs1.length ≠ bs2.length → bs1.getLast h1 ≠ bs2.getLast h2)
    (hcol : bs1.foldl compress init = bs2.foldl compress init) :
    ∃ s1 b1 s2 b2, (s1, b1) ≠ (s2, b2) ∧ compress s1 b1 = compress s2 b2 := by
  by_cases hlen : bs1.length = bs2.length
  · exact merkleDamgard_equal_len compress init bs1.length bs1 bs2 rfl hlen.symm hne hcol
  · have hlastNe := hstr hlen
    obtain ⟨p1, hp1⟩ := list_snoc bs1 h1
    obtain ⟨p2, hp2⟩ := list_snoc bs2 h2
    rw [hp1, hp2, List.foldl_append, List.foldl_append] at hcol
    simp only [List.foldl_cons, List.foldl_nil] at hcol
    exact ⟨_, _, _, _, fun h => hlastNe (Prod.mk.inj h).2, hcol⟩

private theorem sha_collision_reduction_aux {S : Type} [DecidableEq S]
    (blockSize : Nat) (hb : 8 ≤ blockSize)
    (pad : ByteArray → ByteArray) (padLen : Nat → Nat)
    (encode : S → ByteArray) (compress : S → ByteArray → S) (init : S)
    (hencInj : ∀ s1 s2, encode s1 = encode s2 → s1 = s2)
    (hpadSz : ∀ m, (pad m).size = padLen m.size)
    (hpadMod : ∀ m, (pad m).size % blockSize = 0 ∧ 0 < (pad m).size)
    (hpadInj : ∀ m1 m2, m1.size < 2 ^ 61 → m2.size < 2 ^ 61 → pad m1 = pad m2 → m1 = m2)
    (hlast8 : ∀ m1 m2, m1.size < 2 ^ 61 → m2.size < 2 ^ 61 →
      (∀ (k : Nat) (_hk : k < 8),
        (pad m1).data[(pad m1).size - 8 + k]'(lt_data_size (by
          have ⟨hm, hp⟩ := hpadMod m1; have := le_of_mod_zero_pos hm hp; omega)) =
        (pad m2).data[(pad m2).size - 8 + k]'(lt_data_size (by
          have ⟨hm, hp⟩ := hpadMod m2; have := le_of_mod_zero_pos hm hp; omega))) →
      m1.size = m2.size)
    (m1 m2 : ByteArray) (h1 : m1.size < 2 ^ 61) (h2 : m2.size < 2 ^ 61)
    (hne : m1 ≠ m2)
    (hcol : encode ((splitBlocks blockSize (pad m1)).foldl compress init) =
      encode ((splitBlocks blockSize (pad m2)).foldl compress init)) :
    ∃ s1 b1 s2 b2, (s1, b1) ≠ (s2, b2) ∧ compress s1 b1 = compress s2 b2 := by
  have hbPos : 0 < blockSize := by omega
  have hst := hencInj _ _ hcol
  have ⟨hmod1, hpos1⟩ := hpadMod m1
  have ⟨hmod2, hpos2⟩ := hpadMod m2
  have hne1 := splitBlocks_ne_nil hbPos hpos1 hmod1
  have hne2 := splitBlocks_ne_nil hbPos hpos2 hmod2
  have hbsNe : splitBlocks blockSize (pad m1) ≠ splitBlocks blockSize (pad m2) := fun h =>
    hne (hpadInj m1 m2 h1 h2 (splitBlocks_injective hbPos hmod1 hmod2 h))
  refine merkleDamgard_strengthened compress init
    (splitBlocks blockSize (pad m1)) (splitBlocks blockSize (pad m2)) hne1 hne2 hbsNe ?_ hst
  intro hlenNe hlastEq
  apply hlenNe
  have hszEq : m1.size = m2.size := by
    apply hlast8 m1 m2 h1 h2
    intro k hk
    have hbByte := byteArray_get_eq_of_eq hlastEq (blockSize - 8 + k)
      (by rw [List.getLast_eq_getElem]; unfold splitBlocks
          rw [List.getElem_map, extractBlock_size]; omega)
      (by rw [List.getLast_eq_getElem]; unfold splitBlocks
          rw [List.getElem_map, extractBlock_size]; omega)
    rw [splitBlocks_getLast_byte hbPos hpos1 hmod1 hne1 (blockSize - 8 + k) (by omega),
      splitBlocks_getLast_byte hbPos hpos2 hmod2 hne2 (blockSize - 8 + k) (by omega)] at hbByte
    have ha1 : (pad m1).size - blockSize + (blockSize - 8 + k) = (pad m1).size - 8 + k := by
      have := le_of_mod_zero_pos hmod1 hpos1; omega
    have ha2 : (pad m2).size - blockSize + (blockSize - 8 + k) = (pad m2).size - 8 + k := by
      have := le_of_mod_zero_pos hmod2 hpos2; omega
    simpa only [ha1, ha2] using hbByte
  rw [splitBlocks_length, splitBlocks_length, hpadSz, hpadSz, hszEq]

/-- **SHA-256 Merkle-Damgård collision reduction**: any collision between distinct messages
`m1 ≠ m2` (`< 2^61` bytes) reduces to an explicit collision in `sha256CompressBlock`. -/
theorem sha256_collision_reduction (m1 m2 : ByteArray)
    (h1 : m1.size < 2 ^ 61) (h2 : m2.size < 2 ^ 61)
    (hne : m1 ≠ m2) (hcol : sha256 m1 = sha256 m2) :
    Sha256BlockCollision :=
  sha_collision_reduction_aux 64 (by decide) sha256Pad sha256PadLen sha256Encode
    sha256CompressBlock sha256Init sha256Encode_injective sha256Pad_size sha256Pad_size_mod
    sha256Pad_injective
    (fun _ _ ha hb hl => pad_size_eq_of_last8 sha256Pad_ge sha256Pad_last8_byte ha hb hl)
    m1 m2 h1 h2 hne hcol

/-- **SHA-512 Merkle-Damgård collision reduction**: any collision between distinct messages
`m1 ≠ m2` (`< 2^61` bytes) reduces to an explicit collision in `sha512CompressBlock`. -/
theorem sha512_collision_reduction (m1 m2 : ByteArray)
    (h1 : m1.size < 2 ^ 61) (h2 : m2.size < 2 ^ 61)
    (hne : m1 ≠ m2) (hcol : sha512 m1 = sha512 m2) :
    Sha512BlockCollision :=
  sha_collision_reduction_aux 128 (by decide) sha512Pad sha512PadLen sha512Encode
    sha512CompressBlock sha512Init sha512Encode_injective sha512Pad_size sha512Pad_size_mod
    sha512Pad_injective
    (fun _ _ ha hb hl => pad_size_eq_of_last8 sha512Pad_ge sha512Pad_last8_byte ha hb hl)
    m1 m2 h1 h2 hne hcol

end IxMP.Hash.Sha2
