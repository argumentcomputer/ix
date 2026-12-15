import IxMP.Hash.Keccak

/-!
# FIPS 202 Keccak-f[1600], SHA-3 & SHAKE Correctness Proofs (`IxMP.Hash.KeccakProof`)

Proves state-size invariants for every Keccak-f[1600] step mapping and sponge phase, exact
bijection / involution theorems (`piInv_piFwd`, `piFwd_piInv`, `pi_injective`,
`chiRow5_injective`, `chiRow5_surjective`, `iota_involutive`), multi-rate padding injectivity
and cross-domain separation (`pad101_injective`, `pad101_domain_sep`), exact output lengths,
and XOF prefix consistency (`shake128_prefix`, `shake256_prefix`).
-/

set_option autoImplicit false

namespace IxMP.Hash.Keccak

/-! ## Helper Lemmas -/

private theorem lt_data_size {a : ByteArray} {i : Nat} (h : i < a.size) : i < a.data.size := by
  rwa [ByteArray.size] at h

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

private theorem u64_xor_cancel (a b : UInt64) : (a ^^^ b) ^^^ b = a := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem u8_and_7f (s : UInt8) (hs : s.toNat < 128) : s &&& 0x7F = s := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and, show (0x7F : UInt8).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hs]

private theorem u8_or_zero_and_7f (s : UInt8) (hs : s.toNat < 128) :
    (s ||| 0x00) &&& 0x7F = s := by
  have h0 : s ||| 0x00 = s := by
    apply UInt8.eq_of_toBitVec_eq
    simp only [UInt8.toBitVec_or]
    exact BitVec.or_zero
  rw [h0]
  exact u8_and_7f s hs

private theorem u8_or_80_and_7f (s : UInt8) (hs : s.toNat < 128) :
    (s ||| 0x80) &&& 0x7F = s := by
  have hdist : (s ||| 0x80) &&& 0x7F = s &&& 0x7F := by
    apply UInt8.eq_of_toBitVec_eq
    ext i hi
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
                 i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  rw [hdist]
  exact u8_and_7f s hs

/-! ## Keccak-f[1600] State-Size Invariants -/

theorem keccakZeroState_size : keccakZeroState.size = 25 := by
  unfold keccakZeroState; exact Array.size_replicate

theorem theta_size (s : KeccakState) : (theta s).size = 25 := by
  unfold theta; exact Array.size_ofFn

theorem rho_size (s : KeccakState) : (rho s).size = 25 := by
  unfold rho; exact Array.size_ofFn

theorem pi_size (s : KeccakState) : (pi s).size = 25 := by
  unfold pi; exact Array.size_ofFn

theorem chi_size (s : KeccakState) : (chi s).size = 25 := by
  unfold chi; exact Array.size_ofFn

theorem iota_size (rc : UInt64) (s : KeccakState) : (iota rc s).size = 25 := by
  unfold iota; exact Array.size_ofFn

theorem keccakRound_size (rc : UInt64) (s : KeccakState) : (keccakRound rc s).size = 25 :=
  iota_size _ _

theorem keccakFLoop_size_of_eq (rem ir : Nat) (s : KeccakState) (hs : s.size = 25) :
    (keccakFLoop rem ir s).size = 25 := by
  induction rem generalizing ir s with
  | zero => exact hs
  | succ rem ih =>
    unfold keccakFLoop
    exact ih (ir + 1) _ (keccakRound_size _ _)

theorem keccakF1600_size (s : KeccakState) : (keccakF1600 s).size = 25 := by
  unfold keccakF1600 keccakFLoop
  exact keccakFLoop_size_of_eq 23 1 _ (keccakRound_size _ _)

theorem iterKeccakF_size (n : Nat) (s : KeccakState) (hs : s.size = 25) :
    (iterKeccakF n s).size = 25 := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold iterKeccakF
    exact ih (keccakF1600 s) (keccakF1600_size s)

theorem xorBlock_size (rate : Nat) (s : KeccakState) (bs : ByteArray) (off : Nat) :
    (xorBlock rate s bs off).size = 25 := by
  unfold xorBlock; exact Array.size_ofFn

theorem absorbLoop_size (rate : Nat) (padded : ByteArray) (rem off : Nat)
    (s : KeccakState) (hs : s.size = 25) :
    (absorbLoop rate padded rem off s).size = 25 := by
  induction rem generalizing off s with
  | zero => exact hs
  | succ rem ih =>
    unfold absorbLoop
    exact ih (off + rate) _ (keccakF1600_size _)

theorem keccakAbsorb_size (rate : Nat) (padded : ByteArray) :
    (keccakAbsorb rate padded).size = 25 := by
  unfold keccakAbsorb
  split
  · exact keccakZeroState_size
  · exact absorbLoop_size rate padded _ 0 keccakZeroState keccakZeroState_size

/-! ## Step-Mapping Bijection & Involution Properties -/

private theorem piInv_piFwd_pair : ∀ x y : Fin 5, piInv (piFwd (x, y)) = (x, y) := by
  decide

private theorem piFwd_piInv_pair : ∀ x y : Fin 5, piFwd (piInv (x, y)) = (x, y) := by
  decide

/-- `piInv` is a left inverse of `piFwd` on `Fin 5 × Fin 5`. -/
theorem piInv_piFwd (p : Fin 5 × Fin 5) : piInv (piFwd p) = p := by
  rcases p with ⟨x, y⟩
  exact piInv_piFwd_pair x y

/-- `piInv` is a right inverse of `piFwd` on `Fin 5 × Fin 5`. -/
theorem piFwd_piInv (p : Fin 5 × Fin 5) : piFwd (piInv p) = p := by
  rcases p with ⟨x, y⟩
  exact piFwd_piInv_pair x y

/-- The `π` lane permutation is injective on 25-lane states. -/
theorem pi_injective {s1 s2 : KeccakState} (h1 : s1.size = 25) (h2 : s2.size = 25)
    (heq : pi s1 = pi s2) : s1 = s2 := by
  apply Array.ext (by omega)
  intro k hk1 hk2
  let x0 : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by decide)⟩
  let y0 : Fin 5 := ⟨k / 5, by omega⟩
  let dst := piFwd (x0, y0)
  have h1lt : dst.1.val < 5 := dst.1.isLt
  have h2lt : dst.2.val < 5 := dst.2.isLt
  let j : Nat := dst.1.val + 5 * dst.2.val
  have hj : j < 25 := by omega
  have hpi := congrArg (fun a => a[j]?.getD 0) heq
  have hdst1 : j % 5 = dst.1.val := by omega
  have hdst2 : j / 5 = dst.2.val := by omega
  have hinv := piInv_piFwd (x0, y0)
  have hxEq : (dst.1.val + 3 * dst.2.val) % 5 = x0.val :=
    congrArg (fun p : Fin 5 × Fin 5 => p.1.val) hinv
  have hyEq : dst.1.val = y0.val :=
    congrArg (fun p : Fin 5 × Fin 5 => p.2.val) hinv
  have hkRec : x0.val + 5 * y0.val = k := by dsimp only [x0, y0]; omega
  have hget : ∀ (s : KeccakState) (hs : s.size = 25),
      (pi s)[j]?.getD 0 = s[k]'(by omega) := by
    intro s hs
    rw [Array.getElem?_eq_getElem (by rw [pi_size]; exact hj), Option.getD_some]
    unfold pi laneGet
    simp only [Array.getElem_ofFn]
    rw [hdst1, hdst2, hxEq, hyEq, hkRec]
    rw [Array.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hget s1 h1, hget s2 h2] at hpi
  exact hpi

/-- The 5-bit `χ` row transformation is injective on `Fin 32`. -/
theorem chiRow5_injective : ∀ a b : Fin 32, chiRow5 a = chiRow5 b → a = b := by
  decide

/-- The 5-bit `χ` row transformation is surjective on `Fin 32`. -/
theorem chiRow5_surjective : ∀ y : Fin 32, ∃ x : Fin 32, chiRow5 x = y := by
  decide

/-- `ι` is an involution on every 25-lane state: `iota rc (iota rc s) = s`. -/
theorem iota_involutive (rc : UInt64) (s : KeccakState) (hs : s.size = 25) :
    iota rc (iota rc s) = s := by
  apply Array.ext (by rw [iota_size, hs])
  intro i hi1 hi2
  have hi25 : i < 25 := by omega
  have hinner : ∀ (t : KeccakState) (j : Nat) (hj : j < 25),
      (iota rc t)[j]'(by rw [iota_size]; exact hj) =
        if j == 0 then (t[0]?.getD 0) ^^^ rc else t[j]?.getD 0 := by
    intro t j hj
    unfold iota; simp only [Array.getElem_ofFn]
  rw [hinner (iota rc s) i hi25]
  by_cases h0 : i = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [Array.getElem?_eq_getElem (by rw [iota_size]; decide), Option.getD_some,
        hinner s 0 (by decide)]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [Array.getElem?_eq_getElem (by omega), Option.getD_some]
    exact u64_xor_cancel _ _
  · have hb : (i == 0) = false := beq_false_of_ne h0
    rw [hb, ite_eq_right (by decide : false ≠ true),
        Array.getElem?_eq_getElem (by rw [iota_size]; exact hi25), Option.getD_some,
        hinner s i hi25, hb, ite_eq_right (by decide : false ≠ true),
        Array.getElem?_eq_getElem (by omega), Option.getD_some]

/-! ## Multi-Rate Padding (`pad10*1`) Invariants, Injectivity & Domain Separation -/

theorem pad101Len_props (rate len : Nat) (hr : 0 < rate) :
    pad101Len rate len % rate = 0 ∧ 0 < pad101Len rate len ∧ len < pad101Len rate len := by
  unfold pad101Len
  have hlt : len % rate < rate := Nat.mod_lt len hr
  have hdiv : rate * (len / rate) + len % rate = len := Nat.div_add_mod len rate
  have hmul : len + (rate - len % rate) = rate * (len / rate + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨?_, by omega, by omega⟩
  rw [hmul, Nat.mul_mod_right]

theorem pad101_size (rate : Nat) (suffix : UInt8) (msg : ByteArray) :
    (pad101 rate suffix msg).size = pad101Len rate msg.size := by
  unfold pad101; exact Array.size_ofFn

theorem pad101_size_mod_rate (rate : Nat) (hr : 0 < rate) (suffix : UInt8) (msg : ByteArray) :
    (pad101 rate suffix msg).size % rate = 0 ∧ 0 < (pad101 rate suffix msg).size := by
  rw [pad101_size]
  have hp := pad101Len_props rate msg.size hr
  exact ⟨hp.1, hp.2.1⟩

private theorem pad101_getElem_lt (rate : Nat) (suffix : UInt8) (msg : ByteArray)
    (i : Nat) (hi : i < msg.size) (hpad : i < (pad101 rate suffix msg).size) :
    (pad101 rate suffix msg).data[i]'(lt_data_size hpad) = msg.data[i]'(lt_data_size hi) := by
  unfold pad101
  simp only [Array.getElem_ofFn]
  exact dite_eq_left hi

private theorem pad101_getElem_at_len_mask (rate : Nat) (hr : 0 < rate)
    (suffix : UInt8) (hs : suffix.toNat < 128) (msg : ByteArray) :
    let j := msg.size
    let hpad : j < (pad101 rate suffix msg).size := by
      rw [pad101_size]; exact (pad101Len_props rate msg.size hr).2.2
    ((pad101 rate suffix msg).data[j]'(lt_data_size hpad)) &&& 0x7F = suffix := by
  intro j hpad
  unfold pad101
  simp only [Array.getElem_ofFn]
  rw [dite_eq_right (Nat.lt_irrefl msg.size)]
  simp only [j, beq_self_eq_true, ↓reduceIte]
  cases hlast : (msg.size + 1 == pad101Len rate msg.size)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact u8_or_zero_and_7f suffix hs
  · simp only [↓reduceIte]
    exact u8_or_80_and_7f suffix hs

private theorem pad101_getElem_gt_len_mask (rate : Nat) (suffix : UInt8) (msg : ByteArray)
    (j : Nat) (hgt : msg.size < j) (hpad : j < (pad101 rate suffix msg).size) :
    ((pad101 rate suffix msg).data[j]'(lt_data_size hpad)) &&& 0x7F = 0 := by
  unfold pad101
  simp only [Array.getElem_ofFn]
  rw [dite_eq_right (by omega : ¬ j < msg.size)]
  have hne : (j == msg.size) = false := beq_false_of_ne (by omega)
  rw [hne, ite_eq_right (by decide : false ≠ true)]
  cases hlast : (j + 1 == pad101Len rate msg.size)
  · decide
  · decide

/-- Joint injectivity and domain-suffix recovery for `pad101`: whenever two valid domain
suffixes (`0 < s.toNat < 128`) produce identical padded outputs at rate `rate > 0`, both the
domain suffix and the original message must be identical. -/
theorem pad101_suffix_and_msg_inj (rate : Nat) (hr : 0 < rate)
    (s1 s2 : UInt8) (hs1 : 0 < s1.toNat ∧ s1.toNat < 128) (hs2 : 0 < s2.toNat ∧ s2.toNat < 128)
    (m1 m2 : ByteArray) (heq : pad101 rate s1 m1 = pad101 rate s2 m2) :
    s1 = s2 ∧ m1 = m2 := by
  have hsz : (pad101 rate s1 m1).size = (pad101 rate s2 m2).size :=
    congrArg ByteArray.size heq
  have hlen : m1.size = m2.size := by
    by_cases h : m1.size = m2.size
    · exact h
    · rcases Nat.lt_or_gt_of_ne h with h12 | h21
      · have hj2 : m2.size < (pad101 rate s2 m2).size := by
          rw [pad101_size]; exact (pad101Len_props rate m2.size hr).2.2
        have hj1 : m2.size < (pad101 rate s1 m1).size := hsz ▸ hj2
        have hb := byteArray_get_eq_of_eq heq m2.size hj1 hj2
        have hm := congrArg (fun b : UInt8 => b &&& 0x7F) hb
        rw [pad101_getElem_gt_len_mask rate s1 m1 m2.size h12 hj1,
            pad101_getElem_at_len_mask rate hr s2 hs2.2 m2] at hm
        have h0 : s2.toNat = 0 := congrArg UInt8.toNat hm.symm
        omega
      · have hj1 : m1.size < (pad101 rate s1 m1).size := by
          rw [pad101_size]; exact (pad101Len_props rate m1.size hr).2.2
        have hj2 : m1.size < (pad101 rate s2 m2).size := hsz.symm ▸ hj1
        have hb := byteArray_get_eq_of_eq heq m1.size hj1 hj2
        have hm := congrArg (fun b : UInt8 => b &&& 0x7F) hb
        rw [pad101_getElem_at_len_mask rate hr s1 hs1.2 m1,
            pad101_getElem_gt_len_mask rate s2 m2 m1.size h21 hj2] at hm
        have h0 : s1.toNat = 0 := congrArg UInt8.toNat hm
        omega
  have hsEq : s1 = s2 := by
    have hj1 : m1.size < (pad101 rate s1 m1).size := by
      rw [pad101_size]; exact (pad101Len_props rate m1.size hr).2.2
    have hj2 : m1.size < (pad101 rate s2 m2).size := hsz ▸ hj1
    have hb := byteArray_get_eq_of_eq heq m1.size hj1 hj2
    have hm := congrArg (fun b : UInt8 => b &&& 0x7F) hb
    rw [pad101_getElem_at_len_mask rate hr s1 hs1.2 m1] at hm
    have hm2 : ((pad101 rate s2 m2).data[m1.size]'(lt_data_size hj2)) &&& 0x7F = s2 := by
      have hsub := pad101_getElem_at_len_mask rate hr s2 hs2.2 m2
      simpa only [← hlen] using hsub
    exact hm.trans hm2
  have hmEq : m1 = m2 := by
    apply byteArray_ext_get hlen
    intro i hi
    have hi1 : i < (pad101 rate s1 m1).size := by
      rw [pad101_size]; have hp := pad101Len_props rate m1.size hr; omega
    have hi2 : i < (pad101 rate s2 m2).size := hsz ▸ hi1
    have hb := byteArray_get_eq_of_eq heq i hi1 hi2
    rw [pad101_getElem_lt rate s1 m1 i hi hi1,
        pad101_getElem_lt rate s2 m2 i (hlen ▸ hi) hi2] at hb
    exact hb
  exact ⟨hsEq, hmEq⟩

/-- Multi-rate `pad101` is injective for every valid domain suffix (`0 < s.toNat < 128`). -/
theorem pad101_injective (rate : Nat) (hr : 0 < rate) (suffix : UInt8)
    (hs : 0 < suffix.toNat ∧ suffix.toNat < 128) (m1 m2 : ByteArray)
    (heq : pad101 rate suffix m1 = pad101 rate suffix m2) : m1 = m2 :=
  (pad101_suffix_and_msg_inj rate hr suffix suffix hs hs m1 m2 heq).2

/-- Distinct valid domain suffixes (`0x06`, `0x1F`, `0x01`, etc.) never collide after `pad101`
for any pair of messages `m1, m2`. -/
theorem pad101_domain_sep (rate : Nat) (hr : 0 < rate) (s1 s2 : UInt8)
    (hs1 : 0 < s1.toNat ∧ s1.toNat < 128) (hs2 : 0 < s2.toNat ∧ s2.toNat < 128)
    (hne : s1 ≠ s2) (m1 m2 : ByteArray) :
    pad101 rate s1 m1 ≠ pad101 rate s2 m2 :=
  fun heq => hne (pad101_suffix_and_msg_inj rate hr s1 s2 hs1 hs2 m1 m2 heq).1

/-- SHA3-256 (`0x06`) and SHAKE256 (`0x1F`) padded inputs are disjoint for all messages. -/
theorem pad101_sha3_vs_shake_sep (m1 m2 : ByteArray) :
    pad101 136 0x06 m1 ≠ pad101 136 0x1F m2 :=
  pad101_domain_sep 136 (by decide) 0x06 0x1F (by decide) (by decide) (by decide) m1 m2

/-- SHA3-256 (`0x06`) and Ethereum Keccak-256 (`0x01`) padded inputs are disjoint. -/
theorem pad101_sha3_vs_keccak_sep (m1 m2 : ByteArray) :
    pad101 136 0x06 m1 ≠ pad101 136 0x01 m2 :=
  pad101_domain_sep 136 (by decide) 0x06 0x01 (by decide) (by decide) (by decide) m1 m2

/-- SHAKE256 (`0x1F`) and Ethereum Keccak-256 (`0x01`) padded inputs are disjoint. -/
theorem pad101_shake_vs_keccak_sep (m1 m2 : ByteArray) :
    pad101 136 0x1F m1 ≠ pad101 136 0x01 m2 :=
  pad101_domain_sep 136 (by decide) 0x1F 0x01 (by decide) (by decide) (by decide) m1 m2

/-! ## Squeeze Output Sizes & XOF Prefix Consistency -/

theorem squeezeBlockBytes_size (s : KeccakState) (count : Nat) :
    (squeezeBlockBytes s count).size = count := by
  unfold squeezeBlockBytes; exact Array.size_ofFn

theorem keccakSqueezeBlocks_size (rate : Nat) :
    ∀ (n : Nat) (s : KeccakState) (acc : Array UInt8),
      (keccakSqueezeBlocks rate n s acc).size = acc.size + n * rate
  | 0, _, acc => by simp [keccakSqueezeBlocks]
  | n + 1, s, acc => by
    unfold keccakSqueezeBlocks
    rw [keccakSqueezeBlocks_size rate n (keccakF1600 s) (acc ++ squeezeBlockBytes s rate),
        Array.size_append, squeezeBlockBytes_size, Nat.succ_mul]
    omega

theorem keccakSqueezeBlocks_getElem_lt (rate : Nat) :
    ∀ (n : Nat) (s : KeccakState) (acc : Array UInt8) (i : Nat) (hi : i < acc.size),
      (keccakSqueezeBlocks rate n s acc)[i]'(by rw [keccakSqueezeBlocks_size]; omega) =
        acc[i]'hi
  | 0, _, _, _, _ => rfl
  | n + 1, s, acc, i, hi => by
    unfold keccakSqueezeBlocks
    have hi' : i < (acc ++ squeezeBlockBytes s rate).size := by
      rw [Array.size_append]; omega
    rw [keccakSqueezeBlocks_getElem_lt rate n (keccakF1600 s) _ i hi',
        Array.getElem_append_left hi]

theorem keccakSqueezeBlocks_getElem_ge (rate : Nat) (hr : 0 < rate) :
    ∀ (n : Nat) (s : KeccakState) (acc : Array UInt8) (i : Nat),
      acc.size ≤ i → ∀ (hhi : i < acc.size + n * rate),
      (keccakSqueezeBlocks rate n s acc)[i]'(by rw [keccakSqueezeBlocks_size]; exact hhi) =
        stateByte (iterKeccakF ((i - acc.size) / rate) s) ((i - acc.size) % rate)
  | 0, _, _, _, _, hhi => by simp at hhi; omega
  | n + 1, s, acc, i, hlo, hhi => by
    unfold keccakSqueezeBlocks
    let acc' := acc ++ squeezeBlockBytes s rate
    have hsz' : acc'.size = acc.size + rate := by
      rw [Array.size_append, squeezeBlockBytes_size]
    by_cases hlt : i < acc.size + rate
    · have hi' : i < acc'.size := by omega
      rw [keccakSqueezeBlocks_getElem_lt rate n (keccakF1600 s) acc' i hi']
      have hget : acc'[i]'hi' = (squeezeBlockBytes s rate)[i - acc.size]'(by
          rw [squeezeBlockBytes_size]; omega) := by
        exact Array.getElem_append_right (by omega)
      rw [hget]
      unfold squeezeBlockBytes
      simp only [Array.getElem_ofFn]
      have hdiv0 : (i - acc.size) / rate = 0 := Nat.div_eq_of_lt (by omega)
      have hmod0 : (i - acc.size) % rate = i - acc.size := Nat.mod_eq_of_lt (by omega)
      rw [hdiv0, hmod0]
      rfl
    · have hlo' : acc'.size ≤ i := by omega
      have hhi' : i < acc'.size + n * rate := by
        rw [hsz']; have hmul : (n + 1) * rate = n * rate + rate := Nat.succ_mul n rate; omega
      rw [keccakSqueezeBlocks_getElem_ge rate hr n (keccakF1600 s) acc' i hlo' hhi']
      have hsub : i - acc.size = (i - acc'.size) + rate := by omega
      rw [hsub, Nat.add_div_right _ hr, Nat.add_mod_right]
      rfl

private theorem le_ceil_blocks_mul (rate outLen : Nat) (hr : 0 < rate) :
    outLen ≤ ((outLen + rate - 1) / rate) * rate := by
  by_cases h0 : outLen = 0
  · subst h0; exact Nat.zero_le _
  · have hmod := Nat.mod_lt (outLen + rate - 1) hr
    have hdiv := Nat.div_add_mod (outLen + rate - 1) rate
    rw [Nat.mul_comm] at hdiv
    omega

/-- `keccakSqueeze` always returns exactly `outLen` bytes. -/
theorem keccakSqueeze_size (rate : Nat) (s : KeccakState) (outLen : Nat) :
    (keccakSqueeze rate s outLen).size = outLen := by
  unfold keccakSqueeze
  cases h0 : (rate == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hr : 0 < rate := by
      have hne : rate ≠ 0 := fun hz => by subst hz; simp at h0
      omega
    have hle := le_ceil_blocks_mul rate outLen hr
    simp only [ByteArray.size, Array.size_extract, keccakSqueezeBlocks_size,
      Array.size_empty, Nat.zero_add]
    omega
  · simp only [↓reduceIte, ByteArray.size, Array.size_replicate]

/-- Byte `i < outLen` of `keccakSqueeze rate s outLen` depends only on `rate`, `s`, and `i`
(and is independent of `outLen`). -/
theorem keccakSqueeze_getElem (rate : Nat) (hr : 0 < rate) (s : KeccakState) (outLen : Nat)
    (i : Nat) (hi : i < outLen) :
    (keccakSqueeze rate s outLen).data[i]'(by
      rw [← ByteArray.size, keccakSqueeze_size]; exact hi) =
      stateByte (iterKeccakF (i / rate) s) (i % rate) := by
  unfold keccakSqueeze
  have hne : (rate == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [Array.getElem_extract]
  simp only [Nat.zero_add]
  have hle := le_ceil_blocks_mul rate outLen hr
  have hget := keccakSqueezeBlocks_getElem_ge rate hr
    ((outLen + rate - 1) / rate) s #[] i (Nat.zero_le _) (by simp only [Array.size_empty]; omega)
  simpa only [Array.size_empty, Nat.sub_zero] using hget

/-- Prefix consistency of `keccakSqueeze`: squeezing `n` bytes and taking the first `m ≤ n`
bytes produces the exact same `ByteArray` as squeezing `m` bytes directly. -/
theorem keccakSqueeze_prefix (rate : Nat) (s : KeccakState) {m n : Nat} (hmn : m ≤ n) :
    (keccakSqueeze rate s n).extract 0 m = keccakSqueeze rate s m := by
  have hszL : ((keccakSqueeze rate s n).extract 0 m).size = m := by
    rw [ByteArray.size_extract, keccakSqueeze_size]; omega
  have hszR : (keccakSqueeze rate s m).size = m := keccakSqueeze_size rate s m
  apply ByteArray.ext
  apply Array.ext (by simpa only [ByteArray.size] using hszL.trans hszR.symm)
  intro i hi1 hi2
  have hi2' : i < (keccakSqueeze rate s m).size := hi2
  have him : i < m := by omega
  change ((keccakSqueeze rate s n).extract 0 m)[i]'(by simpa only [ByteArray.size] using hi1) =
    (keccakSqueeze rate s m)[i]'(by simpa only [ByteArray.size] using hi2)
  rw [ByteArray.getElem_extract]
  simp only [Nat.zero_add]
  by_cases h0 : rate = 0
  · subst h0
    change (keccakSqueeze 0 s n).data[i]'(by rw [← ByteArray.size, keccakSqueeze_size]; omega) =
      (keccakSqueeze 0 s m).data[i]'(by rw [← ByteArray.size, keccakSqueeze_size]; exact him)
    unfold keccakSqueeze
    simp only [beq_self_eq_true, ↓reduceIte, Array.getElem_replicate]
  · have hr : 0 < rate := by omega
    change (keccakSqueeze rate s n).data[i]'(by rw [← ByteArray.size, keccakSqueeze_size]; omega) =
      (keccakSqueeze rate s m).data[i]'(by rw [← ByteArray.size, keccakSqueeze_size]; exact him)
    rw [keccakSqueeze_getElem rate hr s n i (by omega),
        keccakSqueeze_getElem rate hr s m i him]

theorem keccakSponge_size (rate : Nat) (suffix : UInt8) (msg : ByteArray) (outLen : Nat) :
    (keccakSponge rate suffix msg outLen).size = outLen :=
  keccakSqueeze_size rate _ outLen

theorem keccakSponge_prefix (rate : Nat) (suffix : UInt8) (msg : ByteArray)
    {m n : Nat} (hmn : m ≤ n) :
    (keccakSponge rate suffix msg n).extract 0 m = keccakSponge rate suffix msg m :=
  keccakSqueeze_prefix rate _ hmn

theorem sha3_256_size (msg : ByteArray) : (sha3_256 msg).size = 32 :=
  keccakSponge_size 136 0x06 msg 32

theorem sha3_512_size (msg : ByteArray) : (sha3_512 msg).size = 64 :=
  keccakSponge_size 72 0x06 msg 64

theorem keccak256_size (msg : ByteArray) : (keccak256 msg).size = 32 :=
  keccakSponge_size 136 0x01 msg 32

theorem shake128_size (msg : ByteArray) (outLen : Nat) : (shake128 msg outLen).size = outLen :=
  keccakSponge_size 168 0x1F msg outLen

theorem shake256_size (msg : ByteArray) (outLen : Nat) : (shake256 msg outLen).size = outLen :=
  keccakSponge_size 136 0x1F msg outLen

/-- SHAKE128 XOF prefix consistency: truncating a longer output matches a shorter request. -/
theorem shake128_prefix (msg : ByteArray) {m n : Nat} (hmn : m ≤ n) :
    (shake128 msg n).extract 0 m = shake128 msg m :=
  keccakSponge_prefix 168 0x1F msg hmn

/-- SHAKE256 XOF prefix consistency: truncating a longer output matches a shorter request. -/
theorem shake256_prefix (msg : ByteArray) {m n : Nat} (hmn : m ≤ n) :
    (shake256 msg n).extract 0 m = shake256 msg m :=
  keccakSponge_prefix 136 0x1F msg hmn

end IxMP.Hash.Keccak
