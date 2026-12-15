import IxMP.Cipher.ChaCha20Poly1305
import IxMP.Fixed.Proof

/-!
# Soundness Proofs for ChaCha20-Poly1305 AEAD (`IxMP.Cipher.ChaCha20Poly1305Proof`)

Formal correctness proofs for RFC 8439 ChaCha20, Poly1305, and ChaCha20-Poly1305 AEAD:

- **ChaCha20**: `chacha20Block_size`, `chacha20Xor_size`, `chacha20Xor_get`,
  `chacha20Xor_involutive`.
- **Poly1305**: `reduce130_spec` (exact `mod (2^130 - 5)` + `< 2^130 - 5`), `poly1305Mac_size`,
  `poly1305Mac_eq_spec` (limb-folded MAC equals pure-`Nat` polynomial spec).
- **Constant-time byte equality & AEAD**: `ctBytesEq_eq_true_iff`, `aeadEncrypt_sizes`,
  `aeadDecrypt_aeadEncrypt`, `aeadDecrypt_rejects_bad_tag`.
-/

set_option autoImplicit false

namespace IxMP.Cipher.ChaCha20Poly1305

open IxMP.Fixed

/-! ## `ByteArray` & `UInt8` Helpers -/

private theorem ba_size_push (bs : ByteArray) (b : UInt8) :
    (bs.push b).size = bs.size + 1 :=
  Array.size_push b

private theorem ba_get_push_lt (bs : ByteArray) (b : UInt8) {i : Nat}
    (h : i < bs.size) (h' : i < (bs.push b).size) :
    (bs.push b).data[i]'h' = bs.data[i]'h :=
  Array.getElem_push_lt h

private theorem ba_get_push_eq (bs : ByteArray) (b : UInt8)
    (h : bs.size < (bs.push b).size) :
    (bs.push b).data[bs.size]'h = b :=
  Array.getElem_push_eq

private theorem ba_ext {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ (i : Nat) (h1 : i < a.size) (h2 : i < b.size), a.data[i]'h1 = b.data[i]'h2) :
    a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsz (fun i h1 h2 => hget i h1 h2)

private theorem u8_xor_cancel (a b : UInt8) : (a ^^^ b) ^^^ b = a := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem u8_xor_eq_zero_iff (a b : UInt8) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have hb : a.toBitVec ^^^ b.toBitVec = 0#8 := by
      simpa [UInt8.toBitVec_xor] using congrArg UInt8.toBitVec h
    exact UInt8.toBitVec_inj.mp (BitVec.xor_eq_zero_iff.mp hb)
  · intro h
    subst h
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_xor]
    exact BitVec.xor_self

private theorem u8_or_eq_zero_iff (a b : UInt8) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hv : a.toBitVec ||| b.toBitVec = 0#8 := by
      simpa [UInt8.toBitVec_or] using congrArg UInt8.toBitVec h
    have hz : (0 : UInt8).toBitVec = 0#8 := rfl
    constructor
    · apply UInt8.toBitVec_inj.mp
      rw [hz]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbi := congrArg (fun v => v.getLsbD i) hv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbi
      rw [BitVec.getLsbD_zero]
      exact hbi.1
    · apply UInt8.toBitVec_inj.mp
      rw [hz]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbi := congrArg (fun v => v.getLsbD i) hv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbi
      rw [BitVec.getLsbD_zero]
      exact hbi.2
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem pushLE32_size (out : ByteArray) (w : UInt32) :
    (pushLE32 out w).size = out.size + 4 := by
  unfold pushLE32
  simp only [ba_size_push]

private theorem pushLE64_size (out : ByteArray) (w : UInt64) :
    (pushLE64 out w).size = out.size + 8 := by
  unfold pushLE64
  simp only [ba_size_push]

/-! ## ChaCha20 Size & Involution Proofs -/

theorem chacha20Block_size (key : ByteArray) (ctr : UInt32) (nonce : ByteArray) :
    (chacha20Block key ctr nonce).size = 64 := by
  unfold chacha20Block serializeState
  simp only [pushLE32_size]
  have hempty : (ByteArray.emptyWithCapacity 64).size = 0 := rfl
  rw [hempty]

private theorem chacha20XorChunk_spec (blk msg : ByteArray) (off : Nat) :
    ∀ (rem j : Nat) (out : ByteArray),
      (chacha20XorChunk blk msg off rem j out).size = out.size + rem ∧
      ∀ (i : Nat) (hi : i < (chacha20XorChunk blk msg off rem j out).size),
        if h : i < out.size then
          (chacha20XorChunk blk msg off rem j out).data[i]'hi = out.data[i]'h
        else
          (chacha20XorChunk blk msg off rem j out).data[i]'hi =
            getByteD msg (off + j + (i - out.size)) ^^^ getByteD blk (j + (i - out.size))
  | 0, j, out => by
    unfold chacha20XorChunk
    refine ⟨by omega, fun i hi => ?_⟩
    rw [dite_eq_left hi]
  | rem + 1, j, out => by
    unfold chacha20XorChunk
    dsimp only
    let b := getByteD msg (off + j) ^^^ getByteD blk j
    have ih := chacha20XorChunk_spec blk msg off rem (j + 1) (out.push b)
    have hsz : (chacha20XorChunk blk msg off rem (j + 1) (out.push b)).size =
        out.size + (rem + 1) := by
      rw [ih.1, ba_size_push]; omega
    refine ⟨hsz, fun i hi => ?_⟩
    have ihGet := ih.2 i hi
    by_cases hlt : i < out.size
    · rw [dite_eq_left hlt]
      have hlt' : i < (out.push b).size := by rw [ba_size_push]; omega
      rw [dite_eq_left hlt'] at ihGet
      exact ihGet.trans (ba_get_push_lt out b hlt hlt')
    · rw [dite_eq_right hlt]
      by_cases heq : i = out.size
      · subst i
        have hlt' : out.size < (out.push b).size := by rw [ba_size_push]; omega
        rw [dite_eq_left hlt'] at ihGet
        rw [ihGet, ba_get_push_eq out b hlt', Nat.sub_self, Nat.add_zero, Nat.add_zero]
      · have hnot' : ¬ i < (out.push b).size := by rw [ba_size_push]; omega
        rw [dite_eq_right hnot'] at ihGet
        rw [ihGet, ba_size_push,
          show off + (j + 1) + (i - (out.size + 1)) = off + j + (i - out.size) by omega,
          show j + 1 + (i - (out.size + 1)) = j + (i - out.size) by omega]

private theorem chacha20XorBlocks_spec (key nonce msg : ByteArray) (ctr : UInt32) :
    ∀ (rem blkIdx : Nat) (out : ByteArray),
      out.size = min (blkIdx * 64) msg.size →
      (∀ (i : Nat) (hi : i < out.size),
        out.data[i]'hi =
          getByteD msg i ^^^
            getByteD (chacha20Block key (ctr + UInt32.ofNat (i / 64)) nonce) (i % 64)) →
      (chacha20XorBlocks key nonce msg ctr rem blkIdx out).size =
        min ((blkIdx + rem) * 64) msg.size ∧
      ∀ (i : Nat) (hi : i < (chacha20XorBlocks key nonce msg ctr rem blkIdx out).size),
        (chacha20XorBlocks key nonce msg ctr rem blkIdx out).data[i]'hi =
          getByteD msg i ^^^
            getByteD (chacha20Block key (ctr + UInt32.ofNat (i / 64)) nonce) (i % 64)
  | 0, blkIdx, out, hout, hinv => by
    unfold chacha20XorBlocks
    rw [Nat.add_zero]
    exact ⟨hout, hinv⟩
  | rem + 1, blkIdx, out, hout, hinv => by
    unfold chacha20XorBlocks
    dsimp only
    let off := blkIdx * 64
    let chunk := min 64 (msg.size - off)
    let blk := chacha20Block key (ctr + UInt32.ofNat blkIdx) nonce
    let out' := chacha20XorChunk blk msg off chunk 0 out
    have hchk := chacha20XorChunk_spec blk msg off chunk 0 out
    have hout' : out'.size = min ((blkIdx + 1) * 64) msg.size := by
      dsimp only [out', chunk, off]
      rw [hchk.1, hout]
      omega
    have hinv' : ∀ (i : Nat) (hi : i < out'.size),
        out'.data[i]'hi =
          getByteD msg i ^^^
            getByteD (chacha20Block key (ctr + UInt32.ofNat (i / 64)) nonce) (i % 64) := by
      intro i hi
      have hget := hchk.2 i hi
      by_cases hlt : i < out.size
      · rw [dite_eq_left hlt] at hget
        exact hget.trans (hinv i hlt)
      · rw [dite_eq_right hlt] at hget
        have hpos : 0 < chunk := by rw [hchk.1] at hi; omega
        have hoffLt : off < msg.size := by dsimp only [chunk] at hpos; omega
        have houtEq : out.size = off := by rw [hout]; dsimp only [off]; omega
        have hremLt : i - out.size < 64 := by
          rw [hchk.1] at hi; dsimp only [chunk] at hi; omega
        have hiEq : off + 0 + (i - out.size) = i := by omega
        have hdiv : i / 64 = blkIdx := by
          have : i = blkIdx * 64 + (i - out.size) := by omega
          rw [this, Nat.mul_comm blkIdx 64, Nat.mul_add_div (by decide : 0 < 64),
            Nat.div_eq_of_lt hremLt, Nat.add_zero]
        have hmod : i % 64 = i - out.size := by
          conv => lhs; rw [show i = 64 * blkIdx + (i - out.size) by omega]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hremLt]
        rw [hget, hiEq, Nat.zero_add, hdiv, hmod]
    have ih := chacha20XorBlocks_spec key nonce msg ctr rem (blkIdx + 1) out' hout' hinv'
    rw [show blkIdx + 1 + rem = blkIdx + (rem + 1) by omega] at ih
    exact ih

theorem chacha20Xor_size (key : ByteArray) (ctr : UInt32) (nonce msg : ByteArray) :
    (chacha20Xor key ctr nonce msg).size = msg.size := by
  unfold chacha20Xor
  have h0 : (ByteArray.emptyWithCapacity msg.size).size = min (0 * 64) msg.size := rfl
  have h := (chacha20XorBlocks_spec key nonce msg ctr ((msg.size + 63) / 64) 0
    (ByteArray.emptyWithCapacity msg.size) h0 (fun _ hi => by rw [h0] at hi; simp at hi)).1
  rw [h, Nat.zero_add]
  omega

theorem chacha20Xor_get (key : ByteArray) (ctr : UInt32) (nonce msg : ByteArray)
    (i : Nat) (hi : i < (chacha20Xor key ctr nonce msg).size) :
    (chacha20Xor key ctr nonce msg).data[i]'hi =
      getByteD msg i ^^^
        getByteD (chacha20Block key (ctr + UInt32.ofNat (i / 64)) nonce) (i % 64) := by
  unfold chacha20Xor at hi ⊢
  have h0 : (ByteArray.emptyWithCapacity msg.size).size = min (0 * 64) msg.size := rfl
  exact (chacha20XorBlocks_spec key nonce msg ctr ((msg.size + 63) / 64) 0
    (ByteArray.emptyWithCapacity msg.size) h0 (fun _ hi => by rw [h0] at hi; simp at hi)).2 i hi

/-- **Stream-cipher involution**: applying `chacha20Xor` twice with the same `(key, ctr, nonce)`
recovers the original message byte-for-byte. -/
theorem chacha20Xor_involutive (key : ByteArray) (ctr : UInt32) (nonce msg : ByteArray) :
    chacha20Xor key ctr nonce (chacha20Xor key ctr nonce msg) = msg := by
  apply ba_ext
  · rw [chacha20Xor_size, chacha20Xor_size]
  · intro i hi1 hi2
    have hiMid : i < (chacha20Xor key ctr nonce msg).size := by rw [chacha20Xor_size]; exact hi2
    rw [chacha20Xor_get, getByteD, dite_eq_left hiMid, chacha20Xor_get,
      getByteD, dite_eq_left hi2]
    exact u8_xor_cancel _ _

/-! ## Poly1305 (`reduce130_spec`, `poly1305Mac_eq_spec`) -/

private theorem p1305U256_toNat : p1305U256.toNat = p1305 := by
  unfold p1305U256 p1305 U256.toNat
  decide

private theorem p1305_pos : 0 < p1305 := by
  unfold p1305; decide

private theorem pow130_eq : 2 ^ 130 = p1305 + 5 := by
  unfold p1305; decide

private theorem mod_fold130 (a b : Nat) :
    (a + b * 2 ^ 130) % p1305 = (a + b * 5) % p1305 := by
  rw [pow130_eq, Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm a,
    Nat.mul_comm b p1305, Nat.add_mul_mod_self_left]

private theorem u64_zero_or_one_p {x : UInt64} (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
  by_cases h0 : x.toNat = 0
  · left; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0)
  · right; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_one]; omega)

private theorem u64_and3_toNat (w : UInt64) : (w &&& 3).toNat = w.toNat % 4 := by
  rw [UInt64.toNat_and, show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr2_toNat (w : UInt64) : (w >>> 2).toNat = w.toNat / 4 := by
  have h := IxMP.Word.toNat_shr w 2 (by decide)
  simpa using h

private theorem u64_shl62_toNat (w : UInt64) : (w <<< 62).toNat = (w.toNat % 4) * 2 ^ 62 := by
  rw [IxMP.Word.toNat_shl w 62 (by decide)]
  have h62 : (62 : UInt64).toNat = 62 := rfl
  have h64 : (2 : Nat) ^ 64 = 4 * 2 ^ 62 := rfl
  rw [h62, h64, Nat.mul_mod_mul_right]

private theorem condSubP1305_spec (a : U256) (ha : a.toNat < 2 * p1305) :
    (condSubP1305 a).toNat = a.toNat % p1305 ∧ (condSubP1305 a).toNat < p1305 := by
  unfold condSubP1305
  have ⟨hsub, hbr⟩ := U256.toNat_subWithBorrow a p1305U256 0
  rcases hq : U256.subWithBorrow a p1305U256 0 with ⟨d, br⟩
  rw [hq] at hsub hbr
  dsimp only at hsub hbr ⊢
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero, p1305U256_toNat] at hsub
  rcases u64_zero_or_one_p hbr with rfl | rfl
  · rw [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at hsub
    have hmask : (0 : UInt64) - 0 = ctMask false := rfl
    rw [hmask, U256.ctSelect_false]
    have hrew : a.toNat = d.toNat + p1305 := hsub.symm
    refine ⟨?_, by omega⟩
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [UInt64.toNat_one, Nat.one_mul] at hsub
    have hdLt := U256.toNat_lt d
    have hmask : (0 : UInt64) - 1 = ctMask true := rfl
    rw [hmask, U256.ctSelect_true]
    exact ⟨(Nat.mod_eq_of_lt (by omega)).symm, by omega⟩

private theorem u256_zero123_toNat (a : UInt64) :
    (U256.mk a 0 0 0).toNat = a.toNat := by
  unfold U256.toNat; dsimp only
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [hz]; omega

private theorem u256_zero23_toNat (a b : UInt64) :
    (U256.mk a b 0 0).toNat = a.toNat + b.toNat * 2 ^ 64 := by
  unfold U256.toNat; dsimp only
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [hz]; omega

private theorem u256_zero3_toNat (a b c : UInt64) :
    (U256.mk a b c 0).toNat = a.toNat + b.toNat * 2 ^ 64 + c.toNat * 2 ^ 128 := by
  unfold U256.toNat; dsimp only
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [hz]; omega

private theorem poly_sum_lt {a b : Nat} (ha : a < 2 ^ 130) (hb : b < 2 ^ 126) :
    a + 5 * b < 8 * 2 ^ 128 := by omega

private theorem mulrow_top_zero {a b s2 s3 s4 : Nat}
    (h : a + s2 * 2 ^ 128 + s3 * 2 ^ 192 + s4 * 2 ^ 256 = b) (hb : b < 8 * 2 ^ 128) :
    s2 < 8 ∧ a + s2 * 2 ^ 128 = b := by
  have h192 : 8 * 2 ^ 128 ≤ 2 ^ 192 := by decide
  have h256 : 8 * 2 ^ 128 ≤ 2 ^ 256 := by decide
  have hs3 : s3 = 0 := by
    cases s3 with
    | zero => rfl
    | succ k =>
      have : 2 ^ 192 ≤ (k + 1) * 2 ^ 192 := by
        rw [Nat.succ_mul]; exact Nat.le_add_left _ _
      omega
  have hs4 : s4 = 0 := by
    cases s4 with
    | zero => rfl
    | succ k =>
      have : 2 ^ 256 ≤ (k + 1) * 2 ^ 256 := by
        rw [Nat.succ_mul]; exact Nat.le_add_left _ _
      omega
  subst hs3; subst hs4
  rw [Nat.zero_mul] at h
  have h' : a + s2 * 2 ^ 128 = b := (Nat.add_zero _).symm.trans ((Nat.add_zero _).symm.trans h)
  refine ⟨?_, h'⟩
  by_cases hlt : s2 < 8
  · exact hlt
  · exfalso
    have hmul : 8 * 2 ^ 128 ≤ s2 * 2 ^ 128 :=
      Nat.mul_le_mul_right _ (Nat.le_of_not_lt hlt)
    omega

private theorem div4_le1 {a b : Nat} (h1 : a = b / 4) (h2 : b < 8) : a ≤ 1 := by omega

private theorem slo_lt_pow130 {a b c : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 4) :
    a + b * 2 ^ 64 + c * 2 ^ 128 < 2 ^ 130 := by omega

private theorem poly_carry_zero {t ct s c : Nat}
    (h : t + ct * 2 ^ 256 = s + c * 5) (hs : s < 2 ^ 130) (hc : c ≤ 1) : ct = 0 := by
  cases ct with
  | zero => rfl
  | succ k =>
    have h256 : 2 ^ 130 + 5 < 2 ^ 256 := by decide
    have hge : 2 ^ 256 ≤ (k + 1) * 2 ^ 256 := by
      rw [Nat.succ_mul]; exact Nat.le_add_left _ _
    omega

private theorem poly_t_lt {t s c : Nat}
    (ht : t = s + c * 5) (hs : s < 2 ^ 130) (hc : c ≤ 1) : t < 2 * p1305 := by
  unfold p1305; omega

/-- **Poly1305 limb-folded reduction theorem**: `reduce130 x` computes `x.toNat % (2^130 - 5)`
and returns a strictly canonical residue `< 2^130 - 5` for every `x : U256`. -/
theorem reduce130_spec (x : U256) :
    (reduce130 x).toNat = x.toNat % p1305 ∧ (reduce130 x).toNat < p1305 := by
  unfold reduce130
  dsimp only
  let lo2 := x.l2 &&& 3
  let hi0 := (x.l2 >>> 2) + (x.l3 <<< 62)
  let hi1 := x.l3 >>> 2
  let lo : U256 := ⟨x.l0, x.l1, lo2, 0⟩
  let hi : U256 := ⟨hi0, hi1, 0, 0⟩
  have hhi0 : hi0.toNat = x.l2.toNat / 4 + (x.l3.toNat % 4) * 2 ^ 62 := by
    dsimp only [hi0]
    rw [UInt64.toNat_add, u64_shr2_toNat, u64_shl62_toNat]
    have hl2 := UInt64.toNat_lt x.l2
    exact Nat.mod_eq_of_lt (by omega)
  have hloEq : lo.toNat = x.l0.toNat + x.l1.toNat * 2 ^ 64 + lo2.toNat * 2 ^ 128 :=
    u256_zero3_toNat x.l0 x.l1 lo2
  have hhiEq : hi.toNat = hi0.toNat + hi1.toNat * 2 ^ 64 := u256_zero23_toNat hi0 hi1
  have hsplit : lo.toNat + hi.toNat * 2 ^ 130 = x.toNat := by
    rw [hloEq, hhiEq, hhi0]
    dsimp only [lo2, hi1]
    rw [u64_and3_toNat, u64_shr2_toNat]
    unfold U256.toNat
    have h1 : (2 : Nat) ^ 62 * 2 ^ 130 = 2 ^ 192 := rfl
    have h2 : (2 : Nat) ^ 64 * 2 ^ 130 = 4 * 2 ^ 192 := rfl
    have h3 : (2 : Nat) ^ 130 = 4 * 2 ^ 128 := rfl
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (x.l3.toNat % 4), h1,
      Nat.mul_assoc (x.l3.toNat / 4), h2, h3]
    have hl2 : x.l2.toNat % 4 + x.l2.toNat / 4 * 4 = x.l2.toNat := by omega
    have hl3 : x.l3.toNat % 4 + x.l3.toNat / 4 * 4 = x.l3.toNat := by omega
    have hm2 : (x.l2.toNat % 4) * 2 ^ 128 + x.l2.toNat / 4 * (4 * 2 ^ 128) =
        x.l2.toNat * 2 ^ 128 := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, hl2]
    have hm3 : (x.l3.toNat % 4) * 2 ^ 192 + x.l3.toNat / 4 * (4 * 2 ^ 192) =
        x.l3.toNat * 2 ^ 192 := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, hl3]
    omega
  have hloLt : lo.toNat < 2 ^ 130 := by
    rw [hloEq]; dsimp only [lo2]; rw [u64_and3_toNat]
    have h0 := UInt64.toNat_lt x.l0; have h1 := UInt64.toNat_lt x.l1
    omega
  have hhiLt : hi.toNat < 2 ^ 126 := by
    rw [hhiEq, hhi0]; dsimp only [hi1]; rw [u64_shr2_toNat]
    have h2 := UInt64.toNat_lt x.l2; have h3 := UInt64.toNat_lt x.l3
    omega
  have hrow := U256.mulRow4_spec x.l0 x.l1 (x.l2 &&& 3) 0 5
    ⟨(x.l2 >>> 2) + (x.l3 <<< 62), x.l3 >>> 2, 0, 0⟩
  rcases hq1 : U256.mulRow4 x.l0 x.l1 (x.l2 &&& 3) 0 5
      ⟨(x.l2 >>> 2) + (x.l3 <<< 62), x.l3 >>> 2, 0, 0⟩ with ⟨s0, s1, s2, s3, s4⟩
  rw [hq1] at hrow
  dsimp only at hrow ⊢
  have h5 : (5 : UInt64).toNat = 5 := rfl
  have hz0 : (0 : UInt64).toNat = 0 := rfl
  rw [h5, hz0, Nat.zero_mul, Nat.add_zero] at hrow
  have hrowEq : s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 +
      s3.toNat * 2 ^ 192 + s4.toNat * 2 ^ 256 = lo.toNat + 5 * hi.toNat := by
    rw [hloEq]; dsimp only [lo2, hi, hi0, hi1]; exact hrow
  have hsSumLt := poly_sum_lt hloLt hhiLt
  have ⟨hs2Lt, hrowEq'⟩ := mulrow_top_zero hrowEq hsSumLt
  let c := s2 >>> 2
  have hcEq : c.toNat = s2.toNat / 4 := u64_shr2_toNat s2
  have hcLe : c.toNat ≤ 1 := div4_le1 hcEq hs2Lt
  let slo : U256 := ⟨s0, s1, s2 &&& 3, 0⟩
  have hsloEq0 : slo.toNat = s0.toNat + s1.toNat * 2 ^ 64 + (s2 &&& 3).toNat * 2 ^ 128 :=
    u256_zero3_toNat s0 s1 (s2 &&& 3)
  have hsloLt : slo.toNat < 2 ^ 130 := by
    rw [hsloEq0, u64_and3_toNat]
    exact slo_lt_pow130 (UInt64.toNat_lt s0) (UInt64.toNat_lt s1) (Nat.mod_lt _ (by decide))
  have hsloEq : slo.toNat + c.toNat * 2 ^ 130 = lo.toNat + 5 * hi.toNat := by
    rw [hsloEq0, u64_and3_toNat, hcEq]
    have h130 : (2 : Nat) ^ 130 = 4 * 2 ^ 128 := rfl
    have hdiv : (s2.toNat % 4) * 2 ^ 128 + s2.toNat / 4 * (4 * 2 ^ 128) =
        s2.toNat * 2 ^ 128 := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div' s2.toNat 4]
    rw [h130, Nat.add_assoc, hdiv, hrowEq']
  have hc5 : (c * 5).toNat = c.toNat * 5 := by
    rw [UInt64.toNat_mul, show (5 : UInt64).toNat = 5 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 5 hcLe) (by decide))]
  have ⟨ht, _⟩ := U256.toNat_addWithCarry ⟨s0, s1, s2 &&& 3, 0⟩ ⟨(s2 >>> 2) * 5, 0, 0, 0⟩ 0
  rcases hq2 : U256.addWithCarry ⟨s0, s1, s2 &&& 3, 0⟩ ⟨(s2 >>> 2) * 5, 0, 0, 0⟩ 0 with ⟨t, ct⟩
  rw [hq2] at ht
  dsimp only at ht ⊢
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  have h5u : (U256.mk ((s2 >>> 2) * 5) 0 0 0).toNat = c.toNat * 5 := by
    rw [u256_zero123_toNat, hc5]
  rw [hz, Nat.add_zero, h5u] at ht
  change t.toNat + ct.toNat * 2 ^ 256 = slo.toNat + c.toNat * 5 at ht
  have hct0 : ct.toNat = 0 := poly_carry_zero ht hsloLt hcLe
  rw [hct0, Nat.zero_mul, Nat.add_zero] at ht
  have htLt : t.toNat < 2 * p1305 := poly_t_lt ht hsloLt hcLe
  have hmod : t.toNat % p1305 = x.toNat % p1305 := by
    calc t.toNat % p1305
      _ = (slo.toNat + c.toNat * 5) % p1305 := by rw [ht]
      _ = (slo.toNat + c.toNat * 2 ^ 130) % p1305 := (mod_fold130 _ _).symm
      _ = (lo.toNat + hi.toNat * 5) % p1305 := by rw [hsloEq, Nat.mul_comm 5 hi.toNat]
      _ = (lo.toNat + hi.toNat * 2 ^ 130) % p1305 := (mod_fold130 _ _).symm
      _ = x.toNat % p1305 := by rw [hsplit]
  have hcs := condSubP1305_spec t htLt
  exact ⟨hcs.1.trans hmod, hcs.2⟩

private theorem u64_and_lt {a m : UInt64} (hm : m.toNat < 2 ^ 60) :
    (a &&& m).toNat < 2 ^ 60 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right hm

private theorem clampRU256_lt (key32 : ByteArray) :
    (clampRU256 key32).toNat < 2 ^ 124 := by
  unfold clampRU256
  rw [u256_zero23_toNat]
  have h0 : (readLE64 key32 0 &&& 0x0ffffffc0fffffff).toNat < 2 ^ 60 :=
    u64_and_lt (by change (0x0ffffffc0fffffff : Nat) % 2 ^ 64 < 2 ^ 60; omega)
  have h1 : (readLE64 key32 8 &&& 0x0ffffffc0ffffffc).toNat < 2 ^ 60 :=
    u64_and_lt (by change (0x0ffffffc0ffffffc : Nat) % 2 ^ 64 < 2 ^ 60; omega)
  omega

private theorem readPolyBlockU256_lt (msg : ByteArray) (off len : Nat) :
    (readPolyBlockU256 msg off len).toNat < 2 ^ 129 := by
  let r := readPolyBlockU256 msg off len
  have h0 := UInt64.toNat_lt r.l0
  have h1 := UInt64.toNat_lt r.l1
  have h2 : r.l2.toNat ≤ 1 := by
    dsimp only [r, readPolyBlockU256]
    split <;> decide
  have h3 : r.l3.toNat = 0 := rfl
  change r.toNat < 2 ^ 129
  unfold U256.toNat
  omega

private theorem pow2_mul_pow2_p (a b c : Nat) (h : a + b = c) :
    (2 ^ a : Nat) * 2 ^ b = 2 ^ c := by
  subst h
  exact (Nat.pow_add 2 a b).symm

private theorem mul_shift_eq_p (a b c : Nat) {x : Nat} (h : a + b = c) :
    x * 2 ^ a * 2 ^ b = x * 2 ^ c := by
  rw [Nat.mul_assoc, pow2_mul_pow2_p a b c h]

private theorem u512_low256_eq_of_lt (p : U512) (hlt : p.toNat < 2 ^ 256) :
    (U256.mk p.l0 p.l1 p.l2 p.l3).toNat = p.toNat := by
  have hge : (U256.mk p.l0 p.l1 p.l2 p.l3).toNat +
      (U256.mk p.l4 p.l5 p.l6 p.l7).toNat * 2 ^ 256 = p.toNat := by
    unfold U512.toNat U256.toNat; dsimp only
    have e64 : ∀ a, a * 2 ^ 64 * 2 ^ 256 = a * 2 ^ 320 := fun _ => mul_shift_eq_p 64 256 320 rfl
    have e128 : ∀ a, a * 2 ^ 128 * 2 ^ 256 = a * 2 ^ 384 := fun _ => mul_shift_eq_p 128 256 384 rfl
    have e192 : ∀ a, a * 2 ^ 192 * 2 ^ 256 = a * 2 ^ 448 := fun _ => mul_shift_eq_p 192 256 448 rfl
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, e64, e128, e192]
    ac_rfl
  cases hhi : (U256.mk p.l4 p.l5 p.l6 p.l7).toNat with
  | zero =>
    rw [hhi, Nat.zero_mul, Nat.add_zero] at hge
    exact hge
  | succ k =>
    exfalso
    have : 2 ^ 256 ≤ (k + 1) * 2 ^ 256 := by rw [Nat.succ_mul]; exact Nat.le_add_left _ _
    omega

private theorem poly1305Step_spec {h r blk : U256}
    (hh : h.toNat < p1305) (hr : r.toNat < 2 ^ 124) (hblk : blk.toNat < 2 ^ 129) :
    (poly1305Step h r blk).toNat = ((h.toNat + blk.toNat) * r.toNat) % p1305 ∧
    (poly1305Step h r blk).toNat < p1305 := by
  unfold poly1305Step
  have ⟨hs, _⟩ := U256.toNat_addWithCarry h blk 0
  rcases hq : U256.addWithCarry h blk 0 with ⟨s, cs⟩
  rw [hq] at hs; dsimp only at hs ⊢
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hs
  have hsumLt : h.toNat + blk.toNat < 2 ^ 131 := by unfold p1305 at hh; omega
  have hcs0 : cs.toNat = 0 := by
    have : 2 ^ 131 < 2 ^ 256 := by decide
    omega
  rw [hcs0, Nat.zero_mul, Nat.add_zero] at hs
  have hpLt : (U256.mul s r).toNat < 2 ^ 256 := by
    rw [U256.toNat_mul, hs]
    have hmul : (h.toNat + blk.toNat) * r.toNat < 2 ^ 131 * 2 ^ 124 :=
      Nat.mul_lt_mul_of_lt_of_lt hsumLt hr
    have h255 : 2 ^ 131 * 2 ^ 124 < 2 ^ 256 := by decide
    exact Nat.lt_trans hmul h255
  have hlow := u512_low256_eq_of_lt (U256.mul s r) hpLt
  have hred := reduce130_spec ⟨(U256.mul s r).l0, (U256.mul s r).l1,
    (U256.mul s r).l2, (U256.mul s r).l3⟩
  rw [hlow, U256.toNat_mul, hs] at hred
  exact hred

private theorem poly1305Loop_eq_specLoop (r : U256) (hr : r.toNat < 2 ^ 124) (msg : ByteArray) :
    ∀ (rem off : Nat) (acc : U256), acc.toNat < p1305 →
      (poly1305Loop r msg rem off acc).toNat = poly1305SpecLoop r.toNat msg rem off acc.toNat ∧
      (poly1305Loop r msg rem off acc).toNat < p1305
  | 0, _, acc, hacc => ⟨rfl, hacc⟩
  | rem + 1, off, acc, hacc => by
    unfold poly1305Loop poly1305SpecLoop
    dsimp only
    have hstep := poly1305Step_spec hacc hr (readPolyBlockU256_lt msg off (min 16 (msg.size - off)))
    have ih := poly1305Loop_eq_specLoop r hr msg rem (off + 16)
      (poly1305Step acc r (readPolyBlockU256 msg off (min 16 (msg.size - off)))) hstep.2
    rw [hstep.1] at ih
    exact ih

theorem poly1305Mac_size (key32 msg : ByteArray) :
    (poly1305Mac key32 msg).size = 16 := by
  unfold poly1305Mac encodeTag16
  dsimp only
  rw [pushLE64_size, pushLE64_size]
  rfl

private theorem u256_l0_eq_ofNat (t : U256) : t.l0 = UInt64.ofNat t.toNat := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat']
  unfold U256.toNat
  have hlt0 := UInt64.toNat_lt t.l0
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := rfl
  have h192 : (2 : Nat) ^ 192 = 2 ^ 128 * 2 ^ 64 := rfl
  rw [h128, h192, ← Nat.mul_assoc t.l2.toNat, ← Nat.mul_assoc t.l3.toNat,
    Nat.add_assoc t.l0.toNat, ← Nat.add_mul, Nat.add_assoc t.l0.toNat, ← Nat.add_mul,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt0]

private theorem u256_l1_eq_ofNat (t : U256) : t.l1 = UInt64.ofNat (t.toNat / 2 ^ 64) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat']
  unfold U256.toNat
  have hlt0 := UInt64.toNat_lt t.l0
  have hlt1 := UInt64.toNat_lt t.l1
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := rfl
  have h192 : (2 : Nat) ^ 192 = 2 ^ 128 * 2 ^ 64 := rfl
  rw [h128, h192, ← Nat.mul_assoc t.l2.toNat, ← Nat.mul_assoc t.l3.toNat,
    Nat.add_assoc t.l0.toNat, ← Nat.add_mul, Nat.add_assoc t.l0.toNat, ← Nat.add_mul,
    Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64), Nat.div_eq_of_lt hlt0, Nat.zero_add,
    h128, ← Nat.mul_assoc t.l3.toNat, Nat.add_assoc t.l1.toNat, ← Nat.add_mul,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]

/-- **Poly1305 MAC soundness**: the fast limb-folded `poly1305Mac` agrees byte-for-byte with
the pure-`Nat` mathematical `mod (2^130 - 5)` specification `poly1305Spec`. -/
theorem poly1305Mac_eq_spec (key32 msg : ByteArray) :
    poly1305Mac key32 msg = poly1305Spec (clampR key32) (readSU256 key32).toNat msg := by
  unfold poly1305Mac poly1305Spec encodeTag16 clampR
  dsimp only
  have hloop := poly1305Loop_eq_specLoop (clampRU256 key32) (clampRU256_lt key32) msg
    ((msg.size + 15) / 16) 0 U256.zero p1305_pos
  have hsLt : (readSU256 key32).toNat < 2 ^ 128 := by
    unfold readSU256
    rw [u256_zero23_toNat]
    have h0 := UInt64.toNat_lt (readLE64 key32 16)
    have h1 := UInt64.toNat_lt (readLE64 key32 24)
    omega
  have ⟨htag, _⟩ := U256.toNat_addWithCarry
    (poly1305Loop (clampRU256 key32) msg ((msg.size + 15) / 16) 0 U256.zero) (readSU256 key32) 0
  rcases hq : U256.addWithCarry
      (poly1305Loop (clampRU256 key32) msg ((msg.size + 15) / 16) 0 U256.zero)
      (readSU256 key32) 0 with ⟨tag, ctag⟩
  rw [hq] at htag
  dsimp only at htag ⊢
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at htag
  have hct0 : ctag.toNat = 0 := by
    have hlt1 : p1305 + 2 ^ 128 < 2 ^ 256 := by unfold p1305; decide
    have := hloop.2
    omega
  rw [hct0, Nat.zero_mul, Nat.add_zero, hloop.1, show U256.zero.toNat = 0 from rfl] at htag
  rw [u256_l0_eq_ofNat tag, u256_l1_eq_ofNat tag, htag]

/-! ## Constant-Time Equality & AEAD Soundness -/

private theorem ctBytesEqLoop_eq_zero_iff (a b : ByteArray) :
    ∀ (rem i : Nat) (diff : UInt8),
      ctBytesEqLoop a b rem i diff = 0 ↔
        diff = 0 ∧ ∀ k, i ≤ k → k < i + rem → getByteD a k = getByteD b k
  | 0, i, diff => by
    unfold ctBytesEqLoop
    exact ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, fun ⟨h, _⟩ => h⟩
  | rem + 1, i, diff => by
    unfold ctBytesEqLoop
    rw [ctBytesEqLoop_eq_zero_iff a b rem (i + 1), u8_or_eq_zero_iff, u8_xor_eq_zero_iff]
    constructor
    · rintro ⟨⟨hd, hi⟩, hrest⟩
      refine ⟨hd, fun k hk1 hk2 => ?_⟩
      by_cases hki : k = i
      · subst k; exact hi
      · exact hrest k (by omega) (by omega)
    · rintro ⟨hd, hall⟩
      exact ⟨⟨hd, hall i (Nat.le_refl i) (by omega)⟩,
        fun k hk1 hk2 => hall k (by omega) (by omega)⟩

/-- **Constant-time equality soundness & completeness**: `ctBytesEq a b = true ↔ a = b`. -/
theorem ctBytesEq_eq_true_iff (a b : ByteArray) :
    ctBytesEq a b = true ↔ a = b := by
  unfold ctBytesEq
  by_cases hsz : a.size = b.size
  · have hne : (a.size != b.size) = false := by
      simp [bne, hsz]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, ctBytesEqLoop_eq_zero_iff, Nat.zero_add]
    constructor
    · rintro ⟨_, hall⟩
      apply ba_ext hsz
      intro i h1 h2
      have hk := hall i (Nat.zero_le i) h1
      unfold getByteD at hk
      rw [dite_eq_left h1, dite_eq_left h2] at hk
      exact hk
    · intro hab
      subst hab
      exact ⟨trivial, fun _ _ _ => rfl⟩
  · have hne : (a.size != b.size) = true := by
      simp [bne, hsz]
    rw [hne]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact ⟨fun h => False.elim h, fun hab => hsz (congrArg ByteArray.size hab)⟩

theorem aeadEncrypt_sizes (key nonce aad pt : ByteArray) :
    (aeadEncrypt key nonce aad pt).1.size = pt.size ∧
    (aeadEncrypt key nonce aad pt).2.size = 16 := by
  unfold aeadEncrypt
  exact ⟨chacha20Xor_size key 1 nonce pt, poly1305Mac_size _ _⟩

/-- **AEAD round-trip soundness**: decrypting the ciphertext and tag produced by `aeadEncrypt`
with the same `(key, nonce, aad)` always recovers `some pt`. -/
theorem aeadDecrypt_aeadEncrypt (key nonce aad pt : ByteArray) :
    let (ct, tag) := aeadEncrypt key nonce aad pt
    aeadDecrypt key nonce aad ct tag = some pt := by
  unfold aeadEncrypt aeadDecrypt
  dsimp only
  rw [(ctBytesEq_eq_true_iff _ _).mpr rfl]
  simp only [↓reduceIte]
  rw [chacha20Xor_involutive]

/-- **AEAD tag forgery rejection**: `aeadDecrypt` returns `none` for any tag that differs from
the authentic tag produced by `aeadEncrypt`. -/
theorem aeadDecrypt_rejects_bad_tag (key nonce aad pt tag : ByteArray)
    (hbad : tag ≠ (aeadEncrypt key nonce aad pt).2) :
    aeadDecrypt key nonce aad (aeadEncrypt key nonce aad pt).1 tag = none := by
  unfold aeadEncrypt at hbad ⊢
  unfold aeadDecrypt
  dsimp only at hbad ⊢
  have hfalse : ctBytesEq tag (poly1305Mac (poly1305KeyGen key nonce)
      (aeadMacData aad (chacha20Xor key 1 nonce pt))) = false := by
    cases h : ctBytesEq tag (poly1305Mac (poly1305KeyGen key nonce)
        (aeadMacData aad (chacha20Xor key 1 nonce pt))) with
    | false => rfl
    | true => exact False.elim (hbad ((ctBytesEq_eq_true_iff _ _).mp h))
  rw [hfalse]
  simp only [Bool.false_eq_true, ↓reduceIte]

end IxMP.Cipher.ChaCha20Poly1305
