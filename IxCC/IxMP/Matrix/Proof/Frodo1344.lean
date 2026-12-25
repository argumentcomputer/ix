import IxMP.Matrix.Frodo1344

/-!
# Soundness Proofs for `IxMP.Matrix.Frodo1344`

Formal verification of:
1. Constant-time CDT Gaussian sampler (`ctGt15_spec`, `cdtScan_eq_cdtCount`,
   `sampleCdt1344_spec`, `sampleCdt1344_centeredInt`, `sampleCdt1344_bounded`,
   `sampleMatrix_bounded`).
2. Message encode/decode round-trip and noise tolerance
   (`decodeNibble_encodeNibble_noisy`, `frodoDecode_frodoEncode_noisy`,
   `frodoDecode_frodoEncode` for all noise entries `|e_ij| < 2^11`).
3. Lossless little-endian 16-bit wire codecs (`unpack16_pack16`, `pack16_unpack16`).
4. Wrapping `UInt16` matrix dimension, linearity, associativity, and exact
   FrodoKEM key-agreement / decryption theorems (`mulMat_add_left`,
   `mulMat_add_right`, `mulMat_assoc`, `frodo_key_agreement_diff`,
   `frodo_kem_decaps_exact`).
-/

namespace IxMP.Matrix.Frodo1344

/-! ## 1. `UInt16` & `UInt8` arithmetic and bit-level helpers -/

private theorem uint16_ext {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.toNat_inj.mp h

private theorem uint8_ext {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.toNat_inj.mp h

private theorem uint16_add_assoc (a b c : UInt16) : (a + b) + c = a + (b + c) := by
  apply uint16_ext
  simp only [UInt16.toNat_add]
  omega

private theorem uint16_add_comm (a b : UInt16) : a + b = b + a := by
  apply uint16_ext
  simp only [UInt16.toNat_add]
  omega

private theorem uint16_add_zero (a : UInt16) : a + 0 = a := by
  apply uint16_ext
  simp only [UInt16.toNat_add, UInt16.toNat_zero, Nat.add_zero]
  exact Nat.mod_eq_of_lt a.toNat_lt

private theorem uint16_zero_add (a : UInt16) : 0 + a = a := by
  rw [uint16_add_comm, uint16_add_zero]

private theorem uint16_mul_zero (a : UInt16) : a * 0 = 0 := by
  apply uint16_ext
  simp

private theorem uint16_zero_mul (a : UInt16) : 0 * a = 0 := by
  apply uint16_ext
  simp

private theorem uint16_mul_add (a b c : UInt16) : a * (b + c) = a * b + a * c := by
  apply uint16_ext
  simp only [UInt16.toNat_mul, UInt16.toNat_add]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

private theorem uint16_add_mul (a b c : UInt16) : (a + b) * c = a * c + b * c := by
  apply uint16_ext
  simp only [UInt16.toNat_mul, UInt16.toNat_add]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod]

private theorem uint16_mul_assoc (a b c : UInt16) : (a * b) * c = a * (b * c) := by
  apply uint16_ext
  simp only [UInt16.toNat_mul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private theorem uint16_sub_add_comm (a b c : UInt16) : (a + b) - c = (a - c) + b := by
  apply uint16_ext
  simp only [UInt16.toNat_sub, UInt16.toNat_add]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  omega

private theorem uint16_sub_sub_assoc (a b c d : UInt16) :
    ((a + b) + c) - (a + d) = (b + c) - d := by
  apply uint16_ext
  simp only [UInt16.toNat_sub, UInt16.toNat_add]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  omega

private theorem uint16_xor_allOnes_add_one (x : UInt16) : ((0 - 1 : UInt16) ^^^ x) + 1 = 0 - x := by
  have hbv : ((0 - 1 : UInt16) ^^^ x).toBitVec = ~~~x.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [UInt16.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_not]
    have h1 : (0 - 1 : UInt16).toBitVec = BitVec.allOnes 16 := by decide
    rw [h1, BitVec.getLsbD_allOnes]
    by_cases hi : i < 16 <;> simp [hi]
  have hnot : ((0 - 1 : UInt16) ^^^ x).toNat = 65535 - x.toNat := by
    change ((0 - 1 : UInt16) ^^^ x).toBitVec.toNat = 65535 - x.toBitVec.toNat
    rw [hbv, BitVec.toNat_not]
  apply uint16_ext
  rw [UInt16.toNat_add, hnot, UInt16.toNat_sub]
  have hx := x.toNat_lt
  have h1 : (1 : UInt16).toNat = 1 := rfl
  have h0 : (0 : UInt16).toNat = 0 := rfl
  rw [h1, h0]
  omega

private theorem uint16_zero_xor (x : UInt16) : (0 : UInt16) ^^^ x = x := by
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp

private theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  unfold BitVec.getLsbD Nat.testBit
  rw [Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))]
  rfl

private theorem uint8_recombine_nibbles (b : UInt8) :
    (b &&& (0x0F : UInt8)) ||| (((b >>> 4) &&& (0x0F : UInt8)) <<< 4) = b := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, UInt8.toBitVec_shiftLeft,
    UInt8.toBitVec_shiftRight]
  by_cases hi8 : i < 8
  · by_cases hi4 : i < 4
    · have h15 : (15#8)[i] = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide +revert
      simp [hi8, hi4, h15]
    · have hsub : i - 4 < 8 := by omega
      have h15a : (15#8)[i] = false := by
        have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide +revert
      have h15b : (15#8)[i - 4] = true := by
        have : i - 4 = 0 ∨ i - 4 = 1 ∨ i - 4 = 2 ∨ i - 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h] <;> rfl
      have hadd : 4 + (i - 4) = i := by omega
      simp [hi8, hi4, h15a, h15b, hadd]
  · simp [hi8, bv_getLsbD_of_ge _ (Nat.le_of_not_lt hi8)]

private theorem uint16_recombine_bytes (w : UInt16) :
    w.toUInt8.toUInt16 ||| ((w >>> 8).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
    UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight]
  by_cases hi16 : i < 16
  · by_cases hlt : i < 8
    · simp [hi16, hlt]
    · have hsub : i - 8 < 8 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [hi16, hlt, hsub, hadd]
  · simp [hi16, bv_getLsbD_of_ge _ (Nat.le_of_not_lt hi16)]

private theorem uint16_low_byte_of_recombine (lo hi : UInt8) :
    (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toUInt8 = lo := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt16]
  by_cases hi8 : i < 8
  · simp [hi8]
  · simp [hi8, bv_getLsbD_of_ge _ (Nat.le_of_not_lt hi8)]

private theorem uint16_high_byte_of_recombine (lo hi : UInt8) :
    ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) >>> 8).toUInt8 = hi := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt16.toBitVec_or,
    UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16]
  by_cases hi8 : i < 8
  · have hlt16 : 8 + i < 16 := by omega
    have hnot8 : ¬ (8 + i < 8) := by omega
    have hsub : 8 + i - 8 = i := by omega
    have hi16 : i < 16 := by omega
    simp [hi8, hlt16, hnot8, hsub, hi16]
  · simp [hi8, bv_getLsbD_of_ge _ (Nat.le_of_not_lt hi8)]

/-! ## 2. Constant-time CDT Gaussian sampler proofs -/

/-- Specification count of entries in `cdtTable` strictly less than `t`. -/
def cdtCount (t : UInt16) : Nat :=
  (cdtTable.filter fun thresh => decide (thresh < t)).length

/-- Exact branchless 15-bit comparison specification. -/
theorem ctGt15_spec {thresh t : UInt16} (hTh : thresh.toNat < 32768) (hT : t.toNat < 32768) :
    ctGt15 thresh t = if thresh < t then 1 else 0 := by
  unfold ctGt15
  apply uint16_ext
  rw [UInt16.toNat_shiftRight, UInt16.toNat_sub, Nat.shiftRight_eq_div_pow]
  have h15 : (15 : UInt16).toNat % 16 = 15 := by decide
  rw [h15]
  by_cases hlt : thresh < t
  · have hltNat : thresh.toNat < t.toNat := hlt
    simp only [hlt, ↓reduceIte]
    have h1 : (1 : UInt16).toNat = 1 := rfl
    rw [h1]
    omega
  · have hgeNat : t.toNat ≤ thresh.toNat := Nat.not_lt.mp hlt
    simp only [hlt, ↓reduceIte]
    have h0 : (0 : UInt16).toNat = 0 := rfl
    rw [h0]
    omega

/-- Any `15`-bit threshold input `t = r >>> 1` satisfies `t.toNat < 32768`. -/
theorem shr1_lt_32768 (r : UInt16) : (r >>> 1).toNat < 32768 := by
  rw [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h1 : (1 : UInt16).toNat % 16 = 1 := by decide
  rw [h1]
  have hr := r.toNat_lt
  omega

/-- Every `t < 32768` produces at most 6 entries strictly smaller than `t` in `cdtTable`. -/
theorem cdtCount_le_six {t : UInt16} (hT : t.toNat < 32768) : cdtCount t ≤ 6 := by
  unfold cdtCount cdtTable
  have hlast : ¬ ((32767 : UInt16) < t) := by
    intro h
    have : 32767 < t.toNat := h
    omega
  simp only [List.filter_cons, List.filter_nil, decide_eq_false hlast, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> split <;> split <;> split <;> split <;> simp

private theorem cdtScan_aux_eq (t : UInt16) (hT : t.toNat < 32768) :
    ∀ (xs : List UInt16) (acc : Nat),
      (∀ x ∈ xs, x.toNat < 32768) →
      acc + xs.length < 65536 →
      xs.foldl (fun a thresh => a + ctGt15 thresh t) (UInt16.ofNat acc) =
        UInt16.ofNat (acc + (xs.filter fun thresh => decide (thresh < t)).length)
  | [], acc, _, _ => by simp
  | x :: xs, acc, hx, hbound => by
      have hx0 : x.toNat < 32768 := hx x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y.toNat < 32768 := fun y hy => hx y (List.mem_cons_of_mem _ hy)
      simp only [List.foldl_cons, List.filter_cons]
      rw [ctGt15_spec hx0 hT]
      by_cases hlt : x < t
      · simp only [hlt, ↓reduceIte, decide_true, List.length_cons]
        have hstep : UInt16.ofNat acc + (1 : UInt16) = UInt16.ofNat (acc + 1) := by
          apply uint16_ext
          simp only [UInt16.toNat_add, UInt16.toNat_ofNat]
          have h1 : (1 : UInt16).toNat = 1 := rfl
          change (acc % 65536 + 1) % 65536 = (acc + 1) % 65536
          omega
        rw [hstep]
        have hrec := cdtScan_aux_eq t hT xs (acc + 1) hxs (by simp only [List.length_cons] at hbound; omega)
        rw [hrec]
        congr 1
        omega
      · simp only [hlt, ↓reduceIte, uint16_add_zero]
        exact cdtScan_aux_eq t hT xs acc hxs (by simp only [List.length_cons] at hbound; omega)

/-- Exact equivalence between the branchless full-scan `cdtScan` and threshold count in `cdtTable`. -/
theorem cdtScan_eq_cdtCount {t : UInt16} (hT : t.toNat < 32768) :
    cdtScan t = UInt16.ofNat (cdtCount t) := by
  unfold cdtScan cdtCount
  have hall : ∀ x ∈ cdtTable, x.toNat < 32768 := by
    intro x hx
    simp only [cdtTable, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlen : 0 + cdtTable.length < 65536 := by simp [cdtTable]
  simpa using cdtScan_aux_eq t hT cdtTable 0 hall hlen

/-- Exact specification of `sampleCdt1344`: signed threshold count in `cdtTable` mod `2^16`. -/
theorem sampleCdt1344_spec (r : UInt16) :
    sampleCdt1344 r =
      if r &&& 1 == 1 then (0 : UInt16) - UInt16.ofNat (cdtCount (r >>> 1))
      else UInt16.ofNat (cdtCount (r >>> 1)) := by
  unfold sampleCdt1344
  dsimp only
  have ht : (r >>> 1).toNat < 32768 := shr1_lt_32768 r
  rw [cdtScan_eq_cdtCount ht]
  have hbit : (r &&& 1).toNat = 0 ∨ (r &&& 1).toNat = 1 := by
    rw [UInt16.toNat_and]
    have h1 : (1 : UInt16).toNat = 1 := rfl
    rw [h1]
    have hle : r.toNat &&& 1 ≤ 1 := Nat.and_le_right
    omega
  rcases hbit with h0 | h1
  · have hsign : (r &&& 1) = 0 := uint16_ext h0
    simp only [hsign]
    have hne : ((0 : UInt16) == 1) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hsub0 : (0 : UInt16) - 0 = 0 := by decide
    rw [hsub0, uint16_zero_xor, uint16_add_zero]
  · have hsign : (r &&& 1) = 1 := uint16_ext h1
    simp only [hsign, beq_self_eq_true, ↓reduceIte]
    exact uint16_xor_allOnes_add_one _

/-- Signed integer semantics of `sampleCdt1344` in `[-6, 6]`. -/
theorem sampleCdt1344_centeredInt (r : UInt16) :
    centeredInt16 (sampleCdt1344 r) =
      if r &&& 1 == 1 then -(cdtCount (r >>> 1) : Int)
      else (cdtCount (r >>> 1) : Int) := by
  rw [sampleCdt1344_spec]
  have hle : cdtCount (r >>> 1) ≤ 6 := cdtCount_le_six (shr1_lt_32768 r)
  have hofNat : (UInt16.ofNat (cdtCount (r >>> 1))).toNat = cdtCount (r >>> 1) := by
    change cdtCount (r >>> 1) % 65536 = cdtCount (r >>> 1)
    omega
  by_cases hneg : (r &&& 1 == 1) = true
  · simp only [hneg, ↓reduceIte, centeredInt16, UInt16.toNat_sub, UInt16.toNat_zero, hofNat]
    by_cases hz : cdtCount (r >>> 1) = 0
    · simp [hz]
    · have hnotlt : ¬ ((2 ^ 16 - cdtCount (r >>> 1) + 0) % 2 ^ 16 < 32768) := by omega
      simp only [hnotlt, ↓reduceIte]
      omega
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte, centeredInt16, hofNat]
    have hlt : cdtCount (r >>> 1) < 32768 := by omega
    simp only [hlt, ↓reduceIte]

/-- Every sample from `sampleCdt1344` has centered magnitude at most `6` (`|sample| ≤ 6`). -/
theorem sampleCdt1344_bounded (r : UInt16) :
    centeredAbs16 (sampleCdt1344 r) ≤ 6 := by
  rw [sampleCdt1344_spec]
  have hle : cdtCount (r >>> 1) ≤ 6 := cdtCount_le_six (shr1_lt_32768 r)
  have hofNat : (UInt16.ofNat (cdtCount (r >>> 1))).toNat = cdtCount (r >>> 1) := by
    change cdtCount (r >>> 1) % 65536 = cdtCount (r >>> 1)
    omega
  by_cases hneg : (r &&& 1 == 1) = true
  · simp only [hneg, ↓reduceIte, centeredAbs16, UInt16.toNat_sub, UInt16.toNat_zero, hofNat]
    by_cases hz : cdtCount (r >>> 1) = 0
    · simp [hz]
    · have hnotlt : ¬ ((2 ^ 16 - cdtCount (r >>> 1) + 0) % 2 ^ 16 < 32768) := by omega
      simp only [hnotlt, ↓reduceIte]
      omega
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte, centeredAbs16, hofNat]
    have hlt : cdtCount (r >>> 1) < 32768 := by omega
    simp only [hlt, ↓reduceIte]
    exact hle

theorem sampleMatrix_size (r : Array UInt16) : (sampleMatrix r).size = r.size := by
  simp [sampleMatrix]

theorem sampleMatrix_bounded (r : Array UInt16) {i : Nat} (hi : i < (sampleMatrix r).size) :
    centeredAbs16 (sampleMatrix r)[i] ≤ 6 := by
  have hi' : i < r.size := by simpa [sampleMatrix] using hi
  simp only [sampleMatrix, Array.getElem_map]
  exact sampleCdt1344_bounded (r[i]'hi')

/-! ## 3. Fast-path kernel equivalences & message encode/decode round-trip -/

private theorem uint8_shr_zero (b : UInt8) : b >>> (0 : UInt8) = b := by
  apply uint8_ext
  rw [UInt8.toNat_shiftRight]
  have h0 : (0 : UInt8).toNat % 8 = 0 := by decide
  rw [h0]
  simp

private theorem addMatLoop_size (a b : Array UInt16) :
    ∀ (rem i : Nat) (ha : i + rem ≤ a.size) (hb : i + rem ≤ b.size) (out : Array UInt16),
      (addMatLoop a b rem i ha hb out).size = out.size + rem
  | 0, _, _, _, out => by simp [addMatLoop]
  | rem + 1, i, ha, hb, out => by
      simp only [addMatLoop]
      rw [addMatLoop_size a b rem (i + 1) _ _ (out.push _), Array.size_push]
      omega

private theorem addMatLoop_getElem (a b : Array UInt16) :
    ∀ (rem i : Nat) (ha : i + rem ≤ a.size) (hb : i + rem ≤ b.size) (out : Array UInt16)
      {idx : Nat} (hidx : idx < (addMatLoop a b rem i ha hb out).size),
      (addMatLoop a b rem i ha hb out)[idx]'hidx =
        if hpre : idx < out.size then out[idx]'hpre
        else a[i + (idx - out.size)]?.getD 0 + b[i + (idx - out.size)]?.getD 0
  | 0, _, _, _, out, idx, hidx => by
      have hlt : idx < out.size := by simpa [addMatLoop] using hidx
      simp [addMatLoop, hlt]
  | rem + 1, i, ha, hb, out, idx, hidx => by
      simp only [addMatLoop] at hidx ⊢
      rw [addMatLoop_getElem a b rem (i + 1) _ _ (out.push _) hidx]
      by_cases hpre : idx < out.size
      · have hpre1 : ∀ v, idx < (out.push v).size := fun _ => by rw [Array.size_push]; omega
        simp only [hpre, hpre1, ↓reduceDIte, Array.getElem_push]
      · by_cases heq : idx = out.size
        · subst heq
          have hpre1 : ∀ v, out.size < (out.push v).size := fun _ => by rw [Array.size_push]; omega
          simp only [Nat.lt_irrefl, ↓reduceDIte, hpre1, Array.getElem_push,
            Nat.sub_self, Nat.add_zero]
          rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
            Option.getD_some, Option.getD_some]
        · have hnot1 : ¬ (idx < out.size + 1) := by omega
          simp only [hpre, Array.size_push, hnot1, ↓reduceDIte]
          have hsub : i + 1 + (idx - (out.size + 1)) = i + (idx - out.size) := by omega
          rw [hsub]

theorem addMat_eq_ofFn (rows cols : Nat) (a b : Array UInt16) :
    addMat rows cols a b =
      Array.ofFn (n := rows * cols) fun idx => a[idx.val]?.getD 0 + b[idx.val]?.getD 0 := by
  unfold addMat
  dsimp only
  split
  · split
    · apply Array.ext
      · rw [addMatLoop_size, Array.size_ofFn]; simp
      · intro idx h1 _
        rw [addMatLoop_getElem, Array.getElem_ofFn]; simp
    · rfl
  · rfl

private theorem subMatLoop_size (a b : Array UInt16) :
    ∀ (rem i : Nat) (ha : i + rem ≤ a.size) (hb : i + rem ≤ b.size) (out : Array UInt16),
      (subMatLoop a b rem i ha hb out).size = out.size + rem
  | 0, _, _, _, out => by simp [subMatLoop]
  | rem + 1, i, ha, hb, out => by
      simp only [subMatLoop]
      rw [subMatLoop_size a b rem (i + 1) _ _ (out.push _), Array.size_push]
      omega

private theorem subMatLoop_getElem (a b : Array UInt16) :
    ∀ (rem i : Nat) (ha : i + rem ≤ a.size) (hb : i + rem ≤ b.size) (out : Array UInt16)
      {idx : Nat} (hidx : idx < (subMatLoop a b rem i ha hb out).size),
      (subMatLoop a b rem i ha hb out)[idx]'hidx =
        if hpre : idx < out.size then out[idx]'hpre
        else a[i + (idx - out.size)]?.getD 0 - b[i + (idx - out.size)]?.getD 0
  | 0, _, _, _, out, idx, hidx => by
      have hlt : idx < out.size := by simpa [subMatLoop] using hidx
      simp [subMatLoop, hlt]
  | rem + 1, i, ha, hb, out, idx, hidx => by
      simp only [subMatLoop] at hidx ⊢
      rw [subMatLoop_getElem a b rem (i + 1) _ _ (out.push _) hidx]
      by_cases hpre : idx < out.size
      · have hpre1 : ∀ v, idx < (out.push v).size := fun _ => by rw [Array.size_push]; omega
        simp only [hpre, hpre1, ↓reduceDIte, Array.getElem_push]
      · by_cases heq : idx = out.size
        · subst heq
          have hpre1 : ∀ v, out.size < (out.push v).size := fun _ => by rw [Array.size_push]; omega
          simp only [Nat.lt_irrefl, ↓reduceDIte, hpre1, Array.getElem_push,
            Nat.sub_self, Nat.add_zero]
          rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
            Option.getD_some, Option.getD_some]
        · have hnot1 : ¬ (idx < out.size + 1) := by omega
          simp only [hpre, Array.size_push, hnot1, ↓reduceDIte]
          have hsub : i + 1 + (idx - (out.size + 1)) = i + (idx - out.size) := by omega
          rw [hsub]

theorem subMat_eq_ofFn (rows cols : Nat) (a b : Array UInt16) :
    subMat rows cols a b =
      Array.ofFn (n := rows * cols) fun idx => a[idx.val]?.getD 0 - b[idx.val]?.getD 0 := by
  unfold subMat
  dsimp only
  split
  · split
    · apply Array.ext
      · rw [subMatLoop_size, Array.size_ofFn]; simp
      · intro idx h1 _
        rw [subMatLoop_getElem, Array.getElem_ofFn]; simp
    · rfl
  · rfl

private theorem dotLoop_eq_sumRange_go (a b : Array UInt16) (inner cols i j : Nat) :
    ∀ (rem k aOff bOff : Nat),
      aOff = i * inner + k → bOff = k * cols + j →
      ∀ (ha : aOff + rem ≤ a.size)
        (hb : rem = 0 ∨ bOff + (rem - 1) * cols < b.size)
        (acc : UInt16),
      dotLoop a b cols rem aOff bOff ha hb acc =
        sumRange.go (fun t => matEntry a inner i t * matEntry b cols t j) k acc rem
  | 0, _, _, _, _, _, _, _, acc => rfl
  | rem + 1, k, aOff, bOff, haEq, hbEq, ha, hb, acc => by
      unfold dotLoop sumRange.go
      dsimp only
      have ha0 : aOff < a.size := by omega
      have hb0 : bOff < b.size := by
        rcases hb with h0 | hlt
        · cases h0
        · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
      have hma : a[aOff]'ha0 = matEntry a inner i k := by
        unfold matEntry; rw [← haEq, Array.getElem?_eq_getElem ha0, Option.getD_some]
      have hmb : b[bOff]'hb0 = matEntry b cols k j := by
        unfold matEntry; rw [← hbEq, Array.getElem?_eq_getElem hb0, Option.getD_some]
      rw [dotLoop_eq_sumRange_go a b inner cols i j rem (k + 1) (aOff + 1) (bOff + cols)
        (by omega) (by rw [hbEq, Nat.add_mul, Nat.one_mul]; omega) _ _ _, hma, hmb]

private theorem mulColsLoop_size (a b : Array UInt16) (inner cols aRowOff : Nat)
    (haRow : aRowOff + inner ≤ a.size) (hb : inner * cols ≤ b.size) :
    ∀ (rem j : Nat) (hRem : j + rem = cols) (out : Array UInt16),
      (mulColsLoop a b inner cols aRowOff haRow hb rem j hRem out).size = out.size + rem
  | 0, _, _, out => by simp [mulColsLoop]
  | rem + 1, j, hRem, out => by
      simp only [mulColsLoop]
      rw [mulColsLoop_size a b inner cols aRowOff haRow hb rem (j + 1) _ (out.push _),
        Array.size_push]
      omega

private theorem mulColsLoop_getElem (a b : Array UInt16) (inner cols i aRowOff : Nat)
    (haRowEq : aRowOff = i * inner)
    (haRow : aRowOff + inner ≤ a.size) (hb : inner * cols ≤ b.size) :
    ∀ (rem j : Nat) (hRem : j + rem = cols) (out : Array UInt16)
      {idx : Nat} (hidx : idx < (mulColsLoop a b inner cols aRowOff haRow hb rem j hRem out).size),
      (mulColsLoop a b inner cols aRowOff haRow hb rem j hRem out)[idx]'hidx =
        if hpre : idx < out.size then out[idx]'hpre
        else sumRange inner (fun k =>
          matEntry a inner i k * matEntry b cols k (j + (idx - out.size)))
  | 0, _, _, out, idx, hidx => by
      have hlt : idx < out.size := by simpa [mulColsLoop] using hidx
      simp [mulColsLoop, hlt]
  | rem + 1, j, hRem, out, idx, hidx => by
      simp only [mulColsLoop] at hidx ⊢
      rw [mulColsLoop_getElem a b inner cols i aRowOff haRowEq haRow hb rem (j + 1) _
        (out.push _) hidx]
      by_cases hpre : idx < out.size
      · have hpre1 : ∀ v, idx < (out.push v).size := fun _ => by rw [Array.size_push]; omega
        simp only [hpre, hpre1, ↓reduceDIte, Array.getElem_push]
      · by_cases heq : idx = out.size
        · subst heq
          have hpre1 : ∀ v, out.size < (out.push v).size := fun _ => by rw [Array.size_push]; omega
          simp only [Nat.lt_irrefl, ↓reduceDIte, hpre1, Array.getElem_push,
            Nat.sub_self, Nat.add_zero]
          unfold sumRange
          exact dotLoop_eq_sumRange_go a b inner cols i j inner 0 aRowOff j
            (by omega) (by simp) haRow _ 0
        · have hnot1 : ¬ (idx < out.size + 1) := by omega
          simp only [hpre, Array.size_push, hnot1, ↓reduceDIte]
          have hsub : j + 1 + (idx - (out.size + 1)) = j + (idx - out.size) := by omega
          rw [hsub]

private theorem mulRowsLoop_size (a b : Array UInt16) (inner cols : Nat)
    (hb : inner * cols ≤ b.size) :
    ∀ (rem aRowOff : Nat) (ha : aRowOff + rem * inner ≤ a.size) (out : Array UInt16),
      (mulRowsLoop a b inner cols hb rem aRowOff ha out).size = out.size + rem * cols
  | 0, _, _, out => by simp [mulRowsLoop]
  | rem + 1, aRowOff, ha, out => by
      simp only [mulRowsLoop]
      rw [mulRowsLoop_size a b inner cols hb rem _ _ _, mulColsLoop_size,
        Nat.add_mul, Nat.one_mul]
      omega

private theorem mulRowsLoop_getElem (a b : Array UInt16) (inner cols : Nat)
    (hb : inner * cols ≤ b.size) :
    ∀ (rem i aRowOff : Nat), aRowOff = i * inner →
      ∀ (ha : aRowOff + rem * inner ≤ a.size) (out : Array UInt16),
        out.size = i * cols →
        ∀ {idx : Nat} (hidx : idx < (mulRowsLoop a b inner cols hb rem aRowOff ha out).size),
        (mulRowsLoop a b inner cols hb rem aRowOff ha out)[idx]'hidx =
          if hpre : idx < out.size then out[idx]'hpre
          else sumRange inner (fun k =>
            matEntry a inner (idx / cols) k * matEntry b cols k (idx % cols))
  | 0, _, _, _, _, out, _, idx, hidx => by
      have hlt : idx < out.size := by simpa [mulRowsLoop] using hidx
      simp [mulRowsLoop, hlt]
  | rem + 1, i, aRowOff, haRowEq, ha, out, hout, idx, hidx => by
      simp only [mulRowsLoop] at hidx ⊢
      have haRow : aRowOff + inner ≤ a.size := by
        have hle : aRowOff + inner ≤ aRowOff + (rem + 1) * inner := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.le_trans hle ha
      let out' := mulColsLoop a b inner cols aRowOff haRow hb cols 0 (Nat.zero_add cols) out
      have haNextEq : aRowOff + inner = (i + 1) * inner := by
        rw [haRowEq, Nat.add_mul, Nat.one_mul]
      have hout' : out'.size = (i + 1) * cols := by
        rw [mulColsLoop_size, hout, Nat.add_mul, Nat.one_mul]
      rw [mulRowsLoop_getElem a b inner cols hb rem (i + 1) (aRowOff + inner) haNextEq _ out'
        hout' hidx]
      by_cases hpre : idx < out.size
      · have hpre' : idx < out'.size := by rw [mulColsLoop_size]; omega
        simp only [hpre, hpre', ↓reduceDIte]
        rw [mulColsLoop_getElem a b inner cols i aRowOff haRowEq]
        simp only [hpre, ↓reduceDIte]
      · by_cases hpre' : idx < out'.size
        · simp only [hpre, hpre', ↓reduceDIte]
          rw [mulColsLoop_getElem a b inner cols i aRowOff haRowEq]
          simp only [hpre, ↓reduceDIte, Nat.zero_add]
          have hsz' : out'.size = out.size + cols := mulColsLoop_size ..
          have hcolsPos : 0 < cols := by omega
          have hrLt : idx - out.size < cols := by omega
          have hidxEq : idx = cols * i + (idx - out.size) := by
            rw [Nat.mul_comm, ← hout]; omega
          have hdiv : idx / cols = i := by
            rw [hidxEq, Nat.mul_add_div hcolsPos, Nat.div_eq_of_lt hrLt, Nat.add_zero]
          have hmod : idx % cols = idx - out.size :=
            calc idx % cols = (cols * i + (idx - out.size)) % cols := congrArg (· % cols) hidxEq
              _ = (idx - out.size) % cols := Nat.mul_add_mod cols i (idx - out.size)
              _ = idx - out.size := Nat.mod_eq_of_lt hrLt
          rw [hdiv, hmod]
        · simp only [hpre, hpre', ↓reduceDIte]

theorem mulMat_eq_ofFn (rows inner cols : Nat) (a b : Array UInt16) :
    mulMat rows inner cols a b =
      Array.ofFn (n := rows * cols) fun idx =>
        sumRange inner (fun k =>
          matEntry a inner (idx.val / cols) k * matEntry b cols k (idx.val % cols)) := by
  unfold mulMat
  split
  · split
    · apply Array.ext
      · rw [mulRowsLoop_size, Array.size_ofFn]; simp
      · intro idx h1 _
        rw [mulRowsLoop_getElem a b inner cols _ rows 0 0 (by simp) _ _ (by simp) h1,
          Array.getElem_ofFn]
        simp
    · rfl
  · rfl

private theorem mulAddColsLoop_size (a b e : Array UInt16) (inner cols aRowOff : Nat)
    (haRow : aRowOff + inner ≤ a.size) (hb : inner * cols ≤ b.size) :
    ∀ (rem j eOff : Nat) (hRem : j + rem = cols) (he : eOff + rem ≤ e.size) (out : Array UInt16),
      (mulAddColsLoop a b e inner cols aRowOff haRow hb rem j eOff hRem he out).size =
        out.size + rem
  | 0, _, _, _, _, out => by simp [mulAddColsLoop]
  | rem + 1, j, eOff, hRem, he, out => by
      simp only [mulAddColsLoop]
      rw [mulAddColsLoop_size a b e inner cols aRowOff haRow hb rem (j + 1) (eOff + 1) _ _
        (out.push _), Array.size_push]
      omega

private theorem mulAddColsLoop_getElem (a b e : Array UInt16) (inner cols i aRowOff : Nat)
    (haRowEq : aRowOff = i * inner)
    (haRow : aRowOff + inner ≤ a.size) (hb : inner * cols ≤ b.size) :
    ∀ (rem j eOff : Nat), eOff = i * cols + j →
      ∀ (hRem : j + rem = cols) (he : eOff + rem ≤ e.size) (out : Array UInt16)
        {idx : Nat}
        (hidx :
          idx < (mulAddColsLoop a b e inner cols aRowOff haRow hb rem j eOff hRem he out).size),
      (mulAddColsLoop a b e inner cols aRowOff haRow hb rem j eOff hRem he out)[idx]'hidx =
        if hpre : idx < out.size then out[idx]'hpre
        else sumRange inner (fun k =>
          matEntry a inner i k * matEntry b cols k (j + (idx - out.size))) +
          matEntry e cols i (j + (idx - out.size))
  | 0, _, _, _, _, _, out, idx, hidx => by
      have hlt : idx < out.size := by simpa [mulAddColsLoop] using hidx
      simp [mulAddColsLoop, hlt]
  | rem + 1, j, eOff, heOffEq, hRem, he, out, idx, hidx => by
      simp only [mulAddColsLoop] at hidx ⊢
      rw [mulAddColsLoop_getElem a b e inner cols i aRowOff haRowEq haRow hb rem (j + 1) (eOff + 1)
        (by omega) _ _ (out.push _) hidx]
      by_cases hpre : idx < out.size
      · have hpre1 : ∀ v, idx < (out.push v).size := fun _ => by rw [Array.size_push]; omega
        simp only [hpre, hpre1, ↓reduceDIte, Array.getElem_push]
      · by_cases heq : idx = out.size
        · subst heq
          have hpre1 : ∀ v, out.size < (out.push v).size := fun _ => by rw [Array.size_push]; omega
          simp only [Nat.lt_irrefl, ↓reduceDIte, hpre1, Array.getElem_push,
            Nat.sub_self, Nat.add_zero]
          have hme : e[eOff]'(by omega) = matEntry e cols i j := by
            unfold matEntry; rw [← heOffEq, Array.getElem?_eq_getElem (by omega), Option.getD_some]
          unfold sumRange
          rw [dotLoop_eq_sumRange_go a b inner cols i j inner 0 aRowOff j
            (by omega) (by simp) haRow _ 0, hme]
        · have hnot1 : ¬ (idx < out.size + 1) := by omega
          simp only [hpre, Array.size_push, hnot1, ↓reduceDIte]
          have hsub : j + 1 + (idx - (out.size + 1)) = j + (idx - out.size) := by omega
          rw [hsub]

private theorem mulAddRowsLoop_size (a b e : Array UInt16) (inner cols : Nat)
    (hb : inner * cols ≤ b.size) :
    ∀ (rem aRowOff eRowOff : Nat)
      (ha : aRowOff + rem * inner ≤ a.size) (he : eRowOff + rem * cols ≤ e.size)
      (out : Array UInt16),
      (mulAddRowsLoop a b e inner cols hb rem aRowOff eRowOff ha he out).size =
        out.size + rem * cols
  | 0, _, _, _, _, out => by simp [mulAddRowsLoop]
  | rem + 1, aRowOff, eRowOff, ha, he, out => by
      simp only [mulAddRowsLoop]
      rw [mulAddRowsLoop_size a b e inner cols hb rem _ _ _ _ _, mulAddColsLoop_size,
        Nat.add_mul, Nat.one_mul]
      omega

private theorem mulAddRowsLoop_getElem (a b e : Array UInt16) (inner cols : Nat)
    (hb : inner * cols ≤ b.size) :
    ∀ (rem i aRowOff eRowOff : Nat),
      aRowOff = i * inner → eRowOff = i * cols →
      ∀ (ha : aRowOff + rem * inner ≤ a.size) (he : eRowOff + rem * cols ≤ e.size)
        (out : Array UInt16), out.size = i * cols →
        ∀ {idx : Nat}
          (hidx : idx < (mulAddRowsLoop a b e inner cols hb rem aRowOff eRowOff ha he out).size),
        (mulAddRowsLoop a b e inner cols hb rem aRowOff eRowOff ha he out)[idx]'hidx =
          if hpre : idx < out.size then out[idx]'hpre
          else sumRange inner (fun k =>
            matEntry a inner (idx / cols) k * matEntry b cols k (idx % cols)) +
            matEntry e cols (idx / cols) (idx % cols)
  | 0, _, _, _, _, _, _, _, out, _, idx, hidx => by
      have hlt : idx < out.size := by simpa [mulAddRowsLoop] using hidx
      simp [mulAddRowsLoop, hlt]
  | rem + 1, i, aRowOff, eRowOff, haRowEq, heRowEq, ha, he, out, hout, idx, hidx => by
      simp only [mulAddRowsLoop] at hidx ⊢
      have haRow : aRowOff + inner ≤ a.size := by
        have hle : aRowOff + inner ≤ aRowOff + (rem + 1) * inner := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.le_trans hle ha
      have heRow : eRowOff + cols ≤ e.size := by
        have hle : eRowOff + cols ≤ eRowOff + (rem + 1) * cols := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.le_trans hle he
      let out' := mulAddColsLoop a b e inner cols aRowOff haRow hb cols 0 eRowOff
        (Nat.zero_add cols) heRow out
      have haNextEq : aRowOff + inner = (i + 1) * inner := by
        rw [haRowEq, Nat.add_mul, Nat.one_mul]
      have heNextEq : eRowOff + cols = (i + 1) * cols := by
        rw [heRowEq, Nat.add_mul, Nat.one_mul]
      have hout' : out'.size = (i + 1) * cols := by
        rw [mulAddColsLoop_size, hout, Nat.add_mul, Nat.one_mul]
      rw [mulAddRowsLoop_getElem a b e inner cols hb rem (i + 1) (aRowOff + inner) (eRowOff + cols)
        haNextEq heNextEq _ _ out' hout' hidx]
      by_cases hpre : idx < out.size
      · have hpre' : idx < out'.size := by rw [mulAddColsLoop_size]; omega
        simp only [hpre, hpre', ↓reduceDIte]
        rw [mulAddColsLoop_getElem a b e inner cols i aRowOff haRowEq haRow hb cols 0 eRowOff
          (by rw [heRowEq, Nat.add_zero])]
        simp only [hpre, ↓reduceDIte]
      · by_cases hpre' : idx < out'.size
        · simp only [hpre, hpre', ↓reduceDIte]
          rw [mulAddColsLoop_getElem a b e inner cols i aRowOff haRowEq haRow hb cols 0 eRowOff
            (by rw [heRowEq, Nat.add_zero])]
          simp only [hpre, ↓reduceDIte, Nat.zero_add]
          have hsz' : out'.size = out.size + cols := mulAddColsLoop_size ..
          have hcolsPos : 0 < cols := by omega
          have hrLt : idx - out.size < cols := by omega
          have hidxEq : idx = cols * i + (idx - out.size) := by
            rw [Nat.mul_comm, ← hout]; omega
          have hdiv : idx / cols = i := by
            rw [hidxEq, Nat.mul_add_div hcolsPos, Nat.div_eq_of_lt hrLt, Nat.add_zero]
          have hmod : idx % cols = idx - out.size :=
            calc idx % cols = (cols * i + (idx - out.size)) % cols := congrArg (· % cols) hidxEq
              _ = (idx - out.size) % cols := Nat.mul_add_mod cols i (idx - out.size)
              _ = idx - out.size := Nat.mod_eq_of_lt hrLt
          rw [hdiv, hmod]
        · simp only [hpre, hpre', ↓reduceDIte]

theorem mulAddMat_eq_ofFn (rows inner cols : Nat) (a b e : Array UInt16) :
    mulAddMat rows inner cols a b e =
      Array.ofFn (n := rows * cols) fun idx =>
        sumRange inner (fun k =>
          matEntry a inner (idx.val / cols) k * matEntry b cols k (idx.val % cols)) +
          matEntry e cols (idx.val / cols) (idx.val % cols) := by
  unfold mulAddMat
  split
  · split
    · split
      · apply Array.ext
        · rw [mulAddRowsLoop_size, Array.size_ofFn]; simp
        · intro idx h1 _
          rw [mulAddRowsLoop_getElem a b e inner cols _ rows 0 0 0 (by simp) (by simp) _ _ _
            (by simp) h1, Array.getElem_ofFn]
          simp
      · rfl
    · rfl
  · rfl

private theorem frodoEncodeLoop_size (data : Array UInt8) :
    ∀ (rem i : Nat) (h : i + rem ≤ data.size) (out : Array UInt16),
      (frodoEncodeLoop data rem i h out).size = out.size + 2 * rem
  | 0, _, _, out => by simp [frodoEncodeLoop]
  | rem + 1, i, h, out => by
      simp only [frodoEncodeLoop]
      rw [frodoEncodeLoop_size data rem (i + 1) _ ((out.push _).push _),
        Array.size_push, Array.size_push]
      omega

private theorem frodoEncodeLoop_getElem (data : Array UInt8) :
    ∀ (rem i : Nat) (h : i + rem ≤ data.size) (out : Array UInt16)
      {idx : Nat} (hidx : idx < (frodoEncodeLoop data rem i h out).size),
      (frodoEncodeLoop data rem i h out)[idx]'hidx =
        if hpre : idx < out.size then out[idx]'hpre
        else
          let d := idx - out.size
          encodeNibble (byteAt ⟨data⟩ (i + d / 2) >>> UInt8.ofNat ((d % 2) * 4))
  | 0, _, _, out, idx, hidx => by
      have hlt : idx < out.size := by simpa [frodoEncodeLoop] using hidx
      simp [frodoEncodeLoop, hlt]
  | rem + 1, i, h, out, idx, hidx => by
      simp only [frodoEncodeLoop] at hidx ⊢
      rw [frodoEncodeLoop_getElem data rem (i + 1) _ ((out.push _).push _) hidx]
      by_cases hpre : idx < out.size
      · have hpre1 : ∀ v, idx < (out.push v).size := fun _ => by rw [Array.size_push]; omega
        have hpre2 : ∀ v1 v2, idx < ((out.push v1).push v2).size := fun _ _ => by
          rw [Array.size_push, Array.size_push]; omega
        simp only [hpre, hpre2, ↓reduceDIte, Array.getElem_push, hpre1]
      · by_cases heq0 : idx = out.size
        · subst heq0
          have hpre1 : ∀ v, out.size < (out.push v).size := fun _ => by rw [Array.size_push]; omega
          have hpre2 : ∀ v1 v2, out.size < ((out.push v1).push v2).size := fun _ _ => by
            rw [Array.size_push, Array.size_push]; omega
          simp only [Nat.lt_irrefl, ↓reduceDIte, hpre2, Array.getElem_push, hpre1,
            Nat.sub_self, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.zero_mul]
          unfold byteAt
          rw [Array.getElem?_eq_getElem (by dsimp only; omega), Option.getD_some]
          have h0 : UInt8.ofNat 0 = (0 : UInt8) := rfl
          rw [h0, uint8_shr_zero]
        · by_cases heq1 : idx = out.size + 1
          · subst heq1
            have hnot0 : ¬ (out.size + 1 < out.size) := by omega
            have hnot1 : ∀ v, ¬ (out.size + 1 < (out.push v).size) := fun _ => by
              rw [Array.size_push]; omega
            have hpre2 : ∀ v1 v2, out.size + 1 < ((out.push v1).push v2).size := fun _ _ => by
              rw [Array.size_push, Array.size_push]; omega
            simp only [hnot0, ↓reduceDIte, hpre2, Array.getElem_push, hnot1]
            have hsub : out.size + 1 - out.size = 1 := by omega
            simp only [hsub]
            unfold byteAt
            rw [Array.getElem?_eq_getElem (by dsimp only; omega), Option.getD_some]
            rfl
          · have hnot2 : ¬ (idx < out.size + 1 + 1) := by omega
            simp only [hpre, Array.size_push, hnot2, ↓reduceDIte]
            have hdiv : i + 1 + (idx - (out.size + 1 + 1)) / 2 = i + (idx - out.size) / 2 := by
              omega
            have hmod : (idx - (out.size + 1 + 1)) % 2 = (idx - out.size) % 2 := by omega
            rw [hdiv, hmod]

theorem frodoEncode_eq_ofFn (m : ByteArray) :
    frodoEncode m =
      Array.ofFn (n := msgEntries) fun idx =>
        encodeNibble (byteAt m (idx.val / 2) >>> UInt8.ofNat ((idx.val % 2) * 4)) := by
  cases m with
  | mk data =>
    unfold frodoEncode
    split
    · apply Array.ext
      · rw [frodoEncodeLoop_size, Array.size_ofFn]
        rfl
      · intro idx h1 _
        rw [frodoEncodeLoop_getElem, Array.getElem_ofFn]; simp
    · rfl

private theorem frodoDecodeLoop_size (mat : Array UInt16) :
    ∀ (rem i : Nat) (h : i + 2 * rem ≤ mat.size) (out : Array UInt8),
      (frodoDecodeLoop mat rem i h out).size = out.size + rem
  | 0, _, _, out => by simp [frodoDecodeLoop]
  | rem + 1, i, h, out => by
      simp only [frodoDecodeLoop]
      rw [frodoDecodeLoop_size mat rem (i + 2) _ (out.push _), Array.size_push]
      omega

private theorem frodoDecodeLoop_getElem (mat : Array UInt16) :
    ∀ (rem i : Nat) (h : i + 2 * rem ≤ mat.size) (out : Array UInt8)
      {idx : Nat} (hidx : idx < (frodoDecodeLoop mat rem i h out).size),
      (frodoDecodeLoop mat rem i h out)[idx]'hidx =
        if hpre : idx < out.size then out[idx]'hpre
        else
          decodeNibble (mat[i + 2 * (idx - out.size)]?.getD 0) |||
            (decodeNibble (mat[i + 2 * (idx - out.size) + 1]?.getD 0) <<< 4)
  | 0, _, _, out, idx, hidx => by
      have hlt : idx < out.size := by simpa [frodoDecodeLoop] using hidx
      simp [frodoDecodeLoop, hlt]
  | rem + 1, i, h, out, idx, hidx => by
      simp only [frodoDecodeLoop] at hidx ⊢
      rw [frodoDecodeLoop_getElem mat rem (i + 2) _ (out.push _) hidx]
      by_cases hpre : idx < out.size
      · have hpre1 : ∀ v, idx < (out.push v).size := fun _ => by rw [Array.size_push]; omega
        simp only [hpre, hpre1, ↓reduceDIte, Array.getElem_push]
      · by_cases heq : idx = out.size
        · subst heq
          have hpre1 : ∀ v, out.size < (out.push v).size := fun _ => by rw [Array.size_push]; omega
          simp only [Nat.lt_irrefl, ↓reduceDIte, hpre1, Array.getElem_push,
            Nat.sub_self, Nat.mul_zero, Nat.add_zero]
          rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
            Option.getD_some, Option.getD_some]
        · have hnot1 : ¬ (idx < out.size + 1) := by omega
          simp only [hpre, Array.size_push, hnot1, ↓reduceDIte]
          have h0 : i + 2 + 2 * (idx - (out.size + 1)) = i + 2 * (idx - out.size) := by omega
          rw [h0]

theorem frodoDecode_eq_ofFn (mat : Array UInt16) :
    frodoDecode mat =
      ByteArray.mk (Array.ofFn (n := msgBytes) fun idx =>
        decodeNibble (mat[2 * idx.val]?.getD 0) |||
          (decodeNibble (mat[2 * idx.val + 1]?.getD 0) <<< 4)) := by
  unfold frodoDecode
  split
  · apply congrArg ByteArray.mk
    apply Array.ext
    · rw [frodoDecodeLoop_size, Array.size_ofFn]
      rfl
    · intro idx h1 _
      rw [frodoDecodeLoop_getElem, Array.getElem_ofFn]; simp
  · rfl

theorem frodoEncode_size (m : ByteArray) : (frodoEncode m).size = msgEntries := by
  rw [frodoEncode_eq_ofFn]; simp

theorem frodoDecode_size (mat : Array UInt16) : (frodoDecode mat).size = msgBytes := by
  rw [frodoDecode_eq_ofFn]; simp [ByteArray.size]

private theorem nat_and_15_of_lt_16 {k : Nat} (hk : k < 16) : k &&& 15 = k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
    k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Decoding a single encoded 4-bit nibble perturbed by any noise `e` with `|e| < 2048`
recovers the exact 4-bit nibble. -/
theorem decodeNibble_encodeNibble_noisy (nib : UInt8) (e : UInt16)
    (hNoise : centeredAbs16 e < 2048) :
    decodeNibble (encodeNibble nib + e) = nib &&& (0x0F : UInt8) := by
  unfold decodeNibble encodeNibble roundHalf encodeShift
  have hnibLt : (nib &&& (0x0F : UInt8)).toNat < 16 := by
    rw [UInt8.toNat_and]
    have h15 : (0x0F : UInt8).toNat = 15 := rfl
    rw [h15]
    have hle : nib.toNat &&& 15 ≤ 15 := Nat.and_le_right
    omega
  have hEncToNat : ((nib &&& (0x0F : UInt8)).toUInt16 <<< 12).toNat =
      (nib &&& (0x0F : UInt8)).toNat * 4096 := by
    rw [UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
    have h12 : (12 : UInt16).toNat % 16 = 12 := by decide
    rw [h12]
    omega
  have hSumToNat : (((nib &&& (0x0F : UInt8)).toUInt16 <<< 12) + e + 2048).toNat / 4096 =
      (nib &&& (0x0F : UInt8)).toNat := by
    rw [UInt16.toNat_add, UInt16.toNat_add, hEncToNat]
    have h2048 : (2048 : UInt16).toNat = 2048 := rfl
    rw [h2048]
    unfold centeredAbs16 at hNoise
    have heLt := e.toNat_lt
    by_cases he : e.toNat < 32768
    · simp only [he, ↓reduceIte] at hNoise
      omega
    · simp only [he, ↓reduceIte] at hNoise
      omega
  apply uint8_ext
  rw [UInt8.toNat_and, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h12 : (12 : UInt16).toNat % 16 = 12 := by decide
  have h15 : (0x0F : UInt8).toNat = 15 := rfl
  rw [h12, h15]
  have hpow : (2 : Nat) ^ 12 = 4096 := rfl
  rw [hpow, hSumToNat]
  have hmod : (nib &&& (0x0F : UInt8)).toNat % 256 = (nib &&& (0x0F : UInt8)).toNat := by omega
  rw [hmod]
  exact nat_and_15_of_lt_16 hnibLt

private theorem frodoEncode_getElem (m : ByteArray) {idx : Nat} (h : idx < msgEntries) :
    (frodoEncode m)[idx]'(by rw [frodoEncode_size]; exact h) =
      encodeNibble (byteAt m (idx / 2) >>> UInt8.ofNat ((idx % 2) * 4)) := by
  simp [frodoEncode_eq_ofFn]

private theorem addMat_getElem {rows cols idx : Nat} (a b : Array UInt16) (h : idx < rows * cols) :
    (addMat rows cols a b)[idx]'(by rw [addMat_eq_ofFn]; simp [h]) =
      a[idx]?.getD 0 + b[idx]?.getD 0 := by
  simp [addMat_eq_ofFn]

private theorem addMat_getElem?_getD {rows cols idx : Nat} (a b : Array UInt16)
    (h : idx < rows * cols) :
    (addMat rows cols a b)[idx]?.getD 0 = a[idx]?.getD 0 + b[idx]?.getD 0 := by
  rw [Array.getElem?_eq_getElem (by rw [addMat_eq_ofFn]; simp [h]), Option.getD_some,
    addMat_getElem _ _ h]

private theorem subMat_getElem {rows cols idx : Nat} (a b : Array UInt16) (h : idx < rows * cols) :
    (subMat rows cols a b)[idx]'(by rw [subMat_eq_ofFn]; simp [h]) =
      a[idx]?.getD 0 - b[idx]?.getD 0 := by
  simp [subMat_eq_ofFn]

private theorem subMat_getElem?_getD {rows cols idx : Nat} (a b : Array UInt16)
    (h : idx < rows * cols) :
    (subMat rows cols a b)[idx]?.getD 0 = a[idx]?.getD 0 - b[idx]?.getD 0 := by
  rw [Array.getElem?_eq_getElem (by rw [subMat_eq_ofFn]; simp [h]), Option.getD_some,
    subMat_getElem _ _ h]

private theorem mulMat_getElem {rows inner cols idx : Nat} (a b : Array UInt16)
    (h : idx < rows * cols) :
    (mulMat rows inner cols a b)[idx]'(by rw [mulMat_eq_ofFn]; simp [h]) =
      sumRange inner (fun k => matEntry a inner (idx / cols) k * matEntry b cols k (idx % cols)) := by
  simp [mulMat_eq_ofFn]

private theorem mulMat_getElem?_getD {rows inner cols idx : Nat} (a b : Array UInt16)
    (h : idx < rows * cols) :
    (mulMat rows inner cols a b)[idx]?.getD 0 =
      sumRange inner (fun k => matEntry a inner (idx / cols) k * matEntry b cols k (idx % cols)) := by
  rw [Array.getElem?_eq_getElem (by rw [mulMat_eq_ofFn]; simp [h]), Option.getD_some,
    mulMat_getElem _ _ h]

private theorem mulAddMat_getElem {rows inner cols idx : Nat} (a b e : Array UInt16)
    (h : idx < rows * cols) :
    (mulAddMat rows inner cols a b e)[idx]'(by rw [mulAddMat_eq_ofFn]; simp [h]) =
      sumRange inner (fun k => matEntry a inner (idx / cols) k * matEntry b cols k (idx % cols)) +
        matEntry e cols (idx / cols) (idx % cols) := by
  simp [mulAddMat_eq_ofFn]

/-- Exact noisy recovery: `frodoDecode (frodoEncode m + e) = m` for every 32-byte
message `m` and every noise matrix `e` whose entries all satisfy `|e_ij| < 2^11 = 2048`. -/
theorem frodoDecode_frodoEncode_noisy (m : ByteArray) (e : Array UInt16)
    (hm : m.size = msgBytes)
    (hNoise : ∀ i < msgEntries, centeredAbs16 (e[i]?.getD 0) < 2048) :
    frodoDecode (addMat mBar nBar (frodoEncode m) e) = m := by
  cases m with
  | mk data =>
    have hdataSize : data.size = msgBytes := hm
    rw [frodoDecode_eq_ofFn]
    apply congrArg ByteArray.mk
    apply Array.ext
    · simp [hdataSize]
    · intro i hi1 hi2
      simp only [Array.size_ofFn] at hi1
      simp only [Array.getElem_ofFn]
      have h2i : 2 * i < msgEntries := by unfold msgEntries msgBytes at *; omega
      have h2i1 : 2 * i + 1 < msgEntries := by unfold msgEntries msgBytes at *; omega
      have h2iMN : 2 * i < mBar * nBar := h2i
      have h2i1MN : 2 * i + 1 < mBar * nBar := h2i1
      have hAdd0 : (addMat mBar nBar (frodoEncode ⟨data⟩) e)[2 * i]?.getD 0 =
          encodeNibble (data[i] >>> (0 : UInt8)) + e[2 * i]?.getD 0 := by
        rw [addMat_getElem?_getD _ _ h2iMN]
        rw [Array.getElem?_eq_getElem (by rw [frodoEncode_size]; exact h2i), Option.getD_some,
          frodoEncode_getElem _ h2i]
        have hdiv : (2 * i) / 2 = i := by omega
        have hmod : (2 * i) % 2 = 0 := by omega
        rw [hdiv, hmod]
        unfold byteAt
        rw [Array.getElem?_eq_getElem hi2, Option.getD_some]
        rfl
      have hAdd1 : (addMat mBar nBar (frodoEncode ⟨data⟩) e)[2 * i + 1]?.getD 0 =
          encodeNibble (data[i] >>> (4 : UInt8)) + e[2 * i + 1]?.getD 0 := by
        rw [addMat_getElem?_getD _ _ h2i1MN]
        rw [Array.getElem?_eq_getElem (by rw [frodoEncode_size]; exact h2i1), Option.getD_some,
          frodoEncode_getElem _ h2i1]
        have hdiv : (2 * i + 1) / 2 = i := by omega
        have hmod : (2 * i + 1) % 2 = 1 := by omega
        rw [hdiv, hmod]
        unfold byteAt
        rw [Array.getElem?_eq_getElem hi2, Option.getD_some]
        rfl
      rw [hAdd0, hAdd1]
      rw [decodeNibble_encodeNibble_noisy _ _ (hNoise (2 * i) h2i),
        decodeNibble_encodeNibble_noisy _ _ (hNoise (2 * i + 1) h2i1)]
      rw [uint8_shr_zero]
      exact uint8_recombine_nibbles data[i]

/-- Exact noiseless round-trip: `frodoDecode (frodoEncode m) = m` for every 32-byte message `m`. -/
theorem frodoDecode_frodoEncode (m : ByteArray) (hm : m.size = msgBytes) :
    frodoDecode (frodoEncode m) = m := by
  have hzero : addMat mBar nBar (frodoEncode m) (zeroMat mBar nBar) = frodoEncode m := by
    apply Array.ext
    · rw [addMat_eq_ofFn, frodoEncode_size]; simp [mBar, nBar, msgEntries]
    · intro i hi1 hi2
      have hi64 : i < msgEntries := by rwa [frodoEncode_size] at hi2
      have hiMN : i < mBar * nBar := hi64
      rw [addMat_getElem _ _ hiMN]
      rw [Array.getElem?_eq_getElem (by rw [frodoEncode_size]; exact hi64), Option.getD_some]
      have hz0 : (zeroMat mBar nBar)[i]?.getD 0 = 0 := by
        unfold zeroMat
        rw [Array.getElem?_eq_getElem (by simp [hiMN]), Option.getD_some, Array.getElem_replicate]
      rw [hz0, uint16_add_zero]
  rw [← hzero]
  apply frodoDecode_frodoEncode_noisy m (zeroMat mBar nBar) hm
  intro i hi
  have hi' : i < (zeroMat mBar nBar).size := by
    simpa [zeroMat, mBar, nBar, msgEntries] using hi
  rw [Array.getElem?_eq_getElem hi', Option.getD_some]
  simp [zeroMat, centeredAbs16]

/-! ## 4. Lossless little-endian `pack16` / `unpack16` wire codecs -/

theorem pack16_size (a : Array UInt16) : (pack16 a).size = 2 * a.size := by
  simp [pack16, ByteArray.size]

theorem unpack16_size (b : ByteArray) : (unpack16 b).size = b.size / 2 := by
  simp [unpack16]

private theorem byteAt_pack16 (a : Array UInt16) {idx : Nat} (h : idx < 2 * a.size) :
    byteAt (pack16 a) idx = (a[idx / 2]?.getD 0 >>> UInt16.ofNat ((idx % 2) * 8)).toUInt8 := by
  unfold byteAt pack16
  rw [Array.getElem?_eq_getElem (by simp [h]), Option.getD_some, Array.getElem_ofFn]

/-- Lossless wire round-trip: `unpack16 (pack16 a) = a` for every `Array UInt16`. -/
theorem unpack16_pack16 (a : Array UInt16) : unpack16 (pack16 a) = a := by
  apply Array.ext
  · simp [unpack16, pack16, ByteArray.size]
  · intro i hi1 hi2
    simp only [unpack16, Array.getElem_ofFn]
    have h2i : 2 * i < 2 * a.size := by omega
    have h2i1 : 2 * i + 1 < 2 * a.size := by omega
    rw [byteAt_pack16 a h2i, byteAt_pack16 a h2i1]
    have hdiv0 : (2 * i) / 2 = i := by omega
    have hmod0 : (2 * i) % 2 = 0 := by omega
    have hdiv1 : (2 * i + 1) / 2 = i := by omega
    have hmod1 : (2 * i + 1) % 2 = 1 := by omega
    rw [hdiv0, hmod0, hdiv1, hmod1]
    rw [Array.getElem?_eq_getElem hi2, Option.getD_some]
    have hshr0 : a[i] >>> UInt16.ofNat (0 * 8) = a[i] := by
      apply uint16_ext
      rw [UInt16.toNat_shiftRight]
      have h0 : (UInt16.ofNat (0 * 8)).toNat % 16 = 0 := by decide
      rw [h0]
      simp
    have hsh8 : UInt16.ofNat (1 * 8) = 8 := rfl
    rw [hshr0, hsh8]
    exact uint16_recombine_bytes a[i]

/-- Inverse lossless wire round-trip: `pack16 (unpack16 b) = b` for every even-length `ByteArray`. -/
theorem pack16_unpack16 (b : ByteArray) (heven : b.size % 2 = 0) :
    pack16 (unpack16 b) = b := by
  cases b with
  | mk data =>
    have hdataEven : data.size % 2 = 0 := heven
    unfold pack16
    apply congrArg ByteArray.mk
    apply Array.ext
    · simp only [Array.size_ofFn, unpack16, ByteArray.size]
      omega
    · intro i hi1 hi2
      simp only [Array.getElem_ofFn]
      have hiHalf : i / 2 < (unpack16 ⟨data⟩).size := by
        simp only [unpack16, Array.size_ofFn, ByteArray.size]
        omega
      rw [Array.getElem?_eq_getElem hiHalf, Option.getD_some]
      simp only [unpack16, Array.getElem_ofFn, byteAt]
      have h2k : 2 * (i / 2) < data.size := by omega
      have h2k1 : 2 * (i / 2) + 1 < data.size := by omega
      rw [Array.getElem?_eq_getElem h2k, Option.getD_some]
      rw [Array.getElem?_eq_getElem h2k1, Option.getD_some]
      by_cases hpar : i % 2 = 0
      · have hidx : 2 * (i / 2) = i := by omega
        rw [hpar]
        have hshr0 : ∀ w : UInt16, w >>> UInt16.ofNat (0 * 8) = w := by
          intro w
          apply uint16_ext
          rw [UInt16.toNat_shiftRight]
          have h0 : (UInt16.ofNat (0 * 8)).toNat % 16 = 0 := by decide
          rw [h0]
          simp
        rw [hshr0, uint16_low_byte_of_recombine]
        congr 1
      · have hodd : i % 2 = 1 := by omega
        have hidx : 2 * (i / 2) + 1 = i := by omega
        rw [hodd]
        have hsh8 : UInt16.ofNat (1 * 8) = 8 := rfl
        rw [hsh8, uint16_high_byte_of_recombine]
        congr 1

/-! ## 5. `sumRange` algebraic lemmas & matrix linearity / associativity / key agreement -/

private theorem sumRange_go_acc (f : Nat → UInt16) :
    ∀ (rem i : Nat) (acc : UInt16),
      sumRange.go f i acc rem = acc + sumRange.go f i 0 rem
  | 0, _, acc => by simp [sumRange.go]
  | rem + 1, i, acc => by
      simp only [sumRange.go, uint16_zero_add]
      rw [sumRange_go_acc f rem (i + 1) (acc + f i),
        sumRange_go_acc f rem (i + 1) (f i), uint16_add_assoc]

private theorem sumRange_go_succ_right (f : Nat → UInt16) :
    ∀ (rem i : Nat),
      sumRange.go f i 0 (rem + 1) = sumRange.go f i 0 rem + f (i + rem)
  | 0, i => by simp [sumRange.go]
  | rem + 1, i => by
      change sumRange.go f (i + 1) (0 + f i) (rem + 1) =
        sumRange.go f (i + 1) (0 + f i) rem + f (i + (rem + 1))
      rw [uint16_zero_add,
        sumRange_go_acc f (rem + 1) (i + 1) (f i),
        sumRange_go_succ_right f rem (i + 1),
        sumRange_go_acc f rem (i + 1) (f i), uint16_add_assoc]
      have hidx : i + 1 + rem = i + (rem + 1) := by omega
      rw [hidx]

theorem sumRange_zero (f : Nat → UInt16) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (len : Nat) (f : Nat → UInt16) :
    sumRange (len + 1) f = sumRange len f + f len := by
  unfold sumRange
  simpa using sumRange_go_succ_right f len 0

theorem sumRange_congr {len : Nat} {f g : Nat → UInt16} (h : ∀ k < len, f k = g k) :
    sumRange len f = sumRange len g := by
  induction len with
  | zero => rfl
  | succ k ih =>
      rw [sumRange_succ, sumRange_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

theorem sumRange_add (len : Nat) (f g : Nat → UInt16) :
    sumRange len (fun k => f k + g k) = sumRange len f + sumRange len g := by
  induction len with
  | zero => simp [sumRange_zero]
  | succ k ih =>
      rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
      rw [uint16_add_assoc, ← uint16_add_assoc (sumRange k g),
        uint16_add_comm (sumRange k g) (f k), uint16_add_assoc, ← uint16_add_assoc]

theorem sumRange_mul_left (len : Nat) (c : UInt16) (f : Nat → UInt16) :
    c * sumRange len f = sumRange len (fun k => c * f k) := by
  induction len with
  | zero => simp [sumRange_zero]
  | succ k ih =>
      rw [sumRange_succ, sumRange_succ, uint16_mul_add, ih]

theorem sumRange_mul_right (len : Nat) (f : Nat → UInt16) (c : UInt16) :
    sumRange len f * c = sumRange len (fun k => f k * c) := by
  induction len with
  | zero => simp [sumRange_zero]
  | succ k ih =>
      rw [sumRange_succ, sumRange_succ, uint16_add_mul, ih]

theorem sumRange_swap (m k : Nat) (f : Nat → Nat → UInt16) :
    sumRange m (fun i => sumRange k (fun j => f i j)) =
      sumRange k (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumRange_zero]
      induction k with
      | zero => rfl
      | succ l ihl => rw [sumRange_succ, ← ihl, uint16_add_zero]
  | succ m' ih =>
      rw [sumRange_succ, ih, ← sumRange_add]
      apply sumRange_congr
      intro j _
      rw [sumRange_succ]

/-! ### Dimension preservation lemmas -/

theorem addMat_size (rows cols : Nat) (a b : Array UInt16) :
    (addMat rows cols a b).size = rows * cols := by
  rw [addMat_eq_ofFn]; simp

theorem subMat_size (rows cols : Nat) (a b : Array UInt16) :
    (subMat rows cols a b).size = rows * cols := by
  rw [subMat_eq_ofFn]; simp

theorem mulMat_size (rows inner cols : Nat) (a b : Array UInt16) :
    (mulMat rows inner cols a b).size = rows * cols := by
  rw [mulMat_eq_ofFn]; simp

theorem mulAddMat_size (rows inner cols : Nat) (a b e : Array UInt16) :
    (mulAddMat rows inner cols a b e).size = rows * cols := by
  rw [mulAddMat_eq_ofFn]; simp

theorem mulAddAsPlusE_size (a s e : Array UInt16) (n_ : Nat := n) (nBar_ : Nat := nBar) :
    (mulAddAsPlusE a s e n_ nBar_).size = n_ * nBar_ :=
  mulAddMat_size n_ n_ nBar_ a s e

theorem mulAddSaPlusE_size (s' a e' : Array UInt16) (mBar_ : Nat := mBar) (n_ : Nat := n) :
    (mulAddSaPlusE s' a e' mBar_ n_).size = mBar_ * n_ :=
  mulAddMat_size mBar_ n_ n_ s' a e'

theorem mulAddSbPlusE_size (s' b e'' : Array UInt16) (mBar_ : Nat := mBar) (n_ : Nat := n)
    (nBar_ : Nat := nBar) :
    (mulAddSbPlusE s' b e'' mBar_ n_ nBar_).size = mBar_ * nBar_ :=
  mulAddMat_size mBar_ n_ nBar_ s' b e''

/-! ### Entry-level helper lemmas -/

private theorem matEntry_addMat {rows cols i j : Nat} (hi : i < rows) (hj : j < cols)
    (a b : Array UInt16) :
    matEntry (addMat rows cols a b) cols i j = matEntry a cols i j + matEntry b cols i j := by
  have hlt : i * cols + j < rows * cols := by
    calc i * cols + j < i * cols + cols := Nat.add_lt_add_left hj _
      _ = (i + 1) * cols := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ rows * cols := Nat.mul_le_mul_right cols hi
  unfold matEntry
  exact addMat_getElem?_getD a b hlt

private theorem matEntry_mulMat {rows inner cols i j : Nat} (hi : i < rows) (hj : j < cols)
    (a b : Array UInt16) :
    matEntry (mulMat rows inner cols a b) cols i j =
      sumRange inner (fun k => matEntry a inner i k * matEntry b cols k j) := by
  have hlt : i * cols + j < rows * cols := by
    calc i * cols + j < i * cols + cols := Nat.add_lt_add_left hj _
      _ = (i + 1) * cols := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ rows * cols := Nat.mul_le_mul_right cols hi
  unfold matEntry
  rw [mulMat_getElem?_getD a b hlt]
  have hdiv : (i * cols + j) / cols = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * cols + j) % cols = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]
  rfl

private theorem matEntry_mulAddMat {rows inner cols i j : Nat} (hi : i < rows) (hj : j < cols)
    (a b e : Array UInt16) :
    matEntry (mulAddMat rows inner cols a b e) cols i j =
      sumRange inner (fun k => matEntry a inner i k * matEntry b cols k j) + matEntry e cols i j := by
  have hlt : i * cols + j < rows * cols := by
    calc i * cols + j < i * cols + cols := Nat.add_lt_add_left hj _
      _ = (i + 1) * cols := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ rows * cols := Nat.mul_le_mul_right cols hi
  unfold matEntry
  rw [Array.getElem?_eq_getElem (by rw [mulAddMat_size]; exact hlt), Option.getD_some,
    mulAddMat_getElem _ _ _ hlt]
  have hdiv : (i * cols + j) / cols = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * cols + j) % cols = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]
  rfl

/-! ### Algebraic linearity, associativity, and FrodoKEM key-agreement identity -/

theorem addMat_comm (rows cols : Nat) (a b : Array UInt16) :
    addMat rows cols a b = addMat rows cols b a := by
  apply Array.ext
  · simp [addMat_size]
  · intro idx h1 _
    rw [addMat_size] at h1
    rw [addMat_getElem _ _ h1, addMat_getElem _ _ h1]
    exact uint16_add_comm _ _

theorem addMat_assoc (rows cols : Nat) (a b c : Array UInt16) :
    addMat rows cols (addMat rows cols a b) c = addMat rows cols a (addMat rows cols b c) := by
  apply Array.ext
  · simp [addMat_size]
  · intro idx h1 _
    rw [addMat_size] at h1
    rw [addMat_getElem _ _ h1, addMat_getElem _ _ h1,
      addMat_getElem?_getD a b h1, addMat_getElem?_getD b c h1]
    exact uint16_add_assoc _ _ _

theorem mulAddMat_eq_addMat_mulMat (rows inner cols : Nat) (a b e : Array UInt16) :
    mulAddMat rows inner cols a b e = addMat rows cols (mulMat rows inner cols a b) e := by
  apply Array.ext
  · simp [mulAddMat_size, addMat_size]
  · intro idx h1 _
    rw [mulAddMat_size] at h1
    rw [mulAddMat_getElem _ _ _ h1, addMat_getElem _ _ h1, mulMat_getElem?_getD a b h1]
    unfold matEntry
    have hre : idx / cols * cols + idx % cols = idx := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx cols
    rw [hre]

/-- Left distributivity of wrapping `UInt16` matrix multiplication: `(A + B) * C = A * C + B * C`. -/
theorem mulMat_add_left (rows inner cols : Nat) (a b c : Array UInt16) :
    mulMat rows inner cols (addMat rows inner a b) c =
      addMat rows cols (mulMat rows inner cols a c) (mulMat rows inner cols b c) := by
  apply Array.ext
  · simp [mulMat_size, addMat_size]
  · intro idx h1 _
    rw [mulMat_size] at h1
    have hcolsPos : 0 < cols := by
      cases cols with
      | zero => simp at h1
      | succ _ => exact Nat.succ_pos _
    have hi : idx / cols < rows := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rw [mulMat_getElem _ _ h1, addMat_getElem _ _ h1,
      mulMat_getElem?_getD a c h1, mulMat_getElem?_getD b c h1, ← sumRange_add]
    apply sumRange_congr
    intro k hk
    rw [matEntry_addMat hi hk, uint16_add_mul]

/-- Right distributivity of wrapping `UInt16` matrix multiplication: `A * (B + C) = A * B + A * C`. -/
theorem mulMat_add_right (rows inner cols : Nat) (a b c : Array UInt16) :
    mulMat rows inner cols a (addMat inner cols b c) =
      addMat rows cols (mulMat rows inner cols a b) (mulMat rows inner cols a c) := by
  apply Array.ext
  · simp [mulMat_size, addMat_size]
  · intro idx h1 _
    rw [mulMat_size] at h1
    have hcolsPos : 0 < cols := by
      cases cols with
      | zero => simp at h1
      | succ _ => exact Nat.succ_pos _
    have hj : idx % cols < cols := Nat.mod_lt idx hcolsPos
    rw [mulMat_getElem _ _ h1, addMat_getElem _ _ h1,
      mulMat_getElem?_getD a b h1, mulMat_getElem?_getD a c h1, ← sumRange_add]
    apply sumRange_congr
    intro k hk
    rw [matEntry_addMat hk hj, uint16_mul_add]

/-- Associativity of wrapping `UInt16` matrix multiplication: `(A * B) * C = A * (B * C)`. -/
theorem mulMat_assoc (m k l p : Nat) (a b c : Array UInt16) :
    mulMat m l p (mulMat m k l a b) c = mulMat m k p a (mulMat k l p b c) := by
  apply Array.ext
  · simp [mulMat_size]
  · intro idx h1 _
    rw [mulMat_size] at h1
    have hpPos : 0 < p := by
      cases p with
      | zero => simp at h1
      | succ _ => exact Nat.succ_pos _
    have hi : idx / p < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : idx % p < p := Nat.mod_lt idx hpPos
    rw [mulMat_getElem _ _ h1, mulMat_getElem _ _ h1]
    have hL : sumRange l (fun r => matEntry (mulMat m k l a b) l (idx / p) r * matEntry c p r (idx % p)) =
        sumRange l (fun r => sumRange k (fun t => (matEntry a k (idx / p) t * matEntry b l t r) * matEntry c p r (idx % p))) := by
      apply sumRange_congr
      intro r hr
      rw [matEntry_mulMat hi hr, sumRange_mul_right]
    have hR : sumRange k (fun t => matEntry a k (idx / p) t * matEntry (mulMat k l p b c) p t (idx % p)) =
        sumRange k (fun t => sumRange l (fun r => matEntry a k (idx / p) t * (matEntry b l t r * matEntry c p r (idx % p)))) := by
      apply sumRange_congr
      intro t ht
      rw [matEntry_mulMat ht hj, sumRange_mul_left]
    rw [hL, hR, sumRange_swap]
    apply sumRange_congr
    intro t _
    apply sumRange_congr
    intro r _
    exact uint16_mul_assoc _ _ _

/-- Exact FrodoKEM key-agreement difference identity mod `2^16`:
`(S' * (A * S + E) + E'') - (S' * A + E') * S = (S' * E + E'') - E' * S`. -/
theorem frodo_key_agreement_diff (mBar_ n_ nBar_ : Nat)
    (a s e s' e' e'' : Array UInt16) :
    subMat mBar_ nBar_
      (mulAddSbPlusE s' (mulAddAsPlusE a s e n_ nBar_) e'' mBar_ n_ nBar_)
      (mulMat mBar_ n_ nBar_ (mulAddSaPlusE s' a e' mBar_ n_) s) =
    subMat mBar_ nBar_
      (mulAddMat mBar_ n_ nBar_ s' e e'')
      (mulMat mBar_ n_ nBar_ e' s) := by
  unfold mulAddSbPlusE mulAddAsPlusE mulAddSaPlusE
  rw [mulAddMat_eq_addMat_mulMat, mulAddMat_eq_addMat_mulMat, mulAddMat_eq_addMat_mulMat,
    mulAddMat_eq_addMat_mulMat]
  rw [mulMat_add_right, mulMat_add_left, mulMat_assoc]
  apply Array.ext
  · simp [subMat_size]
  · intro idx h1 _
    rw [subMat_size] at h1
    rw [subMat_getElem _ _ h1, subMat_getElem _ _ h1,
      addMat_getElem?_getD _ _ h1, addMat_getElem?_getD _ _ h1,
      addMat_getElem?_getD _ _ h1, addMat_getElem?_getD _ _ h1]
    exact uint16_sub_sub_assoc _ _ _ _

/-- End-to-end FrodoKEM-1344 algebraic decryption theorem:
when `B = A * S + E`, `B' = S' * A + E'`, `V = S' * B + E''`, and `C = V + frodoEncode m`,
decrypting `frodoDecode (C - B' * S)` recovers `m` exactly whenever every entry of the
noise term `N = (S' * E + E'') - E' * S` satisfies `|N_ij| < 2^11 = 2048`. -/
theorem frodo_kem_decaps_exact (n_ : Nat)
    (a s e s' e' e'' : Array UInt16) (m : ByteArray)
    (hm : m.size = msgBytes)
    (hNoise : ∀ i < msgEntries,
      centeredAbs16 ((subMat mBar nBar
        (mulAddMat mBar n_ nBar s' e e'')
        (mulMat mBar n_ nBar e' s))[i]?.getD 0) < 2048) :
    frodoDecode
      (subMat mBar nBar
        (addMat mBar nBar
          (mulAddSbPlusE s' (mulAddAsPlusE a s e n_ nBar) e'' mBar n_ nBar)
          (frodoEncode m))
        (mulMat mBar n_ nBar (mulAddSaPlusE s' a e' mBar n_) s)) = m := by
  have hSubAdd :
      subMat mBar nBar
        (addMat mBar nBar
          (mulAddSbPlusE s' (mulAddAsPlusE a s e n_ nBar) e'' mBar n_ nBar)
          (frodoEncode m))
        (mulMat mBar n_ nBar (mulAddSaPlusE s' a e' mBar n_) s) =
      addMat mBar nBar
        (frodoEncode m)
        (subMat mBar nBar
          (mulAddMat mBar n_ nBar s' e e'')
          (mulMat mBar n_ nBar e' s)) := by
    rw [← frodo_key_agreement_diff mBar n_ nBar a s e s' e' e'']
    apply Array.ext
    · simp [subMat_size, addMat_size]
    · intro idx h1 _
      rw [subMat_size] at h1
      rw [subMat_getElem _ _ h1, addMat_getElem _ _ h1,
        addMat_getElem?_getD _ _ h1, subMat_getElem?_getD _ _ h1]
      rw [uint16_sub_add_comm, uint16_add_comm]
  rw [hSubAdd]
  exact frodoDecode_frodoEncode_noisy m _ hm hNoise

end IxMP.Matrix.Frodo1344
