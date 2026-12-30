import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.FieldModel
import Cryptix.CertiFRI.Stark.Verifier
import CryptixProofs.CertiFRI.P3.GoldilocksExt3
import CryptixProofs.CertiFRI.P3.GoldilocksModel

/-! # Endpoint 1 verifier refinement, part 1: encodings, transcript and translation

The building blocks for refining the Mathlib-free Protocol `v6` batch verifier
`Ix.Cert.MultiStark.verifyBatch` to CertiFRI's `Cryptix.CertiFRI.Stark.verifyBatchTensor` over
`Cryptix.CertiFRI.P3.{prunedMmcs, baseHasherSep .v6Batch, ext3HasherSep .v6Batch, challenger3V6Batch}`.

1. **Canonical byte encodings, round trip and injectivity.**
   - `goldilocks_ofCanonical?_val`, `goldilocks_ofCanonical?_eq_some_iff`,
     `goldilocks_ofCanonical?_injective`, `goldilocks_ofCanonical?_none_of_ge`;
   - `goldilocks_word64_pushBytes_empty`, `goldilocks_ofCanonical?_word64_pushBytes`,
     `goldilocks_pushBytes_injective`;
   - `goldilocksExt3_ofCanonical?_roundtrip`, `goldilocksExt3_ofCanonical?_eq_some_iff`,
     `goldilocksExt3_ofBytesAt?_pushBytes`, `goldilocksExt3_pushBytes_injective`;
   - `digest_ofBytes?_toBytes`, `digest_toBytes_injective`.
2. **`ChallengerState` against `challenger3V6Batch`.**
   - On non-exhausted states, the fail-closed `sampleBaseStrict`, `sampleExtStrict`,
     `sampleExtManyStrict` and `checkPowWitnessStrict` agree with `challenger3V6Batch`.
   - `v6BatchInit sys` is the `v6` preamble state. It absorbs `"multi-stark/v6"`,
     `[3, 2, 0, 1]`, the `StarkParams`, `[3, 2]` and `computeVkDigest sys.circuits`, and
     the digest is bound injectively (`v6BatchInit_injective_vkDigest`).
   - `challengerState_sponge_step`: a refill hashes `s.input` with the transcript key and
     chains the digest into `input`. The transcript domain is disjoint from the `v6` Merkle
     leaf and node domains (`DomainSep`).
3. **Translation and algebra.** The `toCertiFri` maps on systems, circuits, headers and
   proofs; `sysCircuit_toCertiFri_quotientDegree`; `goldilocks_fieldOfNat_eq_ofNat`;
   `fingerprintVals_eq_certifri`; `messagesAccumulator?_refines` and
   `claimsAccumulator?_refines`; `efPow2_eq_fieldPowTwo`; `activeCircuitIndices_toList`;
   `goldilocksExt3_basisTable`; and `tripleMul_eq_coordMul` (Karatsuba `tripleMul` equals
   `coordMul 3 (basisTable Goldilocks)`).

No `sorry`, no custom `axiom`, no `native_decide` and no `bv_decide`; every theorem depends
only on axioms in `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Cert.MultiStark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-! ## 1. Canonical Byte-Encoding Roundtrip & Injectivity -/

section ByteEncoding

private theorem uint64_shift_toUInt8_toNat (w k : UInt64) (hk : k.toNat < 64) :
    ((w >>> k).toUInt8).toNat = (w.toNat / 2 ^ k.toNat) % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

private theorem uint64_eq_of_le_bytes {a b : UInt64}
    (h0 : a.toUInt8 = b.toUInt8)
    (h1 : (a >>> 8).toUInt8 = (b >>> 8).toUInt8)
    (h2 : (a >>> 16).toUInt8 = (b >>> 16).toUInt8)
    (h3 : (a >>> 24).toUInt8 = (b >>> 24).toUInt8)
    (h4 : (a >>> 32).toUInt8 = (b >>> 32).toUInt8)
    (h5 : (a >>> 40).toUInt8 = (b >>> 40).toUInt8)
    (h6 : (a >>> 48).toUInt8 = (b >>> 48).toUInt8)
    (h7 : (a >>> 56).toUInt8 = (b >>> 56).toUInt8) : a = b := by
  have e0 : a.toNat % 256 = b.toNat % 256 := by
    simpa [UInt64.toNat_toUInt8] using congrArg UInt8.toNat h0
  have e1 : (a.toNat / 2 ^ 8) % 256 = (b.toNat / 2 ^ 8) % 256 := by
    simpa [uint64_shift_toUInt8_toNat a 8 (by decide),
      uint64_shift_toUInt8_toNat b 8 (by decide)] using congrArg UInt8.toNat h1
  have e2 : (a.toNat / 2 ^ 16) % 256 = (b.toNat / 2 ^ 16) % 256 := by
    simpa [uint64_shift_toUInt8_toNat a 16 (by decide),
      uint64_shift_toUInt8_toNat b 16 (by decide)] using congrArg UInt8.toNat h2
  have e3 : (a.toNat / 2 ^ 24) % 256 = (b.toNat / 2 ^ 24) % 256 := by
    simpa [uint64_shift_toUInt8_toNat a 24 (by decide),
      uint64_shift_toUInt8_toNat b 24 (by decide)] using congrArg UInt8.toNat h3
  have e4 : (a.toNat / 2 ^ 32) % 256 = (b.toNat / 2 ^ 32) % 256 := by
    simpa [uint64_shift_toUInt8_toNat a 32 (by decide),
      uint64_shift_toUInt8_toNat b 32 (by decide)] using congrArg UInt8.toNat h4
  have e5 : (a.toNat / 2 ^ 40) % 256 = (b.toNat / 2 ^ 40) % 256 := by
    simpa [uint64_shift_toUInt8_toNat a 40 (by decide),
      uint64_shift_toUInt8_toNat b 40 (by decide)] using congrArg UInt8.toNat h5
  have e6 : (a.toNat / 2 ^ 48) % 256 = (b.toNat / 2 ^ 48) % 256 := by
    simpa [uint64_shift_toUInt8_toNat a 48 (by decide),
      uint64_shift_toUInt8_toNat b 48 (by decide)] using congrArg UInt8.toNat h6
  have e7 : (a.toNat / 2 ^ 56) % 256 = (b.toNat / 2 ^ 56) % 256 := by
    simpa [uint64_shift_toUInt8_toNat a 56 (by decide),
      uint64_shift_toUInt8_toNat b 56 (by decide)] using congrArg UInt8.toNat h7
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  exact UInt64.toNat_inj.mp (by omega)

private theorem testBit_u64_byte0 (w : UInt64) (i : Nat) :
    (w.toUInt8.toUInt64.toNat).testBit i = (decide (i < 8) && w.toNat.testBit i) := by
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow]

private theorem testBit_u64_byte (w k : UInt64) (hk : k.toNat < 64) (i : Nat) :
    (((w >>> k).toUInt8.toUInt64 <<< k).toNat).testBit i =
      (decide (i < 64) && decide (k.toNat ≤ i) && decide (i < k.toNat + 8) && w.toNat.testBit i) := by
  have hmod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk
  rw [UInt64.toNat_shiftLeft, hmod, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, hmod, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h1 : i < 64
  · by_cases h2 : k.toNat ≤ i
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases h3 : i < k.toNat + 8
      · have hsub : i - k.toNat < 8 := by omega
        have hadd : k.toNat + (i - k.toNat) = i := by omega
        simp [h1, h2, h3, hsub, hadd]
      · have hsub : ¬(i - k.toNat < 8) := by omega
        simp [h1, h2, h3, hsub]
    · simp [h1, h2]
  · simp [h1]

private theorem uint64_or_le_bytes (w : UInt64) :
    (w.toUInt8.toUInt64 |||
      ((w >>> 8).toUInt8.toUInt64 <<< 8) |||
      ((w >>> 16).toUInt8.toUInt64 <<< 16) |||
      ((w >>> 24).toUInt8.toUInt64 <<< 24) |||
      ((w >>> 32).toUInt8.toUInt64 <<< 32) |||
      ((w >>> 40).toUInt8.toUInt64 <<< 40) |||
      ((w >>> 48).toUInt8.toUInt64 <<< 48) |||
      ((w >>> 56).toUInt8.toUInt64 <<< 56)) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, Nat.testBit_lor, testBit_u64_byte0,
    testBit_u64_byte w 8 (by decide), testBit_u64_byte w 16 (by decide),
    testBit_u64_byte w 24 (by decide), testBit_u64_byte w 32 (by decide),
    testBit_u64_byte w 40 (by decide), testBit_u64_byte w 48 (by decide),
    testBit_u64_byte w 56 (by decide)]
  change (decide (i < 8) && w.toNat.testBit i ||
    decide (i < 64) && decide (8 ≤ i) && decide (i < 16) && w.toNat.testBit i ||
    decide (i < 64) && decide (16 ≤ i) && decide (i < 24) && w.toNat.testBit i ||
    decide (i < 64) && decide (24 ≤ i) && decide (i < 32) && w.toNat.testBit i ||
    decide (i < 64) && decide (32 ≤ i) && decide (i < 40) && w.toNat.testBit i ||
    decide (i < 64) && decide (40 ≤ i) && decide (i < 48) && w.toNat.testBit i ||
    decide (i < 64) && decide (48 ≤ i) && decide (i < 56) && w.toNat.testBit i ||
    decide (i < 64) && decide (56 ≤ i) && decide (i < 64) && w.toNat.testBit i) = w.toNat.testBit i
  by_cases h64 : i < 64
  · cases hb : w.toNat.testBit i
    · simp
    · have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
          (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
      rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
      · simp [h]
      · simp [h64, h1, h2]
      · simp [h64, h1, h2]
      · simp [h64, h1, h2]
      · simp [h64, h1, h2]
      · simp [h64, h1, h2]
      · simp [h64, h1, h2]
      · simp [h64, h1]
  · have hw : w.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h64, show ¬(i < 8) by omega, Nat.testBit_lt_two_pow hw]

private theorem testBit_u32_byte0 (w : UInt32) (i : Nat) :
    (w.toUInt8.toUInt32.toNat).testBit i = (decide (i < 8) && w.toNat.testBit i) := by
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow]

private theorem testBit_u32_byte (w k : UInt32) (hk : k.toNat < 32) (i : Nat) :
    (((w >>> k).toUInt8.toUInt32 <<< k).toNat).testBit i =
      (decide (i < 32) && decide (k.toNat ≤ i) && decide (i < k.toNat + 8) && w.toNat.testBit i) := by
  have hmod : k.toNat % 32 = k.toNat := Nat.mod_eq_of_lt hk
  rw [UInt32.toNat_shiftLeft, hmod, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8,
    UInt32.toNat_shiftRight, hmod, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h1 : i < 32
  · by_cases h2 : k.toNat ≤ i
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases h3 : i < k.toNat + 8
      · have hsub : i - k.toNat < 8 := by omega
        have hadd : k.toNat + (i - k.toNat) = i := by omega
        simp [h1, h2, h3, hsub, hadd]
      · have hsub : ¬(i - k.toNat < 8) := by omega
        simp [h1, h2, h3, hsub]
    · simp [h1, h2]
  · simp [h1]

private theorem uint32_or_le_bytes (w : UInt32) :
    (w.toUInt8.toUInt32 |||
      ((w >>> 8).toUInt8.toUInt32 <<< 8) |||
      ((w >>> 16).toUInt8.toUInt32 <<< 16) |||
      ((w >>> 24).toUInt8.toUInt32 <<< 24)) = w := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_or, Nat.testBit_lor, testBit_u32_byte0,
    testBit_u32_byte w 8 (by decide), testBit_u32_byte w 16 (by decide),
    testBit_u32_byte w 24 (by decide)]
  change (decide (i < 8) && w.toNat.testBit i ||
    decide (i < 32) && decide (8 ≤ i) && decide (i < 16) && w.toNat.testBit i ||
    decide (i < 32) && decide (16 ≤ i) && decide (i < 24) && w.toNat.testBit i ||
    decide (i < 32) && decide (24 ≤ i) && decide (i < 32) && w.toNat.testBit i) = w.toNat.testBit i
  by_cases h32 : i < 32
  · cases hb : w.toNat.testBit i
    · simp
    · have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
      rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
      · simp [h]
      · simp [h32, h1, h2]
      · simp [h32, h1, h2]
      · simp [h32, h1]
  · have hw : w.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h32, show ¬(i < 8) by omega, Nat.testBit_lt_two_pow hw]

/-- `Goldilocks.ofCanonical?` round-trips on every canonical element `a : Goldilocks`. -/
theorem goldilocks_ofCanonical?_val (a : Goldilocks) :
    Goldilocks.ofCanonical? a.val = some a := by
  unfold Goldilocks.ofCanonical?
  simp only [a.canonical, ↓reduceDIte]

/-- Exact characterization of `Goldilocks.ofCanonical? w = some a`. -/
theorem goldilocks_ofCanonical?_eq_some_iff (w : UInt64) (a : Goldilocks) :
    Goldilocks.ofCanonical? w = some a ↔ a.val = w ∧ w.toNat < Goldilocks.order := by
  unfold Goldilocks.ofCanonical?
  constructor
  · intro h
    by_cases hlt : w < (0xFFFFFFFF00000001 : UInt64)
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h
      subst h
      exact ⟨rfl, UInt64.lt_iff_toNat_lt.mp hlt⟩
    · simp only [hlt, ↓reduceDIte] at h
      cases h
  · rintro ⟨rfl, _⟩
    simp only [a.canonical, ↓reduceDIte]

/-- `Goldilocks.ofCanonical?` is injective on accepted words. -/
theorem goldilocks_ofCanonical?_injective {w₁ w₂ : UInt64} {a : Goldilocks}
    (h₁ : Goldilocks.ofCanonical? w₁ = some a)
    (h₂ : Goldilocks.ofCanonical? w₂ = some a) : w₁ = w₂ :=
  ((goldilocks_ofCanonical?_eq_some_iff w₁ a).mp h₁).1.symm.trans
    ((goldilocks_ofCanonical?_eq_some_iff w₂ a).mp h₂).1

/-- `Goldilocks.ofCanonical?` rejects every non-canonical word `w ≥ p`. -/
theorem goldilocks_ofCanonical?_none_of_ge {w : UInt64} (h : Goldilocks.order ≤ w.toNat) :
    Goldilocks.ofCanonical? w = none := by
  unfold Goldilocks.ofCanonical?
  have hnot : ¬ (w < (0xFFFFFFFF00000001 : UInt64)) := by
    rw [UInt64.lt_iff_toNat_lt]
    change ¬ (w.toNat < Goldilocks.order)
    omega
  simp only [hnot, ↓reduceDIte]

private theorem byteArray_size_push (b : ByteArray) (x : UInt8) :
    (b.push x).size = b.size + 1 := by
  cases b; simp [ByteArray.push, ByteArray.size]

private theorem byteArray_getElem_push_lt {b : ByteArray} {x : UInt8} {i : Nat}
    (h : i < b.size) :
    (b.push x)[i]'(by rw [byteArray_size_push]; omega) = b[i] := by
  cases b with | mk d =>
  simp only [ByteArray.push, ByteArray.getElem_eq_getElem_data]
  exact Array.getElem_push_lt h

private theorem byteArray_getElem_push_eq (b : ByteArray) (x : UInt8) :
    (b.push x)[b.size]'(by rw [byteArray_size_push]; omega) = x := by
  cases b with | mk d =>
  simp only [ByteArray.push, ByteArray.getElem_eq_getElem_data, ByteArray.size]
  exact Array.getElem_push_eq

private theorem byteOrZero_push_lt {b : ByteArray} {x : UInt8} {i : Nat} (h : i < b.size) :
    LittleEndian.byteOrZero (b.push x) i = LittleEndian.byteOrZero b i := by
  unfold LittleEndian.byteOrZero
  have h' : i < (b.push x).size := by rw [byteArray_size_push]; omega
  simp only [h, h', ↓reduceDIte]
  exact byteArray_getElem_push_lt h

private theorem byteOrZero_push_eq (b : ByteArray) (x : UInt8) :
    LittleEndian.byteOrZero (b.push x) b.size = x := by
  unfold LittleEndian.byteOrZero
  have h' : b.size < (b.push x).size := by rw [byteArray_size_push]; omega
  simp only [h', ↓reduceDIte]
  exact byteArray_getElem_push_eq b x

private theorem byteOrZero_pushWord32_lt {b : ByteArray} {w : UInt32} {i : Nat} (h : i < b.size) :
    LittleEndian.byteOrZero (LittleEndian.pushWord32 b w) i = LittleEndian.byteOrZero b i := by
  unfold LittleEndian.pushWord32
  rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt h]

private theorem word32_pushWord32_lt {b : ByteArray} {w : UInt32} {i : Nat}
    (h : i + 3 < b.size) :
    LittleEndian.word32 (LittleEndian.pushWord32 b w) i = LittleEndian.word32 b i := by
  unfold LittleEndian.word32
  rw [byteOrZero_pushWord32_lt (by omega), byteOrZero_pushWord32_lt (by omega),
    byteOrZero_pushWord32_lt (by omega), byteOrZero_pushWord32_lt (by omega)]

private theorem word32_pushWord32_eq (b : ByteArray) (w : UInt32) :
    LittleEndian.word32 (LittleEndian.pushWord32 b w) b.size = w := by
  unfold LittleEndian.word32 LittleEndian.pushWord32
  have e0 : LittleEndian.byteOrZero
      ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8)
      b.size = w.toUInt8 := by
    rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
      byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
      byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
      byteOrZero_push_eq]
  have e1 : LittleEndian.byteOrZero
      ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8)
      (b.size + 1) = (w >>> 8).toUInt8 := by
    rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
      byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
      show b.size + 1 = (b.push w.toUInt8).size by simp,
      byteOrZero_push_eq]
  have e2 : LittleEndian.byteOrZero
      ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8)
      (b.size + 2) = (w >>> 16).toUInt8 := by
    rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
      show b.size + 2 = ((b.push w.toUInt8).push (w >>> 8).toUInt8).size by simp,
      byteOrZero_push_eq]
  have e3 : LittleEndian.byteOrZero
      ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8)
      (b.size + 3) = (w >>> 24).toUInt8 := by
    rw [show b.size + 3 = (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).size by
        simp,
      byteOrZero_push_eq]
  rw [e0, e1, e2, e3]
  exact uint32_or_le_bytes w

private theorem size_pushWord32 (b : ByteArray) (w : UInt32) :
    (LittleEndian.pushWord32 b w).size = b.size + 4 := by
  unfold LittleEndian.pushWord32
  simp

private theorem size_goldilocks_pushBytes (b : ByteArray) (a : Goldilocks) :
    (a.pushBytes b).size = b.size + 8 := by
  unfold Goldilocks.pushBytes
  simp

private theorem byteOrZero_goldilocks_pushBytes_lt {b : ByteArray} {a : Goldilocks} {i : Nat}
    (h : i < b.size) :
    LittleEndian.byteOrZero (a.pushBytes b) i = LittleEndian.byteOrZero b i := by
  unfold Goldilocks.pushBytes
  rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt (by simp only [byteArray_size_push]; omega),
    byteOrZero_push_lt h]

private theorem word64_pushBytes_lt {b : ByteArray} {a : Goldilocks} {i : Nat}
    (h : i + 7 < b.size) :
    LittleEndian.word64 (a.pushBytes b) i = LittleEndian.word64 b i := by
  unfold LittleEndian.word64
  rw [byteOrZero_goldilocks_pushBytes_lt (by omega),
    byteOrZero_goldilocks_pushBytes_lt (by omega),
    byteOrZero_goldilocks_pushBytes_lt (by omega),
    byteOrZero_goldilocks_pushBytes_lt (by omega),
    byteOrZero_goldilocks_pushBytes_lt (by omega),
    byteOrZero_goldilocks_pushBytes_lt (by omega),
    byteOrZero_goldilocks_pushBytes_lt (by omega),
    byteOrZero_goldilocks_pushBytes_lt (by omega)]

private theorem word64_pushBytes_eq (b : ByteArray) (a : Goldilocks) :
    LittleEndian.word64 (a.pushBytes b) b.size = a.val := by
  unfold LittleEndian.word64 Goldilocks.pushBytes
  set w := a.val
  have h0 : LittleEndian.byteOrZero
      ((((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
        (w >>> 48).toUInt8).push (w >>> 56).toUInt8) b.size = w.toUInt8 := by
    repeat rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega)]
    exact byteOrZero_push_eq b w.toUInt8
  have h1 : LittleEndian.byteOrZero
      ((((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
        (w >>> 48).toUInt8).push (w >>> 56).toUInt8) (b.size + 1) = (w >>> 8).toUInt8 := by
    repeat rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega)]
    rw [show b.size + 1 = (b.push w.toUInt8).size by simp]
    exact byteOrZero_push_eq _ _
  have h2 : LittleEndian.byteOrZero
      ((((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
        (w >>> 48).toUInt8).push (w >>> 56).toUInt8) (b.size + 2) = (w >>> 16).toUInt8 := by
    repeat rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega)]
    rw [show b.size + 2 = ((b.push w.toUInt8).push (w >>> 8).toUInt8).size by simp]
    exact byteOrZero_push_eq _ _
  have h3 : LittleEndian.byteOrZero
      ((((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
        (w >>> 48).toUInt8).push (w >>> 56).toUInt8) (b.size + 3) = (w >>> 24).toUInt8 := by
    repeat rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega)]
    rw [show b.size + 3 = (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).size by
      simp]
    exact byteOrZero_push_eq _ _
  have h4 : LittleEndian.byteOrZero
      ((((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
        (w >>> 48).toUInt8).push (w >>> 56).toUInt8) (b.size + 4) = (w >>> 32).toUInt8 := by
    repeat rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega)]
    rw [show b.size + 4 = ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
      (w >>> 24).toUInt8).size by simp]
    exact byteOrZero_push_eq _ _
  have h5 : LittleEndian.byteOrZero
      ((((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
        (w >>> 48).toUInt8).push (w >>> 56).toUInt8) (b.size + 5) = (w >>> 40).toUInt8 := by
    repeat rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega)]
    rw [show b.size + 5 = (((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
      (w >>> 24).toUInt8).push (w >>> 32).toUInt8).size by simp]
    exact byteOrZero_push_eq _ _
  have h6 : LittleEndian.byteOrZero
      ((((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
        (w >>> 48).toUInt8).push (w >>> 56).toUInt8) (b.size + 6) = (w >>> 48).toUInt8 := by
    repeat rw [byteOrZero_push_lt (by simp only [byteArray_size_push]; omega)]
    rw [show b.size + 6 = ((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
      (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).size by simp]
    exact byteOrZero_push_eq _ _
  have h7 : LittleEndian.byteOrZero
      ((((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
        (w >>> 48).toUInt8).push (w >>> 56).toUInt8) (b.size + 7) = (w >>> 56).toUInt8 := by
    rw [show b.size + 7 = (((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
      (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
      (w >>> 48).toUInt8).size by simp]
    exact byteOrZero_push_eq _ _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact uint64_or_le_bytes w

/-- Reading 8 little-endian bytes from `a.pushBytes ByteArray.empty` recovers `a.val` identically. -/
theorem goldilocks_word64_pushBytes_empty (a : Goldilocks) :
    LittleEndian.word64 (a.pushBytes ByteArray.empty) 0 = a.val :=
  word64_pushBytes_eq ByteArray.empty a

/-- Full byte-encoding roundtrip for `Goldilocks`: `pushBytes` → `word64` → `ofCanonical?`. -/
theorem goldilocks_ofCanonical?_word64_pushBytes (a : Goldilocks) :
    Goldilocks.ofCanonical? (LittleEndian.word64 (a.pushBytes ByteArray.empty) 0) = some a := by
  rw [goldilocks_word64_pushBytes_empty, goldilocks_ofCanonical?_val]

private theorem byteArray_push_inj {b₁ b₂ : ByteArray} {x y : UInt8}
    (h : b₁.push x = b₂.push y) : b₁ = b₂ ∧ x = y := by
  cases b₁ with | mk d₁ =>
  cases b₂ with | mk d₂ =>
  simp only [ByteArray.push, ByteArray.mk.injEq] at h
  have hlist : d₁.toList ++ [x] = d₂.toList ++ [y] := by
    have := congrArg Array.toList h
    simpa [Array.toList_push] using this
  have hl := List.append_inj_left' hlist rfl
  refine ⟨congrArg ByteArray.mk (Array.toList_inj.mp hl), ?_⟩
  exact List.singleton_inj.mp (List.append_inj_right' hlist rfl)

/-- `Goldilocks.pushBytes` is injective in the encoded base-field element. -/
theorem goldilocks_pushBytes_injective {pre : ByteArray} {a b : Goldilocks}
    (h : a.pushBytes pre = b.pushBytes pre) : a = b := by
  unfold Goldilocks.pushBytes at h
  obtain ⟨h, e7⟩ := byteArray_push_inj h
  obtain ⟨h, e6⟩ := byteArray_push_inj h
  obtain ⟨h, e5⟩ := byteArray_push_inj h
  obtain ⟨h, e4⟩ := byteArray_push_inj h
  obtain ⟨h, e3⟩ := byteArray_push_inj h
  obtain ⟨h, e2⟩ := byteArray_push_inj h
  obtain ⟨h, e1⟩ := byteArray_push_inj h
  obtain ⟨_, e0⟩ := byteArray_push_inj h
  exact Goldilocks.ext (uint64_eq_of_le_bytes e0 e1 e2 e3 e4 e5 e6 e7)

/-- `GoldilocksExt3.ofCanonical?` round-trips on every canonical cubic extension element. -/
theorem goldilocksExt3_ofCanonical?_roundtrip (a : GoldilocksExt3) :
    GoldilocksExt3.ofCanonical? a.c0.val a.c1.val a.c2.val = some a := by
  unfold GoldilocksExt3.ofCanonical?
  rw [goldilocks_ofCanonical?_val, goldilocks_ofCanonical?_val, goldilocks_ofCanonical?_val]

/-- Exact characterization of `GoldilocksExt3.ofCanonical? w0 w1 w2 = some a`. -/
theorem goldilocksExt3_ofCanonical?_eq_some_iff (w0 w1 w2 : UInt64) (a : GoldilocksExt3) :
    GoldilocksExt3.ofCanonical? w0 w1 w2 = some a ↔
      a.c0.val = w0 ∧ a.c1.val = w1 ∧ a.c2.val = w2 := by
  unfold GoldilocksExt3.ofCanonical?
  constructor
  · intro h
    cases h0 : Goldilocks.ofCanonical? w0 with
    | none => simp [h0] at h
    | some c0 =>
      cases h1 : Goldilocks.ofCanonical? w1 with
      | none => simp [h0, h1] at h
      | some c1 =>
        cases h2 : Goldilocks.ofCanonical? w2 with
        | none => simp [h0, h1, h2] at h
        | some c2 =>
          simp only [h0, h1, h2, Option.some.injEq] at h
          subst h
          exact ⟨((goldilocks_ofCanonical?_eq_some_iff w0 c0).mp h0).1,
            ((goldilocks_ofCanonical?_eq_some_iff w1 c1).mp h1).1,
            ((goldilocks_ofCanonical?_eq_some_iff w2 c2).mp h2).1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [goldilocks_ofCanonical?_val, goldilocks_ofCanonical?_val, goldilocks_ofCanonical?_val]

/-- Full 24-byte encoding roundtrip for `GoldilocksExt3`: `pushBytes` → `ofBytesAt?`. -/
theorem goldilocksExt3_ofBytesAt?_pushBytes (a : GoldilocksExt3) :
    GoldilocksExt3.ofBytesAt? (a.pushBytes ByteArray.empty) 0 = some a := by
  have hsz : (a.pushBytes ByteArray.empty).size = 24 := by
    unfold GoldilocksExt3.pushBytes
    simp [size_goldilocks_pushBytes]
  have hget : ∀ (bs : ByteArray) (i : Nat), i < bs.size → bs.get! i = LittleEndian.byteOrZero bs i := by
    intro bs i hi
    unfold LittleEndian.byteOrZero
    simp only [hi, ↓reduceDIte]
    cases bs with | mk d =>
    simp [ByteArray.get!, ByteArray.getElem_eq_getElem_data, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  have hword : ∀ (bs : ByteArray) (base : Nat), base + 8 ≤ bs.size →
      ((bs.get! (base + 0)).toUInt64 ||| ((bs.get! (base + 1)).toUInt64 <<< 8) |||
        ((bs.get! (base + 2)).toUInt64 <<< 16) ||| ((bs.get! (base + 3)).toUInt64 <<< 24) |||
        ((bs.get! (base + 4)).toUInt64 <<< 32) ||| ((bs.get! (base + 5)).toUInt64 <<< 40) |||
        ((bs.get! (base + 6)).toUInt64 <<< 48) ||| ((bs.get! (base + 7)).toUInt64 <<< 56)) =
      LittleEndian.word64 bs base := fun bs base hle => by
    unfold LittleEndian.word64
    rw [hget bs (base + 0) (by omega), hget bs (base + 1) (by omega),
      hget bs (base + 2) (by omega), hget bs (base + 3) (by omega),
      hget bs (base + 4) (by omega), hget bs (base + 5) (by omega),
      hget bs (base + 6) (by omega), hget bs (base + 7) (by omega)]
    rfl
  unfold GoldilocksExt3.ofBytesAt?
  simp only [Nat.zero_add, hsz, Nat.le_refl, ↓reduceIte]
  rw [hword _ 0 (by omega), hword _ 8 (by omega), hword _ 16 (by omega)]
  have hw0 : LittleEndian.word64 (a.pushBytes ByteArray.empty) 0 = a.c0.val := by
    unfold GoldilocksExt3.pushBytes
    rw [word64_pushBytes_lt (by simp [size_goldilocks_pushBytes]),
      word64_pushBytes_lt (by simp [size_goldilocks_pushBytes])]
    exact goldilocks_word64_pushBytes_empty a.c0
  have hw1 : LittleEndian.word64 (a.pushBytes ByteArray.empty) 8 = a.c1.val := by
    unfold GoldilocksExt3.pushBytes
    rw [word64_pushBytes_lt (by simp [size_goldilocks_pushBytes]),
      show (8 : Nat) = (a.c0.pushBytes ByteArray.empty).size by simp [size_goldilocks_pushBytes],
      word64_pushBytes_eq]
  have hw2 : LittleEndian.word64 (a.pushBytes ByteArray.empty) 16 = a.c2.val := by
    unfold GoldilocksExt3.pushBytes
    rw [show (16 : Nat) = (a.c1.pushBytes (a.c0.pushBytes ByteArray.empty)).size by
        simp [size_goldilocks_pushBytes],
      word64_pushBytes_eq]
  rw [hw0, hw1, hw2]
  exact goldilocksExt3_ofCanonical?_roundtrip a

/-- `GoldilocksExt3.pushBytes` is injective in the encoded cubic extension element. -/
theorem goldilocksExt3_pushBytes_injective {pre : ByteArray} {a b : GoldilocksExt3}
    (h : a.pushBytes pre = b.pushBytes pre) : a = b := by
  have h1 : a.c2.pushBytes (a.c1.pushBytes (a.c0.pushBytes pre)) =
      b.c2.pushBytes (b.c1.pushBytes (b.c0.pushBytes pre)) := h
  unfold Goldilocks.pushBytes at h1
  obtain ⟨h1, c2_7⟩ := byteArray_push_inj h1
  obtain ⟨h1, c2_6⟩ := byteArray_push_inj h1
  obtain ⟨h1, c2_5⟩ := byteArray_push_inj h1
  obtain ⟨h1, c2_4⟩ := byteArray_push_inj h1
  obtain ⟨h1, c2_3⟩ := byteArray_push_inj h1
  obtain ⟨h1, c2_2⟩ := byteArray_push_inj h1
  obtain ⟨h1, c2_1⟩ := byteArray_push_inj h1
  obtain ⟨h1, c2_0⟩ := byteArray_push_inj h1
  obtain ⟨h1, c1_7⟩ := byteArray_push_inj h1
  obtain ⟨h1, c1_6⟩ := byteArray_push_inj h1
  obtain ⟨h1, c1_5⟩ := byteArray_push_inj h1
  obtain ⟨h1, c1_4⟩ := byteArray_push_inj h1
  obtain ⟨h1, c1_3⟩ := byteArray_push_inj h1
  obtain ⟨h1, c1_2⟩ := byteArray_push_inj h1
  obtain ⟨h1, c1_1⟩ := byteArray_push_inj h1
  obtain ⟨h1, c1_0⟩ := byteArray_push_inj h1
  obtain ⟨h1, c0_7⟩ := byteArray_push_inj h1
  obtain ⟨h1, c0_6⟩ := byteArray_push_inj h1
  obtain ⟨h1, c0_5⟩ := byteArray_push_inj h1
  obtain ⟨h1, c0_4⟩ := byteArray_push_inj h1
  obtain ⟨h1, c0_3⟩ := byteArray_push_inj h1
  obtain ⟨h1, c0_2⟩ := byteArray_push_inj h1
  obtain ⟨h1, c0_1⟩ := byteArray_push_inj h1
  obtain ⟨_, c0_0⟩ := byteArray_push_inj h1
  cases a; cases b
  congr 1
  · exact Goldilocks.ext (uint64_eq_of_le_bytes c0_0 c0_1 c0_2 c0_3 c0_4 c0_5 c0_6 c0_7)
  · exact Goldilocks.ext (uint64_eq_of_le_bytes c1_0 c1_1 c1_2 c1_3 c1_4 c1_5 c1_6 c1_7)
  · exact Goldilocks.ext (uint64_eq_of_le_bytes c2_0 c2_1 c2_2 c2_3 c2_4 c2_5 c2_6 c2_7)

/-- 32-byte digest roundtrip: `Digest.ofBytes? d.toBytes = some d`. -/
theorem digest_ofBytes?_toBytes (d : Digest) :
    Digest.ofBytes? d.toBytes = some d := by
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    have hb0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
    set b0 := ByteArray.emptyWithCapacity 32
    set b1 := LittleEndian.pushWord32 b0 w0
    set b2 := LittleEndian.pushWord32 b1 w1
    set b3 := LittleEndian.pushWord32 b2 w2
    set b4 := LittleEndian.pushWord32 b3 w3
    set b5 := LittleEndian.pushWord32 b4 w4
    set b6 := LittleEndian.pushWord32 b5 w5
    set b7 := LittleEndian.pushWord32 b6 w6
    set b8 := LittleEndian.pushWord32 b7 w7
    have hs1 : b1.size = 4 := by simp [b1, size_pushWord32, hb0]
    have hs2 : b2.size = 8 := by simp [b2, size_pushWord32, hs1]
    have hs3 : b3.size = 12 := by simp [b3, size_pushWord32, hs2]
    have hs4 : b4.size = 16 := by simp [b4, size_pushWord32, hs3]
    have hs5 : b5.size = 20 := by simp [b5, size_pushWord32, hs4]
    have hs6 : b6.size = 24 := by simp [b6, size_pushWord32, hs5]
    have hs7 : b7.size = 28 := by simp [b7, size_pushWord32, hs6]
    have hs8 : b8.size = 32 := by simp [b8, size_pushWord32, hs7]
    have hto : (Digest.mk w0 w1 w2 w3 w4 w5 w6 w7).toBytes = b8 := rfl
    unfold Digest.ofBytes?
    rw [hto, hs8]
    simp only [↓reduceIte, Option.some.injEq, Digest.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show b8 = LittleEndian.pushWord32 b7 w7 from rfl, word32_pushWord32_lt (by omega),
        show b7 = LittleEndian.pushWord32 b6 w6 from rfl, word32_pushWord32_lt (by omega),
        show b6 = LittleEndian.pushWord32 b5 w5 from rfl, word32_pushWord32_lt (by omega),
        show b5 = LittleEndian.pushWord32 b4 w4 from rfl, word32_pushWord32_lt (by omega),
        show b4 = LittleEndian.pushWord32 b3 w3 from rfl, word32_pushWord32_lt (by omega),
        show b3 = LittleEndian.pushWord32 b2 w2 from rfl, word32_pushWord32_lt (by omega),
        show b2 = LittleEndian.pushWord32 b1 w1 from rfl, word32_pushWord32_lt (by omega),
        show b1 = LittleEndian.pushWord32 b0 w0 from rfl, ← hb0, word32_pushWord32_eq]
    · rw [show b8 = LittleEndian.pushWord32 b7 w7 from rfl, word32_pushWord32_lt (by omega),
        show b7 = LittleEndian.pushWord32 b6 w6 from rfl, word32_pushWord32_lt (by omega),
        show b6 = LittleEndian.pushWord32 b5 w5 from rfl, word32_pushWord32_lt (by omega),
        show b5 = LittleEndian.pushWord32 b4 w4 from rfl, word32_pushWord32_lt (by omega),
        show b4 = LittleEndian.pushWord32 b3 w3 from rfl, word32_pushWord32_lt (by omega),
        show b3 = LittleEndian.pushWord32 b2 w2 from rfl, word32_pushWord32_lt (by omega),
        show b2 = LittleEndian.pushWord32 b1 w1 from rfl, ← hs1, word32_pushWord32_eq]
    · rw [show b8 = LittleEndian.pushWord32 b7 w7 from rfl, word32_pushWord32_lt (by omega),
        show b7 = LittleEndian.pushWord32 b6 w6 from rfl, word32_pushWord32_lt (by omega),
        show b6 = LittleEndian.pushWord32 b5 w5 from rfl, word32_pushWord32_lt (by omega),
        show b5 = LittleEndian.pushWord32 b4 w4 from rfl, word32_pushWord32_lt (by omega),
        show b4 = LittleEndian.pushWord32 b3 w3 from rfl, word32_pushWord32_lt (by omega),
        show b3 = LittleEndian.pushWord32 b2 w2 from rfl, ← hs2, word32_pushWord32_eq]
    · rw [show b8 = LittleEndian.pushWord32 b7 w7 from rfl, word32_pushWord32_lt (by omega),
        show b7 = LittleEndian.pushWord32 b6 w6 from rfl, word32_pushWord32_lt (by omega),
        show b6 = LittleEndian.pushWord32 b5 w5 from rfl, word32_pushWord32_lt (by omega),
        show b5 = LittleEndian.pushWord32 b4 w4 from rfl, word32_pushWord32_lt (by omega),
        show b4 = LittleEndian.pushWord32 b3 w3 from rfl, ← hs3, word32_pushWord32_eq]
    · rw [show b8 = LittleEndian.pushWord32 b7 w7 from rfl, word32_pushWord32_lt (by omega),
        show b7 = LittleEndian.pushWord32 b6 w6 from rfl, word32_pushWord32_lt (by omega),
        show b6 = LittleEndian.pushWord32 b5 w5 from rfl, word32_pushWord32_lt (by omega),
        show b5 = LittleEndian.pushWord32 b4 w4 from rfl, ← hs4, word32_pushWord32_eq]
    · rw [show b8 = LittleEndian.pushWord32 b7 w7 from rfl, word32_pushWord32_lt (by omega),
        show b7 = LittleEndian.pushWord32 b6 w6 from rfl, word32_pushWord32_lt (by omega),
        show b6 = LittleEndian.pushWord32 b5 w5 from rfl, ← hs5, word32_pushWord32_eq]
    · rw [show b8 = LittleEndian.pushWord32 b7 w7 from rfl, word32_pushWord32_lt (by omega),
        show b7 = LittleEndian.pushWord32 b6 w6 from rfl, ← hs6, word32_pushWord32_eq]
    · rw [show b8 = LittleEndian.pushWord32 b7 w7 from rfl, ← hs7, word32_pushWord32_eq]

/-- 32-byte digest encoding injectivity (`Cryptix.CertiFRI.P3.DomainSep.digest_toBytes_injective`). -/
theorem digest_toBytes_injective {d₁ d₂ : Digest} (h : d₁.toBytes = d₂.toBytes) : d₁ = d₂ :=
  Cryptix.CertiFRI.P3.DomainSep.digest_toBytes_injective h

end ByteEncoding

/-! ## 2. `ChallengerState` Refinement to `challenger3V6Batch` & `SpongeCommitted` -/

section ChallengerRefinement

theorem sampleByte_exhausted (hash : ByteArray → ByteArray) (s : ChallengerState) :
    (ChallengerState.sampleByte hash s).2.exhausted = false →
      s.exhausted = false ∨ s.output = [] := by
  unfold ChallengerState.sampleByte
  cases ho : s.output with
  | nil => intro _; exact Or.inr rfl
  | cons b tl => intro h; exact Or.inl h

theorem sampleByte_preserves_not_exhausted (hash : ByteArray → ByteArray) {s : ChallengerState}
    (hs : s.exhausted = false) :
    (ChallengerState.sampleByte hash s).2.exhausted = false := by
  unfold ChallengerState.sampleByte
  cases ho : s.output with
  | nil =>
    dsimp only
    generalize hash s.input = dig
    cases dig.toList.reverse <;> rfl
  | cons b tl => exact hs

theorem sampleBytes_preserves_not_exhausted (hash : ByteArray → ByteArray) :
    ∀ (count : Nat) (_shift _acc : UInt64) {_s : ChallengerState},
      _s.exhausted = false → (ChallengerState.sampleBytes hash count _shift _acc _s).2.exhausted = false
  | 0, _, _, _, hs => hs
  | count + 1, _, _, _, hs =>
    sampleBytes_preserves_not_exhausted hash count _ _ (sampleByte_preserves_not_exhausted hash hs)

theorem sampleWord_preserves_not_exhausted (hash : ByteArray → ByteArray) {s : ChallengerState}
    (hs : s.exhausted = false) :
    (ChallengerState.sampleWord hash s).2.exhausted = false :=
  sampleBytes_preserves_not_exhausted hash 8 0 0 hs

theorem observeBytes_preserves_not_exhausted {s : ChallengerState} (bytes : ByteArray)
    (hs : s.exhausted = false) : (s.observeBytes bytes).exhausted = false := hs

theorem observe3_preserves_not_exhausted {s : ChallengerState}
    (o : Observation Goldilocks GoldilocksExt3 Digest) (hs : s.exhausted = false) :
    (s.observe3 o).exhausted = false := by
  cases o <;> exact hs

theorem observeNat_preserves_not_exhausted {s : ChallengerState} (n : Nat)
    (hs : s.exhausted = false) : (observeNat s n).exhausted = false := hs

theorem observeAll_preserves_not_exhausted {s : ChallengerState}
    (obs : List (Observation Goldilocks GoldilocksExt3 Digest)) (hs : s.exhausted = false) :
    (challenger3V6Batch.observeAll s obs).exhausted = false := by
  induction obs generalizing s with
  | nil => exact hs
  | cons o os ih => exact ih (observe3_preserves_not_exhausted o hs)

/-- Fail-closed `sampleBaseStrict` agrees identically with `ChallengerState.sampleBaseWith`
on every non-exhausted state and preserves `exhausted = false`. -/
theorem sampleBaseStrict_refines_sampleBaseWith :
    ∀ (fuel : Nat) {s s' : ChallengerState} {a : F},
      s.exhausted = false →
      sampleBaseStrict fuel s = some (a, s') →
      ChallengerState.sampleBaseWith (blake3Transcript .v6Batch) fuel s = some (a, s') ∧
        s'.exhausted = false
  | 0, _, _, _, _, h => by simp [sampleBaseStrict] at h
  | fuel + 1, s, s', a, hs, h => by
    unfold sampleBaseStrict at h
    unfold ChallengerState.sampleBaseWith
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have hw := sampleWord_preserves_not_exhausted (blake3Transcript .v6Batch) hs
    cases hc : Goldilocks.ofCanonical? (ChallengerState.sampleWord (blake3Transcript .v6Batch) s).1 with
    | some v =>
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨rfl, rfl⟩, hw⟩
    | none =>
      simp only [hc] at h ⊢
      exact sampleBaseStrict_refines_sampleBaseWith fuel hw h

/-- Fail-closed `sampleExtStrict` agrees identically with `challenger3V6Batch.sampleExt`
on every non-exhausted state and preserves `exhausted = false`. -/
theorem sampleExtStrict_refines_challenger3V6Batch {s s' : ChallengerState} {e : EF}
    (hs : s.exhausted = false) (h : sampleExtStrict s = some (e, s')) :
    challenger3V6Batch.sampleExt s = (e, s') ∧ s'.exhausted = false := by
  unfold sampleExtStrict at h
  cases h0 : sampleBaseStrict ChallengerState.rejectionFuel s with
  | none => simp [h0] at h
  | some p0 =>
    obtain ⟨c0, s1⟩ := p0
    obtain ⟨hb0, hs1⟩ := sampleBaseStrict_refines_sampleBaseWith _ hs h0
    simp [h0] at h
    cases h1 : sampleBaseStrict ChallengerState.rejectionFuel s1 with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨c1, s2⟩ := p1
      obtain ⟨hb1, hs2⟩ := sampleBaseStrict_refines_sampleBaseWith _ hs1 h1
      simp [h1] at h
      cases h2 : sampleBaseStrict ChallengerState.rejectionFuel s2 with
      | none => simp [h2] at h
      | some p2 =>
        obtain ⟨c2, s3⟩ := p2
        obtain ⟨hb2, hs3⟩ := sampleBaseStrict_refines_sampleBaseWith _ hs2 h2
        simp [h2] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, hs3⟩
        change ChallengerState.sampleExt3 (blake3Transcript .v6Batch) s = (⟨c0, c1, c2⟩, s3)
        unfold ChallengerState.sampleExt3 ChallengerState.sampleExt3? ChallengerState.sampleBase
        simp only [hb0, hb1, hb2]

/-- `sampleExtManyStrict` agrees identically with `Cryptix.CertiFRI.Fri.sampleExtMany challenger3V6Batch`. -/
theorem sampleExtManyStrict_refines_sampleExtMany :
    ∀ (n : Nat) {s s' : ChallengerState} {arr : Array EF},
      s.exhausted = false →
      sampleExtManyStrict n s = some (arr, s') →
      Cryptix.CertiFRI.Fri.sampleExtMany challenger3V6Batch n s = (arr.toList, s') ∧ s'.exhausted = false
  | 0, s, s', arr, hs, h => by
    simp only [sampleExtManyStrict, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hs⟩
  | n + 1, s, s', arr, hs, h => by
    unfold sampleExtManyStrict at h
    cases h1 : sampleExtStrict s with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨r, s1⟩ := p1
      obtain ⟨he1, hs1⟩ := sampleExtStrict_refines_challenger3V6Batch hs h1
      simp [h1] at h
      cases h2 : sampleExtManyStrict n s1 with
      | none => simp [h2] at h
      | some p2 =>
        obtain ⟨rs, s2⟩ := p2
        obtain ⟨he2, hs2⟩ := sampleExtManyStrict_refines_sampleExtMany n hs1 h2
        simp [h2] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, hs2⟩
        unfold Cryptix.CertiFRI.Fri.sampleExtMany
        simp only [he1, he2, Array.toList_append, List.cons_append, List.nil_append]

/-- `checkPowWitnessStrict` strictly refines `challenger3V6Batch.checkWitness` and preserves
`exhausted = false`. -/
theorem checkPowWitnessStrict_refines_checkWitness (st : ChallengerState) (bits : Nat) (wit : F) :
    (checkPowWitnessStrict st bits wit).2 = (challenger3V6Batch.checkWitness st bits wit).2 ∧
    ((checkPowWitnessStrict st bits wit).1 = true →
      (challenger3V6Batch.checkWitness st bits wit).1 = true) ∧
    (st.exhausted = false → (challenger3V6Batch.checkWitness st bits wit).2.exhausted = false) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    unfold checkPowWitnessStrict at h
    exact (Bool.and_eq_true _ _ |>.mp h).1
  · intro hs
    unfold Challenger.checkWitness
    have hok : challenger3V6Batch.ok st = true := by
      show (!st.exhausted) = true
      simp [hs]
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact hs
    · exact sampleWord_preserves_not_exhausted (blake3Transcript .v6Batch)
        (observe3_preserves_not_exhausted (.base wit) hs)

/-- **Exact Protocol `v6` Batch Preamble Initial Challenger State (`v6BatchInit`):**
Captures the exact prefix absorbed by `Ix.Cert.MultiStark.Transcript` BEFORE
`Cryptix.CertiFRI.Stark.batchFirstMessage`:
`"multi-stark/v6"` + `[3, 2, 0, 1]` + 7 `StarkParams` limbs + `[3, 2]` +
`computeVkDigest sys.circuits`. -/
def v6BatchInit (sys : StarkSystem) : ChallengerState :=
  let s := initialChallenger sys.params
  let s := observeNat s 3
  let s := observeNat s 2
  s.observe3 (.digest (computeVkDigest sys.circuits))

theorem v6BatchInit_not_exhausted (sys : StarkSystem) :
    (v6BatchInit sys).exhausted = false := rfl

theorem v6BatchInit_output_empty (sys : StarkSystem) :
    (v6BatchInit sys).output = [] := rfl

/-- `v6BatchInit` binds `computeVkDigest sys.circuits` injectively into the initial sponge input
buffer for any fixed `StarkParams`. -/
theorem v6BatchInit_injective_vkDigest {sys₁ sys₂ : StarkSystem}
    (hp : sys₁.params = sys₂.params)
    (h : v6BatchInit sys₁ = v6BatchInit sys₂) :
    computeVkDigest sys₁.circuits = computeVkDigest sys₂.circuits := by
  have hin : (v6BatchInit sys₁).input = (v6BatchInit sys₂).input := congrArg ChallengerState.input h
  unfold v6BatchInit at hin
  dsimp only at hin
  rw [hp] at hin
  generalize (observeNat (observeNat (initialChallenger sys₂.params) 3) 2) = preState at hin
  simp only [ChallengerState.observe3, ChallengerState.observeBytes] at hin
  have hbytes : (computeVkDigest sys₁.circuits).toBytes = (computeVkDigest sys₂.circuits).toBytes := by
    have hdata : (preState.input ++ (computeVkDigest sys₁.circuits).toBytes).data.toList =
      (preState.input ++ (computeVkDigest sys₂.circuits).toBytes).data.toList :=
      congrArg (fun ba => ba.data.toList) hin
    simp only [ByteArray.data_append, Array.toList_append] at hdata
    have htail := List.append_cancel_left hdata
    cases h1 : (computeVkDigest sys₁.circuits).toBytes
    cases h2 : (computeVkDigest sys₂.circuits).toBytes
    rw [h1, h2] at htail
    exact congrArg ByteArray.mk (Array.toList_inj.mp htail)
  exact digest_toBytes_injective hbytes

/-- **Incremental Sponge Transition & Domain Separation (`challengerState_sponge_step`):**
When `output = []`, `ChallengerState.sampleByte (blake3Transcript .v6Batch)` evaluates the
domain-separated BLAKE3 `derive_key("multi-stark/v6/transcript/batch")` hash on `s.input`,
chains the resulting 32-byte digest into the next sponge state `input := digest` (matching
`Cryptix.CertiFRI.Oracle.SpongeCommitted`), and its keyed compression domain is provably disjoint from
both `v6` Merkle leaf hashing and `v6` Merkle 2-to-1 node compression. -/
theorem challengerState_sponge_step (s : ChallengerState) (ho : s.output = []) :
    (ChallengerState.sampleByte (blake3Transcript .v6Batch) s).2.input =
      (Blake3.deriveKeyWithKey v6TranscriptBatchKey s.input).toBytes ∧
    (∀ payload, DomainSep.v6Batch.leafInput payload ≠ DomainSep.v6Batch.transcriptInput s.input) ∧
    (∀ l r, DomainSep.v6Batch.nodeInput l r ≠ DomainSep.v6Batch.transcriptInput s.input) := by
  refine ⟨?_, fun payload => DomainSep.v6Batch.leafInput_ne_transcriptInput payload s.input,
    fun l r => DomainSep.v6Batch.nodeInput_ne_transcriptInput l r s.input⟩
  unfold ChallengerState.sampleByte blake3Transcript
  rw [ho]
  dsimp only
  have hk : DomainSep.v6Batch.transcriptKey = v6TranscriptBatchKey := rfl
  rw [hk]
  generalize (Blake3.deriveKeyWithKey v6TranscriptBatchKey s.input).toBytes = dig
  cases dig.toList.reverse <;> rfl

end ChallengerRefinement

/-! ## 3. Structural Translation `toCertiFri` & Core Algebraic Bridges -/

section Translation

def ColSource.toCertiFri : ColSource → Cryptix.CertiFRI.Stark.Source
  | .preprocessed => .preprocessed
  | .main => .main
  | .stage2 => .stage2

def RowOffset.toBool : RowOffset → Bool
  | .current => false
  | .next => true

def GraphNode.toCertiFri : GraphNode → Cryptix.CertiFRI.Stark.Node F
  | .const v => .const v
  | .var src off col => .var ⟨src.toCertiFri, off.toBool, col⟩
  | .publicInput idx => .pub idx
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

def CompiledLookup.toCertiFri (lk : CompiledLookup) : Cryptix.CertiFRI.Stark.Lookup :=
  ⟨lk.multiplicity, lk.args⟩

def SysCircuit.toCertiFri (c : SysCircuit) : Cryptix.CertiFRI.Stark.Circuit F where
  graph := {
    nodes := c.nodes.map GraphNode.toCertiFri
    zeros := c.zeros
    lookups := c.lookups.map CompiledLookup.toCertiFri
  }
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  stage2Width := c.stage2Width
  lookupGroupSize := max 1 c.lookupGroupSize
  constraintCount := c.constraintCount
  maxConstraintDegree := c.maxConstraintDegree

def StarkSystem.toCertiFri (sys : StarkSystem) : Cryptix.CertiFRI.Stark.System F D where
  circuits := sys.circuits.map SysCircuit.toCertiFri
  preprocessedCommit := sys.preprocessedCommit.bind fun cap => cap[0]?
  preprocessedIndices := sys.preprocessedIndices
  fri := sys.params.toFriParams
  maxLogDegree := 32

def ShardHeader.toCertiFri (h : ShardHeader) : Cryptix.CertiFRI.Stark.ShardHeader F D where
  active := h.active
  stage1Commit := h.stage1Trace.getD 0 default
  logDegrees := h.logDegrees
  claims := h.claims

def BatchMessage.toCertiFri (m : BatchMessage) : Cryptix.CertiFRI.Stark.BatchMessage F where
  args := m.args
  multiplicity := m.multiplicity

def BatchPreamble.toCertiFri (p : BatchPreamble) : Cryptix.CertiFRI.Stark.BatchPreamble F D where
  headers := p.headers.map ShardHeader.toCertiFri
  messages := p.messages.map BatchMessage.toCertiFri

def ShardProof.toCertiFri (p : ShardProof) :
    Cryptix.CertiFRI.Stark.Proof F EF D (PrunedPaths D) (PrunedPaths D) where
  active := p.active
  stage1Commit := p.commitments.stage1Trace.getD 0 default
  stage2Commit := p.commitments.stage2Trace.getD 0 default
  quotientCommit := p.commitments.quotientChunks.getD 0 default
  intermediateAccumulators := p.intermediateAccumulators
  logDegrees := p.logDegrees
  quotientOpened := p.quotientOpenedValues
  preprocessedOpened := p.preprocessedOpenedValues.getD #[]
  stage1Opened := p.stage1OpenedValues
  stage2Opened := p.stage2OpenedValues
  openingProof := p.openingProof

def BatchProof.toCertiFri (b : BatchProof) :
    Cryptix.CertiFRI.Stark.BatchProof F EF D (PrunedPaths D) (PrunedPaths D) where
  preamble := b.preamble.toCertiFri
  proofs := b.proofs.map ShardProof.toCertiFri

private theorem nextPowerOfTwo_eq_shift (n : Nat) :
    n.nextPowerOfTwo = if n ≤ 1 then 1 else 1 <<< (Nat.log2 (n - 1) + 1) := by
  by_cases h1 : n ≤ 1
  · simp only [h1, ↓reduceIte]
    have hle : n.nextPowerOfTwo ≤ 1 := Nat.nextPowerOfTwo_le h1 ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo n
    have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  · simp only [h1, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
    have hpos : n - 1 ≠ 0 := by omega
    have hlo : 2 ^ Nat.log2 (n - 1) ≤ n - 1 := Nat.log2_self_le hpos
    have hhi : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := Nat.lt_log2_self
    have hle1 : n.nextPowerOfTwo ≤ 2 ^ (Nat.log2 (n - 1) + 1) :=
      Nat.nextPowerOfTwo_le (by omega) ⟨Nat.log2 (n - 1) + 1, rfl⟩
    obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo n
    have hge_n : n ≤ 2 ^ k := hk ▸ Nat.le_nextPowerOfTwo n
    have hge1 : 2 ^ (Nat.log2 (n - 1) + 1) ≤ 2 ^ k := by
      by_contra hlt
      have hkle : k ≤ Nat.log2 (n - 1) := by
        have : k < Nat.log2 (n - 1) + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega)
        omega
      have h2k : 2 ^ k ≤ 2 ^ Nat.log2 (n - 1) := Nat.pow_le_pow_right (by omega) hkle
      omega
    omega

/-- `SysCircuit.toCertiFri` preserves `quotientDegree` identically for all `maxConstraintDegree`. -/
theorem sysCircuit_toCertiFri_quotientDegree (c : SysCircuit) :
    c.toCertiFri.quotientDegree = c.quotientDegree :=
  nextPowerOfTwo_eq_shift (max c.maxConstraintDegree 2 - 1)

theorem goldilocks_toZMod_injective {a b : F}
    (h : Goldilocks.toZMod a = Goldilocks.toZMod b) : a = b := by
  have ha : a.toNat < Goldilocks.order := a.toNat_lt_order
  have hb : b.toNat < Goldilocks.order := b.toNat_lt_order
  have hval : a.toNat = b.toNat := by
    rw [← ZMod.val_natCast_of_lt ha, ← ZMod.val_natCast_of_lt hb]
    exact congrArg ZMod.val h
  exact Goldilocks.ext (UInt64.toNat_inj.mp hval)

private theorem goldilocks_toZMod_fieldOfNatBits :
    ∀ (bits n : Nat),
      Goldilocks.toZMod (Cryptix.CertiFRI.fieldOfNatBits bits n : Goldilocks) = ((n % 2 ^ bits : Nat) : GoldilocksField)
  | 0, n => by
    simp [Cryptix.CertiFRI.fieldOfNatBits, Goldilocks.toZMod_zero, Nat.mod_one]
  | bits + 1, n => by
    unfold Cryptix.CertiFRI.fieldOfNatBits
    have ih := goldilocks_toZMod_fieldOfNatBits bits (n / 2)
    have hdiv : n % 2 ^ (bits + 1) = 2 * ((n / 2) % 2 ^ bits) + n % 2 := by
      have hq := Nat.div_add_mod n 2
      have hq2 := Nat.div_add_mod (n / 2) (2 ^ bits)
      have hmod : n % (2 * 2 ^ bits) = 2 * ((n / 2) % 2 ^ bits) + n % 2 := by
        have hlt : 2 * ((n / 2) % 2 ^ bits) + n % 2 < 2 * 2 ^ bits := by
          have := Nat.mod_lt (n / 2) (Nat.two_pow_pos bits)
          have := Nat.mod_lt n (by decide : 0 < 2)
          omega
        have heq : n = 2 * 2 ^ bits * ((n / 2) / 2 ^ bits) + (2 * ((n / 2) % 2 ^ bits) + n % 2) := by
          calc n = 2 * (n / 2) + n % 2 := hq.symm
            _ = 2 * (2 ^ bits * ((n / 2) / 2 ^ bits) + (n / 2) % 2 ^ bits) + n % 2 := by rw [hq2]
            _ = 2 * 2 ^ bits * ((n / 2) / 2 ^ bits) + (2 * ((n / 2) % 2 ^ bits) + n % 2) := by ring
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rwa [Nat.pow_succ']
    by_cases hpar : n % 2 = 0
    · simp only [hpar, ↓reduceIte]
      change Goldilocks.toZMod ((Cryptix.CertiFRI.fieldOfNatBits bits (n / 2) : Goldilocks) +
        (Cryptix.CertiFRI.fieldOfNatBits bits (n / 2) : Goldilocks)) = _
      rw [Goldilocks.toZMod_add, ih, hdiv, hpar, Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · simp only [hpar, ↓reduceIte]
      have h1 : n % 2 = 1 := by omega
      change Goldilocks.toZMod (((Cryptix.CertiFRI.fieldOfNatBits bits (n / 2) : Goldilocks) +
        (Cryptix.CertiFRI.fieldOfNatBits bits (n / 2) : Goldilocks)) + 1) = _
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, ih, Goldilocks.toZMod_one, hdiv, h1,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring

/-- Goldilocks executable `fieldOfNat n` equals `Goldilocks.ofNat n` for every `n : Nat`. -/
theorem goldilocks_fieldOfNat_eq_ofNat (n : Nat) :
    (Cryptix.CertiFRI.fieldOfNat n : Goldilocks) = Goldilocks.ofNat n := by
  have h1 : Goldilocks.toZMod (Cryptix.CertiFRI.fieldOfNat n : Goldilocks) = (n : GoldilocksField) := by
    unfold Cryptix.CertiFRI.fieldOfNat
    rw [goldilocks_toZMod_fieldOfNatBits]
    have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    rw [Nat.mod_eq_of_lt hlt]
  have h2 : Goldilocks.toZMod (Goldilocks.ofNat n) = (n : GoldilocksField) := by
    unfold Goldilocks.ofNat
    have hU : UInt64.size = 2 ^ 64 := rfl
    have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
    have hP : (0xFFFFFFFF00000001 : UInt64).toNat = 0xFFFFFFFF00000001 := rfl
    have hmod : n % Goldilocks.order < Goldilocks.order :=
      Nat.mod_lt n (by omega)
    have hmodU : n % Goldilocks.order < UInt64.size := by omega
    have htoNat : (n % Goldilocks.order).toUInt64.toNat = n % Goldilocks.order :=
      UInt64.toNat_ofNat_of_lt hmodU
    have hlt64 : (n % Goldilocks.order).toUInt64 < (0xFFFFFFFF00000001 : UInt64) := by
      rw [UInt64.lt_iff_toNat_lt, htoNat, hP]
      omega
    unfold Goldilocks.ofUInt64
    simp only [hlt64, ↓reduceDIte, Goldilocks.toZMod, htoNat]
    exact ZMod.natCast_mod n Goldilocks.order
  exact goldilocks_toZMod_injective (h1.trans h2.symm)

theorem goldilocksExt3_toModel_injective {a b : EF}
    (h : GoldilocksExt3.toModel a = GoldilocksExt3.toModel b) : a = b := by
  have h0 : Goldilocks.toZMod a.c0 = Goldilocks.toZMod b.c0 := congrArg Fp3Model.c0 h
  have h1 : Goldilocks.toZMod a.c1 = Goldilocks.toZMod b.c1 := congrArg Fp3Model.c1 h
  have h2 : Goldilocks.toZMod a.c2 = Goldilocks.toZMod b.c2 := congrArg Fp3Model.c2 h
  cases a; cases b
  congr 1
  · exact goldilocks_toZMod_injective h0
  · exact goldilocks_toZMod_injective h1
  · exact goldilocks_toZMod_injective h2

theorem goldilocksExt3_add_comm (a b : EF) : a.add b = b.add a :=
  goldilocksExt3_toModel_injective (by
    show GoldilocksExt3.toModel (a + b) = GoldilocksExt3.toModel (b + a)
    rw [GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_add, add_comm])

theorem goldilocksExt3_mul_comm (a b : EF) : a.mul b = b.mul a :=
  goldilocksExt3_toModel_injective (by
    show GoldilocksExt3.toModel (a * b) = GoldilocksExt3.toModel (b * a)
    rw [GoldilocksExt3.toModel_mul, GoldilocksExt3.toModel_mul, mul_comm])

/-- `fingerprintVals` equals `Cryptix.CertiFRI.Stark.fingerprint` identically on `GoldilocksExt3`. -/
theorem fingerprintVals_eq_certifri (gamma : EF) (args : Array F) :
    fingerprintVals gamma args = Cryptix.CertiFRI.Stark.fingerprint gamma args := by
  unfold fingerprintVals Cryptix.CertiFRI.Stark.fingerprint
  rw [← Array.foldr_toList, ← Array.foldr_toList]
  have hgo : ∀ l : List F,
      l.foldr (fun v acc => (GoldilocksExt3.embed v).add (gamma.mul acc)) GoldilocksExt3.zero =
      l.foldr (fun a acc => acc * gamma + ExtensionOps.embed a) (0 : EF) := by
    intro l
    induction l with
    | nil => simp only [List.foldr_nil]; rfl
    | cons a rest ih =>
      rw [List.foldr_cons, List.foldr_cons, ih]
      change (GoldilocksExt3.embed a).add (gamma.mul _) =
        ((List.foldr (fun a acc => acc * gamma + ExtensionOps.embed a) (0 : EF) rest).mul gamma).add
          (GoldilocksExt3.embed a)
      rw [goldilocksExt3_add_comm, goldilocksExt3_mul_comm]
  exact hgo args.toList

private theorem foldlM_messagesAccumulator_eq (beta gamma : EF)
    (l : List BatchMessage) (acc res : EF)
    (h : l.foldlM (m := Option) (init := acc) (fun acc m =>
      let denom := beta.add (fingerprintVals gamma m.args)
      if denom == GoldilocksExt3.zero then none
      else some (acc.add ((GoldilocksExt3.embed m.multiplicity).mul denom.inv))) = some res) :
    l.foldl (fun (st : Bool × EF) m =>
      let denominator := beta + Cryptix.CertiFRI.Stark.fingerprint gamma m.args
      (st.1 && !(denominator == 0), st.2 + denominator⁻¹ * ExtensionOps.embed m.multiplicity))
      (true, acc) = (true, res) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | cons m ms ih =>
    rw [List.foldlM_cons] at h
    dsimp only at h
    have hfp := fingerprintVals_eq_certifri gamma m.args
    cases hz : (beta.add (fingerprintVals gamma m.args) == GoldilocksExt3.zero) with
    | true =>
      rw [hz] at h
      change none = some res at h
      cases h
    | false =>
      rw [hz] at h
      change List.foldlM (m := Option) _ (acc.add ((GoldilocksExt3.embed m.multiplicity).mul
        (beta.add (fingerprintVals gamma m.args)).inv)) ms = some res at h
      have hnz : (beta + Cryptix.CertiFRI.Stark.fingerprint gamma m.args == 0) = false := by
        rw [← hfp]; exact hz
      have hmul : (beta + Cryptix.CertiFRI.Stark.fingerprint gamma m.args)⁻¹ *
          ExtensionOps.embed m.multiplicity =
          (GoldilocksExt3.embed m.multiplicity).mul
            (beta.add (fingerprintVals gamma m.args)).inv := by
        rw [← hfp]
        exact goldilocksExt3_mul_comm _ _
      rw [List.foldl_cons]
      dsimp only
      rw [hnz]
      simp only [Bool.not_false, Bool.and_true]
      rw [hmul]
      exact ih _ h

/-- `messagesAccumulator?` refines `Cryptix.CertiFRI.Stark.messagesAccumulator`. -/
theorem messagesAccumulator?_refines (beta gamma : EF) (messages : Array BatchMessage) {res : EF}
    (h : messagesAccumulator? beta gamma messages = some res) :
    Cryptix.CertiFRI.Stark.messagesAccumulator beta gamma
      (messages.toList.map fun m => (m.args, m.multiplicity)) = (true, res) := by
  unfold messagesAccumulator? at h
  rw [← Array.foldlM_toList] at h
  unfold Cryptix.CertiFRI.Stark.messagesAccumulator
  rw [List.foldl_map]
  have h' : messages.toList.foldlM (m := Option) (init := GoldilocksExt3.zero) (fun acc m =>
      let denom := beta.add (fingerprintVals gamma m.args)
      if denom == GoldilocksExt3.zero then none
      else some (acc.add ((GoldilocksExt3.embed m.multiplicity).mul denom.inv))) = some res := by
    convert h using 2
    funext acc m
    dsimp only
    cases (beta.add (fingerprintVals gamma m.args) == GoldilocksExt3.zero) <;> rfl
  exact foldlM_messagesAccumulator_eq beta gamma messages.toList GoldilocksExt3.zero res h'

private theorem foldlM_claimsAccumulator_eq (beta gamma : EF)
    (l : List (Array F)) (acc res : EF)
    (h : l.foldlM (m := Option) (init := acc) (fun acc c =>
      let denom := beta.add (fingerprintVals gamma c)
      if denom == GoldilocksExt3.zero then none
      else some (acc.add denom.inv)) = some res) :
    l.foldl (fun (st : Bool × EF) claim =>
      let denominator := beta + Cryptix.CertiFRI.Stark.fingerprint gamma claim
      (st.1 && !(denominator == 0), st.2 + denominator⁻¹ * ExtensionOps.embed (1 : F)))
      (true, acc) = (true, res) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | cons c cs ih =>
    rw [List.foldlM_cons] at h
    dsimp only at h
    have hfp := fingerprintVals_eq_certifri gamma c
    cases hz : (beta.add (fingerprintVals gamma c) == GoldilocksExt3.zero) with
    | true =>
      rw [hz] at h
      change none = some res at h
      cases h
    | false =>
      rw [hz] at h
      change List.foldlM (m := Option) _ (acc.add (beta.add (fingerprintVals gamma c)).inv) cs =
        some res at h
      have hnz : (beta + Cryptix.CertiFRI.Stark.fingerprint gamma c == 0) = false := by
        rw [← hfp]; exact hz
      have hone : (beta + Cryptix.CertiFRI.Stark.fingerprint gamma c)⁻¹ * ExtensionOps.embed (1 : F) =
          (beta.add (fingerprintVals gamma c)).inv := by
        apply goldilocksExt3_toModel_injective
        rw [← hfp]
        show GoldilocksExt3.toModel ((beta.add (fingerprintVals gamma c)).inv * (1 : EF)) =
          GoldilocksExt3.toModel (beta.add (fingerprintVals gamma c)).inv
        rw [GoldilocksExt3.toModel_mul, GoldilocksExt3.toModel_one, mul_one]
      rw [List.foldl_cons]
      dsimp only
      rw [hnz]
      simp only [Bool.not_false, Bool.and_true]
      rw [hone]
      exact ih _ h

/-- `claimsAccumulator?` refines `Cryptix.CertiFRI.Stark.claimsAccumulator`. -/
theorem claimsAccumulator?_refines (beta gamma : EF) (claims : Array (Array F)) {res : EF}
    (h : claimsAccumulator? beta gamma claims = some res) :
    Cryptix.CertiFRI.Stark.claimsAccumulator beta gamma claims = (true, res) := by
  unfold claimsAccumulator? at h
  rw [← Array.foldlM_toList] at h
  unfold Cryptix.CertiFRI.Stark.claimsAccumulator Cryptix.CertiFRI.Stark.messagesAccumulator
  rw [List.foldl_map]
  have h' : claims.toList.foldlM (m := Option) (init := GoldilocksExt3.zero) (fun acc c =>
      let denom := beta.add (fingerprintVals gamma c)
      if denom == GoldilocksExt3.zero then none
      else some (acc.add denom.inv)) = some res := by
    convert h using 2
    funext acc c
    dsimp only
    cases (beta.add (fingerprintVals gamma c) == GoldilocksExt3.zero) <;> rfl
  exact foldlM_claimsAccumulator_eq beta gamma claims.toList GoldilocksExt3.zero res h'

private theorem efPow2_toModel (k : Nat) (x : EF) :
    GoldilocksExt3.toModel (efPow2 x k) = (GoldilocksExt3.toModel x) ^ (2 ^ k) := by
  induction k generalizing x with
  | zero =>
    have h0 : efPow2 x 0 = x := by unfold efPow2; rfl
    rw [h0, Nat.pow_zero, pow_one]
  | succ k ih =>
    have hstep : efPow2 x (k + 1) = efPow2 (x.mul x) k := by
      conv_lhs => unfold efPow2
    rw [hstep, ih (x.mul x)]
    have hm : GoldilocksExt3.toModel (x.mul x) = GoldilocksExt3.toModel x * GoldilocksExt3.toModel x :=
      GoldilocksExt3.toModel_mul x x
    rw [hm]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2, pow_mul, sq]

private theorem fieldPowTwo_toModel (k : Nat) (x : EF) :
    GoldilocksExt3.toModel (Cryptix.CertiFRI.fieldPowTwo x k) = (GoldilocksExt3.toModel x) ^ (2 ^ k) := by
  induction k with
  | zero =>
    change GoldilocksExt3.toModel x = (GoldilocksExt3.toModel x) ^ 1
    exact (pow_one _).symm
  | succ k ih =>
    change GoldilocksExt3.toModel (Cryptix.CertiFRI.fieldPowTwo x k * Cryptix.CertiFRI.fieldPowTwo x k) = _
    rw [GoldilocksExt3.toModel_mul, ih]
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    rw [h2, pow_mul, sq]

/-- `efPow2 zeta k` equals `Cryptix.CertiFRI.fieldPowTwo zeta k` for every `k : Nat`. -/
theorem efPow2_eq_fieldPowTwo (k : Nat) (x : EF) :
    efPow2 x k = Cryptix.CertiFRI.fieldPowTwo x k :=
  goldilocksExt3_toModel_injective ((efPow2_toModel k x).trans (fieldPowTwo_toModel k x).symm)

/-- `activeCircuitIndices active` has exact list `Cryptix.CertiFRI.Stark.activeIndices active`. -/
theorem activeCircuitIndices_toList (active : Array Bool) :
    (activeCircuitIndices active).toList = Cryptix.CertiFRI.Stark.activeIndices active := by
  unfold activeCircuitIndices Cryptix.CertiFRI.Stark.activeIndices
  change (Id.run (forIn [:active.size] (#[] : Array Nat) fun i out =>
    if active[i]?.getD false then pure (.yield (out.push i)) else pure (.yield out))).toList = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg : ([:active.size]).start = 0 ∧ ([:active.size]).size = active.size ∧
      ([:active.size]).step = 1 := ⟨rfl, by simp [Std.Legacy.Range.size], rfl⟩
  rw [hrg.1, hrg.2.1, hrg.2.2, ← List.range_eq_range']
  have hgo : ∀ (l : List Nat) (acc : Array Nat),
      (Id.run (forIn l acc fun i out =>
        if active[i]?.getD false then pure (.yield (out.push i)) else pure (.yield out))).toList =
      acc.toList ++ l.filter (fun i => active.getD i false) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i rest ih =>
      intro acc
      rw [List.forIn_cons, List.filter_cons]
      simp only [Array.getD_eq_getD_getElem?]
      cases hval : active[i]?.getD false with
      | true =>
        change (Id.run (forIn rest (acc.push i) fun i out =>
          if active[i]?.getD false then pure (.yield (out.push i)) else pure (.yield out))).toList = _
        simpa [Array.toList_push, List.append_assoc] using ih (acc.push i)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (Id.run (forIn rest acc fun i out =>
          if active[i]?.getD false then pure (.yield (out.push i)) else pure (.yield out))).toList = _
        simpa [Array.getD_eq_getD_getElem?] using ih acc
  simpa using hgo (List.range active.size) #[]

theorem goldilocksExt3_basisElem_0 :
    Cryptix.CertiFRI.Stark.basisElem Goldilocks (EF := EF) 0 = ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero⟩ := rfl

theorem goldilocksExt3_basisElem_1 :
    Cryptix.CertiFRI.Stark.basisElem Goldilocks (EF := EF) 1 = ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero⟩ := rfl

theorem goldilocksExt3_basisElem_2 :
    Cryptix.CertiFRI.Stark.basisElem Goldilocks (EF := EF) 2 = ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.one⟩ := rfl

private theorem basisElem_mul_eq (a b r : EF)
    (hm : GoldilocksExt3.toModel a * GoldilocksExt3.toModel b = GoldilocksExt3.toModel r) :
    a * b = r :=
  goldilocksExt3_toModel_injective (by rw [GoldilocksExt3.toModel_mul]; exact hm)

/-- Exact structure-constant table of `GoldilocksExt3 = Fp[X] / (X^3 - X - 1)`. -/
theorem goldilocksExt3_basisTable :
    Cryptix.CertiFRI.Stark.basisTable Goldilocks (EF := EF) =
      #[1, 0, 0,  0, 1, 0,  0, 0, 1,
        0, 1, 0,  0, 0, 1,  1, 1, 0,
        0, 0, 1,  1, 1, 0,  0, 1, 1] := by
  have he0 : Cryptix.CertiFRI.Stark.basisElem Goldilocks (EF := EF) 0 = ⟨1, 0, 0⟩ := rfl
  have he1 : Cryptix.CertiFRI.Stark.basisElem Goldilocks (EF := EF) 1 = ⟨0, 1, 0⟩ := rfl
  have he2 : Cryptix.CertiFRI.Stark.basisElem Goldilocks (EF := EF) 2 = ⟨0, 0, 1⟩ := rfl
  have hm00 : (⟨1, 0, 0⟩ : EF) * ⟨1, 0, 0⟩ = ⟨1, 0, 0⟩ :=
    basisElem_mul_eq _ _ _ (by ext <;> simp [GoldilocksExt3.toModel, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
  have hm01 : (⟨1, 0, 0⟩ : EF) * ⟨0, 1, 0⟩ = ⟨0, 1, 0⟩ :=
    basisElem_mul_eq _ _ _ (by ext <;> simp [GoldilocksExt3.toModel, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
  have hm02 : (⟨1, 0, 0⟩ : EF) * ⟨0, 0, 1⟩ = ⟨0, 0, 1⟩ :=
    basisElem_mul_eq _ _ _ (by ext <;> simp [GoldilocksExt3.toModel, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
  have hm10 : (⟨0, 1, 0⟩ : EF) * ⟨1, 0, 0⟩ = ⟨0, 1, 0⟩ :=
    basisElem_mul_eq _ _ _ (by ext <;> simp [GoldilocksExt3.toModel, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
  have hm11 : (⟨0, 1, 0⟩ : EF) * ⟨0, 1, 0⟩ = ⟨0, 0, 1⟩ :=
    basisElem_mul_eq _ _ _ (by ext <;> simp [GoldilocksExt3.toModel, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
  have hm12 : (⟨0, 1, 0⟩ : EF) * ⟨0, 0, 1⟩ = ⟨1, 1, 0⟩ :=
    basisElem_mul_eq _ _ _ (by ext <;> simp [GoldilocksExt3.toModel, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
  have hm20 : (⟨0, 0, 1⟩ : EF) * ⟨1, 0, 0⟩ = ⟨0, 0, 1⟩ :=
    basisElem_mul_eq _ _ _ (by ext <;> simp [GoldilocksExt3.toModel, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
  have hm21 : (⟨0, 0, 1⟩ : EF) * ⟨0, 1, 0⟩ = ⟨1, 1, 0⟩ :=
    basisElem_mul_eq _ _ _ (by ext <;> simp [GoldilocksExt3.toModel, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
  have hm22 : (⟨0, 0, 1⟩ : EF) * ⟨0, 0, 1⟩ = ⟨0, 1, 1⟩ :=
    basisElem_mul_eq _ _ _ (by ext <;> simp [GoldilocksExt3.toModel, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
  apply Array.ext
  · simp [Cryptix.CertiFRI.Stark.basisTable, ExtensionOps.degree]
  · intro t h1 _
    have ht : t < 27 := by simpa [Cryptix.CertiFRI.Stark.basisTable, ExtensionOps.degree] using h1
    simp only [Cryptix.CertiFRI.Stark.basisTable, ExtensionOps.degree, Array.getElem_ofFn]
    interval_cases t <;>
      simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, he0, he1, he2,
        hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22] <;> rfl

theorem toModel_add' (a b : EF) : (a.add b).toModel = a.toModel + b.toModel :=
  GoldilocksExt3.toModel_add a b

theorem toModel_sub' (a b : EF) : (a.sub b).toModel = a.toModel - b.toModel :=
  GoldilocksExt3.toModel_sub a b

theorem toModel_mul' (a b : EF) : (a.mul b).toModel = a.toModel * b.toModel :=
  GoldilocksExt3.toModel_mul a b

theorem toModel_neg' (a : EF) : a.neg.toModel = -a.toModel :=
  GoldilocksExt3.toModel_neg a

theorem getD_triple_0 (x0 x1 x2 : EF) : #[x0, x1, x2].getD 0 0 = x0 := rfl
theorem getD_triple_1 (x0 x1 x2 : EF) : #[x0, x1, x2].getD 1 0 = x1 := rfl
theorem getD_triple_2 (x0 x1 x2 : EF) : #[x0, x1, x2].getD 2 0 = x2 := rfl

private abbrev g3BasisArr : Array EF :=
  #[1, 0, 0,  0, 1, 0,  0, 0, 1,
    0, 1, 0,  0, 0, 1,  1, 1, 0,
    0, 0, 1,  1, 1, 0,  0, 1, 1]

/-- Exact algebraic equivalence between `Ix.Cert.MultiStark.tripleMul` and
`Cryptix.CertiFRI.Stark.coordMul 3 (Cryptix.CertiFRI.Stark.basisTable Goldilocks)` in `GoldilocksExt3`. -/
theorem tripleMul_eq_coordMul (a0 a1 a2 b0 b1 b2 : EF) :
    let (r0, r1, r2) := tripleMul a0 a1 a2 b0 b1 b2
    Cryptix.CertiFRI.Stark.coordMul 3 (Cryptix.CertiFRI.Stark.basisTable Goldilocks) #[a0, a1, a2] #[b0, b1, b2] =
      #[r0, r1, r2] := by
  dsimp only
  rw [Cryptix.CertiFRI.Stark.coordMul, goldilocksExt3_basisTable]
  change Array.ofFn (n := 3) (fun k =>
    Cryptix.CertiFRI.Stark.sumRange 3 fun i => Cryptix.CertiFRI.Stark.sumRange 3 fun j =>
      #[a0, a1, a2].getD i 0 * #[b0, b1, b2].getD j 0 * g3BasisArr.getD ((i * 3 + j) * 3 + k.val) 0) = _
  have h000 : g3BasisArr.getD 0 0 = 1 := rfl
  have h001 : g3BasisArr.getD 1 0 = 0 := rfl
  have h002 : g3BasisArr.getD 2 0 = 0 := rfl
  have h010 : g3BasisArr.getD 3 0 = 0 := rfl
  have h011 : g3BasisArr.getD 4 0 = 1 := rfl
  have h012 : g3BasisArr.getD 5 0 = 0 := rfl
  have h020 : g3BasisArr.getD 6 0 = 0 := rfl
  have h021 : g3BasisArr.getD 7 0 = 0 := rfl
  have h022 : g3BasisArr.getD 8 0 = 1 := rfl
  have h100 : g3BasisArr.getD 9 0 = 0 := rfl
  have h101 : g3BasisArr.getD 10 0 = 1 := rfl
  have h102 : g3BasisArr.getD 11 0 = 0 := rfl
  have h110 : g3BasisArr.getD 12 0 = 0 := rfl
  have h111 : g3BasisArr.getD 13 0 = 0 := rfl
  have h112 : g3BasisArr.getD 14 0 = 1 := rfl
  have h120 : g3BasisArr.getD 15 0 = 1 := rfl
  have h121 : g3BasisArr.getD 16 0 = 1 := rfl
  have h122 : g3BasisArr.getD 17 0 = 0 := rfl
  have h200 : g3BasisArr.getD 18 0 = 0 := rfl
  have h201 : g3BasisArr.getD 19 0 = 0 := rfl
  have h202 : g3BasisArr.getD 20 0 = 1 := rfl
  have h210 : g3BasisArr.getD 21 0 = 1 := rfl
  have h211 : g3BasisArr.getD 22 0 = 1 := rfl
  have h212 : g3BasisArr.getD 23 0 = 0 := rfl
  have h220 : g3BasisArr.getD 24 0 = 0 := rfl
  have h221 : g3BasisArr.getD 25 0 = 1 := rfl
  have h222 : g3BasisArr.getD 26 0 = 1 := rfl
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    simp only [Array.getElem_ofFn, Cryptix.CertiFRI.Stark.sumRange, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil,
      getD_triple_0, getD_triple_1, getD_triple_2]
    interval_cases k <;>
    · simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul,
        List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
        h000, h001, h002, h010, h011, h012, h020, h021, h022,
        h100, h101, h102, h110, h111, h112, h120, h121, h122,
        h200, h201, h202, h210, h211, h212, h220, h221, h222]
      apply goldilocksExt3_toModel_injective
      unfold tripleMul
      simp only [GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_mul,
        GoldilocksExt3.toModel_zero, GoldilocksExt3.toModel_one,
        toModel_add', toModel_sub', toModel_mul']
      ring

end Translation

end Ix.Cert.MultiStark
