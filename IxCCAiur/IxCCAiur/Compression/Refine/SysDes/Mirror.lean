import IxCCAiur.Compression.WireBridge.Prim
import Mathlib.Tactic.SplitIfs

/-! # The mirror's key and claims readers on concrete bytes (`Refine.SysDes.Mirror`)

The deployed readers `SystemDeserialize::*` and `StarkVerifier::read_claims` consume a byte
stream one checked byte at a time. Their refinement lemmas compare a derivation with the mirror
readers of `StarkWire` on the bytes `ofBytes l` of the stream. This module computes those
readers on lists of bytes:

* `readU8_cons`, `readU16LE_cons`, `readU16Limb_cons`, `readU32Limb_cons`, `readU64LE_cons`,
  `readDigest_cons`: the fixed-width readers on enough bytes;
* `readU64LE_ok_inv`, `readCanonicalU64VecN_len`: a successful word read consumes eight bytes.

Two deployed readers accept more than the mirror:

* `SystemDeserialize::read_system` returns the bytes after the key; `StarkWire.readSystem`
  rejects trailing bytes. `readSystemOpen` is `readSystem` returning the trailing bytes, and
  `readSystem_eq_open` recovers `readSystem` when there are none.
* `StarkVerifier::read_claims` reads its counts with `ProofDeserialize::read_count`, which
  accepts every word whose top byte is zero (`UInt64::to_field`); the mirror's `readCount`
  accepts counts below `2^32`, and `StarkWire.readClaims` rejects trailing bytes.
  `readClaimsLax` reads with the deployed counts (`readCountLax`) and returns the trailing
  bytes; `readClaims_of_lax` shows that on fewer than `2^35` bytes and without trailing bytes
  it is `readClaims`: every count `c` is followed by at least `8 c` bytes, so it is below
  `2^32`. -/

set_option autoImplicit false

namespace Refine.SysDes

open StarkWire WireBridge

/-! ## Fixed-width readers -/

theorem readLeNatAux_cons (k : Nat) (b : UInt8) (l : List UInt8) (shift acc : Nat) :
    readLeNatAux (k + 1) (ofBytes (b :: l)) shift acc =
      readLeNatAux k (ofBytes l) (shift * 256) (acc + b.toNat * shift) := by
  simp [readLeNatAux, ofBytes, b.toNat_lt]

theorem readLeNatAux_zero (s : ByteList) (shift acc : Nat) :
    readLeNatAux 0 s shift acc = { ok := 1, val := acc, rest := s } := by
  simp [readLeNatAux]

theorem readLeNatAux_nil (k : Nat) (shift acc : Nat) :
    readLeNatAux (k + 1) (ofBytes []) shift acc = { ok := 0, val := 0, rest := .nil } := by
  simp [readLeNatAux, ofBytes]

theorem readU8_cons (b : UInt8) (l : List UInt8) :
    readU8 (ofBytes (b :: l)) = { ok := 1, val := b.toNat, rest := ofBytes l } := by
  simp [readU8, ofBytes, b.toNat_lt]

theorem readU16LE_cons (b0 b1 : UInt8) (l : List UInt8) :
    readU16LE (ofBytes (b0 :: b1 :: l)) =
      { ok := 1, val := b0.toNat + 256 * b1.toNat, rest := ofBytes l } := by
  have hsum := (div256_sum2_eq_zero_iff b0.toNat b1.toNat).mpr ⟨b0.toNat_lt, b1.toNat_lt⟩
  simp [readU16LE, ofBytes, hsum]; omega

theorem readU16Limb_cons (b0 b1 : UInt8) (l : List UInt8) :
    readU16Limb (ofBytes (b0 :: b1 :: l)) =
      { ok := 1, val := b0.toNat + 256 * b1.toNat
        limb := { b0 := b0.toNat, b1 := b1.toNat, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0,
                  b7 := 0 }
        rest := ofBytes l } := by
  have hsum := (div256_sum2_eq_zero_iff b0.toNat b1.toNat).mpr ⟨b0.toNat_lt, b1.toNat_lt⟩
  simp [readU16Limb, ofBytes, hsum]; omega

/-- The value of four little-endian bytes. -/
def le4 (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat

theorem le4_lt (b0 b1 b2 b3 : UInt8) : le4 b0 b1 b2 b3 < 2 ^ 32 := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  unfold le4; omega

theorem u64BytesOfU32_le4 (b0 b1 b2 b3 : UInt8) :
    u64BytesOfU32 (le4 b0 b1 b2 b3) =
      { b0 := b0.toNat, b1 := b1.toNat, b2 := b2.toNat, b3 := b3.toNat, b4 := 0, b5 := 0,
        b6 := 0, b7 := 0 } := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  simp only [u64BytesOfU32, le4, U64Bytes.mk.injEq, and_true]
  omega

theorem readLeNatAux4_cons (b0 b1 b2 b3 : UInt8) (l : List UInt8) :
    readLeNatAux 4 (ofBytes (b0 :: b1 :: b2 :: b3 :: l)) 1 0 =
      { ok := 1, val := le4 b0 b1 b2 b3, rest := ofBytes l } := by
  simp only [readLeNatAux_cons, readLeNatAux_zero, ParseNat.mk.injEq, true_and, and_true, le4]
  omega

theorem readU32Limb_cons (b0 b1 b2 b3 : UInt8) (l : List UInt8) :
    readU32Limb (ofBytes (b0 :: b1 :: b2 :: b3 :: l)) =
      { ok := 1, val := le4 b0 b1 b2 b3
        limb := { b0 := b0.toNat, b1 := b1.toNat, b2 := b2.toNat, b3 := b3.toNat, b4 := 0,
                  b5 := 0, b6 := 0, b7 := 0 }
        rest := ofBytes l } := by
  have hsum := (div256_sum4_eq_zero_iff b0.toNat b1.toNat b2.toNat b3.toNat).mpr
    ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt⟩
  simp [readU32Limb, ofBytes, le4, hsum]; omega

/-- The mirror word of eight bytes. -/
def wordOf (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : U64Bytes :=
  { b0 := b0.toNat, b1 := b1.toNat, b2 := b2.toNat, b3 := b3.toNat
    b4 := b4.toNat, b5 := b5.toNat, b6 := b6.toNat, b7 := b7.toNat }

theorem readU64LE_cons (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (l : List UInt8) :
    readU64LE (ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l)) =
      { ok := 1, val := wordOf b0 b1 b2 b3 b4 b5 b6 b7, rest := ofBytes l } := by
  have hsum := (div256_sum8_eq_zero_iff b0.toNat b1.toNat b2.toNat b3.toNat
    b4.toNat b5.toNat b6.toNat b7.toNat).mpr
    ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt,
     b4.toNat_lt, b5.toNat_lt, b6.toNat_lt, b7.toNat_lt⟩
  simp [readU64LE, ofBytes, wordOf, hsum]

theorem readU64LE_ok_inv {l : List UInt8} (h : (readU64LE (ofBytes l)).ok = 1) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 l', l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l' := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, l'⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    | simp [readU64LE, ofBytes] at h

theorem readDigest_cons (b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7
    e0 e1 e2 e3 e4 e5 e6 e7 : UInt8) (l : List UInt8) :
    readDigest (ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
      c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 ::
      d7 :: e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 :: l)) =
      { ok := 1
        val := { d0 := wordOf b0 b1 b2 b3 b4 b5 b6 b7, d1 := wordOf c0 c1 c2 c3 c4 c5 c6 c7
                 d2 := wordOf d0 d1 d2 d3 d4 d5 d6 d7, d3 := wordOf e0 e1 e2 e3 e4 e5 e6 e7 }
        rest := ofBytes l } := by
  simp only [readDigest, readU64LE_cons]

/-! ## Lengths -/

theorem readCanonicalU64VecN_len : ∀ (n : Nat) (l : List UInt8),
    (readCanonicalU64VecN (ofBytes l) n).ok = 1 →
      ∃ l', (readCanonicalU64VecN (ofBytes l) n).rest = ofBytes l' ∧
        l.length = 8 * n + l'.length
  | 0, l, _ => ⟨l, by simp [readCanonicalU64VecN]⟩
  | n + 1, l, h => by
    by_cases hr : (readU64LE (ofBytes l)).ok = 1
    · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, l', rfl⟩ := readU64LE_ok_inv hr
      simp only [readCanonicalU64VecN, readU64LE_cons] at h ⊢
      split at h
      · simp at h
      · rename_i hc
        simp only [hc] at h ⊢
        obtain ⟨l'', h1, h2⟩ := readCanonicalU64VecN_len n l' h
        exact ⟨l'', h1, by simp only [List.length_cons]; omega⟩
    · have h0 : (readU64LE (ofBytes l)).ok = 0 := by
        have := readU64LE_ofBytes l
        split at this
        · exact absurd this.1 hr
        · exact this
      simp [readCanonicalU64VecN, h0] at h

/-! ## The key reader without the trailing-byte check -/

/-- `StarkWire.readSystem` returning the bytes after the key instead of rejecting them. -/
def readSystemOpen (s : ByteList) : ParseSysKey :=
  let bad : ParseSysKey := { ok := 0, val := dummySysKey, rest := .nil }
  let rProto := readU16LE s
  let rExt := readU16LE rProto.rest
  let rBatch := readU16LE rExt.rest
  let rVk := readDigest rBatch.rest
  let rParams := readSysParams rVk.rest
  let rn := readU16Limb rParams.rest
  let hdrOk := rProto.ok * rExt.ok * rBatch.ok * rVk.ok * rParams.ok * rn.ok
  if hdrOk == 0 || rProto.val != 7 || rExt.val != 3 || rBatch.val != 1 || rParams.val.pinning != 1 then bad
  else
    let rCircs := readSysCircuitsN rn.rest rn.val
    let rCommit := readOptCommit rCircs.rest
    let hasCommit := match rCommit.val with
      | .noCommit => 0
      | .someCommit _ => 1
    let rIdxs := readOptIdxN rCommit.rest hasCommit rn.val 0
    if rCircs.ok * rCommit.ok * rIdxs.ok == 0 then bad
    else if trailerOk rCommit.val rCircs.val rIdxs.val == 0 || !rCircs.material.ok ||
        digestBytesEq rVk.val (vkDigestOfMaterial rn.val rCircs.material.bytes) == 0 ||
        rParams.val.logBlowup < 1 || rParams.val.logBlowup > 4 ||
        assertCircuitsQdOk rCircs.val (pow2Lb rParams.val.logBlowup) == 0 then bad
    else
      let l0 := u64Zero
      let l1 : U64Bytes := { b0 := 1, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
      let l2 : U64Bytes := { b0 := 2, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
      let l3 : U64Bytes := { b0 := 3, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
      let seedHead : U64List :=
        .cons l3 (.cons l2 (.cons l0 (.cons l1 rParams.limbs)))
      let shapeBody : U64List :=
        .cons l3 (.cons l2 (.cons rVk.val.d0 (.cons rVk.val.d1
          (.cons rVk.val.d2 (.cons rVk.val.d3 (.cons rn.limb rCircs.limbs))))))
      { ok := 1
        val :=
          { params := rParams.val
            transcriptLimbs := u64ListAppend seedHead shapeBody
            circuits := rCircs.val
            prepCommit := rCommit.val
            prepIndices := rIdxs.val }
        rest := rIdxs.rest }

/-- **Without trailing bytes the open key reader is `readSystem`.** -/
theorem readSystem_eq_open (s : ByteList) (hok : (readSystemOpen s).ok = 1)
    (hrest : (readSystemOpen s).rest = .nil) : readSystem s = readSystemOpen s := by
  revert hok hrest
  simp only [readSystemOpen, readSystem]
  generalize readU16LE s = rProto
  generalize readU16LE rProto.rest = rExt
  generalize readU16LE rExt.rest = rBatch
  generalize readDigest rBatch.rest = rVk
  generalize readSysParams rVk.rest = rParams
  generalize readU16Limb rParams.rest = rn
  generalize readSysCircuitsN rn.rest rn.val = rCircs
  generalize readOptCommit rCircs.rest = rCommit
  obtain ⟨cok, cval, crest⟩ := rCommit
  cases cval with
  | noCommit =>
    simp only []
    generalize readOptIdxN crest 0 rn.val 0 = rIdxs
    obtain ⟨iok, ival, irest⟩ := rIdxs
    cases irest <;> intro hok hrest
    · split_ifs at hok hrest ⊢
      simp_all
    · split_ifs at hok hrest ⊢
  | someCommit c =>
    simp only []
    generalize readOptIdxN crest 1 rn.val 0 = rIdxs
    obtain ⟨iok, ival, irest⟩ := rIdxs
    cases irest <;> intro hok hrest
    · split_ifs at hok hrest ⊢
      simp_all
    · split_ifs at hok hrest ⊢

/-! ## The claims reader with the deployed counts -/

/-- The deployed count reader (`ProofDeserialize::read_count`): a word whose top byte is zero,
as its value. -/
def readCountLax (s : ByteList) : ParseNat :=
  let r := readU64LE s
  if r.ok == 0 then { ok := 0, val := 0, rest := .nil }
  else if r.val.b7 == 0 then { ok := 1, val := u64Val r.val, rest := r.rest }
  else { ok := 0, val := 0, rest := .nil }

/-- `StarkWire.readClaimsN` with the deployed counts. -/
def readClaimsNLax (s : ByteList) : Nat → ParseU64ListList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let rm := readCountLax s
    if rm.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let rv := readCanonicalU64VecN rm.rest rm.val
      if rv.ok == 0 then { ok := 0, val := .nil, rest := .nil }
      else
        let t := readClaimsNLax rv.rest n
        { ok := t.ok, val := .cons rv.val t.val, rest := t.rest }

/-- `StarkWire.readClaims` with the deployed counts, returning the bytes after the claims. -/
def readClaimsLax (s : ByteList) : ParseU64ListList :=
  let rn := readCountLax s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readClaimsNLax rn.rest rn.val

theorem readU64LE_ok01 (l : List UInt8) :
    (readU64LE (ofBytes l)).ok = 0 ∨ (readU64LE (ofBytes l)).ok = 1 := by
  have := readU64LE_ofBytes l
  split at this
  · exact .inr this.1
  · exact .inl this

theorem readCountLax_ok01 (s : ByteList) :
    (readCountLax s).ok = 0 ∨ (readCountLax s).ok = 1 := by
  simp only [readCountLax]
  split
  · exact .inl rfl
  · split
    · exact .inr rfl
    · exact .inl rfl

theorem readCountLax_cons (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (l : List UInt8) :
    readCountLax (ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l)) =
      if b7.toNat = 0 then
        { ok := 1, val := u64Val (wordOf b0 b1 b2 b3 b4 b5 b6 b7), rest := ofBytes l }
      else { ok := 0, val := 0, rest := .nil } := by
  simp only [readCountLax, readU64LE_cons, wordOf]
  by_cases h : b7.toNat = 0 <;> simp [h]

theorem readCountLax_ok_inv {l : List UInt8} (h : (readCountLax (ofBytes l)).ok = 1) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 l', l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l' ∧
      b7.toNat = 0 ∧
      readCountLax (ofBytes l) =
        { ok := 1, val := u64Val (wordOf b0 b1 b2 b3 b4 b5 b6 b7), rest := ofBytes l' } := by
  have hr : (readU64LE (ofBytes l)).ok = 1 := by
    simp only [readCountLax] at h
    split at h
    · simp at h
    · rename_i h'
      rcases readU64LE_ok01 l with h0 | h1
      · simp [h0] at h'
      · exact h1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, l', rfl⟩ := readU64LE_ok_inv hr
  rw [readCountLax_cons] at h ⊢
  by_cases h7 : b7.toNat = 0
  · exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, l', rfl, h7, by simp [h7]⟩
  · simp [h7] at h

/-- A deployed count followed by at least `8 c` of fewer than `2^35` bytes is the mirror's
count. -/
theorem readCount_of_lax {l : List UInt8} (h : (readCountLax (ofBytes l)).ok = 1)
    (hlen : l.length < 2 ^ 35)
    (hroom : 8 * (readCountLax (ofBytes l)).val ≤ byteListLen (readCountLax (ofBytes l)).rest) :
    readCount (ofBytes l) = readCountLax (ofBytes l) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, l', rfl, h7, hc⟩ := readCountLax_ok_inv h
  rw [hc] at hroom ⊢
  simp only [byteListLen_ofBytes] at hroom
  simp only [List.length_cons] at hlen
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt
  simp only [u64Val, wordOf] at hroom ⊢
  have h4 : b4.toNat = 0 := by omega
  have h5 : b5.toNat = 0 := by omega
  have h6 : b6.toNat = 0 := by omega
  simp only [readCount, readU64LE_cons, wordOf, h4, h5, h6, h7]
  simp

theorem readClaimsNLax_len : ∀ (n : Nat) (l : List UInt8),
    (readClaimsNLax (ofBytes l) n).ok = 1 →
      ∃ l', (readClaimsNLax (ofBytes l) n).rest = ofBytes l' ∧ 8 * n + l'.length ≤ l.length
  | 0, l, _ => ⟨l, by simp [readClaimsNLax]⟩
  | n + 1, l, h => by
    simp only [readClaimsNLax] at h ⊢
    split at h
    · simp at h
    · rename_i hm
      have hm' : (readCountLax (ofBytes l)).ok = 1 := by
        rcases readCountLax_ok01 (ofBytes l) with h0 | h1
        · simp [h0] at hm
        · exact h1
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, l1, rfl, -, hc⟩ := readCountLax_ok_inv hm'
      simp only [hc] at h ⊢
      split at h
      · simp at h
      · rename_i hv
        simp only [hv] at h ⊢
        have hv' : (readCanonicalU64VecN (ofBytes l1)
            (u64Val (wordOf b0 b1 b2 b3 b4 b5 b6 b7))).ok = 1 := by
          rcases readCanonicalU64VecN_ok01 (ofBytes l1) (u64Val (wordOf b0 b1 b2 b3 b4 b5 b6 b7)) with h0 | h1
          · simp [h0] at hv
          · exact h1
        obtain ⟨l2, hr2, hl2⟩ := readCanonicalU64VecN_len _ l1 hv'
        rw [hr2] at h ⊢
        obtain ⟨l3, hr3, hl3⟩ := readClaimsNLax_len n l2 h
        exact ⟨l3, hr3, by simp only [List.length_cons]; omega⟩
where
  readCanonicalU64VecN_ok01 (s : ByteList) : ∀ n : Nat,
      (readCanonicalU64VecN s n).ok = 0 ∨ (readCanonicalU64VecN s n).ok = 1
    | 0 => by simp [readCanonicalU64VecN]
    | n + 1 => by
      simp only [readCanonicalU64VecN]
      split
      · simp
      · exact readCanonicalU64VecN_ok01 _ n

/-- On fewer than `2^35` bytes, `readClaimsNLax` is `readClaimsN` where it succeeds. -/
theorem readClaimsN_of_lax : ∀ (n : Nat) (l : List UInt8),
    (readClaimsNLax (ofBytes l) n).ok = 1 → l.length < 2 ^ 35 →
      readClaimsN (ofBytes l) n = readClaimsNLax (ofBytes l) n
  | 0, l, _, _ => by simp [readClaimsN, readClaimsNLax]
  | n + 1, l, h, hlen => by
    have h0 := h
    simp only [readClaimsNLax] at h
    split at h
    · simp at h
    · rename_i hm
      have hm' : (readCountLax (ofBytes l)).ok = 1 := by
        rcases readCountLax_ok01 (ofBytes l) with h0 | h1
        · simp [h0] at hm
        · exact h1
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, l1, rfl, -, hc⟩ := readCountLax_ok_inv hm'
      simp only [hc] at h
      split at h
      · simp at h
      · rename_i hv
        have hv' : (readCanonicalU64VecN (ofBytes l1)
            (u64Val (wordOf b0 b1 b2 b3 b4 b5 b6 b7))).ok = 1 := by
          rcases readClaimsNLax_len.readCanonicalU64VecN_ok01 (ofBytes l1)
            (u64Val (wordOf b0 b1 b2 b3 b4 b5 b6 b7)) with h0 | h1
          · simp [h0] at hv
          · exact h1
        obtain ⟨l2, hr2, hl2⟩ := readCanonicalU64VecN_len _ l1 hv'
        have hcount : readCount (ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l1)) =
            readCountLax (ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l1)) := by
          refine readCount_of_lax hm' hlen ?_
          rw [hc]
          simp only [byteListLen_ofBytes]
          omega
        simp only [hr2] at h
        have ih := readClaimsN_of_lax n l2 h (by simp only [List.length_cons] at hlen; omega)
        simp only [readClaimsN, readClaimsNLax, hcount, hc, hv, hr2, ih]

/-- **The claims reader with the deployed counts is `readClaims`** on fewer than `2^35` bytes
when it leaves no trailing bytes. -/
theorem readClaims_of_lax {l : List UInt8} (h : (readClaimsLax (ofBytes l)).ok = 1)
    (hnil : (readClaimsLax (ofBytes l)).rest = .nil) (hlen : l.length < 2 ^ 35) :
    readClaims (ofBytes l) = readClaimsLax (ofBytes l) := by
  have h0 := h
  simp only [readClaimsLax] at h hnil ⊢
  split at h
  · simp at h
  · rename_i hm
    have hm' : (readCountLax (ofBytes l)).ok = 1 := by
      rcases readCountLax_ok01 (ofBytes l) with h0 | h1
      · simp [h0] at hm
      · exact h1
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, l1, rfl, -, hc⟩ := readCountLax_ok_inv hm'
    simp only [hc] at h hnil ⊢
    simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h hnil ⊢
    obtain ⟨l2, -, hl2⟩ := readClaimsNLax_len _ l1 h
    have hcount : readCount (ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l1)) =
        readCountLax (ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l1)) := by
      refine readCount_of_lax hm' hlen ?_
      rw [hc]
      simp only [byteListLen_ofBytes]
      omega
    have hN := readClaimsN_of_lax _ l1 h (by simp only [List.length_cons] at hlen; omega)
    simp only [readClaims, hcount, hc, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hN, h, hnil]

end Refine.SysDes
