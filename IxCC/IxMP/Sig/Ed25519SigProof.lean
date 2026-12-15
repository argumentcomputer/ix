import IxMP.Sig.Ed25519Sig
import IxMP.Curve.Ed25519Proof
import IxMP.Hash.Sha2Proof

/-!
# Correctness & Non-Malleability Proofs for RFC 8032 Ed25519 (`IxMP.Sig.Ed25519SigProof`)

Proves output size invariants, little-endian codec round-trip soundness, modulo-`L` scalar
reduction properties, strict RFC 8032 non-malleability (`S < L`), bad-length/non-canonical
rejection, and the algebraic signing scalar relation `S ≡ r + k · s (mod L)` for
`IxMP.Sig.Ed25519Sig`.
-/

set_option autoImplicit false

namespace IxMP.Sig.Ed25519Sig

open IxMP.Fixed
open IxMP.Field
open IxMP.Field.Curve25519
open IxMP.Curve.Ed25519
open IxMP.Hash.Sha2

/-! ## Subgroup Order `L` Bounds & Little-Endian Codec Round-Trip -/

theorem edOrderLNat_pos : 0 < edOrderLNat := by
  unfold edOrderLNat; omega

theorem edOrderLNat_lt_256 : edOrderLNat < 2 ^ 256 := by
  unfold edOrderLNat
  have hpow : 2 ^ 256 = 16 * 2 ^ 252 := by
    have : 256 = 4 + 252 := rfl
    rw [this, Nat.pow_add]
  have hlo : 27742317777372353535851937790883648493 < 2 ^ 252 := by decide
  omega

theorem edOrderL_toNat : edOrderL.toNat = edOrderLNat := by
  unfold edOrderL edOrderLNat U256.toNat
  decide

theorem natToBytesListLE_length :
    ∀ (k n : Nat), (natToBytesListLE k n).length = k
  | 0, _ => rfl
  | k + 1, n => by
    unfold natToBytesListLE
    rw [List.length_cons, natToBytesListLE_length k (n / 256)]

theorem natToBytesLE32_size (n : Nat) : (natToBytesLE32 n).size = 32 := by
  unfold natToBytesLE32
  simp only [ByteArray.size, List.size_toArray, natToBytesListLE_length]

theorem bytesListToNatLE_natToBytesListLE :
    ∀ (k n : Nat), bytesListToNatLE (natToBytesListLE k n) = n % 256 ^ k
  | 0, n => by
    unfold natToBytesListLE bytesListToNatLE
    simp only [Nat.pow_zero, Nat.mod_one]
  | k + 1, n => by
    unfold natToBytesListLE bytesListToNatLE
    rw [bytesListToNatLE_natToBytesListLE k (n / 256), UInt8.toNat_ofNat']
    have hlt : n % 256 < 256 := Nat.mod_lt n (by decide)
    rw [Nat.mod_eq_of_lt hlt]
    have hmPos : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have hqMod : n / 256 % 256 ^ k < 256 ^ k := Nat.mod_lt _ hmPos
    have hbound : n % 256 + 256 * (n / 256 % 256 ^ k) < 256 * 256 ^ k := by
      have hmul : 256 * (n / 256 % 256 ^ k + 1) ≤ 256 * 256 ^ k :=
        Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt hqMod)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    have hdecomp : n = (256 * 256 ^ k) * (n / 256 / 256 ^ k) +
        (n % 256 + 256 * (n / 256 % 256 ^ k)) := by
      have h1 := (Nat.div_add_mod n 256).symm
      have h2 := (Nat.div_add_mod (n / 256) (256 ^ k)).symm
      calc n = 256 * (n / 256) + n % 256 := h1
        _ = 256 * (256 ^ k * (n / 256 / 256 ^ k) + n / 256 % 256 ^ k) + n % 256 := by
          conv => lhs; rw [h2]
        _ = (256 * 256 ^ k) * (n / 256 / 256 ^ k) + (n % 256 + 256 * (n / 256 % 256 ^ k)) := by
          rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    have hdivmod : n % (256 * 256 ^ k) = n % 256 + 256 * (n / 256 % 256 ^ k) := by
      conv => lhs; rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]
    rw [Nat.pow_succ', hdivmod]

/-- Exact 32-byte little-endian round-trip: `bytesToNatLE (natToBytesLE32 n) = n` for all
`n < 2 ^ 256`. -/
theorem bytesToNatLE_natToBytesLE32 (n : Nat) (hn : n < 2 ^ 256) :
    bytesToNatLE (natToBytesLE32 n) = n := by
  unfold bytesToNatLE natToBytesLE32
  dsimp only
  rw [bytesListToNatLE_natToBytesListLE]
  have hpow : 256 ^ 32 = 2 ^ 256 := by
    change (2 ^ 8) ^ 32 = 2 ^ 256
    rw [← Nat.pow_mul]
  rw [hpow, Nat.mod_eq_of_lt hn]

/-! ## Modulo-`L` Scalar Reduction Soundness -/

theorem scalarFromBytes64ModL_toNat (h : ByteArray) :
    (scalarFromBytes64ModL h).toNat = bytesToNatLE h % edOrderLNat := by
  unfold scalarFromBytes64ModL
  rw [U256.toNat_ofNat]
  have hlt : bytesToNatLE h % edOrderLNat < 2 ^ 256 :=
    Nat.lt_trans (Nat.mod_lt _ edOrderLNat_pos) edOrderLNat_lt_256
  exact Nat.mod_eq_of_lt hlt

theorem scalarFromBytes64ModL_lt (h : ByteArray) :
    (scalarFromBytes64ModL h).toNat < edOrderLNat := by
  rw [scalarFromBytes64ModL_toNat]
  exact Nat.mod_lt _ edOrderLNat_pos

theorem scalarAddModL_toNat (a b : U256) :
    (scalarAddModL a b).toNat = (a.toNat + b.toNat) % edOrderLNat := by
  unfold scalarAddModL
  rw [U256.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ edOrderLNat_pos) edOrderLNat_lt_256)

theorem scalarAddModL_lt (a b : U256) : (scalarAddModL a b).toNat < edOrderLNat := by
  rw [scalarAddModL_toNat]
  exact Nat.mod_lt _ edOrderLNat_pos

theorem scalarMulModL_toNat (a b : U256) :
    (scalarMulModL a b).toNat = (a.toNat * b.toNat) % edOrderLNat := by
  unfold scalarMulModL
  rw [U256.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ edOrderLNat_pos) edOrderLNat_lt_256)

theorem scalarMulModL_lt (a b : U256) : (scalarMulModL a b).toNat < edOrderLNat := by
  rw [scalarMulModL_toNat]
  exact Nat.mod_lt _ edOrderLNat_pos

/-! ## Public Key & Signature Size Invariants -/

private theorem pushLE64_size (out : ByteArray) (w : UInt64) :
    (pushLE64 out w).size = out.size + 8 := by
  unfold pushLE64
  simp only [ByteArray.size_push]

theorem edExt_encode_size (P : EdExt) : (EdExt.encode P).size = 32 := by
  unfold EdExt.encode
  dsimp only
  rw [pushLE64_size, pushLE64_size, pushLE64_size, pushLE64_size]
  have hempty : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
  rw [hempty]

/-- Every derived Ed25519 public key is exactly 32 bytes. -/
theorem ed25519PublicKey_size (seed32 : ByteArray) :
    (ed25519PublicKey seed32).size = 32 :=
  edExt_encode_size _

/-- Every produced Ed25519 signature `R || S` is exactly 64 bytes. -/
theorem ed25519Sign_size (seed32 msg : ByteArray) :
    (ed25519Sign seed32 msg).size = 64 := by
  unfold ed25519Sign
  dsimp only
  rw [ByteArray.size_append, edExt_encode_size, natToBytesLE32_size]

/-! ## Signature Slice Extraction, Scalar Relation & Non-Malleability -/

private theorem byteArray_extract_append_left (a b : ByteArray)
    (ha : a.size = 32) :
    (a ++ b).extract 0 32 = a := by
  have hsz : ((a ++ b).extract 0 32).size = a.size := by
    rw [ByteArray.size_extract, ByteArray.size_append, ha]; omega
  apply ByteArray.ext
  apply Array.ext (by simpa only [ByteArray.size] using hsz)
  intro i hi1 hi2
  have hiA : i < a.size := by simpa only [ByteArray.size] using hi2
  change ((a ++ b).extract 0 32)[i]'(by simpa only [ByteArray.size] using hi1) =
    a[i]'hiA
  rw [ByteArray.getElem_extract, ByteArray.getElem_append_left (by omega)]
  congr 1; omega

private theorem byteArray_extract_append_right (a b : ByteArray)
    (ha : a.size = 32) (hb : b.size = 32) :
    (a ++ b).extract 32 64 = b := by
  have hsz : ((a ++ b).extract 32 64).size = b.size := by
    rw [ByteArray.size_extract, ByteArray.size_append, ha, hb]; omega
  apply ByteArray.ext
  apply Array.ext (by simpa only [ByteArray.size] using hsz)
  intro i hi1 hi2
  have hiB : i < b.size := by simpa only [ByteArray.size] using hi2
  change ((a ++ b).extract 32 64)[i]'(by simpa only [ByteArray.size] using hi1) =
    b[i]'hiB
  rw [ByteArray.getElem_extract, ByteArray.getElem_append_right (by rw [ha]; omega)]
  congr 1; rw [ha]; omega

/-- The first 32 bytes of `ed25519Sign seed32 msg` equal the encoded nonce point `R = [r]B`. -/
theorem ed25519Sign_R_eq (seed32 msg : ByteArray) :
    let h := sha512 seed32
    let prefix32 := h.extract 32 64
    let r := scalarFromBytes64ModL (sha512 (prefix32 ++ msg))
    (ed25519Sign seed32 msg).extract 0 32 = EdExt.encode (EdExt.scalarMul r edBasepoint) := by
  unfold ed25519Sign
  dsimp only
  exact byteArray_extract_append_left _ _ (edExt_encode_size _)

/-- **Algebraic signing scalar relation**: the decoded 32-byte scalar `S` in
`ed25519Sign seed32 msg` satisfies `S = (r + k · s) mod L`. -/
theorem ed25519_scalar_relation (seed32 msg : ByteArray) :
    let h := sha512 seed32
    let s := clampEd25519Scalar (h.extract 0 32)
    let prefix32 := h.extract 32 64
    let pubKey := EdExt.encode (EdExt.scalarMul s edBasepoint)
    let r := scalarFromBytes64ModL (sha512 (prefix32 ++ msg))
    let rBytes := EdExt.encode (EdExt.scalarMul r edBasepoint)
    let k := scalarFromBytes64ModL (sha512 (rBytes ++ pubKey ++ msg))
    bytesToNatLE ((ed25519Sign seed32 msg).extract 32 64) =
      (r.toNat + k.toNat * s.toNat) % edOrderLNat := by
  unfold ed25519Sign
  dsimp only
  rw [byteArray_extract_append_right _ _ (edExt_encode_size _) (natToBytesLE32_size _)]
  exact bytesToNatLE_natToBytesLE32 _
    (Nat.lt_trans (Nat.mod_lt _ edOrderLNat_pos) edOrderLNat_lt_256)

/-- **Non-malleable canonical signing scalar**: the scalar `S` encoded in `ed25519Sign seed32 msg`
is strictly `< L`. -/
theorem ed25519Sign_S_lt_L (seed32 msg : ByteArray) :
    bytesToNatLE ((ed25519Sign seed32 msg).extract 32 64) < edOrderLNat := by
  rw [ed25519_scalar_relation]
  exact Nat.mod_lt _ edOrderLNat_pos

/-! ## Verifier Rejection Guarantees -/

/-- `ed25519Verify` rejects any public key whose length is not 32 bytes or signature whose length
is not 64 bytes. -/
theorem ed25519Verify_rejects_bad_size (pubKey msg sig : ByteArray)
    (hbad : pubKey.size ≠ 32 ∨ sig.size ≠ 64) :
    ed25519Verify pubKey msg sig = false := by
  unfold ed25519Verify
  have hcond : (pubKey.size != 32 || sig.size != 64) = true := by
    rcases hbad with hp | hs
    · have h1 : (pubKey.size != 32) = true := bne_iff_ne.mpr hp
      rw [h1, Bool.true_or]
    · have h2 : (sig.size != 64) = true := bne_iff_ne.mpr hs
      rw [h2, Bool.or_true]
  simp only [hcond, ↓reduceIte]

/-- **Strict RFC 8032 non-malleability**: `ed25519Verify` rejects every signature whose decoded
scalar `S = bytesToNatLE (sig.extract 32 64)` satisfies `S ≥ L`. -/
theorem ed25519Verify_rejects_noncanonical_S (pubKey msg sig : ByteArray)
    (hge : edOrderLNat ≤ bytesToNatLE (sig.extract 32 64)) :
    ed25519Verify pubKey msg sig = false := by
  unfold ed25519Verify
  cases hsz : (pubKey.size != 32 || sig.size != 64) with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases EdExt.decode pubKey with
    | none => rfl
    | some _ =>
      dsimp only
      have hdec : decide (edOrderLNat ≤ bytesToNatLE (sig.extract 32 64)) = true :=
        decide_eq_true hge
      simp only [hdec, ↓reduceIte]

end IxMP.Sig.Ed25519Sig
