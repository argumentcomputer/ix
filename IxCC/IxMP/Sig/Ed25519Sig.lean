import IxMP.Curve.Ed25519
import IxMP.Hash.Sha2

/-!
# Certified RFC 8032 Ed25519 Digital Signatures (`IxMP.Sig.Ed25519Sig`)

Complete executable RFC 8032 §5.1.5–5.1.7 Ed25519 signature scheme uniting `IxMP.Curve.Ed25519`
(`EdExt`, `edBasepoint`, `edOrderL`, `EdExt.encode`, `EdExt.decode`, `EdExt.scalarMul`) and
`IxMP.Hash.Sha2` (`sha512`):

- **Scalar arithmetic modulo `L`**: `edOrderLNat`, `bytesToNatLE`, `natToBytesLE32`,
  `scalarFromBytes64ModL`, `scalarAddModL`, `scalarMulModL`.
- **RFC 8032 §5.1.5 KeyGen**: `clampEd25519Scalar`, `ed25519PublicKey`.
- **RFC 8032 §5.1.6 Sign**: `ed25519Sign` (deterministic 64-byte `R || S` signature).
- **RFC 8032 §5.1.7 Verify**: `ed25519Verify` (strict canonical `S < L` + cofactored
  `[8][S]B == [8](R + [k]A)` verification).
-/

set_option autoImplicit false

namespace IxMP.Sig.Ed25519Sig

open IxMP.Fixed
open IxMP.Field
open IxMP.Curve.Ed25519
open IxMP.Hash.Sha2

/-! ## Little-Endian Scalar Codecs & Modulo-`L` Arithmetic -/

/-- Prime subgroup order `L = 2^252 + 27742317777372353535851937790883648493`. -/
def edOrderLNat : Nat :=
  2 ^ 252 + 27742317777372353535851937790883648493

/-- Decode a little-endian list of bytes into a natural number `∑ b_i · 256^i`. -/
def bytesListToNatLE : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * bytesListToNatLE rest

/-- Decode a little-endian `ByteArray` into a natural number. -/
def bytesToNatLE (bs : ByteArray) : Nat :=
  bytesListToNatLE bs.data.toList

/-- Encode the low `k` bytes of `n` in little-endian order as a `List UInt8`. -/
def natToBytesListLE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: natToBytesListLE k (n / 256)

/-- Encode `n` as 32 little-endian bytes (`n mod 2^256`). -/
def natToBytesLE32 (n : Nat) : ByteArray :=
  ByteArray.mk (natToBytesListLE 32 n).toArray

/-- Reduce a little-endian SHA-512 digest modulo `L` into a canonical `U256` (`< L`). -/
def scalarFromBytes64ModL (h : ByteArray) : U256 :=
  U256.ofNat (bytesToNatLE h % edOrderLNat)

/-- Scalar addition modulo `L`, returning a canonical `U256` (`< L`). -/
def scalarAddModL (a b : U256) : U256 :=
  U256.ofNat ((a.toNat + b.toNat) % edOrderLNat)

/-- Scalar multiplication modulo `L`, returning a canonical `U256` (`< L`). -/
def scalarMulModL (a b : U256) : U256 :=
  U256.ofNat ((a.toNat * b.toNat) % edOrderLNat)

/-! ## RFC 8032 §5.1.5–5.1.7 KeyGen, Sign & Verify -/

/-- RFC 8032 §5.1.5 private scalar clamping on the low 32 bytes of `SHA-512(seed)`: clears
bits 0, 1, 2 of byte 0, clears bit 7 of byte 31, and sets bit 6 of byte 31. -/
def clampEd25519Scalar (h32 : ByteArray) : U256 :=
  Curve25519.clampScalar h32

/-- RFC 8032 §5.1.5 Ed25519 public key derivation from a 32-byte private seed (32 bytes). -/
def ed25519PublicKey (seed32 : ByteArray) : ByteArray :=
  let h := sha512 seed32
  let s := clampEd25519Scalar (h.extract 0 32)
  EdExt.encode (EdExt.scalarMul s edBasepoint)

/-- RFC 8032 §5.1.6 deterministic Ed25519 signing returning a 64-byte signature `R || S`. -/
def ed25519Sign (seed32 msg : ByteArray) : ByteArray :=
  let h := sha512 seed32
  let s := clampEd25519Scalar (h.extract 0 32)
  let prefix32 := h.extract 32 64
  let pubKey := EdExt.encode (EdExt.scalarMul s edBasepoint)
  let r := scalarFromBytes64ModL (sha512 (prefix32 ++ msg))
  let rBytes := EdExt.encode (EdExt.scalarMul r edBasepoint)
  let k := scalarFromBytes64ModL (sha512 (rBytes ++ pubKey ++ msg))
  let sVal := (r.toNat + k.toNat * s.toNat) % edOrderLNat
  rBytes ++ natToBytesLE32 sVal

/-- Multiply an extended Ed25519 point by the cofactor `8` via three doublings. -/
@[inline] def mulCofactor8 (P : EdExt) : EdExt :=
  EdExt.double (EdExt.double (EdExt.double P))

/-- RFC 8032 §5.1.7 Ed25519 signature verification with strict non-malleable `S < L` check
and cofactored verification equation `[8][S]B == [8](R + [k]A)`. -/
def ed25519Verify (pubKey msg sig : ByteArray) : Bool :=
  if pubKey.size != 32 || sig.size != 64 then
    false
  else
    match EdExt.decode pubKey with
    | none => false
    | some ptA =>
      let rBytes := sig.extract 0 32
      let sBytes := sig.extract 32 64
      let sVal := bytesToNatLE sBytes
      if decide (edOrderLNat ≤ sVal) then
        false
      else
        match EdExt.decode rBytes with
        | none => false
        | some ptR =>
          let k := scalarFromBytes64ModL (sha512 (rBytes ++ pubKey ++ msg))
          let lhs := mulCofactor8 (EdExt.scalarMul (U256.ofNat sVal) edBasepoint)
          let rhs := mulCofactor8 (EdExt.add ptR (EdExt.scalarMul k ptA))
          EdExt.eq lhs rhs

end IxMP.Sig.Ed25519Sig
