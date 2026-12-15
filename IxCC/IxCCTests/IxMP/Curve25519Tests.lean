import IxMP.Field.Curve25519Proof

/-!
# Certified Curve25519 (`GF(2^255 - 19)`) & RFC 7748 X25519 Tests

Compile-time `#guard` tests and axiom fences for `IxMP.Field.Curve25519` and
`IxMP.Field.Curve25519Proof`:

- `Fe25519` arithmetic, pseudo-Mersenne reduction (`U512.maxVal`), `ctSwap`, and `inv`
  (`mul a (inv a) = one`) across boundary and 255-bit values.
- Official RFC 7748 §5.2 X25519 scalar multiplication test vectors (Vectors 1 & 2).
- Official RFC 7748 §6.1 Alice/Bob Diffie-Hellman key exchange vector.
- RFC 7748 §5 non-canonical `u`-coordinate bit-255 masking test.
- `#guard_msgs in #print axioms` fences on `reduce512_spec`, `mul_spec`, `sqr_spec`,
  `pow_p_sub_two_spec`, and `x25519Step_spec`.
-/

set_option autoImplicit false

open IxMP.Fixed
open IxMP.Field.Curve25519

namespace IxCCTests.IxMP.Curve25519Tests

/-! ## Hex Codec Helpers -/

private def hexDigitVal (c : Char) : UInt8 :=
  if '0' ≤ c && c ≤ '9' then (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then (c.toNat - 'A'.toNat + 10).toUInt8
  else 0

private def parseHexPairs : List Char → ByteArray → ByteArray
  | hi :: lo :: rest, acc =>
    let b := (hexDigitVal hi <<< 4) ||| hexDigitVal lo
    parseHexPairs rest (acc.push b)
  | _, acc => acc

private def hexToBytes (s : String) : ByteArray :=
  parseHexPairs s.toList (ByteArray.emptyWithCapacity (s.length / 2))

private def nibbleHex (n : UInt8) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e'
  | _ => 'f'

private def bytesToHex (bs : ByteArray) : String :=
  let chars := bs.data.foldl (init := []) fun acc b =>
    nibbleHex (b &&& 0x0f) :: nibbleHex (b >>> 4) :: acc
  String.ofList chars.reverse

/-! ## `Fe25519` Field Arithmetic & `inv` Edge Cases -/

private def pMinus1 : U256 :=
  ⟨0xffffffffffffffec, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff⟩

private def pMinus2 : U256 :=
  ⟨0xffffffffffffffeb, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff⟩

#guard condSubP p25519 == zero
#guard condSubP (condSubP U256.maxVal) == ⟨37, 0, 0, 0⟩
#guard reduce512 U512.maxVal == ⟨1443, 0, 0, 0⟩
#guard add pMinus1 one == zero
#guard sub zero one == pMinus1
#guard neg one == pMinus1
#guard neg zero == zero
#guard mul pMinus1 pMinus1 == one
#guard sqr pMinus1 == one
#guard mulA24 one == a24
#guard ctSwap 0 one a24 == (one, a24)
#guard ctSwap 1 one a24 == (a24, one)
#guard inv zero == zero

private def fieldSamples : List U256 :=
  [one, ⟨2, 0, 0, 0⟩, ⟨9, 0, 0, 0⟩, a24, pMinus1, pMinus2,
   ⟨0x123456789abcdef0, 0xfedcba9876543210, 0x0102030405060708, 0x3a4b5c6d7e8f9012⟩]

#guard fieldSamples.all fun a =>
  let invA := inv a
  invA.toNat < p25519Nat && mul a invA == one && sqr a == mul a a

/-! ## Official RFC 7748 §5.2 Test Vectors -/

private def rfcVec1Scalar : String :=
  "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4"
private def rfcVec1U : String :=
  "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"
private def rfcVec1Out : String :=
  "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"

private def rfcVec2Scalar : String :=
  "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d"
private def rfcVec2U : String :=
  "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493"
private def rfcVec2Out : String :=
  "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957"

#guard bytesToHex (x25519 (hexToBytes rfcVec1Scalar) (hexToBytes rfcVec1U)) == rfcVec1Out
#guard bytesToHex (x25519 (hexToBytes rfcVec2Scalar) (hexToBytes rfcVec2U)) == rfcVec2Out

/-! ## Official RFC 7748 §6.1 Diffie-Hellman Key Exchange Vector -/

private def rfcBasepoint : String :=
  "0900000000000000000000000000000000000000000000000000000000000000"
private def rfcBasepointHighBit : String :=
  "0900000000000000000000000000000000000000000000000000000000000080"
private def rfcAlicePriv : String :=
  "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
private def rfcAlicePub : String :=
  "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
private def rfcBobPriv : String :=
  "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
private def rfcBobPub : String :=
  "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
private def rfcSharedSecret : String :=
  "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"

#guard bytesToHex (x25519 (hexToBytes rfcAlicePriv) (hexToBytes rfcBasepoint)) == rfcAlicePub
#guard bytesToHex (x25519 (hexToBytes rfcAlicePriv) (hexToBytes rfcBasepointHighBit)) ==
  rfcAlicePub
#guard bytesToHex (x25519 (hexToBytes rfcBobPriv) (hexToBytes rfcBasepoint)) == rfcBobPub
#guard bytesToHex (x25519 (hexToBytes rfcAlicePriv) (hexToBytes rfcBobPub)) == rfcSharedSecret
#guard bytesToHex (x25519 (hexToBytes rfcBobPriv) (hexToBytes rfcAlicePub)) == rfcSharedSecret

/-! ## Axiom Fences -/

/--
info: 'IxMP.Field.Curve25519.reduce512_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Curve25519.reduce512_spec

/--
info: 'IxMP.Field.Curve25519.mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Curve25519.mul_spec

/--
info: 'IxMP.Field.Curve25519.sqr_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Curve25519.sqr_spec

/--
info: 'IxMP.Field.Curve25519.pow_p_sub_two_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Curve25519.pow_p_sub_two_spec

/--
info: 'IxMP.Field.Curve25519.x25519Step_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Curve25519.x25519Step_spec

end IxCCTests.IxMP.Curve25519Tests
