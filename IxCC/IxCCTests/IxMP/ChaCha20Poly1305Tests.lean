import IxMP.Cipher.ChaCha20Poly1305Proof

/-!
# Certified ChaCha20-Poly1305 AEAD Tests (RFC 8439)

Compile-time `#guard` KATs and axiom fences for `IxMP.Cipher.ChaCha20Poly1305` and
`IxMP.Cipher.ChaCha20Poly1305Proof`:

- RFC 8439 §2.1.1 ChaCha20 quarter round test vector.
- RFC 8439 §2.3.2 ChaCha20 64-byte block function test vector.
- RFC 8439 §2.4.2 ChaCha20 multi-block encryption & involution test vector.
- RFC 8439 §2.5.2 Poly1305 MAC test vector + `poly1305Mac == poly1305Spec` agreement.
- RFC 8439 §2.8.2 AEAD_CHACHA20_POLY1305 encryption, decryption round-trip, and 1-bit tamper
  rejection across ciphertext, AAD, and authentication tag.
- `#guard_msgs in #print axioms` fences on `chacha20Xor_involutive`, `poly1305Mac_eq_spec`,
  `ctBytesEq_eq_true_iff`, `aeadDecrypt_aeadEncrypt`, and `aeadDecrypt_rejects_bad_tag`.
-/

set_option autoImplicit false

open IxMP.Cipher.ChaCha20Poly1305

namespace IxCCTests.IxMP.ChaCha20Poly1305Tests

/-! ## Hex & Bit-Flip Test Helpers -/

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

private def flipBitAt (bs : ByteArray) (idx : Nat) (mask : UInt8) : ByteArray :=
  if h : idx < bs.size then
    ByteArray.mk (bs.data.set idx (bs.data[idx]'h ^^^ mask) h)
  else
    bs

/-! ## RFC 8439 §2.1.1 Quarter Round KAT -/

#guard quarterRound 0x11111111 0x01020304 0x9b8d6f43 0x01234567 ==
  (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb)

/-! ## RFC 8439 §2.3.2 ChaCha20 Block Function KAT -/

private def rfcKey23 : ByteArray :=
  hexToBytes "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"

private def rfcNonce23 : ByteArray :=
  hexToBytes "000000090000004a00000000"

private def rfcBlock23Expected : String :=
  "10f1e7e4d13b5915500fdd1fa32071c4" ++
  "c7d1f4c733c068030422aa9ac3d46c4e" ++
  "d2826446079faa0914c2d705d98b02a2" ++
  "b5129cd1de164eb9cbd083e8a2503c4e"

#guard bytesToHex (chacha20Block rfcKey23 1 rfcNonce23) == rfcBlock23Expected

/-! ## RFC 8439 §2.4.2 ChaCha20 Encryption KAT -/

private def rfcNonce24 : ByteArray :=
  hexToBytes "000000000000004a00000000"

private def rfcSunscreenPt : ByteArray :=
  ("Ladies and Gentlemen of the class of '99: " ++
   "If I could offer you only one tip for the future, " ++
   "sunscreen would be it.").toUTF8

private def rfcCipher24Expected : String :=
  "6e2e359a2568f98041ba0728dd0d6981" ++
  "e97e7aec1d4360c20a27afccfd9fae0b" ++
  "f91b65c5524733ab8f593dabcd62b357" ++
  "1639d624e65152ab8f530c359f0861d8" ++
  "07ca0dbf500d6a6156a38e088a22b65e" ++
  "52bc514d16ccf806818ce91ab7793736" ++
  "5af90bbf74a35be6b40b8eedf2785e42874d"

private def rfcCipher24 : ByteArray :=
  chacha20Xor rfcKey23 1 rfcNonce24 rfcSunscreenPt

#guard bytesToHex rfcCipher24 == rfcCipher24Expected
#guard chacha20Xor rfcKey23 1 rfcNonce24 rfcCipher24 == rfcSunscreenPt

/-! ## RFC 8439 §2.5.2 Poly1305 KAT -/

private def rfcPolyKey : ByteArray :=
  hexToBytes "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b"

private def rfcPolyMsg : ByteArray :=
  "Cryptographic Forum Research Group".toUTF8

private def rfcPolyTagExpected : String :=
  "a8061dc1305136c6c22b8baf0c0127a9"

#guard bytesToHex (poly1305Mac rfcPolyKey rfcPolyMsg) == rfcPolyTagExpected
#guard poly1305Mac rfcPolyKey rfcPolyMsg ==
  poly1305Spec (clampR rfcPolyKey) (readSU256 rfcPolyKey).toNat rfcPolyMsg

/-! ## RFC 8439 §2.8.2 ChaCha20-Poly1305 AEAD KAT & Tamper Rejection -/

private def rfcAeadKey : ByteArray :=
  hexToBytes "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"

private def rfcAeadNonce : ByteArray :=
  hexToBytes "070000004041424344454647"

private def rfcAeadAad : ByteArray :=
  hexToBytes "50515253c0c1c2c3c4c5c6c7"

private def rfcAeadCtExpected : String :=
  "d31a8d34648e60db7b86afbc53ef7ec2" ++
  "a4aded51296e08fea9e2b5a736ee62d6" ++
  "3dbea45e8ca9671282fafb69da92728b" ++
  "1a71de0a9e060b2905d6a5b67ecd3b36" ++
  "92ddbd7f2d778b8c9803aee328091b58" ++
  "fab324e4fad675945585808b4831d7bc" ++
  "3ff4def08e4b7a9de576d26586cec64b6116"

private def rfcAeadTagExpected : String :=
  "1ae10b594f09e26a7e902ecbd0600691"

private def rfcAeadOut : ByteArray × ByteArray :=
  aeadEncrypt rfcAeadKey rfcAeadNonce rfcAeadAad rfcSunscreenPt

#guard bytesToHex rfcAeadOut.1 == rfcAeadCtExpected
#guard bytesToHex rfcAeadOut.2 == rfcAeadTagExpected
#guard aeadDecrypt rfcAeadKey rfcAeadNonce rfcAeadAad rfcAeadOut.1 rfcAeadOut.2 ==
  some rfcSunscreenPt

-- Constant-time equality checks
#guard ctBytesEq rfcAeadOut.2 (hexToBytes rfcAeadTagExpected) == true
#guard ctBytesEq rfcAeadOut.2 (flipBitAt rfcAeadOut.2 0 1) == false
#guard ctBytesEq rfcAeadOut.2 (hexToBytes "1ae1") == false

-- 1-bit tamper rejection on ciphertext, AAD, and tag
#guard (aeadDecrypt rfcAeadKey rfcAeadNonce rfcAeadAad
  (flipBitAt rfcAeadOut.1 0 1) rfcAeadOut.2).isNone
#guard (aeadDecrypt rfcAeadKey rfcAeadNonce rfcAeadAad
  (flipBitAt rfcAeadOut.1 113 0x80) rfcAeadOut.2).isNone
#guard (aeadDecrypt rfcAeadKey rfcAeadNonce (flipBitAt rfcAeadAad 5 0x04)
  rfcAeadOut.1 rfcAeadOut.2).isNone
#guard (aeadDecrypt rfcAeadKey rfcAeadNonce rfcAeadAad
  rfcAeadOut.1 (flipBitAt rfcAeadOut.2 15 0x01)).isNone

/-! ## Axiom Fences -/

/--
info: 'IxMP.Cipher.ChaCha20Poly1305.chacha20Xor_involutive' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.ChaCha20Poly1305.chacha20Xor_involutive

/--
info: 'IxMP.Cipher.ChaCha20Poly1305.poly1305Mac_eq_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.ChaCha20Poly1305.poly1305Mac_eq_spec

/--
info: 'IxMP.Cipher.ChaCha20Poly1305.ctBytesEq_eq_true_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.ChaCha20Poly1305.ctBytesEq_eq_true_iff

/--
info: 'IxMP.Cipher.ChaCha20Poly1305.aeadDecrypt_aeadEncrypt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.ChaCha20Poly1305.aeadDecrypt_aeadEncrypt

/--
info: 'IxMP.Cipher.ChaCha20Poly1305.aeadDecrypt_rejects_bad_tag' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.ChaCha20Poly1305.aeadDecrypt_rejects_bad_tag

end IxCCTests.IxMP.ChaCha20Poly1305Tests
