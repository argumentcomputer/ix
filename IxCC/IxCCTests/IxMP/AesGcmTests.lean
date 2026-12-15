import IxMP.Cipher.AesGcm
import IxMP.Cipher.AesGcmProof

/-!
# Certified FIPS 197 AES-128/256 and NIST SP 800-38D AES-GCM KATs (`IxCCTests.IxMP.AesGcmTests`)

Executable `#guard` test vectors and axiom hygiene fences:
- FIPS 197 Appendix B, C.1 (AES-128), and C.3 (AES-256) block encryption & decryption KATs.
- NIST SP 800-38D / GCM Test Cases 1, 2, 3, 4 (AES-128-GCM) and 13, 14, 15, 16 (AES-256-GCM),
  checking ciphertext, 16-byte tag, decryption round-trip, and 1-bit tampering rejections across
  ciphertext, AAD, and authentication tag.
- Constructive axiom fences (`#print axioms`).
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.AesGcmTests

open IxMP.Cipher.AesGcm

private def hexVal (c : Char) : UInt8 :=
  if '0' ≤ c && c ≤ '9' then UInt8.ofNat (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then UInt8.ofNat (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then UInt8.ofNat (c.toNat - 'A'.toNat + 10)
  else 0

private def hexCharsToBytes : List Char → Array UInt8 → ByteArray
  | a :: b :: rest, acc =>
    hexCharsToBytes rest (acc.push ((hexVal a <<< 4) ||| hexVal b))
  | _, acc => ByteArray.mk acc

private def hex (s : String) : ByteArray :=
  hexCharsToBytes s.toList #[]

private def flipBit (bs : ByteArray) (byteIdx : Nat) (bitMask : UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := bs.size) fun i =>
    if i.val == byteIdx then bs.data[i.val]'(i.isLt) ^^^ bitMask else bs.data[i.val]'(i.isLt))

-- S-box spot checks and fixed-multiplier consistency with general gf256Mul
#guard sboxByte 0x00 == 0x63
#guard sboxByte 0x01 == 0x7c
#guard sboxByte 0x53 == 0xed
#guard invSboxByte 0xed == 0x53
#guard mul2 0x57 == gf256Mul 0x02 0x57 && mul3 0x57 == gf256Mul 0x03 0x57
#guard mul9 0x57 == gf256Mul 0x09 0x57 && mul11 0x57 == gf256Mul 0x0b 0x57
#guard mul13 0x57 == gf256Mul 0x0d 0x57 && mul14 0x57 == gf256Mul 0x0e 0x57

-- FIPS 197 Appendix B (AES-128)
#guard
  let rk := aes128ExpandKey (hex "2b7e151628aed2a6abf7158809cf4f3c")
  let pt := bytesToAesBlock (hex "3243f6a8885a308d313198a2e0370734") 0
  let ct := aesEncryptBlock rk pt
  aesBlockToBytes ct == hex "3925841d02dc09fbdc118597196a0b32" &&
  aesDecryptBlock rk ct == pt

-- FIPS 197 Appendix C.1 (AES-128)
#guard
  let rk := aes128ExpandKey (hex "000102030405060708090a0b0c0d0e0f")
  let pt := bytesToAesBlock (hex "00112233445566778899aabbccddeeff") 0
  let ct := aesEncryptBlock rk pt
  aesBlockToBytes ct == hex "69c4e0d86a7b0430d8cdb78070b4c55a" &&
  aesDecryptBlock rk ct == pt

-- FIPS 197 Appendix C.3 (AES-256)
#guard
  let rk := aes256ExpandKey
    (hex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
  let pt := bytesToAesBlock (hex "00112233445566778899aabbccddeeff") 0
  let ct := aesEncryptBlock rk pt
  aesBlockToBytes ct == hex "8ea2b7ca516745bfeafc49904b496089" &&
  aesDecryptBlock rk ct == pt

-- NIST SP 800-38D / GCM Test Case 1 (AES-128-GCM, empty PT and AAD)
#guard
  let key := hex "00000000000000000000000000000000"
  let iv := hex "000000000000000000000000"
  let (ct, tag) := aesGcmEncrypt key iv ByteArray.empty ByteArray.empty
  ct == ByteArray.empty &&
  tag == hex "58e2fccefa7e3061367f1d57a4e7455a" &&
  aesGcmDecrypt key iv ByteArray.empty ct tag == some ByteArray.empty &&
  aesGcmDecrypt key iv ByteArray.empty ct (flipBit tag 0 1) == none

-- NIST SP 800-38D / GCM Test Case 2 (AES-128-GCM, 16-byte zero PT, empty AAD)
#guard
  let key := hex "00000000000000000000000000000000"
  let iv := hex "000000000000000000000000"
  let pt := hex "00000000000000000000000000000000"
  let (ct, tag) := aesGcmEncrypt key iv ByteArray.empty pt
  ct == hex "0388dace60b6a392f328c2b971b2fe78" &&
  tag == hex "ab6e47d42cec13bdf53a67b21257bddf" &&
  aesGcmDecrypt key iv ByteArray.empty ct tag == some pt &&
  aesGcmDecrypt key iv ByteArray.empty (flipBit ct 7 0x80) tag == none

-- NIST SP 800-38D / GCM Test Case 3 (AES-128-GCM, 64-byte PT, empty AAD)
#guard
  let key := hex "feffe9928665731c6d6a8f9467308308"
  let iv := hex "cafebabefacedbaddecaf888"
  let pt := hex
    ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
     "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255")
  let expCt := hex
    ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
     "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985")
  let (ct, tag) := aesGcmEncrypt key iv ByteArray.empty pt
  ct == expCt &&
  tag == hex "4d5c2af327cd64a62cf35abd2ba6fab4" &&
  aesGcmDecrypt key iv ByteArray.empty ct tag == some pt

-- NIST SP 800-38D / GCM Test Case 4 (AES-128-GCM, 60-byte PT + 20-byte AAD + tamper checks)
#guard
  let key := hex "feffe9928665731c6d6a8f9467308308"
  let iv := hex "cafebabefacedbaddecaf888"
  let aad := hex "feedfacedeadbeeffeedfacedeadbeefabaddad2"
  let pt := hex
    ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
     "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39")
  let expCt := hex
    ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
     "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091")
  let (ct, tag) := aesGcmEncrypt key iv aad pt
  ct == expCt &&
  tag == hex "5bc94fbc3221a5db94fae95ae7121a47" &&
  aesGcmDecrypt key iv aad ct tag == some pt &&
  aesGcmDecrypt key iv aad (flipBit ct 0 1) tag == none &&
  aesGcmDecrypt key iv (flipBit aad 19 1) ct tag == none &&
  aesGcmDecrypt key iv aad ct (flipBit tag 15 1) == none

-- NIST SP 800-38D / GCM Test Case 13 (AES-256-GCM, empty PT and AAD)
#guard
  let key := hex "0000000000000000000000000000000000000000000000000000000000000000"
  let iv := hex "000000000000000000000000"
  let (ct, tag) := aesGcmEncrypt key iv ByteArray.empty ByteArray.empty
  ct == ByteArray.empty &&
  tag == hex "530f8afbc74536b9a963b4f1c4cb738b" &&
  aesGcmDecrypt key iv ByteArray.empty ct tag == some ByteArray.empty

-- NIST SP 800-38D / GCM Test Case 14 (AES-256-GCM, 16-byte zero PT, empty AAD)
#guard
  let key := hex "0000000000000000000000000000000000000000000000000000000000000000"
  let iv := hex "000000000000000000000000"
  let pt := hex "00000000000000000000000000000000"
  let (ct, tag) := aesGcmEncrypt key iv ByteArray.empty pt
  ct == hex "cea7403d4d606b6e074ec5d3baf39d18" &&
  tag == hex "d0d1c8a799996bf0265b98b5d48ab919" &&
  aesGcmDecrypt key iv ByteArray.empty ct tag == some pt

-- NIST SP 800-38D / GCM Test Case 15 (AES-256-GCM, 64-byte PT, empty AAD)
#guard
  let key := hex "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308"
  let iv := hex "cafebabefacedbaddecaf888"
  let pt := hex
    ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
     "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255")
  let expCt := hex
    ("522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa" ++
     "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662898015ad")
  let (ct, tag) := aesGcmEncrypt key iv ByteArray.empty pt
  ct == expCt &&
  tag == hex "b094dac5d93471bdec1a502270e3cc6c" &&
  aesGcmDecrypt key iv ByteArray.empty ct tag == some pt

-- NIST SP 800-38D / GCM Test Case 16 (AES-256-GCM, 60-byte PT + 20-byte AAD + tamper checks)
#guard
  let key := hex "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308"
  let iv := hex "cafebabefacedbaddecaf888"
  let aad := hex "feedfacedeadbeeffeedfacedeadbeefabaddad2"
  let pt := hex
    ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
     "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39")
  let expCt := hex
    ("522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa" ++
     "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662")
  let (ct, tag) := aesGcmEncrypt key iv aad pt
  ct == expCt &&
  tag == hex "76fc6ece0f4e1768cddf8853bb2d551b" &&
  aesGcmDecrypt key iv aad ct tag == some pt &&
  aesGcmDecrypt key iv aad (flipBit ct 31 0x40) tag == none &&
  aesGcmDecrypt key iv (flipBit aad 0 1) ct tag == none &&
  aesGcmDecrypt key iv aad ct (flipBit tag 8 0x10) == none

/--
info: 'IxMP.Cipher.AesGcm.invSboxByte_sboxByte' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.AesGcm.invSboxByte_sboxByte

/--
info: 'IxMP.Cipher.AesGcm.aesDecryptBlock_aesEncryptBlock' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.AesGcm.aesDecryptBlock_aesEncryptBlock

/--
info: 'IxMP.Cipher.AesGcm.gctr_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.AesGcm.gctr_involutive

/--
info: 'IxMP.Cipher.AesGcm.aesGcmDecrypt_aesGcmEncrypt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.AesGcm.aesGcmDecrypt_aesGcmEncrypt

/--
info: 'IxMP.Cipher.AesGcm.aesGcmDecrypt_rejects_bad_tag' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Cipher.AesGcm.aesGcmDecrypt_rejects_bad_tag

end IxCCTests.IxMP.AesGcmTests
