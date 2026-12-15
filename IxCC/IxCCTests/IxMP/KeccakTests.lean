import IxMP.Hash.KeccakProof

/-!
# Official NIST FIPS 202 & Ethereum Keccak-256 Test Vectors + Axiom Fences
(`IxCCTests.IxMP.KeccakTests`)

Verifies `IxMP.Hash.Keccak` against official NIST FIPS 202 test vectors for SHA3-256,
SHA3-512 (including multi-block absorption), SHAKE128, and SHAKE256 (including multi-block
squeezing and prefix consistency), Ethereum Keccak-256 test vectors, rate-boundary padding
cases, and standard-axiom fences on the core proofs.
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.KeccakTests

open IxMP.Hash.Keccak

private def hexChar (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def bytesToHex (bs : ByteArray) : String :=
  let chars := bs.data.toList.flatMap fun b =>
    [hexChar (b.toNat / 16), hexChar (b.toNat % 16)]
  String.ofList chars

private def repeatByte (b : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n b)

/-! ## FIPS 202 LFSR Round Constants & Rotation Table Sanity Checks -/

#guard keccakRC.size == 24 &&
  keccakRC[0]?.getD 0 == 0x0000000000000001 &&
  keccakRC[1]?.getD 0 == 0x0000000000008082 &&
  keccakRC[2]?.getD 0 == 0x800000000000808a &&
  keccakRC[23]?.getD 0 == 0x8000000080008008

#guard keccakRot.size == 25 &&
  keccakRot[0]?.getD 0 == 0 &&
  keccakRot[1]?.getD 0 == 1 &&
  keccakRot[10]?.getD 0 == 3 &&
  keccakRot[7]?.getD 0 == 6 &&
  keccakRot[11]?.getD 0 == 10

/-! ## NIST FIPS 202 SHA3-256 Official Test Vectors -/

#guard bytesToHex (sha3_256 "".toUTF8) ==
  "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"

#guard bytesToHex (sha3_256 "abc".toUTF8) ==
  "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"

#guard bytesToHex (sha3_256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8) ==
  "41c0dba2a9d6240849100376a8235e2c82e1b9998a999e21db32dd97496d3376"

#guard
  let msg112 :=
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
    "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
  bytesToHex (sha3_256 msg112.toUTF8) ==
    "916f6061fe879741ca6469b43971dfdb28b1a32dc36cb3254e812be27aad1d18"

-- Multi-rate absorption & boundary padding checks (135, 136, and 200 bytes for rate = 136).
#guard
  let p135 := pad101 136 0x06 (repeatByte 0x61 135)
  let p136 := pad101 136 0x06 (repeatByte 0x61 136)
  let p200 := pad101 136 0x06 (repeatByte 0xa3 200)
  p135.size == 136 && p135.data[135]?.getD 0 == 0x86 &&
  p136.size == 272 && p136.data[136]?.getD 0 == 0x06 && p136.data[271]?.getD 0 == 0x80 &&
  p200.size == 272 &&
  (sha3_256 (repeatByte 0x61 136)).size == 32 &&
  (sha3_256 (repeatByte 0xa3 200)).size == 32 &&
  (sha3_256 (repeatByte 0x61 135)).data != (sha3_256 (repeatByte 0x61 136)).data

/-! ## NIST FIPS 202 SHA3-512 Official Test Vectors (Including Multi-Block Rate 72) -/

#guard bytesToHex (sha3_512 "".toUTF8) ==
  "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6" ++
  "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"

#guard bytesToHex (sha3_512 "abc".toUTF8) ==
  "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e" ++
  "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"

#guard bytesToHex (sha3_512 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8) ==
  "04a371e84ecfb5b8b77cb48610fca8182dd457ce6f326a0fd3d7ec2f1e91636d" ++
  "ee691fbe0c985302ba1b0d8dc78c086346b533b49c030d99a27daf1139d6e75e"

-- 112 bytes > rate 72 exercises 2-block absorption in SHA3-512.
#guard
  let msg112 :=
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
    "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
  bytesToHex (sha3_512 msg112.toUTF8) ==
    "afebb2ef542e6579c50cad06d2e578f9f8dd6881d7dc824d26360feebf18a4fa" ++
    "73e3261122948efcfd492e74e82e2189ed0fb440d187f382270cb455f21dd185"

/-! ## Original / Ethereum Keccak-256 Official Test Vectors -/

#guard bytesToHex (keccak256 "".toUTF8) ==
  "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

#guard bytesToHex (keccak256 "abc".toUTF8) ==
  "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"

#guard bytesToHex (keccak256 "testing".toUTF8) ==
  "5f16f4c7f149ac4f9510d9cf8cf384038ad348b3bcdc01915f95de12df9d1b02"

/-! ## NIST FIPS 202 SHAKE128 & SHAKE256 Official Vectors + Multi-Block Squeeze -/

#guard bytesToHex (shake128 "".toUTF8 32) ==
  "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"

#guard bytesToHex (shake128 "abc".toUTF8 32) ==
  "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8"

-- Multi-block squeeze (200 bytes > rate 168) and prefix consistency for SHAKE128.
#guard
  let out200 := shake128 "".toUTF8 200
  out200.size == 200 &&
  (out200.extract 0 32).data == (shake128 "".toUTF8 32).data &&
  (out200.extract 0 168).data == (shake128 "".toUTF8 168).data &&
  (out200.extract 168 200).data != (out200.extract 0 32).data

#guard bytesToHex (shake256 "".toUTF8 64) ==
  "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f" ++
  "d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be"

#guard bytesToHex (shake256 "abc".toUTF8 64) ==
  "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739" ++
  "d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"

-- Multi-block squeeze (200 bytes > rate 136), prefix consistency, and domain separation.
#guard
  let out200 := shake256 "".toUTF8 200
  out200.size == 200 &&
  (out200.extract 0 64).data == (shake256 "".toUTF8 64).data &&
  (out200.extract 0 136).data == (shake256 "".toUTF8 136).data &&
  ((shake256 "abc".toUTF8 200).extract 0 64).data == (shake256 "abc".toUTF8 64).data &&
  (sha3_256 "".toUTF8).data != (keccak256 "".toUTF8).data &&
  (sha3_256 "".toUTF8).data != (shake256 "".toUTF8 32).data &&
  (keccak256 "".toUTF8).data != (shake256 "".toUTF8 32).data

/-! ## Axiom Fences -/

/--
info: 'IxMP.Hash.Keccak.pad101_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Hash.Keccak.pad101_injective

/--
info: 'IxMP.Hash.Keccak.pad101_domain_sep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Hash.Keccak.pad101_domain_sep

/--
info: 'IxMP.Hash.Keccak.iota_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Hash.Keccak.iota_involutive

/--
info: 'IxMP.Hash.Keccak.shake256_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Hash.Keccak.shake256_prefix

end IxCCTests.IxMP.KeccakTests
