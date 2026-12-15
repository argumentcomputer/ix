import IxMP.Hash.Sha2Proof

/-!
# Official NIST FIPS 180-4 & RFC 4231 Test Vectors + Axiom Fences (`IxCCTests.IxMP.Sha2Tests`)

Verifies SHA-256 and SHA-512 against official NIST FIPS 180-4 test vectors (empty, `"abc"`,
56-byte, and 112-byte multi-block inputs), HMAC-SHA256 and HMAC-SHA512 against RFC 4231 test
cases 1, 2, 3, 4, and 6 (including key > block size), and fences all Merkle-Damgård theorems to
strictly standard Lean axioms.
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.Sha2Tests

open IxMP.Hash.Sha2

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

private def seqBytes (start count : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := count) fun i => UInt8.ofNat (start + i.val)

/-! ## NIST FIPS 180-4 SHA-256 Official Test Vectors -/

#guard sha256Init.h0 == 0x6a09e667 && sha256K.size == 64 && sha256K[0]?.getD 0 == 0x428a2f98

#guard bytesToHex (sha256 "".toUTF8) ==
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

#guard bytesToHex (sha256 "abc".toUTF8) ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

#guard bytesToHex (sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8) ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

#guard
  let msg112 :=
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
    "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
  bytesToHex (sha256 msg112.toUTF8) ==
    "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"

/-! ## NIST FIPS 180-4 SHA-512 Official Test Vectors -/

#guard sha512Init.h0 == 0x6a09e667f3bcc908 && sha512K.size == 80 &&
  sha512K[0]?.getD 0 == 0x428a2f98d728ae22

#guard bytesToHex (sha512 "".toUTF8) ==
  "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce" ++
  "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"

#guard bytesToHex (sha512 "abc".toUTF8) ==
  "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
  "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"

#guard
  let msg112 :=
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
    "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
  bytesToHex (sha512 msg112.toUTF8) ==
    "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018" ++
    "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"

/-! ## RFC 4231 HMAC-SHA256 & HMAC-SHA512 Official Test Vectors -/

#guard
  let key := repeatByte 0x0b 20
  let data := "Hi There".toUTF8
  bytesToHex (hmacSha256 key data) ==
    "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7" &&
  bytesToHex (hmacSha512 key data) ==
    "87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cde" ++
    "daa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854"

#guard
  let key := "Jefe".toUTF8
  let data := "what do ya want for nothing?".toUTF8
  bytesToHex (hmacSha256 key data) ==
    "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843" &&
  bytesToHex (hmacSha512 key data) ==
    "164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea250554" ++
    "9758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737"

#guard
  let key := repeatByte 0xaa 20
  let data := repeatByte 0xdd 50
  bytesToHex (hmacSha256 key data) ==
    "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe" &&
  bytesToHex (hmacSha512 key data) ==
    "fa73b0089d56a284efb0f0756c890be9b1b5dbdd8ee81a3655f83e33b2279d39" ++
    "bf3e848279a722c806b485a47e67c807b946a337bee8942674278859e13292fb"

#guard
  let key := seqBytes 1 25
  let data := repeatByte 0xcd 50
  bytesToHex (hmacSha256 key data) ==
    "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b" &&
  bytesToHex (hmacSha512 key data) ==
    "b0ba465637458c6990e5a8c5f61d4af7e576d97ff94b872de76f8050361ee3db" ++
    "a91ca5c11aa25eb4d679275cc5788063a5f19741120c4f2de2adebeb10a298dd"

#guard
  let key := repeatByte 0xaa 131
  let data := "Test Using Larger Than Block-Size Key - Hash Key First".toUTF8
  bytesToHex (hmacSha256 key data) ==
    "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54" &&
  bytesToHex (hmacSha512 key data) ==
    "80b24263c7c1a3ebb71493c1dd7be8b49b46d1f41b4aeec1121b013783f8f352" ++
    "6b56d037e05f2598bd0fd2215d6a1e5295e64f73f63f0aec8b915a985d786598"

/-! ## Axiom Fences -/

/--
info: 'IxMP.Hash.Sha2.sha256_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Hash.Sha2.sha256_size

/--
info: 'IxMP.Hash.Sha2.sha256Pad_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Hash.Sha2.sha256Pad_injective

/--
info: 'IxMP.Hash.Sha2.sha256_collision_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Hash.Sha2.sha256_collision_reduction

/--
info: 'IxMP.Hash.Sha2.sha512Pad_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Hash.Sha2.sha512Pad_injective

/--
info: 'IxMP.Hash.Sha2.sha512_collision_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Hash.Sha2.sha512_collision_reduction

end IxCCTests.IxMP.Sha2Tests
