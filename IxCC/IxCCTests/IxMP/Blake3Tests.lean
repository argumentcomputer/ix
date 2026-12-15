import IxMP.Hash.Blake3Proof

/-!
# Certified BLAKE3 Hash, Keyed MAC, KDF & XOF Tests

Compile-time `#guard` KATs (official BLAKE3 `test_vectors.json`) and axiom fences for
`IxMP.Hash.Blake3` and `IxMP.Hash.Blake3Proof`:

- Standard `blake3Hash` KATs: `input_len = 0, 1, 64, 65, 1024, 1025, 2049` (bytes `i % 251`) and
  `"abc"`.
- Official `blake3KeyedHash` KATs (key `"whats the Elvish word for friend"`, `input_len = 0, 1025`).
- Official `blake3DeriveKey` KATs (context `"BLAKE3 2019-12-27 16:29:52 test vectors context"`,
  `input_len = 0, 64`).
- 131-byte extendable-output (`blake3Xof`) check and prefix consistency checks (`takeBytes`).
- `#guard_msgs in #print axioms` fences on `blake3Hash_size`, `blake3Xof_prefix`,
  `blake3_iv_nothing_up_my_sleeve`, `blake3_domain_separation`, and
  `parent_leaf_collision_reduction`.
-/

set_option autoImplicit false

open IxMP.Hash.Blake3

namespace IxCCTests.IxMP.Blake3Tests

/-! ## Hex & Official Test-Vector Input Generator (`i % 251`) -/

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

private def genTestInputLoop : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out => genTestInputLoop rem (i + 1) (out.push (UInt8.ofNat (i % 251)))

private def testInput (n : Nat) : ByteArray :=
  genTestInputLoop n 0 (ByteArray.emptyWithCapacity n)

private def officialKey : ByteArray :=
  "whats the Elvish word for friend".toUTF8

private def officialContext : String :=
  "BLAKE3 2019-12-27 16:29:52 test vectors context"

/-! ## Standard `blake3Hash` Official Test Vectors -/

-- input_len = 0 (empty)
#guard bytesToHex (blake3Hash (testInput 0)) ==
  "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"

-- input_len = 1 ([0x00])
#guard bytesToHex (blake3Hash (testInput 1)) ==
  "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"

-- "abc"
#guard bytesToHex (blake3Hash "abc".toUTF8) ==
  "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"

-- input_len = 64 (exact 1 block)
#guard bytesToHex (blake3Hash (testInput 64)) ==
  "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"

-- input_len = 65 (2 blocks in 1 chunk)
#guard bytesToHex (blake3Hash (testInput 65)) ==
  "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee"

-- input_len = 1024 (exact 1 chunk = 16 blocks)
#guard bytesToHex (blake3Hash (testInput 1024)) ==
  "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"

-- input_len = 1025 (2 chunks — binary Merkle PARENT node)
#guard bytesToHex (blake3Hash (testInput 1025)) ==
  "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"

-- input_len = 2049 (3 chunks — asymmetric binary Merkle tree)
#guard bytesToHex (blake3Hash (testInput 2049)) ==
  "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"

/-! ## Official `blake3KeyedHash` & `blake3DeriveKey` Test Vectors -/

-- keyed_hash, input_len = 0
#guard bytesToHex (blake3KeyedHash officialKey (testInput 0)) ==
  "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26"

-- keyed_hash, input_len = 1025
#guard bytesToHex (blake3KeyedHash officialKey (testInput 1025)) ==
  "357dc55de0c7e382c900fd6e320acc04146be01db6a8ce7210b7189bd664ea69"

-- derive_key, input_len = 0
#guard bytesToHex (blake3DeriveKey officialContext (testInput 0)) ==
  "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d"

-- derive_key, input_len = 64
#guard bytesToHex (blake3DeriveKey officialContext (testInput 64)) ==
  "a5c4a7053fa86b64746d4bb688d06ad1f02a18fce9afd3e818fefaa7126bf73e"

/-! ## 131-Byte XOF Output & Prefix Consistency Checks -/

private def xofEmpty131Expected : String :=
  "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" ++
  "e00f03e7b69af26b7faaf09fcd333050338ddfe085b8cc869ca98b206c08243a" ++
  "26f5487789e8f660afe6c99ef9e0c52b92e7393024a80459cf91f476f9ffdbda" ++
  "7001c22e159b402631f277ca96f2defdf1078282314e763699a31c5363165421" ++
  "cce14d"

#guard bytesToHex (blake3Xof (testInput 0) 131) == xofEmpty131Expected
#guard (blake3Xof (testInput 0) 131).size == 131
#guard takeBytes (blake3Xof (testInput 0) 131) 32 == blake3Hash (testInput 0)
#guard takeBytes (blake3Xof (testInput 0) 131) 64 == blake3Xof (testInput 0) 64
#guard takeBytes (blake3Xof (testInput 0) 131) 65 == blake3Xof (testInput 0) 65
#guard takeBytes (blake3Xof (testInput 1025) 131) 32 == blake3Hash (testInput 1025)

/-! ## Axiom Fences -/

/--
info: 'IxMP.Hash.Blake3.blake3Hash_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Hash.Blake3.blake3Hash_size

/--
info: 'IxMP.Hash.Blake3.blake3Xof_prefix' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Hash.Blake3.blake3Xof_prefix

/--
info: 'IxMP.Hash.Blake3.blake3_iv_nothing_up_my_sleeve' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Hash.Blake3.blake3_iv_nothing_up_my_sleeve

/--
info: 'IxMP.Hash.Blake3.blake3_domain_separation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Hash.Blake3.blake3_domain_separation

/--
info: 'IxMP.Hash.Blake3.parent_leaf_collision_reduction' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Hash.Blake3.parent_leaf_collision_reduction

end IxCCTests.IxMP.Blake3Tests
