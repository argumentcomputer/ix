import IxMP.Sig.Bls12381SigProof

/-!
# Certified HKDF-SHA256, `expand_message_xmd` & BLS12-381 Aggregate Signature Tests

Compile-time `#guard` KATs and axiom fences for `IxMP.Sig.Bls12381Sig` and
`IxMP.Sig.Bls12381SigProof`:

- Official RFC 5869 Appendix A Test Cases 1, 2, 3 (HKDF-SHA256 PRK & OKM + prefix consistency).
- Official RFC 9380 Appendix K.1 `expand_message_xmd` (SHA-256) test vectors.
- Official IETF BLS KeyGen (`draft-irtf-cfrg-bls-signature` §2.3 / EIP-2333) test vector.
- End-to-end BLS12-381 signature, 3-signer `FastAggregateVerify`, 2-signer distinct-message
  `AggregateVerify`, tampering rejections, and rogue-identity rejections (consolidated into one
  `#guard` block so key/signature derivation runs once).
- `#guard_msgs in #print axioms` fences on `hkdfExpand_prefix`, `blsKeyGen_lt_r`,
  `blsVerify_rejects_identity_pk`, and `bls_fast_aggregate_exponent_sound`.
-/

set_option autoImplicit false

open IxMP.Curve.Bls12381
open IxMP.Sig.Bls12381Sig

namespace IxCCTests.IxMP.Bls12381SigTests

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

/-! ## Official RFC 5869 Appendix A HKDF-SHA256 Test Cases 1, 2, 3 -/

-- Test Case 1 (basic SHA-256)
#guard
  let ikm := hexToBytes "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"
  let salt := hexToBytes "000102030405060708090a0b0c"
  let info := hexToBytes "f0f1f2f3f4f5f6f7f8f9"
  let prk := hkdfExtract salt ikm
  let okm := hkdfExpand prk info 42
  bytesToHex prk ==
    "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5" &&
  bytesToHex okm ==
    ("3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf" ++
     "34007208d5b887185865") &&
  takeBytes okm 32 == hkdfExpand prk info 32

-- Test Case 2 (longer 80-byte inputs, 82-byte output)
#guard
  let ikm := hexToBytes
    ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f" ++
     "202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f" ++
     "404142434445464748494a4b4c4d4e4f")
  let salt := hexToBytes
    ("606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f" ++
     "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f" ++
     "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf")
  let info := hexToBytes
    ("b0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecf" ++
     "d0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeef" ++
     "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")
  let prk := hkdfExtract salt ikm
  let okm := hkdfSha256 salt ikm info 82
  bytesToHex prk ==
    "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244" &&
  bytesToHex okm ==
    ("b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c" ++
     "59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71" ++
     "cc30c58179ec3e87c14c01d5c1f3434f1d87") &&
  takeBytes okm 42 == hkdfExpand prk info 42

-- Test Case 3 (zero-length salt & info)
#guard
  let ikm := hexToBytes "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"
  let prk := hkdfExtract ByteArray.empty ikm
  let okm := hkdfExpand prk ByteArray.empty 42
  bytesToHex prk ==
    "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04" &&
  bytesToHex okm ==
    ("8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d" ++
     "9d201395faa4b61a96c8")

/-! ## Official RFC 9380 Appendix K.1 `expand_message_xmd` (SHA-256) KATs -/

#guard
  let dst := "QUUX-V01-CS02-with-expander-SHA256-128".toUTF8
  bytesToHex (expandMessageXmd ByteArray.empty dst 32) ==
    "68a985b87eb6b46952128911f2a4412bbc302a9d759667f87f7a21d803f07235" &&
  bytesToHex (expandMessageXmd "abc".toUTF8 dst 32) ==
    "d8ccab23b5985ccea865c6c97b6e5b8350e794e603b4b97902f53a8a0d605615" &&
  bytesToHex (expandMessageXmd "abcdef0123456789".toUTF8 dst 32) ==
    "eff31487c770a893cfb36f912fbfcbff40d5661771ca4b2cb4eafe524333f5c1" &&
  (expandMessageXmd "abc".toUTF8 dst 48).size == 48 &&
  (expandMessageXmd "abc".toUTF8 dst 128).size == 128

/-! ## Official IETF BLS KeyGen / EIP-2333 Test Case 1 -/

#guard
  let seed := hexToBytes "3141592653589793238462643383279502884197169399375105820974944592"
  blsKeyGen seed ByteArray.empty ==
    29757020647961307431480504535336562678282505419141012933316116377660817309383

/-! ## End-to-End BLS12-381 Signature, FastAggregateVerify & AggregateVerify KATs -/

#guard
  let dst := blsDefaultDst
  let m1 := "hello BLS12-381".toUTF8
  let m2 := "distinct message".toUTF8
  let mBad := "tampered message".toUTF8
  let sk1 := blsKeyGen
    (hexToBytes "3141592653589793238462643383279502884197169399375105820974944592")
    ByteArray.empty
  let sk2 := blsKeyGen "signer-2-seed-for-bls12381-kats!".toUTF8 ByteArray.empty
  let sk3 := blsKeyGen "signer-3-seed-for-bls12381-kats!".toUTF8 ByteArray.empty
  let pk1 := blsSkToPk sk1
  let pk2 := blsSkToPk sk2
  let pk3 := blsSkToPk sk3
  let sig1 := blsSign sk1 dst m1
  let sig2 := blsSign sk2 dst m1
  let sig3 := blsSign sk3 dst m1
  let sig2m2 := blsSign sk2 dst m2
  let fastAgg := blsAggregate [sig1, sig2, sig3]
  let distAgg := blsAggregate [sig1, sig2m2]
  -- Single-signer verification + negative checks
  blsVerify pk1 dst m1 sig1 &&
  blsVerifyMultiPairing pk1 dst m1 sig1 &&
  !blsVerifyMultiPairing pk1 dst mBad sig1 &&
  !blsVerifyMultiPairing pk1 dst m1 (G2Proj.neg sig1) &&
  !blsVerifyMultiPairing pk2 dst m1 sig1 &&
  !blsVerify G1Proj.zero dst m1 sig1 &&
  -- 3-signer same-message FastAggregateVerify + negative & rogue-identity checks
  blsFastAggregateVerify [pk1, pk2, pk3] dst m1 fastAgg &&
  !blsFastAggregateVerify [pk1, pk2, pk3] dst mBad fastAgg &&
  !blsFastAggregateVerify [pk1, G1Proj.zero, pk3] dst m1 fastAgg &&
  !blsFastAggregateVerify [] dst m1 fastAgg &&
  -- 2-signer distinct-message AggregateVerify + negative & rogue-identity checks
  blsAggregateVerify [(pk1, m1), (pk2, m2)] dst distAgg &&
  !blsAggregateVerify [(pk1, m1), (pk2, mBad)] dst distAgg &&
  !blsAggregateVerify [(pk1, m1), (G1Proj.zero, m2)] dst distAgg &&
  !blsAggregateVerify [] dst distAgg

/-! ## Axiom Fences -/

/--
info: 'IxMP.Sig.Bls12381Sig.hkdfExpand_prefix' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Sig.Bls12381Sig.hkdfExpand_prefix

/--
info: 'IxMP.Sig.Bls12381Sig.blsKeyGen_lt_r' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Sig.Bls12381Sig.blsKeyGen_lt_r

/--
info: 'IxMP.Sig.Bls12381Sig.blsVerify_rejects_identity_pk' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Sig.Bls12381Sig.blsVerify_rejects_identity_pk

/--
info: 'IxMP.Sig.Bls12381Sig.bls_fast_aggregate_exponent_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Sig.Bls12381Sig.bls_fast_aggregate_exponent_sound

end IxCCTests.IxMP.Bls12381SigTests
