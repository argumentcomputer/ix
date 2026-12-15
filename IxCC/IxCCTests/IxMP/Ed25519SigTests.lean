import IxMP.Sig.Ed25519SigProof

/-!
# Official RFC 8032 §7.1 Ed25519 Test Vectors & Axiom Fences (`IxCCTests.IxMP.Ed25519SigTests`)

Checks all 3 official RFC 8032 §7.1 Ed25519 test vectors bit-for-bit across public key
derivation (`ed25519PublicKey`), deterministic signing (`ed25519Sign`), and cofactored
verification (`ed25519Verify`), verifies 6 negative tampering and `S + L` malleability attacks,
and fences all main theorems to strictly standard Lean axioms.
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.Ed25519SigTests

open IxMP.Fixed
open IxMP.Sig.Ed25519Sig

private def hexNibble (c : Char) : UInt8 :=
  if '0' ≤ c && c ≤ '9' then UInt8.ofNat (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then UInt8.ofNat (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then UInt8.ofNat (c.toNat - 'A'.toNat + 10)
  else 0

private def hexListToBytes : List Char → List UInt8
  | hi :: lo :: rest => ((hexNibble hi <<< 4) ||| hexNibble lo) :: hexListToBytes rest
  | _ => []

private def hexToBytes (s : String) : ByteArray :=
  ByteArray.mk (hexListToBytes s.toList).toArray

private def hexChar (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def bytesToHex (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun b =>
    [hexChar (b.toNat / 16), hexChar (b.toNat % 16)]

private def flipBit (bs : ByteArray) (idx : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := bs.size) fun i =>
    let b := bs.data[i.val]'i.isLt
    if i.val == idx then b ^^^ 0x01 else b

/-! ## RFC 8032 §7.1 TEST 1 (empty message `""`) -/

private def seed1 : ByteArray :=
  hexToBytes "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"

private def pk1Expected : String :=
  "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

private def sig1Expected : String :=
  "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155" ++
  "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"

#guard bytesToHex (ed25519PublicKey seed1) == pk1Expected

#guard
  let pk := ed25519PublicKey seed1
  let sig := ed25519Sign seed1 ByteArray.empty
  bytesToHex sig == sig1Expected && ed25519Verify pk ByteArray.empty sig == true

/-! ## RFC 8032 §7.1 TEST 2 (1-byte message `0x72`) -/

private def seed2 : ByteArray :=
  hexToBytes "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"

private def pk2Expected : String :=
  "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"

private def sig2Expected : String :=
  "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da" ++
  "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"

#guard bytesToHex (ed25519PublicKey seed2) == pk2Expected

#guard
  let msg := hexToBytes "72"
  let pk := ed25519PublicKey seed2
  let sig := ed25519Sign seed2 msg
  bytesToHex sig == sig2Expected && ed25519Verify pk msg sig == true

/-! ## RFC 8032 §7.1 TEST 3 (2-byte message `0xaf82`) -/

private def seed3 : ByteArray :=
  hexToBytes "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7"

private def pk3Expected : String :=
  "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"

private def sig3Expected : String :=
  "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac" ++
  "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"

#guard bytesToHex (ed25519PublicKey seed3) == pk3Expected

#guard
  let msg := hexToBytes "af82"
  let pk := ed25519PublicKey seed3
  let sig := ed25519Sign seed3 msg
  bytesToHex sig == sig3Expected && ed25519Verify pk msg sig == true

/-! ## Negative Tampering & `S + L` Malleability Rejection Tests -/

#guard
  let pk := hexToBytes pk1Expected
  let sig := hexToBytes sig1Expected
  let rBytes := sig.extract 0 32
  let sVal := bytesToNatLE (sig.extract 32 64)
  let malleatedSig := rBytes ++ natToBytesLE32 (sVal + edOrderLNat)
  !ed25519Verify pk (hexToBytes "00") sig &&
  !ed25519Verify pk ByteArray.empty (flipBit sig 0) &&
  !ed25519Verify pk ByteArray.empty (flipBit sig 32) &&
  !ed25519Verify (flipBit pk 0) ByteArray.empty sig &&
  !ed25519Verify pk ByteArray.empty malleatedSig &&
  !ed25519Verify (pk.extract 0 31) ByteArray.empty sig &&
  !ed25519Verify pk ByteArray.empty (sig.extract 0 63)

/-! ## Axiom Fences -/

/--
info: 'IxMP.Sig.Ed25519Sig.ed25519Sign_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Sig.Ed25519Sig.ed25519Sign_size

/--
info: 'IxMP.Sig.Ed25519Sig.ed25519Sign_S_lt_L' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Sig.Ed25519Sig.ed25519Sign_S_lt_L

/--
info: 'IxMP.Sig.Ed25519Sig.ed25519Verify_rejects_noncanonical_S' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Sig.Ed25519Sig.ed25519Verify_rejects_noncanonical_S

/--
info: 'IxMP.Sig.Ed25519Sig.bytesToNatLE_natToBytesLE32' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Sig.Ed25519Sig.bytesToNatLE_natToBytesLE32

end IxCCTests.IxMP.Ed25519SigTests
