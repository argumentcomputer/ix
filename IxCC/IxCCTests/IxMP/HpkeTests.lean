import IxMP.Protocol.HpkeProof

/-!
# Certified RFC 9180 HPKE Tests

Compile-time `#guard` KATs and axiom fences for `IxMP.Protocol.Hpke` and
`IxMP.Protocol.HpkeProof`:

- Official RFC 9180 Appendix A.2.1 (`DHKEM(X25519, HKDF-SHA256) + HKDF-SHA256 + ChaCha20Poly1305`,
  Base Mode): bit-for-bit `deriveKeyPair` (`skE, pkE, skR, pkR`), `encap`/`decap` (`enc`,
  `shared_secret`), `keySchedule` (`key`, `base_nonce`, `exporter_secret`), and `seq = 0`
  ciphertext + tag (`"Beauty is truth, truth beauty"`, `"Count-0"`).
- Multi-sequence `ctxSeal`/`ctxOpen` (`seq = 0, 1, 2`), `ctxExport`, low-order zero-point
  rejection, sequence overflow guard, and 1-bit tamper rejection across ciphertext, AAD, tag,
  and sequence number.
- End-to-end single-shot Base, PSK (with wrong-PSK rejection), and Auth (with wrong-sender
  rejection) KATs.
- `#guard_msgs in #print axioms` fences on `computeNonce_injective`, `ctxOpen_ctxSeal`,
  `ctxOpen_rejects_bad_tag`, and `ctxSeal_rejects_seq_overflow`.
-/

set_option autoImplicit false

open IxMP.Protocol.Hpke

namespace IxCCTests.IxMP.HpkeTests

/-! ## Hex & Bit-Flip Helpers -/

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

/-! ## Official RFC 9180 Appendix A.2.1 Base-Mode, Multi-Seq, Export & Tamper KATs -/

#guard
  let info := hexToBytes "4f6465206f6e2061204772656369616e2055726e"
  let ikmE := hexToBytes "909a9b35d3dc4713a5e72a4da274b55d3d3821a37e5d099e74a647db583a904b"
  let ikmR := hexToBytes "1ac01f181fdf9f352797655161c58b75c656a6cc2716dcb66372da835542e1df"
  let (skE, pkE) := deriveKeyPair ikmE
  let (skR, pkR) := deriveKeyPair ikmR
  let okKeys :=
    bytesToHex skE == "f4ec9b33b792c372c1d2c2063507b684ef925b8c75a42dbcbf57d63ccd381600" &&
    bytesToHex pkE == "1afa08d3dec047a643885163f1180476fa7ddb54c6a8029ea33f95796bf2ac4a" &&
    bytesToHex skR == "8057991eef8f1f1af18f4a9491d16a1ce333f695d4db8e38da75975c4478e0fb" &&
    bytesToHex pkR == "4310ee97d88cc1f088a5576c77ab0cf5c3ac797f3d95139c6c84b5429c59662a"
  match encap pkR skE with
  | none => false
  | some (ssS, enc) =>
    match decap enc skR with
    | none => false
    | some ssR =>
      let okKem :=
        bytesToHex enc == "1afa08d3dec047a643885163f1180476fa7ddb54c6a8029ea33f95796bf2ac4a" &&
        bytesToHex ssS == "0bbe78490412b4bbea4812666f7916932b828bba79942424abb65244930d69a7" &&
        ssS == ssR
      let ctxS0 := keySchedule modeBase ssS info ByteArray.empty ByteArray.empty
      let ctxR0 := keySchedule modeBase ssR info ByteArray.empty ByteArray.empty
      let okKs :=
        bytesToHex ctxS0.key ==
          "ad2744de8e17f4ebba575b3f5f5a8fa1f69c2a07f6e7500bc60ca6e3e3ec1c91" &&
        bytesToHex ctxS0.baseNonce == "5c4d98150661b848853b547f" &&
        bytesToHex ctxS0.exporterSecret ==
          "a3b010d4994890e2c6968a36f64470d3c824c8f5029942feb11e7a74b2921922"
      let pt0 := hexToBytes "4265617574792069732074727574682c20747275746820626561757479"
      let aad0 := hexToBytes "436f756e742d30"
      let ct0Exp :=
        "1c5250d8034ec2b784ba2cfd69dbdb8af406cfe3ff938e131f0def8c8b60b4db" ++
        "21993c62ce81883d2dd1b51a28"
      match ctxSeal ctxS0 aad0 pt0 with
      | none => false
      | some (ct0, ctxS1) =>
        match ctxOpen ctxR0 aad0 ct0 with
        | none => false
        | some (dec0, ctxR1) =>
          let okSeq0 :=
            bytesToHex ct0 == ct0Exp && dec0 == pt0 && ctxS1.seq == 1 && ctxR1.seq == 1
          let okTamper :=
            (ctxOpen ctxR0 aad0 (flipBitAt ct0 0 1)).isNone &&
            (ctxOpen ctxR0 (flipBitAt aad0 0 1) ct0).isNone &&
            (ctxOpen ctxR0 aad0 (flipBitAt ct0 (ct0.size - 1) 1)).isNone &&
            (ctxOpen ctxR1 aad0 ct0).isNone &&
            (ctxOpen ctxR0 aad0 (hexToBytes "deadbeef")).isNone &&
            (ctxSeal { ctxS0 with seq := maxSeq } aad0 pt0).isNone &&
            (encap (IxMP.Sig.Bls12381Sig.pushZeros 32 (ByteArray.emptyWithCapacity 32)) skE).isNone
          let pt1 := "second message".toUTF8
          let aad1 := "Count-1".toUTF8
          let pt2 := "third message".toUTF8
          let aad2 := "Count-2".toUTF8
          match ctxSeal ctxS1 aad1 pt1 with
          | none => false
          | some (ct1, ctxS2) =>
            match ctxOpen ctxR1 aad1 ct1 with
            | none => false
            | some (dec1, ctxR2) =>
              match ctxSeal ctxS2 aad2 pt2 with
              | none => false
              | some (ct2, ctxS3) =>
                match ctxOpen ctxR2 aad2 ct2 with
                | none => false
                | some (dec2, ctxR3) =>
                  let okMulti :=
                    dec1 == pt1 && dec2 == pt2 && ctxS3.seq == 3 && ctxR3.seq == 3
                  let expS := ctxExport ctxS0 "TestContext".toUTF8 32
                  let expR := ctxExport ctxR0 "TestContext".toUTF8 32
                  let expOther := ctxExport ctxS0 "OtherContext".toUTF8 32
                  let okExp := expS == expR && expS.size == 32 && expS != expOther
                  okKeys && okKem && okKs && okSeq0 && okTamper && okMulti && okExp

/-! ## Single-Shot Base, PSK & Auth Mode End-to-End KATs -/

#guard
  let info := "Ode on a Grecian Urn".toUTF8
  let aad := "associated-data".toUTF8
  let pt := "HPKE Base, PSK, and Auth modes verified".toUTF8
  let (skE, _) := deriveKeyPair
    (hexToBytes "909a9b35d3dc4713a5e72a4da274b55d3d3821a37e5d099e74a647db583a904b")
  let (skR, pkR) := deriveKeyPair
    (hexToBytes "1ac01f181fdf9f352797655161c58b75c656a6cc2716dcb66372da835542e1df")
  let (skS, pkS) := deriveKeyPair
    (hexToBytes "52c4a758a802cd8b936eceea314432798d5baf2d7e9235dc084ab1b9cfa2f736")
  let psk := "0123456789abcdef0123456789abcdef".toUTF8
  let pskId := "example-psk-id".toUTF8
  let okBase :=
    match hpkeSealBase pkR skE info aad pt with
    | some (enc, ct) => hpkeOpenBase enc skR info aad ct == some pt
    | none => false
  let okPsk :=
    match hpkeSealPsk pkR skE info psk pskId aad pt with
    | some (enc, ct) =>
      hpkeOpenPsk enc skR info psk pskId aad ct == some pt &&
      (hpkeOpenPsk enc skR info (flipBitAt psk 0 1) pskId aad ct).isNone
    | none => false
  let okAuth :=
    match hpkeSealAuth pkR skE skS info aad pt with
    | some (enc, ct) =>
      hpkeOpenAuth enc skR pkS info aad ct == some pt &&
      (hpkeOpenAuth enc skR pkR info aad ct).isNone
    | none => false
  okBase && okPsk && okAuth

/-! ## Axiom Fences -/

/--
info: 'IxMP.Protocol.Hpke.computeNonce_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Protocol.Hpke.computeNonce_injective

/--
info: 'IxMP.Protocol.Hpke.ctxOpen_ctxSeal' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Protocol.Hpke.ctxOpen_ctxSeal

/--
info: 'IxMP.Protocol.Hpke.ctxOpen_rejects_bad_tag' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Protocol.Hpke.ctxOpen_rejects_bad_tag

/--
info: 'IxMP.Protocol.Hpke.ctxSeal_rejects_seq_overflow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Protocol.Hpke.ctxSeal_rejects_seq_overflow

/--
info: 'IxMP.Protocol.Hpke.hpkeOpenBase_hpkeSealBase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Protocol.Hpke.hpkeOpenBase_hpkeSealBase

end IxCCTests.IxMP.HpkeTests
