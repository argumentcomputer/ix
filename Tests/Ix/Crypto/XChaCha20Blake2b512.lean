/-
  Tests for `Ix.Crypto.Aead.XChaCha20Blake2b512` (`EA 09`, `CMT-4`):
  - Official RFC 8439 §2.3.2 ChaCha20 block KAT.
  - Official `draft-irtf-cfrg-xchacha` §2.2.1 `HChaCha20` KAT.
  - Seal/open round-trips (0 B, 1 B, 64 B, 130 B).
  - Negative tamper tests: header, version, nonce, AAD, ciphertext, tag, truncation, bad key size.
  - Explicit `CMT-4` cross-key commitment test.
  - Constant-time byte-equality (`ctEq`) checks.

  Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
  `partial`, `@[extern]`, or `Lean.Json`.
-/

module

public import Ix.Crypto.Aead.XChaCha20Blake2b512

set_option autoImplicit false

@[expose] public section

namespace Tests.Ix.Crypto.XChaCha20Blake2b512

open _root_.Ix
open _root_.Ix.TagRegistry
open _root_.Ix.Crypto.Blake2b512
open _root_.Ix.Crypto.Aead.XChaCha20Blake2b512

def assertTrue (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL Tests.Ix.Crypto.XChaCha20Blake2b512: {name}"

def mkSeqBytes (start len : Nat) : ByteArray :=
  ByteArray.mk <| (List.range len).toArray.map (fun i => ((start + i) % 256).toUInt8)

def hexToBytes! (hex : String) : ByteArray :=
  match Digest64.hexBytes? hex.toList ByteArray.empty with
  | some bs => bs
  | none => ByteArray.empty

def flipByte (bs : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx]'h ^^^ mask) h
  else
    bs

/-- RFC 8439 §2.3.2 ChaCha20 block KAT inputs & expected 64-byte block. -/
def rfc8439Key : ByteArray := mkSeqBytes 0 32

def rfc8439Nonce12 : ByteArray :=
  ByteArray.mk #[0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00]

def rfc8439ExpectedHex : String :=
  "10f1e7e4d13b5915500fdd1fa32071c4" ++
  "c7d1f4c733c068030422aa9ac3d46c4e" ++
  "d2826446079faa0914c2d705d98b02a2" ++
  "b5129cd1de164eb9cbd083e8a2503c4e"

/-- `draft-irtf-cfrg-xchacha` §2.2.1 `HChaCha20` KAT inputs & expected 32-byte subkey. -/
def xchachaNonce16 : ByteArray :=
  ByteArray.mk #[
    0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a,
    0x00, 0x00, 0x00, 0x00, 0x31, 0x41, 0x59, 0x27
  ]

def hchachaExpectedHex : String :=
  "82413b4227b27bfed30e42508a877d73" ++
  "a0f9e4d58a74a853c12ec41326d3ecdc"

def hexOfBytes (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun (b : UInt8) =>
    [Digest64.hexDigit (b >>> 4), Digest64.hexDigit (b &&& 15)]

-- Compile-time checks for frozen EA 09 header and pure KATs.
example : envelopeHeader.data.toList = [0xEA, 0x09, 0x00, 0x06] := envelopeHeader_bytes
example : peekHeader envelopeHeader = .ok ⟨.sealedEnvelope, some IxVersion.current, 4, none⟩ :=
  header_roundtrip

def runAll : IO Unit := do
  -- 1. Official RFC 8439 §2.3.2 ChaCha20 block KAT.
  let blk := chacha20Block rfc8439Key 1 rfc8439Nonce12
  let blkExpected := hexToBytes! rfc8439ExpectedHex
  assertTrue "rfc8439_block_size" (blk.size == 64)
  assertTrue "rfc8439_block_kat" (blk == blkExpected && hexOfBytes blk == rfc8439ExpectedHex)

  -- 2. Official draft-irtf-cfrg-xchacha §2.2.1 HChaCha20 KAT.
  let sub := hchacha20 rfc8439Key xchachaNonce16
  let subExpected := hexToBytes! hchachaExpectedHex
  assertTrue "hchacha20_size" (sub.size == 32)
  assertTrue "hchacha20_kat" (sub == subExpected && hexOfBytes sub == hchachaExpectedHex)

  -- 3. Constant-time byte equality checks.
  assertTrue "ctEq_eq_empty" (ctEq ByteArray.empty ByteArray.empty)
  assertTrue "ctEq_eq_seq" (ctEq blk blkExpected)
  assertTrue "ctEq_diff_first" (!ctEq blk (flipByte blk 0 0x01))
  assertTrue "ctEq_diff_last" (!ctEq blk (flipByte blk 63 0x80))
  assertTrue "ctEq_diff_len" (!ctEq blk (blk.push 0x00))

  -- 4. Stream cipher XOR involution sanity check across block boundaries.
  let key1 := mkSeqBytes 0x10 32
  let key2 := flipByte key1 31 0x01
  let nonce1 := mkSeqBytes 0x40 24
  let nonce2 := flipByte nonce1 0 0x80
  let aad1 := mkSeqBytes 0xA0 17
  let aad2 := flipByte aad1 0 0x01
  for len in [0, 1, 64, 130] do
    let pt := mkSeqBytes 0x21 len
    let ct := xchacha20Xor key1 nonce1 1 pt
    assertTrue s!"xchacha20_xor_len_{len}" (xchacha20Xor key1 nonce1 1 ct == pt)

    -- 5. Seal/open round-trip tests (0 B, 1 B, 64 B, 130 B).
    match sealEnvelope key1 nonce1 aad1 pt with
    | none => throw <| IO.userError s!"FAIL sealEnvelope returned none for len={len}"
    | some env =>
      assertTrue s!"envelope_size_len_{len}" (env.size == 92 + len)
      assertTrue s!"envelope_header_len_{len}"
        (env.extract 0 4 == ByteArray.mk #[0xEA, 0x09, 0x00, 0x06])
      assertTrue s!"open_roundtrip_len_{len}" (open? key1 aad1 env == some pt)

  -- 6. Negative tamper matrix on a 130-byte plaintext envelope.
  let pt := mkSeqBytes 0x55 130
  let some env := sealEnvelope key1 nonce1 aad1 pt
    | throw <| IO.userError "FAIL sealEnvelope returned none"
  assertTrue "tamper_header_bank" (open? key1 aad1 (flipByte env 0 0x01) == none)
  assertTrue "tamper_header_kind" (open? key1 aad1 (flipByte env 1 0x01) == none)
  assertTrue "tamper_version_major" (open? key1 aad1 (flipByte env 2 0x01) == none)
  assertTrue "tamper_version_minor" (open? key1 aad1 (flipByte env 3 0x01) == none)
  assertTrue "tamper_nonce_head" (open? key1 aad1 (flipByte env 4 0x01) == none)
  assertTrue "tamper_nonce_tail" (open? key1 aad1 (flipByte env 27 0x80) == none)
  assertTrue "tamper_tag_first" (open? key1 aad1 (flipByte env 28 0x01) == none)
  assertTrue "tamper_tag_last" (open? key1 aad1 (flipByte env 91 0x80) == none)
  assertTrue "tamper_ct_first" (open? key1 aad1 (flipByte env 92 0x01) == none)
  assertTrue "tamper_ct_last" (open? key1 aad1 (flipByte env (env.size - 1) 0x80) == none)
  assertTrue "tamper_aad" (open? key1 aad2 env == none)
  assertTrue "tamper_aad_empty" (open? key1 ByteArray.empty env == none)
  assertTrue "dev_version_rejected" (open? key1 aad1 (flipByte env 2 0xFF) == none)

  -- Truncation and wrong key/nonce length rejections.
  for sz in [0, 3, 4, 27, 28, 91] do
    assertTrue s!"truncated_{sz}" (open? key1 aad1 (env.extract 0 sz) == none)
  assertTrue "short_key_seal" (sealEnvelope (key1.extract 0 31) nonce1 aad1 pt == none)
  assertTrue "long_key_seal" (sealEnvelope (key1.push 0) nonce1 aad1 pt == none)
  assertTrue "short_nonce_seal" (sealEnvelope key1 (nonce1.extract 0 23) aad1 pt == none)
  assertTrue "short_key_open" (open? (key1.extract 0 31) aad1 env == none)

  -- 7. Explicit CMT-4 cross-key commitment tests.
  let dk1 := deriveKeys key1 nonce1
  let dk2 := deriveKeys key2 nonce1
  assertTrue "cmt4_distinct_encKey" (dk1.encKey != dk2.encKey)
  assertTrue "cmt4_distinct_macKey" (dk1.macKey != dk2.macKey)
  assertTrue "cmt4_distinct_commitKey" (dk1.commitKey != dk2.commitKey)
  assertTrue "cmt4_key_independence"
    (dk1.encKey != dk1.macKey.extract 0 32 &&
     dk1.encKey != dk1.commitKey.extract 0 32 &&
     dk1.macKey != dk1.commitKey)
  let some envK2 := sealEnvelope key2 nonce1 aad1 pt
    | throw <| IO.userError "FAIL sealEnvelope k2 returned none"
  assertTrue "cmt4_distinct_tags" (env.extract 28 92 != envK2.extract 28 92)
  assertTrue "cmt4_cross_key_open_none" (open? key2 aad1 env == none)
  assertTrue "cmt4_cross_key_open_rev_none" (open? key1 aad1 envK2 == none)
  -- Attempt to transplant (k1, n1, aad1, ct, tag) under (k2, n2, aad2).
  let some dEnv1 := decodeEnvelope? env
    | throw <| IO.userError "FAIL decodeEnvelope? env"
  let transplanted := encodeEnvelope ⟨nonce2, dEnv1.tag, dEnv1.ciphertext⟩
  assertTrue "cmt4_transplant_none" (open? key2 aad2 transplanted == none)
  assertTrue "cmt4_same_key_diff_nonce_none" (open? key1 aad1 transplanted == none)

  -- 8. Exact `seal` envelope codec round-trip.
  assertTrue "decode_encode_env"
    (match decodeEnvelope? env with
     | some d => encodeEnvelope d == env
     | none => false)

  IO.println "OK Tests.Ix.Crypto.XChaCha20Blake2b512"

end Tests.Ix.Crypto.XChaCha20Blake2b512
