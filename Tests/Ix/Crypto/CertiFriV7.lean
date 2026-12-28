/-
  Test executable & compile-time proofs for `CertiFRI v7-128` (`F9 00`) &
  `v7-128-zk` (`F9 02`) specs (`Ix.Cert.V7.{Params,Envelope,Transcript}`),
  including Lean↔Rust parity vectors against `multi-stark`
  (`Blake2b512V7Challenger::<ExtVal6>`), `< p` rejection sampling checks,
  and fail-closed header/CDHZ25/batch-row-budget rejections.
-/

module

public import Ix.Cert.V7

set_option autoImplicit false

@[expose] public section

namespace Tests.Ix.Crypto.CertiFriV7

open Ix.Cert.V7
open Ix.Crypto.Blake2b512

def hexVal? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

def hexToBytes (s : String) : ByteArray :=
  let cs := s.toList
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: rest, acc =>
      match hexVal? a, hexVal? b with
      | some hi, some lo => go rest (acc.push ((hi <<< 4) ||| lo))
      | _, _ => acc
    | _, acc => acc
  go cs ByteArray.empty

def bytesToHex (bs : ByteArray) : String :=
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)
  Id.run do
    let mut out := ""
    for i in [0:bs.size] do
      let b := (bs.get! i).toNat
      out := out.push (hexDigit (b / 16))
      out := out.push (hexDigit (b % 16))
    return out

def digestOfHex (s : String) : Digest64 :=
  (Digest64.ofBytesAt? (hexToBytes s) 0).getD Digest64.zero

def encodeU64LEList (xs : List UInt64) : ByteArray :=
  xs.foldl (fun acc w => pushWord64 acc w) ByteArray.empty

/-- Exact Rust parity vectors from `multi-stark`
`v7_cdhz25_params_budget_and_fp6_roundtrip` (`seed = "ix-v7-parity-seed"`,
`observe_field(42)`, `sample_challenge::<ExtVal6>()`). -/
def expectedS0Hex : String :=
  "158eedc2c2957beecfa46b2c667a021a62b527e294daf76018c8ddfd2a0ef3d651321716b1f62e790fc9b3e3a37b1a51f38bd58994a452b51c0eb4d2203f00be"

def expectedS1Hex : String :=
  "1ed06ba1f0f9533ac1cbc7c35156fa35c529a43a9a8a08d25ff3a5cc7c259ad59cfdf2e3a729d719d0937cbad3eb71b950c077104165385f40124b02f8549d01"

def expectedCh6Hex : String :=
  "6022cddfd8b11dae5b307cd2a45b5474f0a64f4478e416d23c1b762d947c0c74c04b078bc16e1d442adb62f8f90bc265"

def assertEq (label : String) (cond : Bool) (detail : String := "") : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL [{label}]{if detail.isEmpty then "" else ": " ++ detail}"

def isErr (r : Except HeaderError V7Header) (e : HeaderError) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

/-- Executable test suite for `Ix.Cert.V7`. -/
def runAll : IO Unit := do
  -- 1. Lean↔Rust adaptive transcript parity (0 divergences)
  let seed := "ix-v7-parity-seed".toUTF8
  let c0 := V7Challenger.init seed .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch
  assertEq "parity_s0_round" (c0.round == 0)
  assertEq "parity_s0_bytes" (bytesToHex c0.state.toBytes == expectedS0Hex)
    s!"got={bytesToHex c0.state.toBytes}"

  let c1 := (c0.observeU64 42).flushIfPending
  assertEq "parity_s1_round" (c1.round == 1)
  assertEq "parity_s1_bytes" (bytesToHex c1.state.toBytes == expectedS1Hex)
    s!"got={bytesToHex c1.state.toBytes}"

  let (_, ch6Opt) := c1.sampleExt6
  match ch6Opt with
  | none => throw <| IO.userError "FAIL [parity_ch6]: sampleExt6 returned none"
  | some ch6 =>
    let chHex := bytesToHex (encodeU64LEList ch6)
    assertEq "parity_ch6_len" (ch6.length == 6)
    assertEq "parity_ch6_bytes" (chHex == expectedCh6Hex) s!"got={chHex}"
    assertEq "parity_ch6_canonical" (ch6.all (fun w => w.toNat < goldilocksOrder))

  -- 2. `< p` rejection sampling skips non-canonical words `>= 2^64 - 2^32 + 1`
  let nonCanon : UInt64 := 0xFFFFFFFF00000001
  let maxU64 : UInt64 := 0xFFFFFFFFFFFFFFFF
  let canon : UInt64 := 0xFFFFFFFF00000000
  let injected : V7Challenger :=
    { c1 with outWords := #[nonCanon, maxU64, canon], outPos := 0 }
  let (afterRej, sampledOpt) := V7Challenger.sampleBaseAux 8 injected
  assertEq "rejection_skips_non_canonical" (sampledOpt == some canon && afterRej.outPos == 3)
  let (_, exhausted) := V7Challenger.sampleBaseAux 2 injected
  assertEq "rejection_fails_closed_when_exhausted" (exhausted == none)

  -- 3. `F9 00` / `F9 02` exact 141-byte wire round-trips (`Fp^5` contractive CDHZ25 presets)
  let vk := digestOfHex expectedS0Hex
  let cl := digestOfHex expectedS1Hex
  for (zk, ext, params, fixed, salt) in [
    (false, ExtDegree.fp5, innerLb3Params, true, 0),
    (false, ExtDegree.fp5, innerLb3HighArityParams, false, 0),
    (false, ExtDegree.fp5, innerLb4Params, false, 0),
    (false, ExtDegree.fp5, innerLb4HighArityParams, true, 0),
    (false, ExtDegree.fp5, ep1Lb4Params, true, 0),
    (true,  ExtDegree.fp5, innerLb3Params, true, 64),
    (true,  ExtDegree.fp5, innerLb4Params, true, 64),
    (true,  ExtDegree.fp5, ep1Lb4Params, true, 64)
  ] do
    let hdr : V7Header := {
      zk, extDegree := ext, params, fixedOuterShape := fixed, saltBytes := salt,
      shrinkerVkDigest64 := vk, claimDigest64 := cl
    }
    match hdr.encode with
    | .error e => throw <| IO.userError s!"FAIL [encode]: {repr e}"
    | .ok bs =>
      assertEq "header_len_141" (bs.size == 141)
      assertEq "header_tag" (bs.get! 0 == 0xF9 && bs.get! 1 == (if zk then 0x02 else 0x00))
      assertEq "header_version" (bs.get! 2 == 0x00 && bs.get! 3 == 0x06)
      match V7Header.decode bs with
      | .error e => throw <| IO.userError s!"FAIL [decode]: {repr e}"
      | .ok dec => assertEq "header_roundtrip" (dec == hdr)

  -- 4. Fail-closed header rejections
  assertEq "reject_ixstark7"
    (isErr (V7Header.decode "IXSTARK7".toUTF8) .legacyIxStark7Rejected)
  let validZkHdr : V7Header := {
    zk := true, extDegree := .fp5, params := ep1Lb4Params,
    fixedOuterShape := true, saltBytes := 64,
    shrinkerVkDigest64 := vk, claimDigest64 := cl
  }
  let validZkBytes := match validZkHdr.encode with
    | .ok bs => bs
    | .error _ => ByteArray.empty
  assertEq "reject_f9_01"
    ((V7Header.decode (validZkBytes.set! 1 0x01)).isOk == false)
  assertEq "reject_f9_11"
    ((V7Header.decode (validZkBytes.set! 1 0x11)).isOk == false)
  assertEq "reject_bad_version"
    ((V7Header.decode (validZkBytes.set! 2 0x01)).isOk == false)
  assertEq "reject_bad_minor_05"
    ((V7Header.decode (validZkBytes.set! 3 0x05)).isOk == false)
  assertEq "reject_bad_minor_07"
    ((V7Header.decode (validZkBytes.set! 3 0x07)).isOk == false)
  assertEq "reject_bad_ext_degree_3"
    ((V7Header.decode (validZkBytes.set! 4 0x03)).isOk == false)
  assertEq "reject_unimplemented_ext_degree_6"
    ((V7Header.decode (validZkBytes.set! 4 0x06)).isOk == false)
  assertEq "reject_reserved_flag_bit"
    ((V7Header.decode (validZkBytes.set! 11 0x03)).isOk == false)
  assertEq "reject_zk_no_fixed_outer_shape"
    (isErr (V7Header.decode (validZkBytes.set! 11 0x00)) .missingFixedOuterShape)
  assertEq "reject_zk_32b_salt"
    (isErr (V7Header.decode (validZkBytes.set! 12 32)) (.invalidSaltBytes true 32))
  assertEq "reject_ep1_q130"
    (isErr (V7Header.decode (validZkBytes.set! 6 130)) .paramsBelowCdhz25Floor)
  let validInnerBytes := match ({ validZkHdr with zk := false, params := innerLb3Params, saltBytes := 0 }).encode with
    | .ok bs => bs
    | .error _ => ByteArray.empty
  assertEq "reject_inner_lb3_q174"
    (isErr (V7Header.decode (validInnerBytes.set! 6 174)) .paramsBelowCdhz25Floor)
  assertEq "reject_retired_mla1_lfp0"
    (isErr (V7Header.decode ((validInnerBytes.set! 9 1).set! 10 0)) .paramsBelowCdhz25Floor)
  assertEq "reject_retired_mla1_lfp8"
    (isErr (V7Header.decode (validInnerBytes.set! 9 1)) .paramsBelowCdhz25Floor)
  assertEq "reject_transparent_nonzero_salt"
    (isErr (V7Header.decode (validInnerBytes.set! 12 64)) (.invalidSaltBytes false 64))
  assertEq "reject_truncated_140"
    ((V7Header.decode (validZkBytes.extract 0 140)).isOk == false)

  -- 5. Compile-time CDHZ25 & shard-cap bounds (`<= 4,096` Fp^5 & Fp^6, Lean↔Rust parity)
  assertEq "cdhz25_shards_cap"
    (validBatchShards .fp5 4096 && !validBatchShards .fp5 4097 && !validBatchShards .fp5 0 &&
     validBatchShards .fp6 4096 && !validBatchShards .fp6 4097)
  assertEq "cdhz25_mla1_rejected_lb4_admitted"
    (!meetsCdhz25Floor { innerLb3Params with maxLogArity := 1, logFinalPolyLen := 0 } &&
     !meetsCdhz25Floor { innerLb4Params with maxLogArity := 1, logFinalPolyLen := 0 } &&
     meetsCdhz25Floor innerLb4Params &&
     meetsCdhz25Floor innerLb4HighArityParams)
  assertEq "zk_policy" (zkLeafSaltBytes == 64 && zkFixedOuterShape)

  IO.println "CertiFriV7 tests: ALL PASS"

end Tests.Ix.Crypto.CertiFriV7

def main : IO Unit :=
  Tests.Ix.Crypto.CertiFriV7.runAll
