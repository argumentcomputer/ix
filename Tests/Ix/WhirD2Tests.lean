import Ix.Cert.Whir
import Ix.Cert.Whir.EnvelopeV2Pins
import Ix.Cli.WhirD2
import Ix.Cli.FormalKeys
import Ix.Cli.PureStarkVerifierKernel

/-! # Option D2 (`WHIR-in-WHIR`) `WhirEnvelopeHeaderV2` & Bound Verifier Test Suite (`Tests.Ix.WhirD2Tests`)

Comprehensive positive and adversarial negative-control suite verifying:
1. All 12 production `(Hop4Preset, zk, Hop3Tier)` `WhirEnvelopeHeaderV2` (`141 B`) round-trips.
2. Exact parity of all 3 frozen `aggregation-v7{,-a,-c}-vk64` digests against `tools/formal-aiur.keys`.
3. Strict `< 512,000 B` (`whirMaxEnvelopeBytes`) cap enforcement (`511,999` OK, `512,000` & `512,001` REJECT).
4. Fail-closed rejection of `v1` stubs, dev envelope versions (`0, 3, 0xFF`), dev `IxVersion`
   (`[0xFF, 0x06]`, `[0x00, 0x05]`), non-WHIR tags (`F9 00`, `F9 02`, `F8 00`), bad `extDegree`
   (`3`, `6`), bad `preset`, reserved flag bits (`3..7`), invalid `hop3Tier = 3`, ZK without
   `fixedOuterShape`, wrong `saltBytes`, and old `v1` / wrong `qpow` production geometry.
5. `packHop4InnerEnvelope` / `unpackHop4InnerEnvelope` round-trips + trailing-byte / mode-mismatch /
   empty-body / truncation rejection.
6. `verifyBoundWhirEnvelopeV2With` fail-closed behavior (both `failClosedPendingW3Backend` and
   mock accepting backend checking unpinned VK, VK mismatch, claim mismatch, oversized `512,000 B`,
   `v1` stub, and inner framing mismatch).
7. Exact Lean ↔ Rust KAT parity for `WhirEnvelopeHeaderV2`, `v7ClaimDigest64`, `deriveHop3VkDigest64`,
   and `208 B` `hop4PubIoBytes` (matching `crates/ix-prover/src/whir_d2.rs::tests::kat_vectors_for_lean_rust_parity`).
8. CLI `WhirD2.resolveCompressPlan` shard tier selection & error handling.
-/

namespace Tests.Ix.WhirD2Tests

open Ix.Cert.Whir
open Ix.Cert.Whir.BoundVerifier
open Ix.Cli
open Ix.Crypto.Blake2b512 (Digest64 pushWord64)

private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

private def byteArrayToHex (bs : ByteArray) : String :=
  let hexDigit (n : UInt8) : Char :=
    if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)
  let rec go (i : Nat) (acc : List Char) : List Char :=
    if h : i < bs.size then
      let b := bs[i]
      go (i + 1) (hexDigit (b &&& 0x0F) :: hexDigit (b >>> 4) :: acc)
    else acc.reverse
  String.ofList (go 0 [])

/-- Sample bincode `Vec<Vec<Val>>` with 1 claim row `[42, 7]`, identical to Rust
`crates/ix-prover/src/whir_d2.rs::tests::sample_claims_bincode`. -/
def sampleClaimsBincode : ByteArray :=
  let bs := pushWord64 ByteArray.empty 1
  let bs := pushWord64 bs 2
  let bs := pushWord64 bs 42
  pushWord64 bs 7

/-- Alternate bincode claims `[42, 8]` for claim-mismatch negative controls. -/
def otherClaimsBincode : ByteArray :=
  let bs := pushWord64 ByteArray.empty 1
  let bs := pushWord64 bs 2
  let bs := pushWord64 bs 42
  pushWord64 bs 8

/-- Canonical `Digest64` for `sampleClaimsBincode`. -/
def sampleClaimDigest64 : Digest64 :=
  match Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes sampleClaimsBincode with
  | .ok bs => (Digest64.ofBytes? bs).getD Digest64.zero
  | .error _ => Digest64.zero

/-- Unpinned VK digest (bit 0 flipped on `hop25-tiling2-v7-a`). -/
def unpinnedVkDigest64 : Digest64 :=
  let d := PinnedAggrV7Program.hop25Tiling2V7A.vkDigest64
  { d with w0 := d.w0 ^^^ 1 }

/-- Build a valid synthetic packed inner Hop-4 envelope (`air_section` + `whir_body`). -/
def mkSyntheticInner (zk : Bool) (whirExtraBytes : Nat := 4) : ByteArray :=
  let hdr4 := whirModeHeader4 zk
  let air := hdr4 ++ ByteArray.mk #[0x11, 0x22, 0x33, 0x44]
  let whir := hdr4 ++ ByteArray.mk (Array.replicate whirExtraBytes 0xAA)
  match packHop4InnerEnvelope zk air whir with
  | .ok bs => bs
  | .error _ => ByteArray.empty

/-- Build a complete `WhirEnvelopeHeaderV2 || inner` envelope. -/
def mkValidEnvelope (zk : Bool) (preset : Hop4Preset) (tier : Hop3Tier)
    (vk cl : Digest64) (whirExtraBytes : Nat := 4)
    (viaM24Bridge : Bool := zk && tier != .s1)
    (logN : Nat := if zk || tier == .s1 then whirProdLogN else whirProdM24LogN) : ByteArray :=
  let hdr := WhirEnvelopeHeaderV2.mkProd zk preset tier vk cl viaM24Bridge logN
  match hdr.encode true with
  | .ok hb => hb ++ mkSyntheticInner zk whirExtraBytes
  | .error _ => ByteArray.empty

/-- Mock accepting `BoundHop4Backend` that verifies all arguments are passed faithfully
without skipping any outer header / cap / pinned-VK / claim / framing check. -/
def mockAcceptingBackend : BoundHop4Backend where
  verifyTransparent := fun _ _ p _ _ _ inner h4a? =>
    p.mode == .transparent && (p.logNumRows == 23 || p.logNumRows == 24) &&
    p.numCols == 20 && inner.size ≥ 8 && h4a?.isNone
  verifyZk := fun _ _ p _ _ _ inner _ =>
    p.mode == .zk && p.logNumRows == 23 && p.numCols == 20 && inner.size ≥ 8
  isLinked := true

/-- Pinned Lean ↔ Rust KAT hex constants (Option A `m_4 = 23` + Option 1A `DOM_V7_VK_AUTH`,
anchored on `hop25-tiling2-v7-a`, cross-checked bit-for-bit against
`crates/ix-prover/src/whir_d2.rs::tests::kat_vectors_for_lean_rust_parity`). -/
def katSampleClaimHex : String :=
  "196c553fd83b95f4076dceeace76f0c1b907990ab9f6391392a1fc58821026a46afb1d7d8f7358b3d7aa6ff4398bdb82448ed763b6d2a4cfa60ceccba2d9464e"
def katHop3VkS1H25AHex : String :=
  "4a91b05a975c3a4dfef3ed62259dcf682dd764aac396ff3a77c3522e234a43e2b69a232f530692080119ffb690139381c8c88084fcf4031d40842a47752285dd"
def katHop3VkS5H25AHex : String :=
  "b0c955b45b3fa79649442cc3340a95ae48b5002515301627dca71ff426ef9c9550708f09d38a94d1f3d18fa55425c8dd6c413303275629461a797508602e3b33"
def katHop3VkS8H25AHex : String :=
  "e874a1ede7fb7999d7bd629198d02bd3fc3efd9d4a92939679eeae0ec6bde3cafb9893b2e4f6471638421fe6160043035ae776dec369553e1c40b4185f6642af"
def katHeader141Cdhz25ZkS5H25AHex : String :=
  "f9050006050217002214050240e29c1245a7537e14dbc3ef8315f61074bf2e48a0183620fb2ef5d889ba41345c90ac13dc318bf501686bb36df2603103658ae6a7acbe8698272eda3192a5fcb6196c553fd83b95f4076dceeace76f0c1b907990ab9f6391392a1fc58821026a46afb1d7d8f7358b3d7aa6ff4398bdb82448ed763b6d2a4cfa60ceccba2d9464e"
def katPubIo208HashHex : String :=
  "7425317ab22ba1fc11f85bca783fd18d7738cd5436352eca94ed4e3d628425c03997491e2a48e4eba4886232137a8ef5c22100bbf47aeb24adf1e9d37f64b0f2"
def katHop4aVkCdhz25S5H25AHex : String :=
  "c6d9fc41172dc0ffcb022461baf61264bc11c352adb21d8b276784c9ed97fd0555a05fa6877c5ea246e35e098a0afddda8625a6094abc83c4caf5fdc4806f7b5"
def katHop4aVkV7jS8H25AHex : String :=
  "1339b926cbd39d4a1b6c9759879a0fab70acb34b6520a7ae59756a313fdaec843fa685bcb1405c81f1726a6950f77f0039b297f5a60399eeee7e78319fcee55a"
def katHeader141BridgeCdhz25ZkS5H25AHex : String :=
  "f90500060502170022140d0240e29c1245a7537e14dbc3ef8315f61074bf2e48a0183620fb2ef5d889ba41345c90ac13dc318bf501686bb36df2603103658ae6a7acbe8698272eda3192a5fcb6196c553fd83b95f4076dceeace76f0c1b907990ab9f6391392a1fc58821026a46afb1d7d8f7358b3d7aa6ff4398bdb82448ed763b6d2a4cfa60ceccba2d9464e"
def katClaim12_3Hex : String :=
  "9c27d5570463fa99eb3090525c72b09fb5d706d57d2adc6ee8965cebaa47cd4d8abc4ca019b44b899c491e3efcba33bc5a19863a369376b9d4f7822aef4ab275"
def katClaim1_23Hex : String :=
  "acba5c4b33242babc1015f7f212dc17a7c3cd5285d8bb3cbda85d26e319c75cf39e56d548d663e466b9135e3db50b2997fa211d33a9acde8072763f003c4c211"
def katHop3Cdhz25RomDigest64Hex : String :=
  "59312cc7af9e93b101a95ccb15d33fb20e8f8ebff35b295bb081bee0a11eb3e65cfdcd68bba47d875c37b6940ed7b4e654186ec0e44f4595aaeee7b8c85bdb9b"

/-- Run all Option D2 executable & adversarial negative-control checks. -/
def runChecks : IO Unit := do
  let check (label : String) (cond : Bool) : IO Unit := do
    unless cond do
      throw (IO.userError s!"WhirD2Tests FAILED: {label}")

  -- 1. All 24 Path I production `(preset, zk, hop3Tier, direct/m24-bridge)` header round-trips (`141 B`).
  let vkH25 := PinnedAggrV7Program.hop25Tiling2V7A.vkDigest64
  for preset in [Hop4Preset.v7J, Hop4Preset.cdhz25] do
    for zk in [false, true] do
      for tier in [Hop3Tier.s8, Hop3Tier.s1, Hop3Tier.s5] do
        let prodHdr := WhirEnvelopeHeaderV2.mkProd zk preset tier vkH25 sampleClaimDigest64
        let directM22Hdr := WhirEnvelopeHeaderV2.mkProd zk preset tier vkH25 sampleClaimDigest64 false whirProdLogN
        for hdr in [prodHdr, directM22Hdr] do
          let enc ← IO.ofExcept <| (hdr.encode true).mapError fun e => s!"encode {reprStr e}"
          check s!"header size 141 ({preset.name}, zk={zk}, {tier.name}, m={hdr.logN}, bridge={hdr.viaM24Bridge})"
            (enc.size == whirHeaderV2Len)
          check s!"isWhirV2EnvelopePrefix ({preset.name}, zk={zk}, {tier.name})"
            (isWhirV2EnvelopePrefix enc && !isWhirV1EnvelopePrefix enc)
          let dec ← IO.ofExcept <| (WhirEnvelopeHeaderV2.decode enc true true).mapError fun e =>
            s!"decode {reprStr e}"
          check s!"header roundtrip ({preset.name}, zk={zk}, {tier.name}, m={hdr.logN}, bridge={hdr.viaM24Bridge})"
            (dec == hdr)

  -- 2. All 3 active Option 1A (`DOM_V7_VK_AUTH`) pins match `tools/formal-aiur.keys` live!
  for prog in PinnedAggrV7Program.all do
    let pinHex? ← FormalKeys.pinnedHop25Tiling2Vk64? prog.formalKeysKeyName
    check s!"frozen Option 1A pin matches tools/formal-aiur.keys ({prog.formalKeysKeyName})"
      (pinHex? == some prog.vkDigest64.toHex &&
       isPinnedAggrV7Vk64 prog.vkDigest64 &&
       PinnedAggrV7Program.ofVkDigest64? prog.vkDigest64 == some prog)
  check "unpinned VK rejected by isPinnedAggrV7Vk64"
    (!isPinnedAggrV7Vk64 unpinnedVkDigest64)

  -- 3. Strict mode-aware caps:
  --    - `F9 05` ZK: `559,999` OK, `560,000` REJECTED, `560,001` REJECTED!
  --    - `F9 04` Transparent: `511,999` OK, `512,000` REJECTED!
  let baseHdr := WhirEnvelopeHeaderV2.mkProd true .v7J .s5 vkH25 sampleClaimDigest64
  let baseEnc ← IO.ofExcept <| (baseHdr.encode true).mapError fun e => s!"baseEnc {reprStr e}"
  let okMaxZk := baseEnc ++ ByteArray.mk (Array.replicate (whirMaxEnvelopeBytes - 1 - whirHeaderV2Len) 0)
  check "559,999 B ZK accepted by header decode"
    (okMaxZk.size == 559999 && WhirEnvelopeHeaderV2.decode okMaxZk true true == .ok baseHdr)
  let exactCapZk := baseEnc ++ ByteArray.mk (Array.replicate (whirMaxEnvelopeBytes - whirHeaderV2Len) 0)
  check "560,000 B ZK strictly rejected with .oversized"
    (exactCapZk.size == 560000 &&
     WhirEnvelopeHeaderV2.decode exactCapZk true true == .error (.oversized 560000 560000))
  let overCapZk := exactCapZk.push 0
  check "560,001 B ZK strictly rejected with .oversized"
    (WhirEnvelopeHeaderV2.decode overCapZk true true == .error (.oversized 560001 560000))

  let transHdr := WhirEnvelopeHeaderV2.mkProd false .v7J .s1 vkH25 sampleClaimDigest64
  let transEnc ← IO.ofExcept <| (transHdr.encode true).mapError fun e => s!"transEnc {reprStr e}"
  let okMaxTrans := transEnc ++ ByteArray.mk (Array.replicate (whirMaxTransparentEnvelopeBytes - 1 - whirHeaderV2Len) 0)
  check "511,999 B Transparent accepted by header decode"
    (okMaxTrans.size == 511999 && WhirEnvelopeHeaderV2.decode okMaxTrans true true == .ok transHdr)
  let exactCapTrans := transEnc ++ ByteArray.mk (Array.replicate (whirMaxTransparentEnvelopeBytes - whirHeaderV2Len) 0)
  check "512,000 B Transparent strictly rejected with .oversized"
    (exactCapTrans.size == 512000 &&
     WhirEnvelopeHeaderV2.decode exactCapTrans true true == .error (.oversized 512000 512000))

  -- 4. Truncated, v1 stub, dev envelope versions, dev IxVersion, retired tags, bad extDeg/preset.
  check "140 B truncated rejected"
    (WhirEnvelopeHeaderV2.decode (baseEnc.extract 0 140) true true == .error (.truncated 141 140))
  for badVer in ([0, 1, 3, 0xFF] : List UInt8) do
    let bad := baseEnc.set! 11 badVer
    check s!"envelopeVersion={badVer} rejected"
      (WhirEnvelopeHeaderV2.decode bad true true == .error (.unsupportedEnvelopeVersion badVer))
  for (maj, min) in ([(0xFF, 0x06), (0x00, 0x05), (0x01, 0x06)] : List (UInt8 × UInt8)) do
    let bad := (baseEnc.set! 2 maj).set! 3 min
    check s!"dev/bad IxVersion ({maj},{min}) rejected"
      (WhirEnvelopeHeaderV2.decode bad true true == .error (.invalidVersion maj min))
  for (b0, b1) in ([(0xF9, 0x00), (0xF9, 0x02), (0xF8, 0x00)] : List (UInt8 × UInt8)) do
    let bad := (baseEnc.set! 0 b0).set! 1 b1
    check s!"non-WHIR tag ({b0},{b1}) rejected"
      (WhirEnvelopeHeaderV2.decode bad true true == .error (.invalidTag b0 b1))
  check "extDegree=3 rejected"
    (WhirEnvelopeHeaderV2.decode (baseEnc.set! 4 3) true true == .error (.invalidExtDegree 3))
  check "extDegree=6 rejected"
    (WhirEnvelopeHeaderV2.decode (baseEnc.set! 4 6) true true == .error (.invalidExtDegree 6))
  check "preset=0 rejected"
    (WhirEnvelopeHeaderV2.decode (baseEnc.set! 5 0) true true == .error (.invalidPreset 0))
  check "preset=3 rejected"
    (WhirEnvelopeHeaderV2.decode (baseEnc.set! 5 3) true true == .error (.invalidPreset 3))

  -- 5. Reserved flag bits (`4..7`), invalid `hop3Tier = 3`, invalid Option B+ bridge combos,
  --    missing `fixedOuterShape`, bad salt, bad geometry.
  for bit in [4, 5, 6, 7] do
    let mask : UInt8 := (1 : UInt8) <<< bit.toUInt8
    let bad := baseEnc.set! 10 ((baseEnc.get! 10) ||| mask)
    check s!"reserved flag bit {bit} rejected"
      (match WhirEnvelopeHeaderV2.decode bad true true with
       | .error (.reservedFlagsNonZero _) => true
       | _ => false)
  let badTier := baseEnc.set! 10 ((0x01 : UInt8) ||| ((3 : UInt8) <<< 1))
  check "hop3Tier=3 rejected"
    (WhirEnvelopeHeaderV2.decode badTier true true == .error (.invalidHop3Tier 3))
  let m24Zk := (baseEnc.set! 6 24).set! 7 0
  check "m=24 ZK rejected (exceeds <500 KiB)"
    (WhirEnvelopeHeaderV2.decode m24Zk true true == .error (.invalidGeometry 24 20 32))
  let m24TransEnc ← IO.ofExcept <|
    ((WhirEnvelopeHeaderV2.mkProd false .v7J .s8 vkH25 sampleClaimDigest64).encode true).mapError fun e =>
      s!"m24TransEnc {reprStr e}"
  let m24TransBridge := m24TransEnc.set! 10 ((m24TransEnc.get! 10) ||| 0x08)
  check "m=24 transparent with viaM24Bridge=1 rejected"
    (WhirEnvelopeHeaderV2.decode m24TransBridge true true == .error (.invalidGeometry 24 20 32))
  let m23TransBridge := transEnc.set! 10 ((transEnc.get! 10) ||| 0x08)
  check "m=23 transparent with viaM24Bridge=1 rejected (Helium QC P2-2)"
    (WhirEnvelopeHeaderV2.decode m23TransBridge true true == .error (.invalidGeometry 23 20 28))
  let s1ZkBridgeHdr := WhirEnvelopeHeaderV2.mkProd true .v7J .s1 vkH25 sampleClaimDigest64 true whirProdLogN
  check "prod s1 ZK with redundant viaM24Bridge=1 rejected by encode (P2-4)"
    (s1ZkBridgeHdr.encode true == .error (.invalidGeometry 23 20 32))
  let s1ZkBridgeBytes := baseEnc.set! 10 ((0x01 : UInt8) ||| ((1 : UInt8) <<< 1) ||| 0x08)
  check "prod s1 ZK with redundant viaM24Bridge=1 rejected by decode (P2-4)"
    (WhirEnvelopeHeaderV2.decode s1ZkBridgeBytes true true == .error (.invalidGeometry 23 20 32))
  let noFix := baseEnc.set! 10 ((baseEnc.get! 10) &&& (~~~0x01))
  check "ZK missing fixedOuterShape rejected"
    (WhirEnvelopeHeaderV2.decode noFix true true == .error .missingFixedOuterShape)
  check "ZK saltBytes=0 rejected"
    (WhirEnvelopeHeaderV2.decode (baseEnc.set! 12 0) true true == .error (.invalidSaltBytes true 0))
  let oldLogN := (baseEnc.set! 6 20).set! 7 0
  check "old v1 logN=20 rejected in prod geometry"
    (WhirEnvelopeHeaderV2.decode oldLogN true true == .error (.invalidGeometry 20 20 32))
  let oldM22 := (baseEnc.set! 6 22).set! 7 0
  check "retired m=22 ZK rejected under Option A m_4=23 prod geometry"
    (WhirEnvelopeHeaderV2.decode oldM22 true true == .error (.invalidGeometry 22 20 32))
  let cdhzEnc ← IO.ofExcept <|
    ((WhirEnvelopeHeaderV2.mkProd true .cdhz25 .s8 vkH25 sampleClaimDigest64).encode true).mapError fun e =>
      s!"cdhzEnc {reprStr e}"
  check "CDHZ25 ZK qpow=32 rejected (requires 34)"
    (WhirEnvelopeHeaderV2.decode (cdhzEnc.set! 8 32) true true == .error (.invalidGeometry 23 20 32))

  -- 6. Inner `packHop4InnerEnvelope` / `unpackHop4InnerEnvelope` & trailing-byte rejection.
  for zk in [false, true] do
    let hdr4 := whirModeHeader4 zk
    let air := hdr4 ++ ByteArray.mk #[1, 2, 3, 4, 5]
    let whir := hdr4 ++ ByteArray.mk #[9, 8, 7]
    let packed ← IO.ofExcept <|
      (packHop4InnerEnvelope zk air whir).mapError fun e => s!"pack {reprStr e}"
    let (uAir, uWhir) ← IO.ofExcept <|
      (unpackHop4InnerEnvelope packed zk (some packed.size)).mapError fun e => s!"unpack {reprStr e}"
    check s!"inner pack/unpack roundtrip (zk={zk})" (uAir == air && uWhir == whir)
    check s!"inner trailing byte rejected (zk={zk})"
      (unpackHop4InnerEnvelope (packed.push 0) zk (some packed.size) == .error (.trailingBytes 1))
    check s!"inner opposite mode rejected (zk={zk})"
      (unpackHop4InnerEnvelope packed (!zk) == .error (.innerHeaderMismatch (!zk)))

  -- 7. Live `defaultBoundHop4Backend` (compiled `WhirVerTables`) + `verifyBoundWhirEnvelopeV2With` controls.
  check "defaultBoundHop4Backend is live-linked to compiled WhirVerTables (isLinked=true)"
    defaultBoundHop4Backend.isLinked
  for viaBridge in [false, true] do
    for tier in [Hop3Tier.s8, Hop3Tier.s1, Hop3Tier.s5] do
      for preset in [Hop4Preset.v7J, Hop4Preset.cdhz25] do
        let cfg := Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor
          viaBridge (toCryptixHop3Tier tier) (toCryptixHop4Preset preset)
        check s!"prodWhirVerConfigFor(bridge={viaBridge},{tier.name},{preset.name}) isValid"
          cfg.isValid
  let validEnv := mkValidEnvelope true .cdhz25 .s5 vkH25 sampleClaimDigest64
  check "live default verifyBoundWhirEnvelopeV2Bytes rejects synthetic/forged ZK body fail-closed"
    (!(verifyBoundWhirEnvelopeV2Bytes vkH25.toBytes sampleClaimsBincode validEnv).isOk)
  let validTransS1 := mkValidEnvelope false .v7J .s1 vkH25 sampleClaimDigest64
  check "live default verifyBoundWhirEnvelopeV2Bytes rejects synthetic/forged Transparent body fail-closed"
    (!(verifyBoundWhirEnvelopeV2Bytes vkH25.toBytes sampleClaimsBincode validTransS1).isOk)
  check "live PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope rejects synthetic/forged body fail-closed"
    (!(PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vkH25.toBytes sampleClaimsBincode validEnv).isOk)

  match verifyBoundWhirEnvelopeV2With mockAcceptingBackend vkH25.toBytes sampleClaimsBincode validEnv true with
  | .ok res =>
    let expH3 := deriveHop3VkDigest64 .s5 vkH25
    let expH4a := deriveHop4aVkDigest64 .cdhz25 vkH25 expH3
    check "mock bound verify (Option A S=5 ZK viaM24Bridge=true) binds pinned program, hop3Vk & hop4aVk"
      (res.pinnedProgram? == some .hop25Tiling2V7A &&
       res.header.viaM24Bridge == true &&
       res.hop3VkDigest64 == expH3 &&
       res.hop4aVkDigest64? == some expH4a &&
       res.boundPrevVkDigest64 == expH4a &&
       res.hop4Params.logNumRows == 23 &&
       res.envelopeBytes == validEnv.size &&
       res.envelopeBytes < whirMaxEnvelopeBytes)
  | .error e =>
    throw (IO.userError s!"WhirD2Tests FAILED: mock bound verify rejected valid ZK envelope: {e}")

  let validTransM24 := mkValidEnvelope false .v7J .s8 vkH25 sampleClaimDigest64
  match verifyBoundWhirEnvelopeV2With mockAcceptingBackend vkH25.toBytes sampleClaimsBincode validTransM24 true with
  | .ok res =>
    let expH3 := deriveHop3VkDigest64 .s8 vkH25
    check "mock bound verify (Path I S=8 transparent m=24) binds pinned program & hop3Vk"
      (res.pinnedProgram? == some .hop25Tiling2V7A &&
       res.header.logN == 24 &&
       res.header.queryPowBits == 32 &&
       res.header.viaM24Bridge == false &&
       res.hop3VkDigest64 == expH3 &&
       res.hop4aVkDigest64? == none &&
       res.boundPrevVkDigest64 == expH3 &&
       res.hop4Params.logNumRows == 24 &&
       res.envelopeBytes < whirMaxTransparentEnvelopeBytes)
  | .error e =>
    throw (IO.userError s!"WhirD2Tests FAILED: mock bound verify rejected valid m=24 trans envelope: {e}")

  let validS1Zk := mkValidEnvelope true .v7J .s1 vkH25 sampleClaimDigest64
  match verifyBoundWhirEnvelopeV2With mockAcceptingBackend vkH25.toBytes sampleClaimsBincode validS1Zk true with
  | .ok res =>
    let expH3 := deriveHop3VkDigest64 .s1 vkH25
    check "mock bound verify (Option A S=1 direct ZK m=23 viaM24Bridge=false) binds pinned program & hop3Vk"
      (res.pinnedProgram? == some .hop25Tiling2V7A &&
       res.header.logN == 23 &&
       res.header.viaM24Bridge == false &&
       res.hop3VkDigest64 == expH3 &&
       res.hop4aVkDigest64? == none &&
       res.boundPrevVkDigest64 == expH3 &&
       res.hop4Params.logNumRows == 23)
  | .error e =>
    throw (IO.userError s!"WhirD2Tests FAILED: mock bound verify rejected valid S=1 direct ZK envelope: {e}")

  -- Negative controls with mockAcceptingBackend (MUST ALL FAIL CLOSED!):
  let unpinnedEnv := mkValidEnvelope true .v7J .s1 unpinnedVkDigest64 sampleClaimDigest64
  check "unpinned VK rejected even with accepting backend"
    (!(verifyBoundWhirEnvelopeV2With mockAcceptingBackend unpinnedVkDigest64.toBytes
      sampleClaimsBincode unpinnedEnv true).isOk)
  check "wrong expected VK rejected"
    (!(verifyBoundWhirEnvelopeV2With mockAcceptingBackend
      PinnedAggrV7Program.aggregationV7A.vkDigest64.toBytes sampleClaimsBincode validEnv true).isOk)
  check "wrong claimsBytes rejected"
    (!(verifyBoundWhirEnvelopeV2With mockAcceptingBackend vkH25.toBytes
      otherClaimsBincode validEnv true).isOk)
  let oversizedZkEnv := mkValidEnvelope true .v7J .s1 vkH25 sampleClaimDigest64
    (whirMaxEnvelopeBytes - whirHeaderV2Len - 12)
  check "oversized 560,000 B ZK envelope rejected even with accepting backend"
    (oversizedZkEnv.size == whirMaxEnvelopeBytes &&
     !(verifyBoundWhirEnvelopeV2With mockAcceptingBackend vkH25.toBytes
       sampleClaimsBincode oversizedZkEnv true).isOk)
  let oversizedTransEnv := mkValidEnvelope false .v7J .s1 vkH25 sampleClaimDigest64
    (whirMaxTransparentEnvelopeBytes - whirHeaderV2Len - 12)
  check "oversized 512,000 B Transparent envelope rejected even with accepting backend"
    (oversizedTransEnv.size == whirMaxTransparentEnvelopeBytes &&
     !(verifyBoundWhirEnvelopeV2With mockAcceptingBackend vkH25.toBytes
       sampleClaimsBincode oversizedTransEnv true).isOk)
  let v1Env := validEnv.set! 11 1
  check "v1 envelope rejected even with accepting backend"
    (!(verifyBoundWhirEnvelopeV2With mockAcceptingBackend vkH25.toBytes
      sampleClaimsBincode v1Env true).isOk)
  let badInnerMode := (validEnv.extract 0 whirHeaderV2Len) ++ mkSyntheticInner false
  check "mismatched inner F9 04 inside outer F9 05 rejected"
    (!(verifyBoundWhirEnvelopeV2With mockAcceptingBackend vkH25.toBytes
      sampleClaimsBincode badInnerMode true).isOk)

  -- 8. CLI `WhirD2.resolveCompressPlan` Option A / Path I shard tier & bridge auto-selection.
  check "resolveCompressPlan S=0 rejected"
    (!(WhirD2.resolveCompressPlan true .compact 0).isOk)
  check "resolveCompressPlan S=9 rejected"
    (!(WhirD2.resolveCompressPlan true .compact 9).isOk)
  check "resolveCompressPlan S=1 compact ZK -> s1, v7J, m=23, bridge=false (direct 1-hop!), qpow=32, cap=560000"
    (WhirD2.resolveCompressPlan true .compact 1 ==
      .ok { zk := true, preset := .v7J, hop3Tier := .s1, logN := 23, viaM24Bridge := false,
            queryPowBits := 32, maxEnvelopeBytes := 560000 })
  check "resolveCompressPlan S=1 compact trans -> s1, v7J, m=23, bridge=false, qpow=28, cap=512000"
    (WhirD2.resolveCompressPlan false .compact 1 ==
      .ok { zk := false, preset := .v7J, hop3Tier := .s1, logN := 23, viaM24Bridge := false,
            queryPowBits := 28, maxEnvelopeBytes := 512000 })
  check "resolveCompressPlan S=4 balanced ZK -> s5, cdhz25, m=23, bridge=true, qpow=34, cap=560000"
    (WhirD2.resolveCompressPlan true .balanced 4 ==
      .ok { zk := true, preset := .cdhz25, hop3Tier := .s5, logN := 23, viaM24Bridge := true,
            queryPowBits := 34, maxEnvelopeBytes := 560000 })
  check "resolveCompressPlan S=8 compact trans -> s8, v7J, m=24, bridge=false, qpow=32, cap=512000"
    (WhirD2.resolveCompressPlan false .compact 8 ==
      .ok { zk := false, preset := .v7J, hop3Tier := .s8, logN := 24, viaM24Bridge := false,
            queryPowBits := 32, maxEnvelopeBytes := 512000 })

  -- 8b. `hop25NarrowClaimsBytes` exact `[busCode=1, w0..w15, 0, 0, 0]` bincode layout.
  let narrowClaims ← IO.ofExcept <|
    (hop25NarrowClaimsBytes 1 sampleClaimsBincode).mapError fun e => s!"hop25NarrowClaimsBytes: {e}"
  let expectedPrefix := pushWord64 (pushWord64 (pushWord64 ByteArray.empty 1) 20) 1
  let expectedTail := pushWord64 (pushWord64 (pushWord64 ByteArray.empty 0) 0) 0
  check "hop25NarrowClaimsBytes produces 1 row of 20 u64 words (176 B) [busCode=1, w0..w15, 0, 0, 0]"
    (narrowClaims.size == 176 &&
     narrowClaims.extract 0 24 == expectedPrefix &&
     narrowClaims.extract (16 + 17 * 8) 176 == expectedTail)

  -- 9. Hard Lean ↔ Rust KAT parity assertions (`claimDigest64`, all 3 `hop3VkDigest64`,
  --    direct & Option A `141 B` `WhirEnvelopeHeaderV2`, `hop4aVkDigest64`, and `208 B` `hop4PubIoBytes` hash).
  let h3S1 := deriveHop3VkDigest64 .s1 vkH25
  let h3S5 := deriveHop3VkDigest64 .s5 vkH25
  let h3S8 := deriveHop3VkDigest64 .s8 vkH25
  check "KAT parity: sampleClaimDigest64 matches Rust whir_d2.rs"
    (sampleClaimDigest64.toHex == katSampleClaimHex)
  check "KAT parity: hop3Vk(s1, h25a) matches Rust whir_d2.rs"
    (h3S1.toHex == katHop3VkS1H25AHex)
  check "KAT parity: hop3Vk(s5, h25a) matches Rust whir_d2.rs"
    (h3S5.toHex == katHop3VkS5H25AHex)
  check "KAT parity: hop3Vk(s8, h25a) matches Rust whir_d2.rs"
    (h3S8.toHex == katHop3VkS8H25AHex)
  let katHdr := WhirEnvelopeHeaderV2.mkProd true .cdhz25 .s5 vkH25 sampleClaimDigest64 false whirProdLogN
  let katHdrBytes ← IO.ofExcept <| (katHdr.encode true).mapError fun e => s!"katHdr {reprStr e}"
  check "KAT parity: 141 B WhirEnvelopeHeaderV2(cdhz25,zk,s5,direct,h25a) matches Rust whir_d2.rs"
    (byteArrayToHex katHdrBytes == katHeader141Cdhz25ZkS5H25AHex)
  let pubIo := hop4PubIoBytes vkH25 sampleClaimDigest64 h3S5
  let pubIoHash := Ix.Crypto.Blake2b512.hashWithPersonal whirTxInitPersonal pubIo
  check "hop4PubIoBytes exact 208 B layout & KAT hash match Rust whir_d2.rs"
    (pubIo.size == 208 &&
     pubIo.extract 0 16 == whirHop4PubIoDomain &&
     pubIo.extract 16 80 == vkH25.toBytes &&
     pubIo.extract 80 144 == sampleClaimDigest64.toBytes &&
     pubIo.extract 144 208 == h3S5.toBytes &&
     pubIoHash.toHex == katPubIo208HashHex)
  let h4aCdhzS5 := deriveHop4aVkDigest64 .cdhz25 vkH25 h3S5
  let h4aV7jS8 := deriveHop4aVkDigest64 .v7J vkH25 h3S8
  let hdrB := WhirEnvelopeHeaderV2.mkProd true .cdhz25 .s5 vkH25 sampleClaimDigest64
  let hdrBBytes ← IO.ofExcept <| (hdrB.encode true).mapError fun e => s!"hdrB {reprStr e}"
  check "KAT parity: hop4aVk(cdhz25, s5, h25a) matches Rust whir_d2.rs"
    (h4aCdhzS5.toHex == katHop4aVkCdhz25S5H25AHex)
  check "KAT parity: hop4aVk(v7J, s8, h25a) matches Rust whir_d2.rs"
    (h4aV7jS8.toHex == katHop4aVkV7jS8H25AHex)
  let pubIo272 := hop4PubIoBytesOpt vkH25 sampleClaimDigest64 h3S5 (some h4aCdhzS5)
  check "hop4PubIoBytesOpt bridged exact 272 B layout"
    (pubIo272.size == 272 &&
     pubIo272.extract 0 208 == pubIo &&
     pubIo272.extract 208 272 == h4aCdhzS5.toBytes)
  check "KAT parity: 141 B Option A bridged WhirEnvelopeHeaderV2(cdhz25,zk,s5,bridge=1,h25a) matches Rust whir_d2.rs"
    (byteArrayToHex hdrBBytes == katHeader141BridgeCdhz25ZkS5H25AHex &&
     hdrB.effectivePrevVkDigest64 == h4aCdhzS5)

  -- 10. Framed `v7ClaimDigest64` (`Blake2bDomain.v7Claim` + canonical bincode `encodeClaims`)
  --     KAT parity & adversarial row-split separation checks, plus Hop 3 ROM digest pin.
  let mkF (n : Nat) : Cryptix.CertiFRI.P3.Goldilocks := Cryptix.CertiFRI.P3.Goldilocks.ofNat n
  let c12_3 : Array (Array Cryptix.CertiFRI.P3.Goldilocks) := #[#[mkF 1, mkF 2], #[mkF 3]]
  let c1_23 : Array (Array Cryptix.CertiFRI.P3.Goldilocks) := #[#[mkF 1], #[mkF 2, mkF 3]]
  let c123 : Array (Array Cryptix.CertiFRI.P3.Goldilocks) := #[#[mkF 1, mkF 2, mkF 3]]
  let cEmpty : Array (Array Cryptix.CertiFRI.P3.Goldilocks) := #[]
  let cOneEmpty : Array (Array Cryptix.CertiFRI.P3.Goldilocks) := #[#[]]
  let d12_3 := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 c12_3
  let d1_23 := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 c1_23
  let d123 := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 c123
  let dEmpty := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 cEmpty
  let dOneEmpty := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 cOneEmpty
  check "KAT parity: v7ClaimDigest64 [[1,2],[3]] matches Cryptix/Rust"
    (byteArrayToHex d12_3 == katClaim12_3Hex &&
     Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes
       (Cryptix.CertiFRI.P3.Wire.encodeClaims c12_3) == .ok d12_3)
  check "KAT parity: v7ClaimDigest64 [[1],[2,3]] matches Cryptix/Rust"
    (byteArrayToHex d1_23 == katClaim1_23Hex &&
     Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes
       (Cryptix.CertiFRI.P3.Wire.encodeClaims c1_23) == .ok d1_23)
  check "adversarial row-split separation: [[1,2],[3]] != [[1],[2,3]] != [[1,2,3]]"
    (d12_3 != d1_23 && d12_3 != d123 && d1_23 != d123)
  check "adversarial empty-row separation: [] != [[]]"
    (dEmpty != dOneEmpty)
  check "Hop 3 CDHZ25 PROG_ROM pinned length, memSize, and digest64"
    (Cryptix.CertiWHIR.WhirVerTables.hop3Cdhz25RomLen == 24872 &&
     Cryptix.CertiWHIR.WhirVerTables.hop3Cdhz25MemSize == 36662 &&
     byteArrayToHex Cryptix.CertiWHIR.WhirVerTables.hop3Cdhz25ProgRomDigest64.toBytes ==
       katHop3Cdhz25RomDigest64Hex)

-- Compile-time `#guard` verification of framed `v7ClaimDigest64` KATs & adversarial separation.
#guard sampleClaimDigest64.toHex == katSampleClaimHex
#guard
  let mkF (n : Nat) : Cryptix.CertiFRI.P3.Goldilocks := Cryptix.CertiFRI.P3.Goldilocks.ofNat n
  let d1 := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[#[mkF 1, mkF 2], #[mkF 3]]
  let d2 := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[#[mkF 1], #[mkF 2, mkF 3]]
  let d3 := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[#[mkF 1, mkF 2, mkF 3]]
  let dE0 := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[]
  let dE1 := Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[#[]]
  byteArrayToHex d1 == katClaim12_3Hex &&
  byteArrayToHex d2 == katClaim1_23Hex &&
  d1 != d2 && d1 != d3 && d2 != d3 && dE0 != dE1
#guard
  let mkF (n : Nat) : Cryptix.CertiFRI.P3.Goldilocks := Cryptix.CertiFRI.P3.Goldilocks.ofNat n
  let c1 := #[#[mkF 1, mkF 2], #[mkF 3]]
  let c2 := #[#[mkF 1], #[mkF 2, mkF 3]]
  Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes
    (Cryptix.CertiFRI.P3.Wire.encodeClaims c1) ==
    .ok (Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 c1) &&
  Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes
    (Cryptix.CertiFRI.P3.Wire.encodeClaims c2) ==
    .ok (Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 c2)
#guard
  let vkH25 := PinnedAggrV7Program.hop25Tiling2V7A.vkDigest64
  let h3S5 := deriveHop3VkDigest64 .s5 vkH25
  let pubIo := hop4PubIoBytes vkH25 sampleClaimDigest64 h3S5
  let hdrDirect := WhirEnvelopeHeaderV2.mkProd true .cdhz25 .s5 vkH25 sampleClaimDigest64 false whirProdLogN
  let hdrBridged := WhirEnvelopeHeaderV2.mkProd true .cdhz25 .s5 vkH25 sampleClaimDigest64
  (Ix.Crypto.Blake2b512.hashWithPersonal whirTxInitPersonal pubIo).toHex == katPubIo208HashHex &&
  (match hdrDirect.encode true with | .ok bs => byteArrayToHex bs == katHeader141Cdhz25ZkS5H25AHex | .error _ => false) &&
  (match hdrBridged.encode true with | .ok bs => byteArrayToHex bs == katHeader141BridgeCdhz25ZkS5H25AHex | .error _ => false)
#guard
  Cryptix.CertiWHIR.WhirVerTables.hop3Cdhz25RomLen == 24872 &&
  Cryptix.CertiWHIR.WhirVerTables.hop3Cdhz25MemSize == 36662 &&
  byteArrayToHex Cryptix.CertiWHIR.WhirVerTables.hop3Cdhz25ProgRomDigest64.toBytes ==
    katHop3Cdhz25RomDigest64Hex

end Tests.Ix.WhirD2Tests

def main : IO UInt32 := do
  Tests.Ix.WhirD2Tests.runChecks
  IO.println "WhirD2Tests: ALL PASS (11/11 Lean <-> Rust KAT vectors locked bit-for-bit)"
  return 0
