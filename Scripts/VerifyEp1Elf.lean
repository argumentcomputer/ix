import Lean

/-! # EP1 verifier ELF build and Route D verification (`Scripts/VerifyEp1Elf.lean`)

Rebuild both EP1 closures, compile the grounded stdin ELF of a key-pinning or
claim-binding EP1 verifier, keep it, and apply the pinned theorem to it with the
Route D checker (`IxCC/tools/VerifyRouteD.lean`).

Prerequisites at the repository root:
  `lake build ix Ix.Cert.MultiStark.OuterCompiledPinnedSound`
  (for `tiling2-*`: `Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound`;
   for `claim-*`: `Ix.Cert.MultiStark.OuterClaimPinnedSound` or
   `Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound`)

Hardened trust boundaries:
- Never reads `IX` or `B3SUM` from the environment: always invokes
  `<repo>/.lake/build/bin/ix` directly and hashes closures/ELFs in-process via
  pure-Lean BLAKE3.
- Never scrapes Route D stdout as the source of truth for the ELF digest: hashes
  the ELF bytes directly from disk and cross-checks Route D's reported digest.
- `--closures-only` returns exit code `5` (non-zero partial check, never `0`)
  because neither the ELF binary nor its ABI was verified.

Unified Mode `0x03` (`--nat-cells`): seeds each profile's exact reached `Nat` library
definitions and canonical equation theorems (`IxCC.NatEntry.{op,op_eqn}`) plus the four
`IxCC.NatRep` representation equations into both closures, compiles with
`ixcc compile --nat-cells --max-total-bytes 67108864 --max-records 65536 --max-blobs 65536 --max-record-bytes 1048576 --stdin --rc on --opt --embed-cert`,
and runs `ixcc check-cert --nat-cells --stdin`, `ixcc verify-exe`, and the Route D checker
(`IxCC/tools/VerifyRouteD.lean`) against the committed Mode `0x03` pins for all eight profiles
(`compact`, `balanced`, `tiling2-compact`, `tiling2-balanced`, `claim-compact`, `claim-balanced`,
`claim-tiling2-compact`, `claim-tiling2-balanced`). `--nat-cells --derive-pins` prints the
Mode `0x03` pins for any profile.

Usage:
  `lean --run Scripts/VerifyEp1Elf.lean [--profile PROFILE] [--nat-cells] [--region BYTES|default] [--stack BYTES] [--out ELF] [--check-digest] [existing-ELF]`
  `lean --run Scripts/VerifyEp1Elf.lean [--profile PROFILE] --closures-only`
  `lean --run Scripts/VerifyEp1Elf.lean [--profile PROFILE] --derive-pins`
  `lean --run Scripts/VerifyEp1Elf.lean --self-test`

Exit status: `0` on full ELF + Route D success (or `--derive-pins` / `--self-test`),
`2` on a usage error or missing pins, `3` when Route D rejects or digest cross-check fails,
`4` when `--check-digest` fails, `5` when `--closures-only` passes or a `--nat-cells` ELF was built
without committed Mode `0x03` Route D pins (partial check). -/

namespace VerifyEp1Elf

open System (FilePath)

private def usage : String :=
  "usage: Scripts/VerifyEp1Elf.lean [--profile compact|balanced|tiling2-compact|tiling2-balanced|" ++
  "claim-compact|claim-balanced|claim-tiling2-compact|claim-tiling2-balanced] " ++
  "[--nat-cells] [--region BYTES|default] [--stack BYTES] [--out ELF] [--check-digest] " ++
  "[existing-ELF|--closures-only|--derive-pins|--self-test]"

/-! ## In-Process Pure-Lean BLAKE3 (eliminates `B3SUM` env var & stdout scraping) -/

private def blake3Iv : Array UInt32 := #[
  0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
  0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19
]

private def blake3Perm : Array Nat := #[
  2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
]

private def blake3ChunkStart : UInt32 := 1
private def blake3ChunkEnd   : UInt32 := 2
private def blake3Parent     : UInt32 := 4
private def blake3Root       : UInt32 := 8

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def blake3G (s : Array UInt32) (a b c d : Nat) (mx my : UInt32) : Array UInt32 :=
  let sa := s[a]! + s[b]! + mx
  let sd := rotr32 (s[d]! ^^^ sa) 16
  let sc := s[c]! + sd
  let sb := rotr32 (s[b]! ^^^ sc) 12
  let sa := sa + sb + my
  let sd := rotr32 (sd ^^^ sa) 8
  let sc := sc + sd
  let sb := rotr32 (sb ^^^ sc) 7
  (((s.set! a sa).set! b sb).set! c sc).set! d sd

private def blake3Round (s m : Array UInt32) : Array UInt32 :=
  let s := blake3G s 0 4 8  12 m[0]!  m[1]!
  let s := blake3G s 1 5 9  13 m[2]!  m[3]!
  let s := blake3G s 2 6 10 14 m[4]!  m[5]!
  let s := blake3G s 3 7 11 15 m[6]!  m[7]!
  let s := blake3G s 0 5 10 15 m[8]!  m[9]!
  let s := blake3G s 1 6 11 12 m[10]! m[11]!
  let s := blake3G s 2 7 8  13 m[12]! m[13]!
  blake3G s 3 4 9 14 m[14]! m[15]!

private def blake3Permute (m : Array UInt32) : Array UInt32 :=
  blake3Perm.map fun idx => m[idx]!

private def blake3Compress (cv block : Array UInt32) (counter : UInt64)
    (blockLen flags : UInt32) : Array UInt32 := Id.run do
  let mut s : Array UInt32 := #[
    cv[0]!, cv[1]!, cv[2]!, cv[3]!, cv[4]!, cv[5]!, cv[6]!, cv[7]!,
    blake3Iv[0]!, blake3Iv[1]!, blake3Iv[2]!, blake3Iv[3]!,
    counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags
  ]
  let mut m := block
  for r in [0:7] do
    s := blake3Round s m
    if r < 6 then
      m := blake3Permute m
  let mut out := Array.mkEmpty 8
  for i in [0:8] do
    out := out.push (s[i]! ^^^ s[i + 8]!)
  return out

private def loadBlockWords (bs : ByteArray) (offset len : Nat) : Array UInt32 := Id.run do
  let mut words := Array.mkEmpty 16
  for w in [0:16] do
    let base := w * 4
    let b0 : UInt32 := if base < len then (bs[offset + base]!).toUInt32 else 0
    let b1 : UInt32 := if base + 1 < len then (bs[offset + base + 1]!).toUInt32 else 0
    let b2 : UInt32 := if base + 2 < len then (bs[offset + base + 2]!).toUInt32 else 0
    let b3 : UInt32 := if base + 3 < len then (bs[offset + base + 3]!).toUInt32 else 0
    words := words.push (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  return words

private def chunkCv (bs : ByteArray) (chunkStart chunkLen : Nat) (chunkCounter : UInt64)
    (isRoot : Bool) : Array UInt32 := Id.run do
  let mut cv := blake3Iv
  if chunkLen == 0 then
    let block := Array.replicate 16 (0 : UInt32)
    let flags := blake3ChunkStart ||| blake3ChunkEnd ||| (if isRoot then blake3Root else 0)
    return blake3Compress cv block chunkCounter 0 flags
  let numBlocks := (chunkLen + 63) / 64
  for bi in [0:numBlocks] do
    let bOff := bi * 64
    let bLen := min 64 (chunkLen - bOff)
    let block := loadBlockWords bs (chunkStart + bOff) bLen
    let mut flags : UInt32 := 0
    if bi == 0 then flags := flags ||| blake3ChunkStart
    if bi + 1 == numBlocks then
      flags := flags ||| blake3ChunkEnd
      if isRoot then flags := flags ||| blake3Root
    cv := blake3Compress cv block chunkCounter bLen.toUInt32 flags
  return cv

private def parentCv (left right : Array UInt32) (isRoot : Bool) : Array UInt32 :=
  let block := left ++ right
  let flags := blake3Parent ||| (if isRoot then blake3Root else 0)
  blake3Compress blake3Iv block 0 64 flags

private def wordsToHex (ws : Array UInt32) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty 64
  for w in ws do
    for shift in #[0, 8, 16, 24] do
      let byte := ((w >>> shift.toUInt32) &&& 0xFF).toNat
      chars := chars.push (Nat.digitChar (byte / 16))
      chars := chars.push (Nat.digitChar (byte % 16))
  return String.ofList chars.toList

private def blake3Hex (bs : ByteArray) : String := Id.run do
  if bs.size ≤ 1024 then
    return wordsToHex (chunkCv bs 0 bs.size 0 true)
  let numChunks := (bs.size + 1023) / 1024
  let mut stack : Array (Array UInt32) := #[]
  for ci in [0:numChunks - 1] do
    let off := ci * 1024
    let mut cv := chunkCv bs off 1024 ci.toUInt64 false
    let mut totalChunks := ci + 1
    while (totalChunks &&& 1) == 0 do
      let left := stack.back!
      stack := stack.pop
      cv := parentCv left cv false
      totalChunks := totalChunks >>> 1
    stack := stack.push cv
  let lastIdx := numChunks - 1
  let lastOff := lastIdx * 1024
  let lastLen := bs.size - lastOff
  let mut cv := chunkCv bs lastOff lastLen lastIdx.toUInt64 false
  while stack.size > 1 do
    let left := stack.back!
    stack := stack.pop
    cv := parentCv left cv false
  let left := stack.back!
  return wordsToHex (parentCv left cv true)

/-- The 13 `Nat` primitives reached by all 8 EP1 verifiers (probed across `compact`, `balanced`,
`tiling2-{compact,balanced}`, `claim-{compact,balanced}`, `claim-tiling2-{compact,balanced}`).
Seeding ONLY the reached primitives avoids unreached `gcd`/`xor`/`shiftLeft` entries polluting
shared limb-helper shapes; seeding BOTH `NatEntry.<op>` (definition) and `NatEntry.<op>_eqn`
(theorem) ensures `ix compile --equations` emits both word equations and `IxArrayEquations`
(`Array_set`, `Array_pop`) for the library entries. -/
private def defaultEp1NatPrims : List String :=
  ["add", "sub", "mul", "div", "mod", "pow", "beq", "ble", "land", "lor", "shiftRight",
   "pred", "blt"]

/-- The checked `Nat` library seeds (`IxCC.NatEntry.{op,op_eqn}` for each reached primitive)
plus the four `IxCC.NatRep` representation equations (`toLimbs`/`ofLimbs`). -/
private def natCellsSeedsOf (prims : List String) : List String :=
  (prims.flatMap fun s => [s!"IxCC.NatEntry.{s}", s!"IxCC.NatEntry.{s}_eqn"]) ++
  (["toLimbs_zero", "toLimbs_succ", "ofLimbs_nil", "ofLimbs_cons"].map fun s =>
    s!"IxCC.NatRep.{s}_eqn")

/-- The `ixcc` environment decode caps for Mode `0x03` closures (matching `VerifyRouteD`'s
`binaryLimits`): seeding the `Nat` library takes an EP1 binary closure past the 16 MiB default
(about 21 MiB measured). -/
private def natCellsMaxTotalBytes : String := "67108864"
private def natCellsMaxRecords : String := "65536"
private def natCellsMaxBlobs : String := "65536"
private def natCellsMaxRecordBytes : String := "1048576"

private structure ProfileSpec where
  name : String
  target : String
  envRoot : String
  thmDigest : String
  spec : String
  verifier : String
  helpers : String
  theoremSrc : String
  defaultRegion : String
  isTiling2 : Bool
  bindsClaim : Bool
  /-- Exact `Nat` primitives reached by this profile under Mode `0x03` (`--nat-cells`). -/
  natCellsPrims : List String := defaultEp1NatPrims
  /-- Route D pins of the unified Mode `0x03` (`--nat-cells`) closures. -/
  m03Target : String := ""
  m03EnvRoot : String := ""
  m03ThmDigest : String := ""
  m03Spec : String := ""

-- Consumer pins for the strict key-pinning EP1 verifier theorem (`OuterCompiledPinnedSound`),
-- the 4-hop key-pinning theorem (`OuterTiling2CompiledPinnedSound`), and the claim-binding
-- verifiers (`OuterClaimPinnedSound`, `OuterClaimTiling2PinnedSound`).
-- Unified Mode `0x03` (`--nat-cells`) pins (`m03*`) are committed for all eight profiles.
-- Legacy Mode `0x02` pins (`target..spec`) on `compact`/`balanced`/`tiling2-*` are retained for
-- historical record only; `claim-*` profiles are Mode `0x03`-only (`target..spec` empty).
private def lookupProfile? : String → Option ProfileSpec
  | "compact" => some {
      name := "compact"
      -- CLI default: `stark compact 1 compiled-trace-v1` (`ULTRA_COMPACT_400KB_ZK`)
      -- Pinned `blake3(vkBytes)` = e7b0eade7a4b8936deab09c7a237fc719e4973c5c0704553b525e370af3b8484
      target := "bd20333b2f8278e8e5d2ef2c219d53eeb5b84e373213c4294d65602ec1e5a31d"
      envRoot := "5a9bb2256cbb95c8e4a8ee06b6e573161b0322ac94f721f01d34bf5c0533bd11"
      thmDigest := "af9264882c1a6dd9f9530344f715233390281f31faff6f47545d555948e421d8"
      spec := "90300ffef0c4f06f4ebf2f6f9b04d56cc401f729622c91039b97b9dffe0aaaaa"
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned"
      helpers := "Scripts/Ep1/Ep1Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1Theorem.lean"
      defaultRegion := "1073741824"
      isTiling2 := false
      bindsClaim := false
      m03Target := "bd20333b2f8278e8e5d2ef2c219d53eeb5b84e373213c4294d65602ec1e5a31d"
      m03EnvRoot := "06eca2556507f3ecd402e96ede0f4ddae54606dbb3e41ce8ce0abbf2eb1ec2ba"
      m03ThmDigest := "0f6850f949b2c6379f70000ea1510a11e1d37f74a5ec1233b962d9f3e8c4dde2"
      m03Spec := "762e2f365db1975feb629b51fe9e92338f3700bbcc0295bf49f6a90ed168446c"
    }
  | "balanced" => some {
      name := "balanced"
      -- `stark balanced 1 compiled-trace-v1` (`COMPACT_400KB_BALANCED`)
      -- Pinned `blake3(vkBytes)` = 9f47247711ece9747328628b018be0e54725fd0ce7aa5b4e9e8e6dfe6e588e2a
      target := "8cbb2e90073ba305f065c59e94791ff6be36a8c14ce0d65ba63278cf771f84d9"
      envRoot := "8e9d6acc5983a1cb4a94c632c6a072044cf5c4f1d57f1be308db3cf6d561320e"
      thmDigest := "be2846a675d522fd088b0062c94c2e8354c4c08ad880914b9ac13fa8a70b6545"
      spec := "25f6c754aa1015fc81410e25903fa41d826aba706e24d8b350a4bd2f1f6ba6a3"
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned"
      helpers := "Scripts/Ep1/Ep1Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1Theorem.lean"
      defaultRegion := "1073741824"
      isTiling2 := false
      bindsClaim := false
      m03Target := "8cbb2e90073ba305f065c59e94791ff6be36a8c14ce0d65ba63278cf771f84d9"
      m03EnvRoot := "9a3096b2153058ad0e74cb883b58faf3053d0bc1f417892a1e76ebd9b676aeac"
      m03ThmDigest := "f0d71265617a1ec7c8aa15e1cb44e3df42cb8cb903e0292e9640811ae08be483"
      m03Spec := "76de6445d9c92ea153f63034621602944655c730f41349158ced791926b1fccd"
    }
  | "tiling2-compact" => some {
      name := "tiling2-compact"
      -- `stark compact-lb5 4 lean-tiling2-v1`: tools/ep1-tiling2/outer-stark-compact-lb5.vk
      -- Pinned `blake3(vkBytes)` = 4b44be68708334de802facfb0a3e8949d7ea6fc3f5767eb0cbafe48e543a5405
      target := "83e6bc0ae599397b81a3128ee378e94e06383295055416d36f6fa1dedbd10e8f"
      envRoot := "6fcc63e6260cb3f684fa75696ab2a698d82448ef198b3dcdada4a5b783ab5264"
      thmDigest := "d75843ec3dd3de1c537a778979b43b59982ae9529e567306ac9e72706248e775"
      spec := "ebca91ba2f379d6b003f668db0adc2815a7c249409eaff76ce08d5ffdae6fb9d"
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned"
      helpers := "Scripts/Ep1/Ep1Tiling2Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1Tiling2Theorem.lean"
      defaultRegion := "default"
      isTiling2 := true
      bindsClaim := false
      m03Target := "0c3943098ae682e2351f8c75aa11212fa43fc189532639040245170a3fe8aa8f"
      m03EnvRoot := "37169b712937c776577459a1e27038c7e25b171d06f46ab96e862b4330d281d7"
      m03ThmDigest := "46251d2ad444e20ca9b356812e527299d75a236928ae533b9d970c00b7cf724b"
      m03Spec := "39322fdd37bccefed32e78c806d9c950d7228cfa83034f590e65feecba97b721"
    }
  | "tiling2-balanced" => some {
      name := "tiling2-balanced"
      -- `stark balanced-lb5 4 lean-tiling2-v1`: tools/ep1-tiling2/outer-stark-balanced-lb5.vk
      -- Pinned `blake3(vkBytes)` = f75a0f2218388ce42fa7301af8253f39a65e8e407aacf42072f262b4f0ea6f4a
      target := "bf8f3dd7f081cab95b72b3331e9d55de394bcd660d3bf29f7c948c3ce5041233"
      envRoot := "b309ad7003b0483519d22580b4e750ca8fc8dc90d3f979cebd573d63c9772baa"
      thmDigest := "8f7d9dde68071720949cab9e1de3eb6ddc4b3597677bfaa14d470693d6e6d09e"
      spec := "dd3cc49ba172e9fe073761279e8d6acfade9b4c860e21dad7ed58305d7bbcddd"
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned"
      helpers := "Scripts/Ep1/Ep1Tiling2Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1Tiling2Theorem.lean"
      defaultRegion := "default"
      isTiling2 := true
      bindsClaim := false
      m03Target := "d3d162a0207c0fb3bf0f74c62eedefc89603bbb341aabf84ff89cb42f257850f"
      m03EnvRoot := "d5372f0bdc40c0a1e6eab3748aa7c72445d795f11f45cdd7c46d72fccaccfae8"
      m03ThmDigest := "47165389e32bd29e28d0efeae9545d61669bd8b7c1afc3048fb5ee055407e5de"
      m03Spec := "6e5b7483a55191cf55047eb57cdcddd3e692cfc4633ac82c046fb68b4a9f9f42"
    }
  | "claim-compact" => some {
      name := "claim-compact"
      -- Claim-binding 1-hop compact ELF (pins outer VK + ixvm-c + aggregation-c + Ix.Claim.ser).
      target := ""
      envRoot := ""
      thmDigest := ""
      spec := ""
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned"
      helpers := "Scripts/Ep1/Ep1ClaimHelpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1ClaimTheorem.lean"
      defaultRegion := "1073741824"
      isTiling2 := false
      bindsClaim := true
      m03Target := "9a83a35ead649cd7ea1dcdc21a2f49cb2330a30c96163eadbb74695b49ffbb4f"
      m03EnvRoot := "3359edbf44af6f21091a9d3923e1a03a129d60c40c5df8fee3713c48a41f893e"
      m03ThmDigest := "34702cb4d6a031a729f4d06d6b5ef988c775f7995e2263da17274ba56e580ea4"
      m03Spec := "58daf3854a02fb8ce7b626a5e3c30cbcb0bdaa454f75cf4a9744bf616d6a0d6b"
    }
  | "claim-balanced" => some {
      name := "claim-balanced"
      -- Claim-binding 1-hop balanced ELF (pins outer VK + ixvm-c + aggregation-c + Ix.Claim.ser).
      target := ""
      envRoot := ""
      thmDigest := ""
      spec := ""
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned"
      helpers := "Scripts/Ep1/Ep1ClaimHelpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1ClaimTheorem.lean"
      defaultRegion := "1073741824"
      isTiling2 := false
      bindsClaim := true
      m03Target := "dd6055e2654b5022a0057d7790f77dcf63d58737fda31dde1f1cf4f5804817e4"
      m03EnvRoot := "6a2797e2edd693a56bc79f4eed9bcbdbf330f96188783b9fc7e736cf8eae0abd"
      m03ThmDigest := "7523a1f80aa73f3c66d7270d902d450d1aef78fdf4b765e194254b4a3f8d8741"
      m03Spec := "c6b01fdcb9cac886c33587264771136d1c919213fdc053a59f1f095727490bc3"
    }
  | "claim-tiling2-compact" => some {
      name := "claim-tiling2-compact"
      -- Claim-binding 4-hop compact-lb5 ELF (pins terminal VK + hop 2/3 pins + ixvm-c + aggregation-c + Ix.Claim.ser).
      target := ""
      envRoot := ""
      thmDigest := ""
      spec := ""
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned"
      helpers := "Scripts/Ep1/Ep1ClaimTiling2Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1ClaimTiling2Theorem.lean"
      defaultRegion := "default"
      isTiling2 := true
      bindsClaim := true
      m03Target := "a11540c94c60fe60b514d406e21320d660fd0807590cf0737531fa0ab3090e77"
      m03EnvRoot := "54d083a94f1535121d9f02368b42eda2e7ac9366efb22f20c6b32d702a1f19c8"
      m03ThmDigest := "008fd13b5610780af0e485caf93c7ed5ff46977cb0d7f474f34e95cc6badbb9e"
      m03Spec := "ff8b4bcf5a14d2f5b213c21fde37e370b574a30148a01de878ed4ce440a19702"
    }
  | "claim-tiling2-balanced" => some {
      name := "claim-tiling2-balanced"
      -- Claim-binding 4-hop balanced-lb5 ELF (pins terminal VK + hop 2/3 pins + ixvm-c + aggregation-c + Ix.Claim.ser).
      target := ""
      envRoot := ""
      thmDigest := ""
      spec := ""
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned"
      helpers := "Scripts/Ep1/Ep1ClaimTiling2Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1ClaimTiling2Theorem.lean"
      defaultRegion := "default"
      isTiling2 := true
      bindsClaim := true
      m03Target := "25785477ea7fa918f13f26d411624faaf116db599dbc592f9a3fe10ca01e68d2"
      m03EnvRoot := "f7290a275d8d7c165680ce96c6a6b0d8950468e48e42f00c767e2d1a6ba79ca9"
      m03ThmDigest := "9e4b3e53658070ac7330fb56decdee01261c83e6e1b35a0175b66bf83acb3d41"
      m03Spec := "7c8bbcf9fa71f7d9df96011a1992699629196fcf8bb4179d21753dc48b8a6b76"
    }
  | _ => none

private inductive RunMode where
  | build
  | check (elfPath : String)
  | closures
  | derive
  | selfTest
  deriving BEq

private structure Opts where
  profile : String := "compact"
  out? : Option String := none
  checkDigest : Bool := false
  region? : Option String := none
  stack? : Option String := none
  mode : RunMode := .build
  help : Bool := false
  natCells : Bool := false

private def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--region" :: v :: rest, o => parseOpts rest { o with region? := some v }
  | ["--region"], _ => .error usage
  | "--stack" :: v :: rest, o => parseOpts rest { o with stack? := some v }
  | ["--stack"], _ => .error usage
  | "--profile" :: v :: rest, o => parseOpts rest { o with profile := v }
  | ["--profile"], _ => .error usage
  | "--out" :: v :: rest, o => parseOpts rest { o with out? := some v }
  | ["--out"], _ => .error usage
  | "--check-digest" :: rest, o => parseOpts rest { o with checkDigest := true }
  | "--nat-cells" :: rest, o => parseOpts rest { o with natCells := true }
  | "-h" :: _, o | "--help" :: _, o => .ok { o with help := true }
  | arg :: rest, o =>
    if let some v := (arg.dropPrefix? "--region=").map (·.toString) then
      parseOpts rest { o with region? := some v }
    else if let some v := (arg.dropPrefix? "--stack=").map (·.toString) then
      parseOpts rest { o with stack? := some v }
    else if let some v := (arg.dropPrefix? "--profile=").map (·.toString) then
      parseOpts rest { o with profile := v }
    else if let some v := (arg.dropPrefix? "--out=").map (·.toString) then
      parseOpts rest { o with out? := some v }
    else
      if !rest.isEmpty then .error usage
      else if arg == "--closures-only" then .ok { o with mode := .closures }
      else if arg == "--derive-pins" then .ok { o with mode := .derive }
      else if arg == "--self-test" then .ok { o with mode := .selfTest }
      else .ok { o with mode := .check arg }

private def isPositiveDecimal (s : String) : Bool :=
  match s.toList with
  | c :: cs => ('1' ≤ c && c ≤ '9') && cs.all Char.isDigit
  | [] => false

private def runChecked (cmd : String) (args : Array String)
    (cwd : Option FilePath := none) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd, args, cwd
    stdout := .inherit
    stderr := .inherit
  }
  let code ← child.wait
  unless code == 0 do
    throw <| IO.userError s!"{cmd} {args} failed with exit code {code}"

private def runCapture (cmd : String) (args : Array String)
    (cwd : Option FilePath := none) : IO String := do
  let out ← IO.Process.output { cmd, args, cwd }
  unless out.exitCode == 0 do
    IO.eprint out.stderr
    throw <| IO.userError s!"{cmd} {args} failed with exit code {out.exitCode}"
  return out.stdout

private def runWithLargeStack (cmd : String) (args : Array String)
    (cwd : Option FilePath := none) : IO UInt32 := do
  let child ← IO.Process.spawn {
    cmd := "sh"
    args := #["-c", "ulimit -s 262144 && exec \"$@\"", "_", cmd] ++ args
    cwd
    stdout := .inherit
    stderr := .inherit
  }
  child.wait

private def runWithLargeStackTee (cmd : String) (args : Array String)
    (cwd : Option FilePath := none) : IO (UInt32 × String) := do
  let out ← IO.Process.output {
    cmd := "sh"
    args := #["-c", "ulimit -s 262144 && exec \"$@\"", "_", cmd] ++ args
    cwd
  }
  IO.print out.stdout
  IO.eprint out.stderr
  return (out.exitCode, out.stdout)

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def parseElfDigestFromRouteOut (text : String) : Option String :=
  (text.splitOn "\n").findSome? fun line =>
    let trimmed := line.trimAscii.toString
    match (trimmed.dropPrefix? "ELF BLAKE3 ").map (·.toString) with
    | some hex => if isLowerHex64 hex then some hex else none
    | none => none

private def lookupExpectedDigest (digestsText key : String) : Option String :=
  (digestsText.splitOn "\n").findSome? fun line =>
    let clean := line.trimAscii.toString
    if clean.isEmpty || clean.startsWith "#" then none
    else
      let toks := (clean.splitOn " ").filter (!·.isEmpty)
      match toks with
      | k :: digest :: _ => if k == key then some digest else none
      | _ => none

/-- Normalize an output path without requiring it to exist yet (matching `realpath -m`). -/
private def resolveOutputPath (raw : String) : IO FilePath := do
  let p := FilePath.mk raw
  let parent := p.parent.getD (FilePath.mk ".")
  IO.FS.createDirAll parent
  let realParent ← IO.FS.realPath parent
  let name := p.fileName.getD raw
  return realParent / name

/-- Parse `IxCC/.lake/build/ir/IxCCCorrect/Ep1Bridge/Shipped.setup.json` to collect
`:o.export` build targets and `.c.o.export` linker object paths (no `jq` needed). -/
private def parseSetupJson (setupPath : FilePath) : IO (Array String × Array String) := do
  let text ← IO.FS.readFile setupPath
  let json ← IO.ofExcept (Lean.Json.parse text)
  let importArts ← IO.ofExcept (json.getObjVal? "importArts")
  let .obj map := importArts
    | throw <| IO.userError s!"{setupPath}: expected object for importArts"
  let mut mods : Array String := #[]
  let mut objs : Array String := #[]
  for (modName, val) in map.toArray do
    mods := mods.push s!"+{modName}:o.export"
    match val with
    | .arr outer =>
      match (outer[0]? : Option Lean.Json) with
      | some (.arr inner) =>
        match (inner[0]? : Option Lean.Json) with
        | some (.str oleanPath) =>
          let irPath := oleanPath.replace "/lib/lean/" "/ir/"
          let objPath :=
            if irPath.endsWith ".olean" then
              (irPath.dropEnd 6).toString ++ ".c.o.export"
            else
              irPath
          objs := objs.push objPath
        | _ => throw <| IO.userError s!"{setupPath}: unexpected importArts[{modName}] entry"
      | _ => throw <| IO.userError s!"{setupPath}: empty importArts[{modName}]"
    | _ => throw <| IO.userError s!"{setupPath}: non-array importArts[{modName}]"
  return (mods, objs)

private def runSelfTest : IO Unit := do
  unless blake3Hex ByteArray.empty ==
      "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" do
    throw <| IO.userError "VerifyEp1Elf BLAKE3 empty mismatch"
  let v1025 := ByteArray.mk ((Array.range 1025).map fun i => UInt8.ofNat (i % 251))
  unless blake3Hex v1025 ==
      "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444" do
    throw <| IO.userError "VerifyEp1Elf BLAKE3 1025-byte mismatch"
  let v5000 := ByteArray.mk ((Array.range 5000).map fun i => UInt8.ofNat (i % 251))
  unless blake3Hex v5000 ==
      "ee78d92070de3df1c57c37002abf0a6b1a6589acdeef4d8ffac7cf3d9e8f2836" do
    throw <| IO.userError "VerifyEp1Elf BLAKE3 5000-byte mismatch"
  for p in ["compact", "balanced", "tiling2-compact", "tiling2-balanced"] do
    match lookupProfile? p with
    | some spec =>
      unless isLowerHex64 spec.target && isLowerHex64 spec.envRoot &&
          isLowerHex64 spec.thmDigest && isLowerHex64 spec.spec && !spec.bindsClaim do
        throw <| IO.userError s!"VerifyEp1Elf legacy profile {p} pin check failed"
    | none => throw <| IO.userError s!"VerifyEp1Elf missing legacy profile {p}"
  for p in ["claim-compact", "claim-balanced", "claim-tiling2-compact", "claim-tiling2-balanced"] do
    match lookupProfile? p with
    | some spec =>
      unless spec.bindsClaim && spec.target.isEmpty do
        throw <| IO.userError s!"VerifyEp1Elf claim profile {p} must have empty legacy Mode 0x02 pins"
    | none => throw <| IO.userError s!"VerifyEp1Elf missing claim profile {p}"
  -- Mode `0x03` (`--nat-cells`): exact 13 reached `Nat` primitives (def + `_eqn` each = 26) +
  -- 4 `NatRep` representation equations = 30 distinct seeds, and all eight profiles carry
  -- committed Mode `0x03` Route D pins.
  let defaultSeeds := natCellsSeedsOf defaultEp1NatPrims
  unless defaultSeeds.length == 30 && defaultSeeds.eraseDups.length == 30 do
    throw <| IO.userError "VerifyEp1Elf --nat-cells default seed list must hold 30 distinct constants"
  for p in ["compact", "balanced", "tiling2-compact", "tiling2-balanced",
            "claim-compact", "claim-balanced", "claim-tiling2-compact", "claim-tiling2-balanced"] do
    match lookupProfile? p with
    | some spec =>
      let pSeeds := natCellsSeedsOf spec.natCellsPrims
      unless pSeeds.length == spec.natCellsPrims.length * 2 + 4 &&
          pSeeds.eraseDups.length == pSeeds.length do
        throw <| IO.userError s!"VerifyEp1Elf profile {p} --nat-cells seeds must be distinct"
      unless isLowerHex64 spec.m03Target && isLowerHex64 spec.m03EnvRoot &&
          isLowerHex64 spec.m03ThmDigest && isLowerHex64 spec.m03Spec do
        throw <| IO.userError s!"VerifyEp1Elf profile {p} Mode 0x03 pin check failed"
    | none => throw <| IO.userError s!"VerifyEp1Elf missing profile {p}"
  match parseOpts ["--nat-cells", "--profile", "tiling2-compact"] {} with
  | .ok o =>
    unless o.natCells && o.profile == "tiling2-compact" && o.mode == .build do
      throw <| IO.userError "VerifyEp1Elf --nat-cells option parse mismatch"
  | .error e => throw <| IO.userError s!"VerifyEp1Elf --nat-cells option parse failed: {e}"
  -- Keep Mode `0x03` closure decode limits aligned with `IxCC/tools/VerifyRouteD.lean`'s
  -- `binaryLimits` (`maxRecords := 65536`, `maxBlobs := 65536`, `maxTotalBytes := 64 MiB`,
  -- `maxRecordBytes := 1 MiB`).
  unless natCellsMaxTotalBytes == "67108864" && natCellsMaxRecords == "65536" &&
      natCellsMaxBlobs == "65536" && natCellsMaxRecordBytes == "1048576" do
    throw <| IO.userError "VerifyEp1Elf Mode 0x03 closure limits drifted from VerifyRouteD.binaryLimits"

def run (args : List String) : IO UInt32 := do
  let opts ← match parseOpts args {} with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      return 2
  if opts.help then
    IO.eprintln usage
    return 0
  if opts.mode == .selfTest then
    runSelfTest
    IO.println "[verify-ep1-elf] self-test passed."
    return 0
  if opts.mode != .build && opts.out?.isSome then
    IO.eprintln "--out applies only when the script compiles the ELF"
    return 2
  let isBuildOrCheck := match opts.mode with | .build | .check _ => true | _ => false
  if !isBuildOrCheck && opts.checkDigest then
    IO.eprintln "--check-digest needs an ELF"
    return 2
  let some prof := lookupProfile? opts.profile
    | do
      IO.eprintln s!"unknown profile '{opts.profile}' (expected compact, balanced, tiling2-compact, tiling2-balanced, claim-compact, claim-balanced, claim-tiling2-compact or claim-tiling2-balanced)"
      return 2
  let theoremName := s!"{prof.verifier}_sound_bits_124_ep1"
  let regionVal := opts.region?.getD prof.defaultRegion
  let mut layout : Array String := #[]
  let mut digestKey := prof.name
  if !regionVal.isEmpty && regionVal != "default" then
    unless isPositiveDecimal regionVal do
      IO.eprintln s!"--region takes a number of bytes, not '{regionVal}'"
      return 2
    layout := layout ++ #["--region", regionVal]
    digestKey := digestKey ++ s!":region={regionVal}"
  if let some stackVal := opts.stack? then
    if !stackVal.isEmpty then
      unless isPositiveDecimal stackVal do
        IO.eprintln s!"--stack takes a number of bytes, not '{stackVal}'"
        return 2
      layout := layout ++ #["--stack", stackVal]
      digestKey := digestKey ++ s!":stack={stackVal}"
  if opts.natCells then
    digestKey := digestKey ++ ":nat-cells"
  -- Route D pins of the selected certificate mode (legacy Modes `0x01`/`0x02`, or unified `0x03`).
  let (pTarget, pEnvRoot, pThmDigest, pSpec) :=
    if opts.natCells then (prof.m03Target, prof.m03EnvRoot, prof.m03ThmDigest, prof.m03Spec)
    else (prof.target, prof.envRoot, prof.thmDigest, prof.spec)
  let routePinned := !pTarget.isEmpty
  -- A `--nat-cells` build without committed Mode `0x03` pins is a partial check (exit 5); every
  -- other mode except `--derive-pins` needs the pins.
  let partialBuild := opts.natCells && opts.mode == .build && !routePinned
  if opts.mode != .derive && !routePinned && !partialBuild then
    IO.eprintln s!"profile {prof.name}{if opts.natCells then " (--nat-cells)" else ""} has no Route D pins yet: run --derive-pins, review the theorem, commit the pins"
    return 2
  if partialBuild && opts.checkDigest then
    IO.eprintln "--check-digest needs committed Route D pins; --nat-cells Mode 0x03 pins are not committed yet"
    return 2

  let root ← IO.FS.realPath (FilePath.mk ".")
  let elfArg ← match opts.mode with
    | .build =>
      let defaultOut := (root / ".lake/ep1" / s!"ep1-{prof.name}.elf").toString
      let resolved ← resolveOutputPath (opts.out?.getD defaultOut)
      pure resolved.toString
    | .check existing =>
      let resolved ← IO.FS.realPath (FilePath.mk existing)
      pure resolved.toString
    | .closures => pure "--closures-only"
    | .derive => pure ""
    | .selfTest => pure ""

  let work ← IO.FS.createTempDir
  try
    -- Always resolve the repository-local built `ix` binary; never trust an `IX` env var.
    let ixCandidate := root / ".lake/build/bin/ix"
    unless (← ixCandidate.pathExists) do
      IO.eprintln s!"missing repository-local binary {ixCandidate}; run `lake build ix` first"
      return 2
    let ixPath ← IO.FS.realPath ixCandidate
    let ixccDir := root / "IxCC"
    let helperStem := (FilePath.mk prof.helpers).fileStem.getD "Ep1Helpers"
    let helperOlean := work / s!"{helperStem}.olean"
    let baseLeanPath := (← runCapture "lake" #["env", "printenv", "LEAN_PATH"]).trimAscii.toString
    -- Mode `0x03`: the helper module (same name, so the theorem source's `import` resolves to it)
    -- also imports the checked `Nat` library, so both closures carry it.
    let (helperSrc, extraLeanPath, extraSeeds) ← if opts.natCells then do
        runChecked "lake" #["build", "IxCC.Nat.Proof.LibEqns"] (cwd := some ixccDir)
        let ixccLeanPath :=
          (← runCapture "lake" #["env", "printenv", "LEAN_PATH"] (cwd := some ixccDir)).trimAscii.toString
        let src := work / s!"{helperStem}.lean"
        IO.FS.writeFile src
          ("import IxCC.Nat.Proof.LibEqns\n" ++ (← IO.FS.readFile (FilePath.mk prof.helpers)))
        pure (src.toString, ixccLeanPath, natCellsSeedsOf prof.natCellsPrims)
      else pure (prof.helpers, "", [])
    let mergedLeanPath :=
      ":".intercalate ([work.toString, extraLeanPath, baseLeanPath].filter (!·.isEmpty))
    let binIxe := work / "bin.ixe"
    let binReport := work / "bin.report.json"
    if opts.natCells then
      runChecked "lake" #["env", "env", s!"LEAN_PATH={mergedLeanPath}",
        "lean", "-R", work.toString, "-o", helperOlean.toString, helperSrc]
      runChecked "lake" #[
        "env", "env", s!"LEAN_PATH={mergedLeanPath}",
        ixPath.toString, "compile", "--no-build",
        "--consts", ",".intercalate (prof.verifier :: extraSeeds), "--equations",
        "--report", binReport.toString,
        "--out", binIxe.toString, helperSrc
      ]
    else
      -- Legacy Modes `0x01`/`0x02`: unchanged commands, so the committed closures do not move.
      runChecked "lake" #["env", "lean", "-R", "Scripts/Ep1", "-o", helperOlean.toString, prof.helpers]
      runChecked "lake" #[
        "env", ixPath.toString, "compile", "--no-build",
        "--consts", prof.verifier, "--equations",
        "--report", binReport.toString,
        "--out", binIxe.toString, prof.helpers
      ]
    let thmConsts := ",".intercalate
      ([prof.verifier, theoremName, "ep1GetDNil", "ep1GetDZero"] ++ extraSeeds)
    let thmIxe := work / "thm.ixe"
    runChecked "lake" #[
      "env", "env", s!"LEAN_PATH={mergedLeanPath}",
      ixPath.toString, "compile", "--no-build",
      "--consts", thmConsts, "--equations", "--anon",
      "--out", thmIxe.toString, prof.theoremSrc
    ]

    if opts.mode == .derive then
      let thmNamedIxe := work / "thm-named.ixe"
      runChecked "lake" #[
        "env", "env", s!"LEAN_PATH={mergedLeanPath}",
        ixPath.toString, "compile", "--no-build",
        "--consts", thmConsts, "--equations",
        "--out", thmNamedIxe.toString, prof.theoremSrc
      ]
      let dTarget := (← runCapture "lake" #[
        "env", ixPath.toString, "env", "addr", prof.verifier, "--ixe", binIxe.toString
      ]).trimAscii.toString
      let reportJson ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile binReport))
      let dEnvRoot ← IO.ofExcept (reportJson.getObjValAs? String "root")
      -- Hash the anonymous theorem closure in-process via pure BLAKE3 (no `B3SUM` env var).
      let dThmDigest := blake3Hex (← IO.FS.readBinFile thmIxe)
      let dSpec := (← runCapture "lake" #[
        "env", ixPath.toString, "env", "addr", theoremName, "--ixe", thmNamedIxe.toString
      ]).trimAscii.toString
      IO.println s!"Route D pins of the current sources ({prof.name}{if opts.natCells then ", Mode 0x03 --nat-cells" else ""}):"
      IO.println s!"    target={dTarget}"
      IO.println s!"    env_root={dEnvRoot}"
      IO.println s!"    thm_digest={dThmDigest}"
      IO.println s!"    spec={dSpec}"
      IO.println "Review the theorem at spec, commit these four values above, then run without --derive-pins."
      return 0

    if opts.mode == .build then
      runChecked "lake" #["build", "ixcc"] (cwd := some ixccDir)
      let certPath := work / "ep1.cert"
      let cellsLimitArgs : Array String :=
        #["--max-total-bytes", natCellsMaxTotalBytes, "--max-records", natCellsMaxRecords,
          "--max-blobs", natCellsMaxBlobs, "--max-record-bytes", natCellsMaxRecordBytes]
      let cellsArgs : Array String :=
        if opts.natCells then
          #["--nat-cells"] ++ cellsLimitArgs ++ #["--emit-cert", certPath.toString]
        else #[]
      let compileArgs :=
        #["compile", binIxe.toString,
          "--root", prof.verifier] ++ cellsArgs ++
        #["-o", (work / "ep1.o").toString,
          "--exe", elfArg, "--stdin", "--rc", "on", "--opt", "--embed-cert"
        ] ++ layout
      let rc ← runWithLargeStack ".lake/build/bin/ixcc" compileArgs (cwd := some ixccDir)
      unless rc == 0 do
        throw <| IO.userError s!"ixcc compile failed with exit code {rc}"
      if opts.natCells then
        let ccArgs :=
          #["check-cert", binIxe.toString, "--root", prof.verifier,
            "--nat-cells", "--stdin"] ++ cellsLimitArgs ++ #["--cert", certPath.toString]
        let ccRc ← runWithLargeStack ".lake/build/bin/ixcc" ccArgs (cwd := some ixccDir)
        unless ccRc == 0 do
          throw <| IO.userError s!"ixcc check-cert failed with exit code {ccRc}"
        let expectArgs : Array String :=
          if routePinned then #["--expect-target", pTarget, "--expect-env", pEnvRoot] else #[]
        let veArgs := #["verify-exe", elfArg] ++ cellsLimitArgs ++ expectArgs
        let veRc ← runWithLargeStack ".lake/build/bin/ixcc" veArgs (cwd := some ixccDir)
        unless veRc == 0 do
          throw <| IO.userError s!"ixcc verify-exe failed with exit code {veRc}"

    if partialBuild then
      -- `ixcc compile --embed-cert` writes the ELF only after its grounded Mode `0x03` verifier
      -- accepted the bytes; Route D waits for the committed Mode `0x03` pins.
      let elfBytes ← IO.FS.readBinFile (FilePath.mk elfArg)
      IO.println s!"ELF {elfArg}: {elfBytes.size} bytes, BLAKE3 {blake3Hex elfBytes} (Mode 0x03, --nat-cells)"
      IO.eprintln "No Mode 0x03 Route D pins are committed: Route D was not applied (exiting 5; partial check)."
      return 5

    let modName := "IxCCCorrect.Ep1Bridge.CellsShipped"
    let irBase := ".lake/build/ir/IxCCCorrect/Ep1Bridge/CellsShipped"
    runChecked "lake" #["build", "ixcc", "IxCCCorrect"] (cwd := some ixccDir)
    let (mods, objs) ← parseSetupJson (ixccDir / s!"{irBase}.setup.json")
    runChecked "lake" (#["build", s!"+{modName}:o.export"] ++ mods) (cwd := some ixccDir)
    let objectsRsp := work / "objects.rsp"
    let rspLines := (objs.push s!"{irBase}.c.o.export").map fun p => (Lean.Json.str p).compress
    IO.FS.writeFile objectsRsp ("\n".intercalate rspLines.toList ++ "\n")
    let routeC := work / "route.c"
    let routeBin := work / "route"
    runChecked "lake" #["env", "lean", "-c", routeC.toString, "tools/VerifyRouteD.lean"]
      (cwd := some ixccDir)
    runChecked "lake" #["env", "leanc", "-O2", "-o", routeBin.toString, routeC.toString, s!"@{objectsRsp}"]
      (cwd := some ixccDir)

    let (routeRc, routeOut) ← runWithLargeStackTee routeBin.toString #[
      elfArg, binIxe.toString, thmIxe.toString,
      pTarget, pEnvRoot, pThmDigest, pSpec
    ] (cwd := some ixccDir)
    if opts.mode == .closures then
      -- `VerifyRouteD.lean --closures-only` exits 5 on pass (non-zero partial check).
      unless routeRc == 5 do
        return 3
      IO.eprintln "Closures-only check passed; no executable or ABI was verified (exiting 5)."
      return 5
    unless routeRc == 0 do
      return 3

    -- Hash the ELF directly from disk in-process (never trust scraped stdout as source of truth),
    -- and cross-check that Route D's reported digest agrees.
    let elfBytes ← IO.FS.readBinFile (FilePath.mk elfArg)
    let digest := blake3Hex elfBytes
    match parseElfDigestFromRouteOut routeOut with
    | some routeDigest =>
      unless routeDigest == digest do
        IO.eprintln s!"ELF BLAKE3 cross-check failed: disk={digest}, routeD={routeDigest}"
        return 3
    | none =>
      IO.eprintln "Route D did not report an ELF BLAKE3 digest"
      return 3
    let elfSize := elfBytes.size
    let shortProfile :=
      let s := ((prof.name.dropPrefix? "claim-").map (·.toString)).getD prof.name
      ((s.dropPrefix? "tiling2-").map (·.toString)).getD s
    IO.println s!"ELF {elfArg}: {elfSize} bytes, BLAKE3 {digest}"
    IO.println s!"Applied {theoremName} to the stdin bytes in every model of the pinned theorem environment."
    IO.println s!"A modeled exit 0 printing #1 implies strict {shortProfile} acceptance under the pinned outer key."
    if prof.isTiling2 then
      IO.println "The 124-bit ROM conclusion is about the terminal outer circuit only, and also needs the key checks:"
      IO.println "OuterCompact.outerKeyChecksPinnedVk runs in ep1-tiling2-pinned-keys; the hop-4 fixed-root hypothesis is evaluated by tiling2-fixed-root-check (see tools/ep1-tiling2-caps/README.md)."
    else
      IO.println "The 124-bit ROM conclusion also needs outerKeyCheck of that key, which lake exe ep1-pinned-keys evaluates."
    if prof.bindsClaim then
      IO.println "The claim-binding ELF pins the outer verifying key, ixvm-c, aggregation-c, and recomputes outer claims from Ix.Claim.ser in-binary; apply ClaimPolicy on the frame's Ix.Claim independently."
    else
      IO.println "The legacy ELF binds only the outer verifying key; bind the inner aggregation key digest, expected claim digest, and ClaimPolicy independently (e.g. via Scripts/Ep1/MakeEp1Frame.lean / MakeEp1Tiling2Frame.lean or ix verify)."
    if opts.checkDigest then
      let digestsText ← IO.FS.readFile (root / "Scripts/Ep1/elf-digests.txt")
      let want? := lookupExpectedDigest digestsText digestKey
      let want := want?.getD ""
      if digest.isEmpty || digest != want then
        let shownGot := if digest.isEmpty then "(none)" else digest
        let shownWant := want?.getD "no line"
        IO.eprintln s!"ELF BLAKE3 {shownGot} differs from Scripts/Ep1/elf-digests.txt ({digestKey}: {shownWant})"
        return 4
      IO.println "ELF BLAKE3 matches Scripts/Ep1/elf-digests.txt."
    return 0
  finally
    try IO.FS.removeDirAll work catch _ => pure ()

end VerifyEp1Elf

def main (args : List String) : IO UInt32 :=
  VerifyEp1Elf.run args
