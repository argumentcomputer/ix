/-
  Canonical Bound Option D2 (`WHIR-in-WHIR`) `CertiWHIR` Wire Envelope v2
  (`F9 04 00 06` Transparent `< 512,000 B` & `F9 05 00 06` ZOOK MSB ZK `< 560,000 B`,
  Option A `m_4 = 23`) (`Ix.Cert.Whir.EnvelopeV2`).

  Implements `whir-d2-interface-spec.md` §0, §3.1, §4.1, §4.3, §5, §7.5, and §8.1
  bit-for-bit against Rust `whir-prover/src/wire.rs` and `crates/ix-prover/src/whir_d2.rs`:
  - `[0..2]`:    `[0xF9, 0x04]` (`certiWhirV7_128`, transparent) or
                 `[0xF9, 0x05]` (`certiWhirV7_128Zk`, ZOOK MSB ZK)
  - `[2..4]`:    `[0x00, 0x06]` (`IxVersion.current`, exact-match; rejects dev `0xFF.*`)
  - `[4]`:       `extDegree = 5` (`GoldilocksExt5 = Fp[X] / (X^5 - 3)`)
  - `[5]`:       `preset` (`1 = v7-J`, `2 = CDHZ25`)
  - `[6..8]`:    `logN` (`UInt16` LE; locked to `23` for `F9 05` ZK / `S=1` direct `Hop 4`
                 under Option A, or `24` for `S=2..8` `F9 04` transparent `Hop 4` / `Hop 4a`
                 bridge under Path I)
  - `[8]`:       `queryPowBits` (`UInt8`; locked to `32` for `v7-J` ZK / `m=24` trans, `34` for
                 `CDHZ25` ZK, `28` for `m=23` trans in production Option A / Path I Hop 4)
  - `[9]`:       `numCols` (`UInt8`; locked to `20` in production)
  - `[10]`:      `flags`:
                   - bit `0`: `fixedOuterShape` (`1` mandatory for ZK; `0`/`1` for transparent)
                   - bits `1..2`: `hop3Tier` (`0 = S <= 8 m=27`, `1 = S = 1 m=24`,
                     `2 = S <= 5 m=26`, `3 = rejected`)
                   - bit `3`: `viaM24Bridge` (`1` = `Hop 4b` `m=23` ZK verifying `Hop 4a` `m=24`
                     transparent bridge for `S=2..8` ZK; `0` = direct `Hop 3 -> Hop 4`;
                     unconditionally rejected on transparent `F9 04` envelopes!)
                   - bits `4..7`: reserved (must be `0`)
  - `[11]`:      `envelopeVersion = 2` (strictly rejects unbound `v1` PCS-only stubs & dev versions)
  - `[12]`:      `saltBytes` (`0` for `F9 04`, `64` for `F9 05`)
  - `[13..77]`:  `innerVkDigest64` (`64 B` LE `*-vk64` digest under `Blake2bDomain.v7VerifyingKey`,
                 pinned against `tools/formal-aiur.keys` `aggregation-v7{,-a,-c}-vk64`)
  - `[77..141]`: `claimDigest64` (`64 B` LE `v7ClaimDigest64(claimsBytes)`)
  - `[141..end]`: `pack_hop4_envelope(air_section, whir_body)` (`WhirVerAir` §8,
                  ZERO separate untrusted `targets` array!).

  Strict mode-aware size caps (Option A `#1295`):
  - `F9 04` Transparent: `bs.size < 512_000` (`< 500 KiB`, rejecting `bs.size = 512_000` fail-closed).
  - `F9 05` ZK: `bs.size < 560_000` (`< 550 KiB`, rejecting `bs.size = 560_000` fail-closed).

  Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512
public import Ix.Cert.V7.Params

set_option autoImplicit false

@[expose] public section

namespace Ix.Cert.Whir

open Ix.Crypto.Blake2b512

/-! ## Frozen Option D2 Framing & Protocol Constants -/

/-- Fixed byte length of the `WhirEnvelopeHeaderV2` outer header (`141` B). -/
def whirHeaderV2Len : Nat := 141

/-- Strict `< 500 KiB` (`< 512,000` B) total envelope cap for `F9 04` Transparent envelopes. -/
def whirMaxTransparentEnvelopeBytes : Nat := 500 * 1024

/-- Strict `< 550 KiB` (`< 560,000` B) total envelope cap for `F9 05` ZK envelopes (Option A `#1295`). -/
def whirMaxEnvelopeBytes : Nat := 560000

/-- Mode-specific strict envelope byte cap (`< 512,000` B for `F9 04` Transparent,
`< 560,000` B for `F9 05` ZK), matching `wire.rs` & `Hop4Air.lean` bit-for-bit. -/
@[inline] def whirMaxEnvelopeBytesForMode (zk : Bool) : Nat :=
  if zk then whirMaxEnvelopeBytes else whirMaxTransparentEnvelopeBytes

/-- Bound Option D2 `CertiWHIR` envelope schema version (`2`; rejects `v1` stubs fail-closed). -/
def whirEnvelopeVersionV2 : UInt8 := 2

/-- Legacy unbound PCS-only `v1` schema version (always rejected fail-closed in release paths). -/
def whirEnvelopeVersionV1 : UInt8 := 1

/-- Extension field degree byte (`5` = `GoldilocksExt5 = Fp[X] / (X^5 - 3)`). -/
def whirExtDegreeFp5 : UInt8 := 5

/-- Per-leaf keyed `BLAKE2b-512` salt length in `F9 05` ZK mode (`64` B). -/
def whirZkSaltBytes : UInt8 := 64

/-- Locked production Option A (`#1295`) `Hop 4` / `Hop 4b` hypercube log-rows (`m_4 = 23`,
`8,388,608` rows, `2,093,056` compute macro-rows; strictly `< 560,000 B` for `F9 05` ZK:
`~525.9 KiB` `v7-J`, `~527.5 KiB` `CDHZ25`, and `< 512,000 B` for `S=1` trans: `~449.2/460.3 KiB`). -/
def whirProdLogN : Nat := 23

/-- Locked production Path I `Hop 4` / `Hop 4a` transparent bridge hypercube log-rows (`m = 24`,
`16,777,216` rows, `4,177,920` compute macro-rows; strictly `< 500 KiB` for `F9 04` transparent:
`~486 KiB` `v7-J`, `~499 KiB` `CDHZ25`, `qpow = 32`). -/
def whirProdM24LogN : Nat := 24

/-- Locked `queryPowBits` (`32`) for Path I `m = 24` transparent `Hop 4` / `Hop 4a` bridge. -/
def whirProdM24TransQueryPowBits : Nat := 32

/-- Locked production `Hop 4` base-field column count (`C = 20`). -/
def whirProdNumCols : Nat := 20

/-- Maximum `aggregation-v7` shard count accepted directly by `Hop 3` (`S ≤ 8`). -/
def whirHop3MaxShards : Nat := 8

/-- Fixed `CoreChipAir` v2 `d_pub` ROM-digest IO base (`0x1_0000 = 65536`, unconditionally
disjoint from statement `PUB_IO(0..15)` per `whir-d2-interface-spec.md` §7.5). -/
def whirRomIoBaseFixed : Nat := 0x10000

/-- 16-byte RFC 7693 `personal` tag for `WHIR_TX_INIT` (`Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirTranscriptInit`). -/
def whirTxInitPersonal : ByteArray := "ix/whir/txinit00".toUTF8

/-- 18-byte domain-separation prefix for `hop3VkDigest64` (`whir-d2-interface-spec.md` §4.1). -/
def whirHop3VkDomain : ByteArray := "ix/whir/hop3vk/v2\x00".toUTF8

/-- 19-byte domain-separation prefix for `hop4aVkDigest64` (Path I `m=24` transparent bridge). -/
def whirHop4aVkDomain : ByteArray := "ix/whir/hop4avk/v2\x00".toUTF8

/-- 16-byte domain-separation prefix for `Hop 4` `pub_io_bytes` (`whir-d2-interface-spec.md` §4.1). -/
def whirHop4PubIoDomain : ByteArray := "ix/whir/hop4/v2\x00".toUTF8

/-- 16-byte domain-separation prefix for `Hop 3` `pub_io_bytes` (`whir-d2-interface-spec.md` §3.2). -/
def whirHop3PubIoDomain : ByteArray := "ix/whir/hop3/v2\x00".toUTF8

/-- 4-byte wire framing header for transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`). -/
def whirTransparentHeader4 : ByteArray :=
  Ix.TagRegistry.encodeHeader .certiWhirV7_128 IxVersion.current

/-- 4-byte wire framing header for hiding `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`). -/
def whirZkHeader4 : ByteArray :=
  Ix.TagRegistry.encodeHeader .certiWhirV7_128Zk IxVersion.current

/-- 4-byte mode header prefix (`[0xF9, 0x04|0x05, 0x00, 0x06]`). -/
def whirModeHeader4 (zk : Bool) : ByteArray :=
  if zk then whirZkHeader4 else whirTransparentHeader4

theorem whirTransparentHeader4_eq :
    whirTransparentHeader4 = ByteArray.mk #[0xF9, 0x04, 0x00, 0x06] := by
  decide

theorem whirZkHeader4_eq :
    whirZkHeader4 = ByteArray.mk #[0xF9, 0x05, 0x00, 0x06] := by
  decide

/-! ## Locked `Hop 4` Security Presets & `Hop 3` Shard Tiers -/

/-- Locked 128-bit PQ Option D2 `Hop 4` security preset encoded in header byte `5`. -/
inductive Hop4Preset where
  | v7J    -- `1`: `v7-J` dyadic Johnson (`qpow = 32` ZK, `28` transparent)
  | cdhz25 -- `2`: `CDHZ25` 128-bit PQ QROM (`qpow = 34` ZK, `28` transparent)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Hop4Preset

def code : Hop4Preset → UInt8
  | .v7J => 1
  | .cdhz25 => 2

def ofCode? : UInt8 → Option Hop4Preset
  | 1 => some .v7J
  | 2 => some .cdhz25
  | _ => none

def name : Hop4Preset → String
  | .v7J => "v7-J"
  | .cdhz25 => "CDHZ25"

/-- Locked production `queryPowBits` for `(preset, zk)` (`whir-d2-interface-spec.md` §5):
`32` for `v7-J` ZK, `34` for `CDHZ25` ZK, `28` for transparent. -/
def expectedProdQueryPowBits (p : Hop4Preset) (zk : Bool) : Nat :=
  if zk then
    match p with
    | .v7J => 32
    | .cdhz25 => 34
  else 28

/-- Kernel-certified (`#1276`) Path I transparent `m = 24` (`b0 = 8, k = 3, s = 1, fln = 9,
qpow = 32, R = 5`) `Hop 4` / `Hop 4a` bridge query ladder (`482.92 KiB` `v7-J`, `491.48 KiB`
`CDHZ25`, strictly `< 512,000 B`), matching W1 `hop4{V7J,Cdhz25}M24TransParams` bit-for-bit. -/
def m24TransparentQueries : Hop4Preset → List Nat
  | .v7J => [65, 49, 41, 35, 32]
  | .cdhz25 => [66, 50, 42, 36, 33]

theorem ofCode_roundtrip (p : Hop4Preset) : ofCode? p.code = some p := by
  cases p <;> rfl

end Hop4Preset

/-- `Hop 3` shard-capacity tier encoded in `WhirEnvelopeHeaderV2.flags` bits `1..2`. -/
inductive Hop3Tier where
  /-- `0`: General `S ≤ 8` shards (`m = 27, b0 = 5, fln = 9, qpow = 28, R = 6`). -/
  | s8
  /-- `1`: Single-shard fast path `S = 1` (`m = 24, b0 = 5, fln = 9, qpow = 28, R = 5`). -/
  | s1
  /-- `2`: Mid-scale `S ≤ 5` shards (`m = 26, b0 = 5, fln = 8, qpow = 28, R = 6`, `Init`/`Mathlib`). -/
  | s5
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Hop3Tier

def code : Hop3Tier → UInt8
  | .s8 => 0
  | .s1 => 1
  | .s5 => 2

def ofCode? : UInt8 → Option Hop3Tier
  | 0 => some .s8
  | 1 => some .s1
  | 2 => some .s5
  | _ => none

def name : Hop3Tier → String
  | .s8 => "s8"
  | .s1 => "s1"
  | .s5 => "s5"

def maxShards : Hop3Tier → Nat
  | .s8 => 8
  | .s1 => 1
  | .s5 => 5

def logNumRows : Hop3Tier → Nat
  | .s8 => 27
  | .s1 => 24
  | .s5 => 26

def logFinalPolyLen : Hop3Tier → Nat
  | .s8 => 9
  | .s1 => 9
  | .s5 => 8

def logBlowup0 : Hop3Tier → Nat
  | .s8 => 5
  | .s1 => 8
  | .s5 => 5

def queryPowBits : Hop3Tier → Nat
  | .s8 => 28
  | .s1 => 32
  | .s5 => 28

def queries : Hop3Tier → List Nat
  | .s8 => [103, 70, 54, 45, 38, 34]
  | .s1 => [65, 49, 41, 35, 32]
  | .s5 => [101, 69, 54, 44, 38, 33]

/-- Automatic minimal `Hop 3` tier selection for `shards` (`S = 1 → s1`, `2..5 → s5`,
`6..8 → s8`; rejects `0` or `> 8` so callers run a `Shape 1` shrink first). -/
def forShardCount? (shards : Nat) : Option Hop3Tier :=
  if shards == 1 then some .s1
  else if 2 ≤ shards && shards ≤ 5 then some .s5
  else if 6 ≤ shards && shards ≤ 8 then some .s8
  else none

theorem ofCode_roundtrip (t : Hop3Tier) : ofCode? t.code = some t := by
  cases t <;> rfl

theorem ofCode_three_rejected : ofCode? 3 = none := rfl

theorem forShardCount_sound {n : Nat} {t : Hop3Tier}
    (h : forShardCount? n = some t) : 1 ≤ n ∧ n ≤ t.maxShards := by
  unfold forShardCount? at h
  split at h
  · rename_i h1
    cases h
    simp only [beq_iff_eq] at h1
    subst h1
    exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  · split at h
    · rename_i h25
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h25
      exact ⟨by omega, h25.2⟩
    · split at h
      · rename_i h68
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h68
        exact ⟨by omega, h68.2⟩
      · cases h

theorem forShardCount_zero_rejected : forShardCount? 0 = none := rfl

theorem forShardCount_gt8_rejected (n : Nat) (hn : 8 < n) : forShardCount? n = none := by
  unfold forShardCount?
  have h1 : (n == 1) = false := beq_false_of_ne (by omega)
  have h2 : (decide (2 ≤ n) && decide (n ≤ 5)) = false := by
    simp [show ¬ n ≤ 5 by omega]
  have h3 : (decide (6 ≤ n) && decide (n ≤ 8)) = false := by
    simp [show ¬ n ≤ 8 by omega]
  simp [h1, h2, h3]

end Hop3Tier

/-! ## Frozen Pinned Option 1A (`DOM_V7_VK_AUTH`) Digests (`tools/formal-aiur.keys`) -/

/-- Frozen Option 1A (`Blake2bDomain.v7VkAuth`, `"ix/v7/vk/auth\0\0\0"`) Pure Protocol `v7`
systems admitted as pinned Option D2 inner VKs (`tools/formal-aiur.keys` and
`whir-d2-interface-spec.md` §3.1). Every pinned digest cryptographically binds
`v7_vk_digest_64`, `stage_1_pinning`, `cap_height`, ALL FRI params, `n_circ`, per-circuit
`(prep_h, prep_idx, num_publics = 20)`, `has_prep`, AND `prep_commit`. -/
inductive PinnedAggrV7Program where
  | aggregationV7
  | aggregationV7A
  | aggregationV7C
  | hop25Tiling2V7A
  | hop25Tiling2V7C
  deriving BEq, DecidableEq, Repr, Inhabited

namespace PinnedAggrV7Program

def programName : PinnedAggrV7Program → String
  | .aggregationV7 => "aggregation-v7"
  | .aggregationV7A => "aggregation-v7-a"
  | .aggregationV7C => "aggregation-v7-c"
  | .hop25Tiling2V7A => "hop25-tiling2-v7-a"
  | .hop25Tiling2V7C => "hop25-tiling2-v7-c"

/-- Key name of the standalone `vk-b2m16 <key> <128-hex>` pin in `tools/formal-aiur.keys`. -/
def formalKeysKeyName : PinnedAggrV7Program → String
  | .aggregationV7 => "aggregation-v7-vk-auth64"
  | .aggregationV7A => "aggregation-v7-a-vk-auth64"
  | .aggregationV7C => "aggregation-v7-c-vk-auth64"
  | .hop25Tiling2V7A => "hop25-tiling2-v7-a-vk64"
  | .hop25Tiling2V7C => "hop25-tiling2-v7-c-vk64"

/-- True iff this pinned inner VK is a `Hop 2.5` narrow-tiling shrinker (`FixedHopV7Full`). -/
def isHop25 : PinnedAggrV7Program → Bool
  | .hop25Tiling2V7A | .hop25Tiling2V7C => true
  | _ => false

/-- Exact 128-char lowercase hex of the Option 1A (`DOM_V7_VK_AUTH`) authenticated VK digest
from `tools/formal-aiur.keys`. -/
def vkDigest64Hex : PinnedAggrV7Program → String
  | .aggregationV7 =>
    "2c7f02f75e2826c3146373c47b39da7326ba06089075e4c447774f96aa2cce9c3fe0ea35790c7d15ade36f04f342054986a61d0aa37ea17f12a350efc3394502"
  | .aggregationV7A =>
    "00a0545cb6ce712d067efbc96e26111c7a811b6ec973f192a2c926ea2031a3b9ed7d8136abbed9c396783beeb373f1336c46570f74f178435885b2f9565ceabd"
  | .aggregationV7C =>
    "40d039f0d30b9ce5eda586e7551edcc78ceb4748cf708857602c2e86d5d34d8891c517162525b0cb9db9a401e0ce8ec0626e98bbef5424d31353de1a90abb88e"
  | .hop25Tiling2V7A =>
    "e29c1245a7537e14dbc3ef8315f61074bf2e48a0183620fb2ef5d889ba41345c90ac13dc318bf501686bb36df2603103658ae6a7acbe8698272eda3192a5fcb6"
  | .hop25Tiling2V7C =>
    "2bee9f707b099b568fb936e500ff9258aadd61bafcb44ea124923308387bc34d3d58da8b9d87d952ae2a5bc50ed6ac9ec70fc564d139fdf41dcfd7d5b7dbe65f"

/-- Frozen Option 1A `Digest64` (8 little-endian `UInt64` words) for each pinned inner VK
(`Blake2bDomain.v7VkAuth`, matching `tools/formal-aiur.keys` bit-for-bit). -/
def vkDigest64 : PinnedAggrV7Program → Digest64
  | .aggregationV7 =>
    ⟨0xc326285ef7027f2c, 0x73da397bc4736314, 0xc4e475900806ba26, 0x9cce2caa964f7747,
     0x157d0c7935eae03f, 0x490542f3046fe3ad, 0x7fa17ea30a1da686, 0x024539c3ef50a312⟩
  | .aggregationV7A =>
    ⟨0x2d71ceb65c54a000, 0x1c11266ec9fb7e06, 0x92f173c96e1b817a, 0xb9a33120ea26c9a2,
     0xc3d9beab36817ded, 0x33f173b3ee3b7896, 0x4378f1740f57466c, 0xbdea5c56f9b28558⟩
  | .aggregationV7C =>
    ⟨0xe59c0bd3f039d040, 0xc7dc1e55e786a5ed, 0x578870cf4847eb8c, 0x884dd3d5862e2c60,
     0xcbb025251617c591, 0xc08ecee001a4b99d, 0xd32454efbb986e62, 0x8eb8ab901ade5313⟩
  | .hop25Tiling2V7A =>
    ⟨0x147e53a745129ce2, 0x7410f61583efc3db, 0xfb203618a0482ebf, 0x5c3441ba89d8f52e,
     0x01f58b31dc13ac90, 0x033160f26db36b68, 0x9886beaca7e68a65, 0xb6fca59231da2e27⟩
  | .hop25Tiling2V7C =>
    ⟨0x569b097b709fee2b, 0x5892ff00e536b98f, 0xa14eb4fcba61ddaa, 0x4dc37b3808339224,
     0x52d9879d8bda583d, 0x9eacd60ec55b2aae, 0xf4fd39d164c50fc7, 0x5fe6dbb7d5d7cf1d⟩

/-- Optional Option 1A `DOM_V7_VK_AUTH` slot for `aggregation-v7-c`. -/
def optionalAggregationV7CVk64? : Option Digest64 := some aggregationV7C.vkDigest64

/-- Optional Option 1A `DOM_V7_VK_AUTH` slot for `hop25-tiling2-v7-c`. -/
def optionalHop25Tiling2V7CVk64? : Option Digest64 := some hop25Tiling2V7C.vkDigest64

def all : List PinnedAggrV7Program :=
  [.aggregationV7, .aggregationV7A, .aggregationV7C, .hop25Tiling2V7A, .hop25Tiling2V7C]

def ofProgramName? : String → Option PinnedAggrV7Program
  | "aggregation-v7" => some .aggregationV7
  | "aggregation-v7-a" => some .aggregationV7A
  | "aggregation-v7-c" => some .aggregationV7C
  | "hop25-tiling2-v7-a" => some .hop25Tiling2V7A
  | "hop25-tiling2-v7-c" => some .hop25Tiling2V7C
  | _ => none

/-- Identify which pinned Option 1A inner program owns `d`, if any. -/
def ofVkDigest64? (d : Digest64) : Option PinnedAggrV7Program :=
  if d = aggregationV7.vkDigest64 then some .aggregationV7
  else if d = aggregationV7A.vkDigest64 then some .aggregationV7A
  else if d = aggregationV7C.vkDigest64 then some .aggregationV7C
  else if d = hop25Tiling2V7A.vkDigest64 then some .hop25Tiling2V7A
  else if d = hop25Tiling2V7C.vkDigest64 then some .hop25Tiling2V7C
  else none

/-- True iff `d` equals one of the 5 frozen Option 1A pinned inner VK digests. -/
def isPinnedVk64 (d : Digest64) : Bool :=
  (ofVkDigest64? d).isSome

/-- Kernel-checked: all 5 active pinned `Digest64` words match their exact `tools/formal-aiur.keys`
hex digests bit-for-bit. -/
theorem vkDigest64_toHex_matches_keys :
    aggregationV7.vkDigest64.toHex = aggregationV7.vkDigest64Hex ∧
    aggregationV7A.vkDigest64.toHex = aggregationV7A.vkDigest64Hex ∧
    aggregationV7C.vkDigest64.toHex = aggregationV7C.vkDigest64Hex ∧
    hop25Tiling2V7A.vkDigest64.toHex = hop25Tiling2V7A.vkDigest64Hex ∧
    hop25Tiling2V7C.vkDigest64.toHex = hop25Tiling2V7C.vkDigest64Hex := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Kernel-checked: all 5 active frozen Option 1A pinned digests are pairwise distinct. -/
theorem vkDigest64_pairwise_distinct :
    aggregationV7.vkDigest64 ≠ aggregationV7A.vkDigest64 ∧
    aggregationV7.vkDigest64 ≠ aggregationV7C.vkDigest64 ∧
    aggregationV7.vkDigest64 ≠ hop25Tiling2V7A.vkDigest64 ∧
    aggregationV7.vkDigest64 ≠ hop25Tiling2V7C.vkDigest64 ∧
    aggregationV7A.vkDigest64 ≠ aggregationV7C.vkDigest64 ∧
    aggregationV7A.vkDigest64 ≠ hop25Tiling2V7A.vkDigest64 ∧
    aggregationV7A.vkDigest64 ≠ hop25Tiling2V7C.vkDigest64 ∧
    aggregationV7C.vkDigest64 ≠ hop25Tiling2V7A.vkDigest64 ∧
    aggregationV7C.vkDigest64 ≠ hop25Tiling2V7C.vkDigest64 ∧
    hop25Tiling2V7A.vkDigest64 ≠ hop25Tiling2V7C.vkDigest64 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide, by decide⟩

theorem isPinnedVk64_iff (d : Digest64) :
    isPinnedVk64 d = true ↔
      d = aggregationV7.vkDigest64 ∨
      d = aggregationV7A.vkDigest64 ∨
      d = aggregationV7C.vkDigest64 ∨
      d = hop25Tiling2V7A.vkDigest64 ∨
      d = hop25Tiling2V7C.vkDigest64 := by
  unfold isPinnedVk64 ofVkDigest64?
  by_cases h1 : d = aggregationV7.vkDigest64
  · simp [h1]
  · by_cases h2 : d = aggregationV7A.vkDigest64
    · simp only [h1, ↓reduceIte]; simp [h2]
    · by_cases h3 : d = aggregationV7C.vkDigest64
      · simp only [h1, h2, ↓reduceIte]; simp [h3]
      · by_cases h4 : d = hop25Tiling2V7A.vkDigest64
        · simp only [h1, h2, h3, ↓reduceIte]; simp [h4]
        · by_cases h5 : d = hop25Tiling2V7C.vkDigest64
          · simp only [h1, h2, h3, h4, ↓reduceIte]; simp [h5]
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; simp

theorem ofVkDigest64_sound {d : Digest64} {prog : PinnedAggrV7Program}
    (h : ofVkDigest64? d = some prog) : d = prog.vkDigest64 := by
  unfold ofVkDigest64? at h
  by_cases h1 : d = aggregationV7.vkDigest64
  · simp only [h1, ↓reduceIte] at h; cases h; exact h1
  · by_cases h2 : d = aggregationV7A.vkDigest64
    · simp only [h1, ↓reduceIte] at h; simp only [h2, ↓reduceIte] at h; cases h; exact h2
    · by_cases h3 : d = aggregationV7C.vkDigest64
      · simp only [h1, h2, ↓reduceIte] at h; simp only [h3, ↓reduceIte] at h; cases h; exact h3
      · by_cases h4 : d = hop25Tiling2V7A.vkDigest64
        · simp only [h1, h2, h3, ↓reduceIte] at h; simp only [h4, ↓reduceIte] at h; cases h; exact h4
        · by_cases h5 : d = hop25Tiling2V7C.vkDigest64
          · simp only [h1, h2, h3, h4, ↓reduceIte] at h; simp only [h5, ↓reduceIte] at h; cases h; exact h5
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte] at h; cases h

end PinnedAggrV7Program

/-- Convenience alias: true iff `d` matches one of the 5 frozen Option 1A pinned inner VK digests
(`aggregation-v7{,-a,-c}-vk-auth64` and `hop25-tiling2-v7-{a,c}-vk64`). -/
def isPinnedAggrV7Vk64 (d : Digest64) : Bool :=
  PinnedAggrV7Program.isPinnedVk64 d

/-! ## Little-Endian Wire Helpers & `WhirEnvelopeHeaderV2` (`141 B`) -/

/-- Canonical bound Option D2 `CertiWHIR` (`F9 04` / `F9 05`) 141-byte outer envelope header. -/
structure WhirEnvelopeHeaderV2 where
  zk : Bool
  preset : Hop4Preset
  logN : Nat := whirProdLogN
  queryPowBits : Nat := 32
  numCols : Nat := whirProdNumCols
  fixedOuterShape : Bool := true
  hop3Tier : Hop3Tier := .s8
  /-- `flags` bit `3` (`0x08`): `true` when `Hop 4b` (`m=23`) verifies `Hop 4a` (`m=24` transparent bridge). -/
  viaM24Bridge : Bool := false
  saltBytes : UInt8 := whirZkSaltBytes
  innerVkDigest64 : Digest64
  claimDigest64 : Digest64
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Structured fail-closed error taxonomy for `WhirEnvelopeHeaderV2` & inner framing. -/
inductive WhirHeaderV2Error where
  | truncated (needed available : Nat)
  | oversized (size cap : Nat)
  | invalidTag (b0 b1 : UInt8)
  | invalidVersion (major minor : UInt8)
  | invalidExtDegree (b : UInt8)
  | invalidPreset (b : UInt8)
  | invalidGeometry (logN numCols qpow : Nat)
  | reservedFlagsNonZero (flags : UInt8)
  | invalidHop3Tier (bits : UInt8)
  | unsupportedEnvelopeVersion (got : UInt8)
  | missingFixedOuterShape
  | invalidSaltBytes (zk : Bool) (got : UInt8)
  | digestDecodeFailed
  | innerHeaderTruncated (available : Nat)
  | innerHeaderMismatch (expectedZk : Bool)
  | innerAirLenInvalid (airLen : Nat)
  | innerAirTruncated (needed available : Nat)
  | innerWhirBodyEmpty
  | trailingBytes (extra : Nat)
  deriving BEq, DecidableEq, Repr

@[inline] def pushU16LE (bs : ByteArray) (v : UInt16) : ByteArray :=
  (bs.push v.toUInt8).push (v >>> 8).toUInt8

@[inline] def readU16LE (bs : ByteArray) (off : Nat) : UInt16 :=
  (byteOrZero bs off).toUInt16 ||| ((byteOrZero bs (off + 1)).toUInt16 <<< 8)

@[inline] def readU32LE (bs : ByteArray) (off : Nat) : Nat :=
  (byteOrZero bs off).toNat +
  256 * (byteOrZero bs (off + 1)).toNat +
  65536 * (byteOrZero bs (off + 2)).toNat +
  16777216 * (byteOrZero bs (off + 3)).toNat

/-- True iff `bs` starts with a `CertiWHIR` (`F9 04` or `F9 05`) `Ix 0.6.0` prefix. -/
def isWhirPrefix (bs : ByteArray) : Bool :=
  bs.size ≥ 4 &&
    byteOrZero bs 0 == 0xF9 &&
    (byteOrZero bs 1 == 0x04 || byteOrZero bs 1 == 0x05) &&
    byteOrZero bs 2 == IxVersion.current.major &&
    byteOrZero bs 3 == IxVersion.current.minor

/-- True iff `bs` carries a `WhirEnvelopeHeaderV2` (`F9 04|05 00 06` with `envelopeVersion == 2`). -/
def isWhirV2EnvelopePrefix (bs : ByteArray) : Bool :=
  isWhirPrefix bs && bs.size ≥ 12 && byteOrZero bs 11 == whirEnvelopeVersionV2

/-- True iff `bs` carries a legacy unbound `v1` `CertiWHIR` PCS stub (`envelopeVersion == 1`). -/
def isWhirV1EnvelopePrefix (bs : ByteArray) : Bool :=
  isWhirPrefix bs && bs.size ≥ 12 && byteOrZero bs 11 == whirEnvelopeVersionV1

/-- Construct a production-geometry Option A / Path I `WhirEnvelopeHeaderV2`:
- `hop3Tier = .s1` (`S = 1`): direct 1-hop `logN = 23`, `viaM24Bridge = false`
  (`~525.9/527.5 KiB < 560,000 B` ZK `qpow=32/34`; `~449.2/460.3 KiB < 512,000 B` trans `qpow=28`).
- `hop3Tier ∈ {.s5, .s8}` (`S = 2..8`):
  - `zk = true` (`F9 05`): `logN = 23`, `viaM24Bridge = true`, `qpow = 32/34` (`~525.9/527.5 KiB < 560,000 B`).
  - `zk = false` (`F9 04`): `logN = 24`, `viaM24Bridge = false`, `qpow = 32` (`482.9/491.5 KiB < 512,000 B`).
Pass explicit `viaM24Bridge` / `logN` / `queryPowBits` to override defaults. -/
def WhirEnvelopeHeaderV2.mkProd (zk : Bool) (preset : Hop4Preset) (hop3Tier : Hop3Tier)
    (innerVkDigest64 claimDigest64 : Digest64)
    (viaM24Bridge : Bool := zk && hop3Tier != .s1)
    (logN : Nat := if zk || hop3Tier == .s1 then whirProdLogN else whirProdM24LogN) :
    WhirEnvelopeHeaderV2 :=
  let qpow :=
    if !zk && logN == whirProdM24LogN then whirProdM24TransQueryPowBits
    else preset.expectedProdQueryPowBits zk
  { zk
    preset
    logN
    queryPowBits := qpow
    numCols := whirProdNumCols
    fixedOuterShape := true
    hop3Tier
    viaM24Bridge
    saltBytes := if zk then whirZkSaltBytes else 0
    innerVkDigest64
    claimDigest64 }

/-- Valid geometry predicate for `WhirEnvelopeHeaderV2`, matching Rust `whir_d2.rs` bit-for-bit.
In production (`enforceProd = true`), enforces Option A / Path I locked geometry:
- `zk = true` (`F9 05`): `logN = 23`, `numCols = 20`, `qpow = 32/34`, and `hop3Tier = .s1`
  rejects redundant `viaM24Bridge = true` (P2-4).
- `zk = false` (`F9 04`): `!viaM24Bridge` ALWAYS (transparent envelopes reject `viaM24Bridge = true`!),
  `numCols = 20`, AND either `(logN = 23, qpow = 28)` (`S=1` direct) OR `(logN = 24, qpow = 32)` (`Hop 4a`). -/
def WhirEnvelopeHeaderV2.geometryValid (enforceProd : Bool) (zk : Bool) (preset : Hop4Preset)
    (logN numCols queryPowBits : Nat) (viaM24Bridge : Bool := false)
    (hop3Tier : Hop3Tier := .s8) : Bool :=
  if enforceProd then
    numCols == whirProdNumCols &&
    if zk then
      !(hop3Tier == .s1 && viaM24Bridge) &&
      logN == whirProdLogN && queryPowBits == preset.expectedProdQueryPowBits true
    else
      !viaM24Bridge &&
      ((logN == whirProdLogN && queryPowBits == preset.expectedProdQueryPowBits false) ||
       (logN == whirProdM24LogN && queryPowBits == whirProdM24TransQueryPowBits))
  else
    0 < logN && logN ≤ 30 && 0 < numCols && numCols ≤ 255 && queryPowBits < 64 &&
    (zk || !viaM24Bridge)

/-- Raw 13-byte fixed metadata prefix of `WhirEnvelopeHeaderV2` (bytes `[0..13)`). -/
def WhirEnvelopeHeaderV2.encodePrefix13 (h : WhirEnvelopeHeaderV2) : ByteArray :=
  let fixedBit : UInt8 := if h.fixedOuterShape then 0x01 else 0x00
  let bridgeBit : UInt8 := if h.viaM24Bridge then 0x08 else 0x00
  let flags : UInt8 := fixedBit ||| (h.hop3Tier.code <<< 1) ||| bridgeBit
  let out := (whirModeHeader4 h.zk)
    |>.push whirExtDegreeFp5
    |>.push h.preset.code
  (pushU16LE out h.logN.toUInt16)
    |>.push h.queryPowBits.toUInt8
    |>.push h.numCols.toUInt8
    |>.push flags
    |>.push whirEnvelopeVersionV2
    |>.push h.saltBytes

/-- Encode a `WhirEnvelopeHeaderV2` into exact `141` canonical wire bytes matching
`whir-d2-interface-spec.md` §5, Path I (`flags` bit 3 `viaM24Bridge`), and Rust
`WhirEnvelopeHeaderV2::encode` bit-for-bit. -/
def WhirEnvelopeHeaderV2.encode (h : WhirEnvelopeHeaderV2)
    (enforceProdGeometry : Bool := true) : Except WhirHeaderV2Error ByteArray :=
  if h.zk && !h.fixedOuterShape then
    .error .missingFixedOuterShape
  else if h.zk && h.saltBytes != whirZkSaltBytes then
    .error (.invalidSaltBytes true h.saltBytes)
  else if !h.zk && h.saltBytes != 0 then
    .error (.invalidSaltBytes false h.saltBytes)
  else if !WhirEnvelopeHeaderV2.geometryValid enforceProdGeometry h.zk h.preset
      h.logN h.numCols h.queryPowBits h.viaM24Bridge h.hop3Tier then
    .error (.invalidGeometry h.logN h.numCols h.queryPowBits)
  else
    .ok (h.encodePrefix13 ++ h.innerVkDigest64.toBytes ++ h.claimDigest64.toBytes)

/-- Decode and validate a `141`-byte `F9 04 00 06` / `F9 05 00 06` `WhirEnvelopeHeaderV2`
fail-closed.
When `enforceCap = true` (default), enforces **strict** mode-aware byte caps (Option A `#1295`):
- `F9 04` Transparent: `bs.size < 512_000` (`< 500 KiB`, rejecting `bs.size = 512_000` fail-closed)
- `F9 05` ZK: `bs.size < 560_000` (`< 550 KiB`, rejecting `bs.size = 560_000` fail-closed).
When `enforceProdGeometry = true` (default), enforces locked Option A / Path I Hop-4 production
geometry (`F9 05`: `m=23, qpow=32/34`; `F9 04`: `!viaM24Bridge`, `m=23 qpow=28` or `m=24 qpow=32`; `C=20`). -/
def WhirEnvelopeHeaderV2.decode (bs : ByteArray)
    (enforceProdGeometry : Bool := true) (enforceCap : Bool := true) :
    Except WhirHeaderV2Error WhirEnvelopeHeaderV2 :=
  if bs.size < whirHeaderV2Len then
    .error (.truncated whirHeaderV2Len bs.size)
  else if enforceCap && bs.size ≥ whirMaxEnvelopeBytes then
    .error (.oversized bs.size whirMaxEnvelopeBytes)
  else
    let b0 := byteOrZero bs 0
    let b1 := byteOrZero bs 1
    let zk? : Option Bool :=
      if b0 == 0xF9 && b1 == 0x04 then some false
      else if b0 == 0xF9 && b1 == 0x05 then some true
      else none
    match zk? with
    | none => .error (.invalidTag b0 b1)
    | some zk =>
      let modeCap := whirMaxEnvelopeBytesForMode zk
      if enforceCap && bs.size ≥ modeCap then
        .error (.oversized bs.size modeCap)
      else
        let maj := byteOrZero bs 2
        let min := byteOrZero bs 3
        if maj != IxVersion.current.major || min != IxVersion.current.minor then
          .error (.invalidVersion maj min)
        else
          let extB := byteOrZero bs 4
          if extB != whirExtDegreeFp5 then
            .error (.invalidExtDegree extB)
          else
            let presetB := byteOrZero bs 5
            match Hop4Preset.ofCode? presetB with
            | none => .error (.invalidPreset presetB)
            | some preset =>
              let flags := byteOrZero bs 10
              if (flags &&& (~~~0x0F)) != 0 then
                .error (.reservedFlagsNonZero flags)
              else
                let fixedOuterShape := (flags &&& 0x01) != 0
                let tierBits : UInt8 := (flags >>> 1) &&& 0x03
                let viaM24Bridge := (flags &&& 0x08) != 0
                match Hop3Tier.ofCode? tierBits with
                | none => .error (.invalidHop3Tier tierBits)
                | some hop3Tier =>
                  let envVer := byteOrZero bs 11
                  if envVer != whirEnvelopeVersionV2 then
                    .error (.unsupportedEnvelopeVersion envVer)
                  else
                    let logN := (readU16LE bs 6).toNat
                    let queryPowBits := (byteOrZero bs 8).toNat
                    let numCols := (byteOrZero bs 9).toNat
                    if !WhirEnvelopeHeaderV2.geometryValid enforceProdGeometry zk preset
                        logN numCols queryPowBits viaM24Bridge hop3Tier then
                      .error (.invalidGeometry logN numCols queryPowBits)
                    else
                      let saltBytes := byteOrZero bs 12
                      if zk && !fixedOuterShape then
                        .error .missingFixedOuterShape
                      else if zk && saltBytes != whirZkSaltBytes then
                        .error (.invalidSaltBytes true saltBytes)
                      else if !zk && saltBytes != 0 then
                        .error (.invalidSaltBytes false saltBytes)
                      else
                        match Digest64.ofBytesAt? bs 13, Digest64.ofBytesAt? bs 77 with
                        | some vk, some cl =>
                          .ok {
                            zk, preset, logN, queryPowBits, numCols, fixedOuterShape,
                            hop3Tier, viaM24Bridge, saltBytes,
                            innerVkDigest64 := vk, claimDigest64 := cl
                          }
                        | _, _ => .error .digestDecodeFailed

/-- Decode the 141-byte `WhirEnvelopeHeaderV2` and return `(header, innerBody)` (`bs[141..]`). -/
def WhirEnvelopeHeaderV2.decodeEnvelope (bs : ByteArray)
    (enforceProdGeometry : Bool := true) (enforceCap : Bool := true) :
    Except WhirHeaderV2Error (WhirEnvelopeHeaderV2 × ByteArray) :=
  match WhirEnvelopeHeaderV2.decode bs enforceProdGeometry enforceCap with
  | .error e => .error e
  | .ok hdr => .ok (hdr, bs.extract whirHeaderV2Len bs.size)

/-! ## Inner `pack_hop4_envelope` Framing (`whir-d2-interface-spec.md` §4.3) -/

/-- Pack `(airSection, whirBody)` into `header4 || u32le(airSection.size) || airSection[4..] || whirBody[4..]`,
matching `whir-prover/src/hop4_air.rs::pack_hop4_envelope` and `Hop4Air.lean::unpackAirEnvelope`
bit-for-bit. -/
def packHop4InnerEnvelope (zk : Bool) (airSection whirBody : ByteArray) :
    Except WhirHeaderV2Error ByteArray :=
  let hdr4 := whirModeHeader4 zk
  if airSection.size < 4 then
    .error (.innerAirLenInvalid airSection.size)
  else if whirBody.size < 4 then
    .error (.innerHeaderTruncated whirBody.size)
  else if airSection.extract 0 4 != hdr4 || whirBody.extract 0 4 != hdr4 then
    .error (.innerHeaderMismatch zk)
  else if airSection.size ≥ 2 ^ 32 then
    .error (.innerAirLenInvalid airSection.size)
  else
    let out := pushWord32 hdr4 airSection.size.toUInt32
    .ok (out ++ airSection.extract 4 airSection.size ++ whirBody.extract 4 whirBody.size)

/-- Unpack `(airSection, whirBody)` from a packed Hop-4 inner envelope, checking exact 4-byte
mode header, `airLen ≥ 4`, bounds, and non-empty `whirBody` payload (`whirBody.size > 4`).
When `expectedTotalLen? = some expLen` is provided, rejects trailing bytes (`inner.size > expLen`)
fail-closed with `.trailingBytes`. -/
def unpackHop4InnerEnvelope (inner : ByteArray) (zk : Bool)
    (expectedTotalLen? : Option Nat := none) :
    Except WhirHeaderV2Error (ByteArray × ByteArray) :=
  if inner.size < 8 then
    .error (.innerHeaderTruncated inner.size)
  else
    match expectedTotalLen? with
    | some expLen =>
      if inner.size > expLen then
        .error (.trailingBytes (inner.size - expLen))
      else if inner.size < expLen then
        .error (.truncated expLen inner.size)
      else
        let expectedHdr4 := whirModeHeader4 zk
        let gotHdr4 := inner.extract 0 4
        if gotHdr4 != expectedHdr4 then
          .error (.innerHeaderMismatch zk)
        else
          let airLen := readU32LE inner 4
          if airLen < 4 then
            .error (.innerAirLenInvalid airLen)
          else
            let airBodyLen := airLen - 4
            let whirBodyStart := 8 + airBodyLen
            if inner.size < whirBodyStart then
              .error (.innerAirTruncated whirBodyStart inner.size)
            else if inner.size == whirBodyStart then
              .error .innerWhirBodyEmpty
            else
              .ok (gotHdr4 ++ inner.extract 8 whirBodyStart,
                   gotHdr4 ++ inner.extract whirBodyStart inner.size)
    | none =>
      let expectedHdr4 := whirModeHeader4 zk
      let gotHdr4 := inner.extract 0 4
      if gotHdr4 != expectedHdr4 then
        .error (.innerHeaderMismatch zk)
      else
        let airLen := readU32LE inner 4
        if airLen < 4 then
          .error (.innerAirLenInvalid airLen)
        else
          let airBodyLen := airLen - 4
          let whirBodyStart := 8 + airBodyLen
          if inner.size < whirBodyStart then
            .error (.innerAirTruncated whirBodyStart inner.size)
          else if inner.size == whirBodyStart then
            .error .innerWhirBodyEmpty
          else
            .ok (gotHdr4 ++ inner.extract 8 whirBodyStart,
                 gotHdr4 ++ inner.extract whirBodyStart inner.size)

/-! ## Canonical `hop3VkDigest64` & `hop4PubIoBytes` Derivation (§4.1) -/

/-- Exact `encodeSeedHeader` bytes for a transparent `Hop 3` tier matching
`Cryptix.CertiWHIR.WhirParams.encodeSeedHeader` and Rust `WhirParams::encode_seed_header`
bit-for-bit (`s1` uses Path I kernel-certified `hop3V7J1ShB8Params` `m=24, b0=8, qpow=32`;
`s5`/`s8` use `m=26/27, b0=5, qpow=28`). -/
def hop3TierSeedHeader (tier : Hop3Tier) : ByteArray :=
  let qs := tier.queries
  let bs := whirTransparentHeader4
  let bs := pushWord64 bs tier.logNumRows.toUInt64
  let bs := pushWord64 bs (20 : UInt64)
  let bs := pushWord64 bs tier.logBlowup0.toUInt64
  let bs := pushWord64 bs (3 : UInt64)
  let bs := pushWord64 bs (1 : UInt64)
  let bs := pushWord64 bs tier.logFinalPolyLen.toUInt64
  let bs := pushWord64 bs (2 : UInt64)
  let bs := pushWord64 bs tier.queryPowBits.toUInt64
  let bs := pushWord64 bs (0 : UInt64)
  let bs := pushWord64 bs qs.length.toUInt64
  qs.foldl (fun acc q => pushWord64 acc q.toUInt64) bs

/-- Deterministically derive canonical `hop3VkDigest64` (`whir-d2-interface-spec.md` §4.1):
`WHIR_TX_INIT("ix/whir/hop3vk/v2\0" || hop3TierSeedHeader tier || innerVkDigest64)`.
Matches Rust `compute_hop3_vk_digest64` and Lean `Cryptix.CertiWHIR.Hop4Air.hop3VkDigest64`
bit-for-bit. -/
def deriveHop3VkDigest64 (tier : Hop3Tier) (innerVkDigest64 : Digest64) : Digest64 :=
  let pre := whirHop3VkDomain ++ hop3TierSeedHeader tier ++ innerVkDigest64.toBytes
  hashWithPersonal whirTxInitPersonal pre

/-- Exact `encodeSeedHeader` bytes for transparent `Hop 4` / `Hop 4a` `m = 24` bridge
(`b0 = 8, k = 3, s = 1, fln = 9, ood = 2, qpow = 32, salt = 0, R = 5`, Path I):
`[0xF9, 0x04, 0x00, 0x06] || 10 * u64le(...) || queries * u64le`. -/
def hop4M24SeedHeader (preset : Hop4Preset) : ByteArray :=
  let qs := preset.m24TransparentQueries
  let bs := whirTransparentHeader4
  let bs := pushWord64 bs whirProdM24LogN.toUInt64
  let bs := pushWord64 bs (20 : UInt64)
  let bs := pushWord64 bs (8 : UInt64)
  let bs := pushWord64 bs (3 : UInt64)
  let bs := pushWord64 bs (1 : UInt64)
  let bs := pushWord64 bs (9 : UInt64)
  let bs := pushWord64 bs (2 : UInt64)
  let bs := pushWord64 bs whirProdM24TransQueryPowBits.toUInt64
  let bs := pushWord64 bs (0 : UInt64)
  let bs := pushWord64 bs qs.length.toUInt64
  qs.foldl (fun acc q => pushWord64 acc q.toUInt64) bs

/-- Deterministically derive canonical `hop4aVkDigest64` for Path I `viaM24Bridge = true`:
`WHIR_TX_INIT("ix/whir/hop4avk/v2\0" || hop4M24SeedHeader preset || innerVkDigest64 || hop3VkDigest64)`.
Pinned on `TAG_PUB_IO` of `Hop 4b` (`m = 23` ZK) when verifying `Hop 4a` (`m = 24` transparent). -/
def deriveHop4aVkDigest64 (preset : Hop4Preset) (innerVkDigest64 hop3VkDigest64 : Digest64) : Digest64 :=
  let pre := whirHop4aVkDomain ++ hop4M24SeedHeader preset ++
    innerVkDigest64.toBytes ++ hop3VkDigest64.toBytes
  hashWithPersonal whirTxInitPersonal pre

/-- Effective previous-hop VK pinned on `TAG_PUB_IO`:
`hop4aVkDigest64` when `viaM24Bridge = true`, else `hop3VkDigest64`. -/
def WhirEnvelopeHeaderV2.effectivePrevVkDigest64 (h : WhirEnvelopeHeaderV2) : Digest64 :=
  let hop3Vk := deriveHop3VkDigest64 h.hop3Tier h.innerVkDigest64
  if h.viaM24Bridge then deriveHop4aVkDigest64 h.preset h.innerVkDigest64 hop3Vk else hop3Vk

/-- Canonical `208`-byte (direct) or `272`-byte (bridged `Hop 4b`, `viaM24Bridge = true`) `Hop 4`
public statement preimage (`whir-d2-interface-spec.md` §4.1 & §8.1), matching Rust
`Hop4WhirVerAir::encode_pub_io_bytes_opt` and `Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt`
bit-for-bit:
- `hop4aVkDigest64? = none`: `"ix/whir/hop4/v2\0" || innerVk || claim || hop3Vk` (`208 B`)
- `hop4aVkDigest64? = some h4a`: appends `|| hop4aVkDigest64` (`272 B`). -/
def hop4PubIoBytesOpt (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64)
    (hop4aVkDigest64? : Option Digest64 := none) : ByteArray :=
  let base :=
    whirHop4PubIoDomain ++
      innerVkDigest64.toBytes ++
      claimDigest64.toBytes ++
      hop3VkDigest64.toBytes
  match hop4aVkDigest64? with
  | none => base
  | some h4a => base ++ h4a.toBytes

/-- Canonical `208`-byte direct `Hop 4` public statement preimage (`whir-d2-interface-spec.md` §4.1):
`"ix/whir/hop4/v2\0" (16 B) || innerVkDigest64 (64 B) || claimDigest64 (64 B) || hop3VkDigest64 (64 B)`. -/
def hop4PubIoBytes (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64) : ByteArray :=
  hop4PubIoBytesOpt innerVkDigest64 claimDigest64 hop3VkDigest64 none

theorem hop4PubIoBytesOpt_size (vk cl h3 : Digest64) (h4a? : Option Digest64) :
    (hop4PubIoBytesOpt vk cl h3 h4a?).size = match h4a? with | none => 208 | some _ => 272 := by
  cases h4a? with
  | none =>
    unfold hop4PubIoBytesOpt whirHop4PubIoDomain
    simp only [ByteArray.size_append, Digest64.toBytes_size]
    decide
  | some h4a =>
    unfold hop4PubIoBytesOpt whirHop4PubIoDomain
    simp only [ByteArray.size_append, Digest64.toBytes_size]
    decide

theorem hop4PubIoBytes_size (vk cl h3 : Digest64) :
    (hop4PubIoBytes vk cl h3).size = 208 :=
  hop4PubIoBytesOpt_size vk cl h3 none

/-! ## Formal Soundness & Fail-Closed Theorems (Zero `sorry`, Standard 3 Axioms) -/

private theorem byteOrZero_push_lt (bs : ByteArray) (b : UInt8) (i : Nat) (h : i < bs.size) :
    byteOrZero (bs.push b) i = byteOrZero bs i := by
  cases bs with
  | mk data =>
    change i < data.size at h
    have h1 : i < (data.push b).size := by simp [Array.size_push]; omega
    simp only [byteOrZero, ByteArray.push, ByteArray.size, h, h1, ↓reduceDIte]
    exact Array.getElem_push_lt h

private theorem byteOrZero_push_eq (bs : ByteArray) (b : UInt8) :
    byteOrZero (bs.push b) bs.size = b := by
  cases bs with
  | mk data =>
    have h1 : data.size < (data.push b).size := by simp [Array.size_push]
    simp only [byteOrZero, ByteArray.push, ByteArray.size, h1, ↓reduceDIte]
    exact Array.getElem_push_eq

private theorem byteOrZero_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    byteOrZero (a ++ b) i = byteOrZero a i := by
  have h1 : i < (a ++ b).size := by simp [ByteArray.size_append]; omega
  simp only [byteOrZero, h, h1, ↓reduceDIte]
  exact ByteArray.getElem_append_left h

private theorem byteOrZero_append_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    byteOrZero (a ++ b) i = byteOrZero b (i - a.size) := by
  by_cases hlt : i < (a ++ b).size
  · have h2 : i - a.size < b.size := by
      rw [ByteArray.size_append] at hlt
      omega
    simp only [byteOrZero, hlt, h2, ↓reduceDIte]
    exact ByteArray.getElem_append_right h
  · have h2 : ¬ (i - a.size < b.size) := by
      rw [ByteArray.size_append] at hlt
      omega
    simp only [byteOrZero, hlt, h2, ↓reduceDIte]

private theorem uint16_reconstruct (v : UInt16) :
    v.toUInt8.toUInt16 ||| ((v >>> 8).toUInt8.toUInt16 <<< 8) = v := by
  apply UInt16.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getElem_or, BitVec.getElem_setWidth]
  by_cases c0 : i < 8
  · simp [c0, BitVec.getLsbD_eq_getElem hi]
  · simp [c0, show 8 ≤ i by omega, show i - 8 < 8 by omega,
      show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]

private theorem uint64_reconstruct (w : UInt64) :
    (((((((w.toUInt8.toUInt64 ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)) |||
      ((w >>> 16).toUInt8.toUInt64 <<< 16)) |||
      ((w >>> 24).toUInt8.toUInt64 <<< 24)) |||
      ((w >>> 32).toUInt8.toUInt64 <<< 32)) |||
      ((w >>> 40).toUInt8.toUInt64 <<< 40)) |||
      ((w >>> 48).toUInt8.toUInt64 <<< 48)) |||
      ((w >>> 56).toUInt8.toUInt64 <<< 56)) = w := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.getElem_or, BitVec.getElem_setWidth]
  by_cases c0 : i < 8
  · simp [c0, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
      BitVec.getLsbD_eq_getElem hi]
  · by_cases c1 : i < 16
    · simp [c0, c1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
        show i < 24 by omega, show i < 32 by omega, show i < 40 by omega,
        show i < 48 by omega, show i < 56 by omega, BitVec.getLsbD_eq_getElem hi]
    · by_cases c2 : i < 24
      · simp [c0, c1, c2, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega,
          show 16 + (i - 16) = i by omega, show i < 32 by omega, show i < 40 by omega,
          show i < 48 by omega, show i < 56 by omega, BitVec.getLsbD_eq_getElem hi]
      · by_cases c3 : i < 32
        · simp [c0, c1, c2, c3, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
            show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
            show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
            BitVec.getLsbD_eq_getElem hi]
        · by_cases c4 : i < 40
          · simp [c0, c1, c2, c3, c4, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
              show ¬ i - 24 < 8 by omega, show i - 32 < 8 by omega,
              show 32 + (i - 32) = i by omega, show i < 48 by omega, show i < 56 by omega,
              BitVec.getLsbD_eq_getElem hi]
          · by_cases c5 : i < 48
            · simp [c0, c1, c2, c3, c4, c5, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
                show ¬ i - 24 < 8 by omega, show ¬ i - 32 < 8 by omega,
                show i - 40 < 8 by omega, show 40 + (i - 40) = i by omega,
                show i < 56 by omega, BitVec.getLsbD_eq_getElem hi]
            · by_cases c6 : i < 56
              · simp [c0, c1, c2, c3, c4, c5, c6, show ¬ i - 8 < 8 by omega,
                  show ¬ i - 16 < 8 by omega, show ¬ i - 24 < 8 by omega,
                  show ¬ i - 32 < 8 by omega, show ¬ i - 40 < 8 by omega,
                  show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega,
                  BitVec.getLsbD_eq_getElem hi]
              · simp [c0, c1, c2, c3, c4, c5, c6, show ¬ i - 8 < 8 by omega,
                  show ¬ i - 16 < 8 by omega, show ¬ i - 24 < 8 by omega,
                  show ¬ i - 32 < 8 by omega, show ¬ i - 40 < 8 by omega,
                  show ¬ i - 48 < 8 by omega, show i - 56 < 8 by omega,
                  show 56 + (i - 56) = i by omega, BitVec.getLsbD_eq_getElem hi]

private theorem pushWord64_size (bs : ByteArray) (w : UInt64) :
    (pushWord64 bs w).size = bs.size + 8 := by
  unfold pushWord64
  simp [ByteArray.size_push]

private theorem word64_push_lt (bs : ByteArray) (b : UInt8) (off : Nat)
    (h : off + 7 < bs.size) :
    word64 (bs.push b) off = word64 bs off := by
  unfold word64
  rw [byteOrZero_push_lt bs b off (by omega),
      byteOrZero_push_lt bs b (off + 1) (by omega),
      byteOrZero_push_lt bs b (off + 2) (by omega),
      byteOrZero_push_lt bs b (off + 3) (by omega),
      byteOrZero_push_lt bs b (off + 4) (by omega),
      byteOrZero_push_lt bs b (off + 5) (by omega),
      byteOrZero_push_lt bs b (off + 6) (by omega),
      byteOrZero_push_lt bs b (off + 7) (by omega)]

private theorem word64_pushWord64_lt (bs : ByteArray) (w : UInt64) (off : Nat)
    (h : off + 7 < bs.size) :
    word64 (pushWord64 bs w) off = word64 bs off := by
  unfold pushWord64
  rw [word64_push_lt _ _ off (by simp [ByteArray.size_push]; omega),
      word64_push_lt _ _ off (by simp [ByteArray.size_push]; omega),
      word64_push_lt _ _ off (by simp [ByteArray.size_push]; omega),
      word64_push_lt _ _ off (by simp [ByteArray.size_push]; omega),
      word64_push_lt _ _ off (by simp [ByteArray.size_push]; omega),
      word64_push_lt _ _ off (by simp [ByteArray.size_push]; omega),
      word64_push_lt _ _ off (by simp [ByteArray.size_push]; omega),
      word64_push_lt _ _ off h]

private theorem word64_pushWord64_eq (bs : ByteArray) (w : UInt64) :
    word64 (pushWord64 bs w) bs.size = w := by
  let b0 := bs.push w.toUInt8
  let b1 := b0.push (w >>> 8).toUInt8
  let b2 := b1.push (w >>> 16).toUInt8
  let b3 := b2.push (w >>> 24).toUInt8
  let b4 := b3.push (w >>> 32).toUInt8
  let b5 := b4.push (w >>> 40).toUInt8
  let b6 := b5.push (w >>> 48).toUInt8
  let b7 := b6.push (w >>> 56).toUInt8
  have s0 : b0.size = bs.size + 1 := ByteArray.size_push ..
  have s1 : b1.size = bs.size + 2 := by rw [ByteArray.size_push, s0]
  have s2 : b2.size = bs.size + 3 := by rw [ByteArray.size_push, s1]
  have s3 : b3.size = bs.size + 4 := by rw [ByteArray.size_push, s2]
  have s4 : b4.size = bs.size + 5 := by rw [ByteArray.size_push, s3]
  have s5 : b5.size = bs.size + 6 := by rw [ByteArray.size_push, s4]
  have s6 : b6.size = bs.size + 7 := by rw [ByteArray.size_push, s5]
  have g0 : byteOrZero b7 bs.size = w.toUInt8 := by
    rw [byteOrZero_push_lt b6 _ _ (by omega), byteOrZero_push_lt b5 _ _ (by omega),
        byteOrZero_push_lt b4 _ _ (by omega), byteOrZero_push_lt b3 _ _ (by omega),
        byteOrZero_push_lt b2 _ _ (by omega), byteOrZero_push_lt b1 _ _ (by omega),
        byteOrZero_push_lt b0 _ _ (by omega), byteOrZero_push_eq]
  have g1 : byteOrZero b7 (bs.size + 1) = (w >>> 8).toUInt8 := by
    rw [byteOrZero_push_lt b6 _ _ (by omega), byteOrZero_push_lt b5 _ _ (by omega),
        byteOrZero_push_lt b4 _ _ (by omega), byteOrZero_push_lt b3 _ _ (by omega),
        byteOrZero_push_lt b2 _ _ (by omega), byteOrZero_push_lt b1 _ _ (by omega),
        ← s0, byteOrZero_push_eq]
  have g2 : byteOrZero b7 (bs.size + 2) = (w >>> 16).toUInt8 := by
    rw [byteOrZero_push_lt b6 _ _ (by omega), byteOrZero_push_lt b5 _ _ (by omega),
        byteOrZero_push_lt b4 _ _ (by omega), byteOrZero_push_lt b3 _ _ (by omega),
        byteOrZero_push_lt b2 _ _ (by omega), ← s1, byteOrZero_push_eq]
  have g3 : byteOrZero b7 (bs.size + 3) = (w >>> 24).toUInt8 := by
    rw [byteOrZero_push_lt b6 _ _ (by omega), byteOrZero_push_lt b5 _ _ (by omega),
        byteOrZero_push_lt b4 _ _ (by omega), byteOrZero_push_lt b3 _ _ (by omega),
        ← s2, byteOrZero_push_eq]
  have g4 : byteOrZero b7 (bs.size + 4) = (w >>> 32).toUInt8 := by
    rw [byteOrZero_push_lt b6 _ _ (by omega), byteOrZero_push_lt b5 _ _ (by omega),
        byteOrZero_push_lt b4 _ _ (by omega), ← s3, byteOrZero_push_eq]
  have g5 : byteOrZero b7 (bs.size + 5) = (w >>> 40).toUInt8 := by
    rw [byteOrZero_push_lt b6 _ _ (by omega), byteOrZero_push_lt b5 _ _ (by omega),
        ← s4, byteOrZero_push_eq]
  have g6 : byteOrZero b7 (bs.size + 6) = (w >>> 48).toUInt8 := by
    rw [byteOrZero_push_lt b6 _ _ (by omega), ← s5, byteOrZero_push_eq]
  have g7 : byteOrZero b7 (bs.size + 7) = (w >>> 56).toUInt8 := by
    rw [← s6, byteOrZero_push_eq]
  change word64 b7 bs.size = w
  unfold word64
  rw [g0, g1, g2, g3, g4, g5, g6, g7]
  exact uint64_reconstruct w

private theorem word64_append_left (a b : ByteArray) (off : Nat) (h : off + 7 < a.size) :
    word64 (a ++ b) off = word64 a off := by
  unfold word64
  rw [byteOrZero_append_left a b off (by omega),
      byteOrZero_append_left a b (off + 1) (by omega),
      byteOrZero_append_left a b (off + 2) (by omega),
      byteOrZero_append_left a b (off + 3) (by omega),
      byteOrZero_append_left a b (off + 4) (by omega),
      byteOrZero_append_left a b (off + 5) (by omega),
      byteOrZero_append_left a b (off + 6) (by omega),
      byteOrZero_append_left a b (off + 7) (by omega)]

private theorem word64_append_right (a b : ByteArray) (off : Nat) (h : a.size ≤ off) :
    word64 (a ++ b) off = word64 b (off - a.size) := by
  unfold word64
  rw [byteOrZero_append_right a b off (by omega),
      byteOrZero_append_right a b (off + 1) (by omega),
      byteOrZero_append_right a b (off + 2) (by omega),
      byteOrZero_append_right a b (off + 3) (by omega),
      byteOrZero_append_right a b (off + 4) (by omega),
      byteOrZero_append_right a b (off + 5) (by omega),
      byteOrZero_append_right a b (off + 6) (by omega),
      byteOrZero_append_right a b (off + 7) (by omega),
      show off + 1 - a.size = off - a.size + 1 by omega,
      show off + 2 - a.size = off - a.size + 2 by omega,
      show off + 3 - a.size = off - a.size + 3 by omega,
      show off + 4 - a.size = off - a.size + 4 by omega,
      show off + 5 - a.size = off - a.size + 5 by omega,
      show off + 6 - a.size = off - a.size + 6 by omega,
      show off + 7 - a.size = off - a.size + 7 by omega]

private theorem digest64_ofBytesAt_toBytes (d : Digest64) :
    Digest64.ofBytesAt? d.toBytes 0 = some d := by
  have hsz : d.toBytes.size = 64 := Digest64.toBytes_size d
  unfold Digest64.ofBytesAt?
  simp only [Nat.zero_add, hsz, Nat.le_refl, ↓reduceIte]
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    unfold Digest64.toBytes
    simp only [List.foldl]
    let a0 := ByteArray.emptyWithCapacity 64
    let a1 := pushWord64 a0 w0
    let a2 := pushWord64 a1 w1
    let a3 := pushWord64 a2 w2
    let a4 := pushWord64 a3 w3
    let a5 := pushWord64 a4 w4
    let a6 := pushWord64 a5 w5
    let a7 := pushWord64 a6 w6
    let a8 := pushWord64 a7 w7
    have s0 : a0.size = 0 := rfl
    have s1 : a1.size = 8 := by rw [pushWord64_size, s0]
    have s2 : a2.size = 16 := by rw [pushWord64_size, s1]
    have s3 : a3.size = 24 := by rw [pushWord64_size, s2]
    have s4 : a4.size = 32 := by rw [pushWord64_size, s3]
    have s5 : a5.size = 40 := by rw [pushWord64_size, s4]
    have s6 : a6.size = 48 := by rw [pushWord64_size, s5]
    have s7 : a7.size = 56 := by rw [pushWord64_size, s6]
    have e0 : word64 a8 0 = w0 := by
      rw [word64_pushWord64_lt a7 _ 0 (by omega), word64_pushWord64_lt a6 _ 0 (by omega),
          word64_pushWord64_lt a5 _ 0 (by omega), word64_pushWord64_lt a4 _ 0 (by omega),
          word64_pushWord64_lt a3 _ 0 (by omega), word64_pushWord64_lt a2 _ 0 (by omega),
          word64_pushWord64_lt a1 _ 0 (by omega), ← s0, word64_pushWord64_eq]
    have e1 : word64 a8 8 = w1 := by
      rw [word64_pushWord64_lt a7 _ 8 (by omega), word64_pushWord64_lt a6 _ 8 (by omega),
          word64_pushWord64_lt a5 _ 8 (by omega), word64_pushWord64_lt a4 _ 8 (by omega),
          word64_pushWord64_lt a3 _ 8 (by omega), word64_pushWord64_lt a2 _ 8 (by omega),
          ← s1, word64_pushWord64_eq]
    have e2 : word64 a8 16 = w2 := by
      rw [word64_pushWord64_lt a7 _ 16 (by omega), word64_pushWord64_lt a6 _ 16 (by omega),
          word64_pushWord64_lt a5 _ 16 (by omega), word64_pushWord64_lt a4 _ 16 (by omega),
          word64_pushWord64_lt a3 _ 16 (by omega), ← s2, word64_pushWord64_eq]
    have e3 : word64 a8 24 = w3 := by
      rw [word64_pushWord64_lt a7 _ 24 (by omega), word64_pushWord64_lt a6 _ 24 (by omega),
          word64_pushWord64_lt a5 _ 24 (by omega), word64_pushWord64_lt a4 _ 24 (by omega),
          ← s3, word64_pushWord64_eq]
    have e4 : word64 a8 32 = w4 := by
      rw [word64_pushWord64_lt a7 _ 32 (by omega), word64_pushWord64_lt a6 _ 32 (by omega),
          word64_pushWord64_lt a5 _ 32 (by omega), ← s4, word64_pushWord64_eq]
    have e5 : word64 a8 40 = w5 := by
      rw [word64_pushWord64_lt a7 _ 40 (by omega), word64_pushWord64_lt a6 _ 40 (by omega),
          ← s5, word64_pushWord64_eq]
    have e6 : word64 a8 48 = w6 := by
      rw [word64_pushWord64_lt a7 _ 48 (by omega), ← s6, word64_pushWord64_eq]
    have e7 : word64 a8 56 = w7 := by
      rw [← s7, word64_pushWord64_eq]
    change some (⟨word64 a8 0, word64 a8 8, word64 a8 16, word64 a8 24,
      word64 a8 32, word64 a8 40, word64 a8 48, word64 a8 56⟩ : Digest64) = some _
    rw [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem digest64_ofBytesAt_append (pre suf : ByteArray) (d : Digest64) :
    Digest64.ofBytesAt? (pre ++ d.toBytes ++ suf) pre.size = some d := by
  have hsz : d.toBytes.size = 64 := Digest64.toBytes_size d
  have h1 : pre.size + 64 ≤ (pre ++ d.toBytes ++ suf).size := by
    simp only [ByteArray.size_append, hsz]; omega
  have hbase := digest64_ofBytesAt_toBytes d
  unfold Digest64.ofBytesAt? at hbase ⊢
  simp only [Nat.zero_add, hsz, Nat.le_refl, ↓reduceIte, h1] at hbase ⊢
  have rw_w : ∀ k : Nat, k ≤ 56 →
      word64 (pre ++ d.toBytes ++ suf) (pre.size + k) = word64 d.toBytes k := by
    intro k hk
    rw [word64_append_left (pre ++ d.toBytes) suf (pre.size + k) (by simp [ByteArray.size_append, hsz]; omega)]
    rw [word64_append_right pre d.toBytes (pre.size + k) (by omega)]
    simp [Nat.add_sub_cancel_left]
  rw [show pre.size = pre.size + 0 by omega]
  rw [rw_w 0 (by omega), rw_w 8 (by omega), rw_w 16 (by omega), rw_w 24 (by omega),
      rw_w 32 (by omega), rw_w 40 (by omega), rw_w 48 (by omega), rw_w 56 (by omega)]
  exact hbase

private theorem flags_roundtrip (fixed : Bool) (t : Hop3Tier) (bridge : Bool) :
    let fixedBit : UInt8 := if fixed then 0x01 else 0x00
    let bridgeBit : UInt8 := if bridge then 0x08 else 0x00
    let flags : UInt8 := fixedBit ||| (t.code <<< 1) ||| bridgeBit
    (flags &&& (~~~0x0F)) = 0 ∧
    ((flags &&& 0x01) != 0) = fixed ∧
    Hop3Tier.ofCode? ((flags >>> 1) &&& 0x03) = some t ∧
    ((flags &&& 0x08) != 0) = bridge := by
  cases fixed <;> cases t <;> cases bridge <;> decide

private theorem encodePrefix13_size (h : WhirEnvelopeHeaderV2) :
    h.encodePrefix13.size = 13 := by
  unfold WhirEnvelopeHeaderV2.encodePrefix13 whirModeHeader4 pushU16LE
  cases h.zk
  · simp [whirTransparentHeader4_eq, ByteArray.size]
  · simp [whirZkHeader4_eq, ByteArray.size]

private theorem encodePrefix13_bytes (h : WhirEnvelopeHeaderV2) :
    let p := h.encodePrefix13
    let fixedBit : UInt8 := if h.fixedOuterShape then 0x01 else 0x00
    let bridgeBit : UInt8 := if h.viaM24Bridge then 0x08 else 0x00
    let flags : UInt8 := fixedBit ||| (h.hop3Tier.code <<< 1) ||| bridgeBit
    byteOrZero p 0 = 0xF9 ∧
    byteOrZero p 1 = (if h.zk then 0x05 else 0x04) ∧
    byteOrZero p 2 = IxVersion.current.major ∧
    byteOrZero p 3 = IxVersion.current.minor ∧
    byteOrZero p 4 = whirExtDegreeFp5 ∧
    byteOrZero p 5 = h.preset.code ∧
    byteOrZero p 6 = h.logN.toUInt16.toUInt8 ∧
    byteOrZero p 7 = (h.logN.toUInt16 >>> 8).toUInt8 ∧
    byteOrZero p 8 = h.queryPowBits.toUInt8 ∧
    byteOrZero p 9 = h.numCols.toUInt8 ∧
    byteOrZero p 10 = flags ∧
    byteOrZero p 11 = whirEnvelopeVersionV2 ∧
    byteOrZero p 12 = h.saltBytes := by
  dsimp only
  let base : ByteArray := whirModeHeader4 h.zk
  let p4 := base.push whirExtDegreeFp5
  let p5 := p4.push h.preset.code
  let p6 := p5.push h.logN.toUInt16.toUInt8
  let p7 := p6.push (h.logN.toUInt16 >>> 8).toUInt8
  let p8 := p7.push h.queryPowBits.toUInt8
  let p9 := p8.push h.numCols.toUInt8
  let flags : UInt8 :=
    (if h.fixedOuterShape then (0x01 : UInt8) else 0x00) |||
    (h.hop3Tier.code <<< 1) |||
    (if h.viaM24Bridge then (0x08 : UInt8) else 0x00)
  let p10 := p9.push flags
  let p11 := p10.push whirEnvelopeVersionV2
  let p12 := p11.push h.saltBytes
  have sb : base.size = 4 := by
    dsimp [base, whirModeHeader4]
    cases h.zk <;> decide
  have s4 : p4.size = 5 := by rw [ByteArray.size_push, sb]
  have s5 : p5.size = 6 := by rw [ByteArray.size_push, s4]
  have s6 : p6.size = 7 := by rw [ByteArray.size_push, s5]
  have s7 : p7.size = 8 := by rw [ByteArray.size_push, s6]
  have s8 : p8.size = 9 := by rw [ByteArray.size_push, s7]
  have s9 : p9.size = 10 := by rw [ByteArray.size_push, s8]
  have s10 : p10.size = 11 := by rw [ByteArray.size_push, s9]
  have s11 : p11.size = 12 := by rw [ByteArray.size_push, s10]
  have peel : ∀ i : Nat, i < 4 → byteOrZero p12 i = byteOrZero base i := by
    intro i hi
    rw [byteOrZero_push_lt p11 _ i (by omega), byteOrZero_push_lt p10 _ i (by omega),
        byteOrZero_push_lt p9 _ i (by omega), byteOrZero_push_lt p8 _ i (by omega),
        byteOrZero_push_lt p7 _ i (by omega), byteOrZero_push_lt p6 _ i (by omega),
        byteOrZero_push_lt p5 _ i (by omega), byteOrZero_push_lt p4 _ i (by omega),
        byteOrZero_push_lt base _ i (by omega)]
  change byteOrZero p12 0 = _ ∧ byteOrZero p12 1 = _ ∧ byteOrZero p12 2 = _ ∧
    byteOrZero p12 3 = _ ∧ byteOrZero p12 4 = _ ∧ byteOrZero p12 5 = _ ∧
    byteOrZero p12 6 = _ ∧ byteOrZero p12 7 = _ ∧ byteOrZero p12 8 = _ ∧
    byteOrZero p12 9 = _ ∧ byteOrZero p12 10 = _ ∧ byteOrZero p12 11 = _ ∧
    byteOrZero p12 12 = _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [peel 0 (by omega)]; dsimp [base, whirModeHeader4]; cases h.zk <;> decide
  · rw [peel 1 (by omega)]; dsimp [base, whirModeHeader4]; cases h.zk <;> decide
  · rw [peel 2 (by omega)]; dsimp [base, whirModeHeader4]; cases h.zk <;> decide
  · rw [peel 3 (by omega)]; dsimp [base, whirModeHeader4]; cases h.zk <;> decide
  · rw [byteOrZero_push_lt p11 _ 4 (by omega), byteOrZero_push_lt p10 _ 4 (by omega),
        byteOrZero_push_lt p9 _ 4 (by omega), byteOrZero_push_lt p8 _ 4 (by omega),
        byteOrZero_push_lt p7 _ 4 (by omega), byteOrZero_push_lt p6 _ 4 (by omega),
        byteOrZero_push_lt p5 _ 4 (by omega), byteOrZero_push_lt p4 _ 4 (by omega),
        ← sb, byteOrZero_push_eq]
  · rw [byteOrZero_push_lt p11 _ 5 (by omega), byteOrZero_push_lt p10 _ 5 (by omega),
        byteOrZero_push_lt p9 _ 5 (by omega), byteOrZero_push_lt p8 _ 5 (by omega),
        byteOrZero_push_lt p7 _ 5 (by omega), byteOrZero_push_lt p6 _ 5 (by omega),
        byteOrZero_push_lt p5 _ 5 (by omega), ← s4, byteOrZero_push_eq]
  · rw [byteOrZero_push_lt p11 _ 6 (by omega), byteOrZero_push_lt p10 _ 6 (by omega),
        byteOrZero_push_lt p9 _ 6 (by omega), byteOrZero_push_lt p8 _ 6 (by omega),
        byteOrZero_push_lt p7 _ 6 (by omega), byteOrZero_push_lt p6 _ 6 (by omega),
        ← s5, byteOrZero_push_eq]
  · rw [byteOrZero_push_lt p11 _ 7 (by omega), byteOrZero_push_lt p10 _ 7 (by omega),
        byteOrZero_push_lt p9 _ 7 (by omega), byteOrZero_push_lt p8 _ 7 (by omega),
        byteOrZero_push_lt p7 _ 7 (by omega), ← s6, byteOrZero_push_eq]
  · rw [byteOrZero_push_lt p11 _ 8 (by omega), byteOrZero_push_lt p10 _ 8 (by omega),
        byteOrZero_push_lt p9 _ 8 (by omega), byteOrZero_push_lt p8 _ 8 (by omega),
        ← s7, byteOrZero_push_eq]
  · rw [byteOrZero_push_lt p11 _ 9 (by omega), byteOrZero_push_lt p10 _ 9 (by omega),
        byteOrZero_push_lt p9 _ 9 (by omega), ← s8, byteOrZero_push_eq]
  · rw [byteOrZero_push_lt p11 _ 10 (by omega), byteOrZero_push_lt p10 _ 10 (by omega),
        ← s9, byteOrZero_push_eq]
  · rw [byteOrZero_push_lt p11 _ 11 (by omega), ← s10, byteOrZero_push_eq]
  · rw [← s11, byteOrZero_push_eq]

private theorem geometryValid_bounds {enforceProd zk viaM24Bridge : Bool} {preset : Hop4Preset}
    {hop3Tier : Hop3Tier} {logN numCols qpow : Nat}
    (h : WhirEnvelopeHeaderV2.geometryValid enforceProd zk preset logN numCols qpow
      viaM24Bridge hop3Tier = true) :
    logN < 2 ^ 16 ∧ numCols < 256 ∧ qpow < 256 ∧ (zk = false → viaM24Bridge = false) := by
  unfold WhirEnvelopeHeaderV2.geometryValid at h
  cases enforceProd
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at h
    refine ⟨by omega, by omega, by omega, fun hzk => ?_⟩
    rw [hzk] at h
    rcases h.2 with hf | hnb
    · cases hf
    · exact hnb
  · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hcols, hrest⟩ := h
    cases zk
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hrest
      obtain ⟨hnb, h23 | h24⟩ := hrest
      · obtain ⟨h23, hq28⟩ := h23
        have hq : qpow < 256 := by rw [hq28]; cases preset <;> decide
        exact ⟨by rw [h23]; decide, by rw [hcols]; decide, hq, fun _ => hnb⟩
      · obtain ⟨h24, hq32⟩ := h24
        exact ⟨by rw [h24]; decide, by rw [hcols]; decide, by rw [hq32]; decide, fun _ => hnb⟩
    · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨_, h23⟩, hq⟩ := hrest
      have hq' : qpow < 256 := by rw [hq]; cases preset <;> decide
      exact ⟨by rw [h23]; decide, by rw [hcols]; decide, hq', fun hf => by cases hf⟩

/-- Kernel-checked: every successfully encoded `WhirEnvelopeHeaderV2` is strictly `141` bytes. -/
theorem WhirEnvelopeHeaderV2.encode_size {h : WhirEnvelopeHeaderV2} {enforceProd : Bool}
    {bs : ByteArray} (henc : h.encode enforceProd = .ok bs) :
    bs.size = whirHeaderV2Len := by
  unfold WhirEnvelopeHeaderV2.encode at henc
  split at henc; · cases henc
  split at henc; · cases henc
  split at henc; · cases henc
  split at henc; · cases henc
  cases henc
  simp only [ByteArray.size_append, encodePrefix13_size, Digest64.toBytes_size, whirHeaderV2Len]

/-- Kernel-checked: `WhirEnvelopeHeaderV2.encode` followed by `decode` (even with an arbitrary
attached `body` keeping total length strictly `< whirMaxEnvelopeBytesForMode h.zk`:
`< 512_000` for `F9 04` Transparent, `< 560_000` for `F9 05` ZK) round-trips bit-for-bit! -/
theorem WhirEnvelopeHeaderV2.encode_decode_with_body {h : WhirEnvelopeHeaderV2}
    {enforceProd enforceCap : Bool} {hdrBytes body : ByteArray}
    (henc : h.encode enforceProd = .ok hdrBytes)
    (hcap : enforceCap = true → hdrBytes.size + body.size < whirMaxEnvelopeBytesForMode h.zk) :
    WhirEnvelopeHeaderV2.decode (hdrBytes ++ body) enforceProd enforceCap = .ok h := by
  have hsz : hdrBytes.size = 141 := WhirEnvelopeHeaderV2.encode_size henc
  unfold WhirEnvelopeHeaderV2.encode at henc
  split at henc; · cases henc
  rename_i hzkFix
  split at henc; · cases henc
  rename_i hzkSalt
  split at henc; · cases henc
  rename_i htrSalt
  split at henc; · cases henc
  rename_i hgeomNot
  cases henc
  have hgeom : WhirEnvelopeHeaderV2.geometryValid enforceProd h.zk h.preset
      h.logN h.numCols h.queryPowBits h.viaM24Bridge h.hop3Tier = true := by
    cases hg : WhirEnvelopeHeaderV2.geometryValid enforceProd h.zk h.preset
        h.logN h.numCols h.queryPowBits h.viaM24Bridge h.hop3Tier
    · simp [hg] at hgeomNot
    · rfl
  obtain ⟨hlogN_lt, hcols_lt, hqpow_lt, _⟩ := geometryValid_bounds hgeom
  let full := h.encodePrefix13 ++ h.innerVkDigest64.toBytes ++ h.claimDigest64.toBytes ++ body
  have hfull_sz : full.size = 141 + body.size := by
    dsimp [full]
    simp only [ByteArray.size_append, encodePrefix13_size, Digest64.toBytes_size]
  have hnot_trunc : ¬ full.size < whirHeaderV2Len := by
    rw [hfull_sz]; unfold whirHeaderV2Len; omega
  have hmodeLe : whirMaxEnvelopeBytesForMode h.zk ≤ whirMaxEnvelopeBytes := by
    cases h.zk <;> decide
  have hnot_over : (enforceCap && decide (full.size ≥ whirMaxEnvelopeBytes)) = false := by
    cases hEC : enforceCap
    · rfl
    · have hlt := hcap hEC
      rw [hsz] at hlt
      simp [hfull_sz, show ¬ 141 + body.size ≥ whirMaxEnvelopeBytes by omega]
  have hnot_over_mode :
      (enforceCap && decide (full.size ≥ whirMaxEnvelopeBytesForMode h.zk)) = false := by
    cases hEC : enforceCap
    · rfl
    · have hlt := hcap hEC
      rw [hsz] at hlt
      simp [hfull_sz, show ¬ 141 + body.size ≥ whirMaxEnvelopeBytesForMode h.zk by omega]
  have hget_pre : ∀ i : Nat, i < 13 → byteOrZero full i = byteOrZero h.encodePrefix13 i := by
    intro i hi
    dsimp [full]
    rw [ByteArray.append_assoc, ByteArray.append_assoc]
    exact byteOrZero_append_left h.encodePrefix13 _ i (by rw [encodePrefix13_size]; exact hi)
  have hp := encodePrefix13_bytes h
  have hb0 : byteOrZero full 0 = 0xF9 := by rw [hget_pre 0 (by omega)]; exact hp.1
  have hb1 : byteOrZero full 1 = if h.zk then 0x05 else 0x04 := by
    rw [hget_pre 1 (by omega)]; exact hp.2.1
  have hb2 : byteOrZero full 2 = IxVersion.current.major := by
    rw [hget_pre 2 (by omega)]; exact hp.2.2.1
  have hb3 : byteOrZero full 3 = IxVersion.current.minor := by
    rw [hget_pre 3 (by omega)]; exact hp.2.2.2.1
  have hb4 : byteOrZero full 4 = whirExtDegreeFp5 := by
    rw [hget_pre 4 (by omega)]; exact hp.2.2.2.2.1
  have hb5 : byteOrZero full 5 = h.preset.code := by
    rw [hget_pre 5 (by omega)]; exact hp.2.2.2.2.2.1
  have hb6 : byteOrZero full 6 = h.logN.toUInt16.toUInt8 := by
    rw [hget_pre 6 (by omega)]; exact hp.2.2.2.2.2.2.1
  have hb7 : byteOrZero full 7 = (h.logN.toUInt16 >>> 8).toUInt8 := by
    rw [hget_pre 7 (by omega)]; exact hp.2.2.2.2.2.2.2.1
  have hb8 : byteOrZero full 8 = h.queryPowBits.toUInt8 := by
    rw [hget_pre 8 (by omega)]; exact hp.2.2.2.2.2.2.2.2.1
  have hb9 : byteOrZero full 9 = h.numCols.toUInt8 := by
    rw [hget_pre 9 (by omega)]; exact hp.2.2.2.2.2.2.2.2.2.1
  have hb10 : byteOrZero full 10 =
      ((if h.fixedOuterShape then (0x01 : UInt8) else 0x00) |||
       (h.hop3Tier.code <<< 1) |||
       (if h.viaM24Bridge then (0x08 : UInt8) else 0x00)) := by
    rw [hget_pre 10 (by omega)]; exact hp.2.2.2.2.2.2.2.2.2.2.1
  have hb11 : byteOrZero full 11 = whirEnvelopeVersionV2 := by
    rw [hget_pre 11 (by omega)]; exact hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hb12 : byteOrZero full 12 = h.saltBytes := by
    rw [hget_pre 12 (by omega)]; exact hp.2.2.2.2.2.2.2.2.2.2.2.2
  have hlogN_rt : (readU16LE full 6).toNat = h.logN := by
    unfold readU16LE
    rw [hb6, hb7, uint16_reconstruct]
    simpa [UInt16.toNat_ofNat] using Nat.mod_eq_of_lt hlogN_lt
  have hqpow_rt : (byteOrZero full 8).toNat = h.queryPowBits := by
    rw [hb8]
    simpa [UInt8.toNat_ofNat] using Nat.mod_eq_of_lt hqpow_lt
  have hcols_rt : (byteOrZero full 9).toNat = h.numCols := by
    rw [hb9]
    simpa [UInt8.toNat_ofNat] using Nat.mod_eq_of_lt hcols_lt
  have hvk_rt : Digest64.ofBytesAt? full 13 = some h.innerVkDigest64 := by
    dsimp [full]
    rw [ByteArray.append_assoc (a := h.encodePrefix13 ++ h.innerVkDigest64.toBytes)]
    simpa [encodePrefix13_size] using
      digest64_ofBytesAt_append h.encodePrefix13 (h.claimDigest64.toBytes ++ body) h.innerVkDigest64
  have hcl_rt : Digest64.ofBytesAt? full 77 = some h.claimDigest64 := by
    dsimp [full]
    have h77 : (h.encodePrefix13 ++ h.innerVkDigest64.toBytes).size = 77 := by
      simp [ByteArray.size_append, encodePrefix13_size, Digest64.toBytes_size]
    simpa [h77] using
      digest64_ofBytesAt_append (h.encodePrefix13 ++ h.innerVkDigest64.toBytes) body h.claimDigest64
  have hfl := flags_roundtrip h.fixedOuterShape h.hop3Tier h.viaM24Bridge
  have hzk_match :
      (if byteOrZero full 0 == 0xF9 && byteOrZero full 1 == 0x04 then some false
       else if byteOrZero full 0 == 0xF9 && byteOrZero full 1 == 0x05 then some true
       else none) = some h.zk := by
    rw [hb0, hb1]
    cases h.zk <;> decide
  change WhirEnvelopeHeaderV2.decode full enforceProd enforceCap = .ok h
  unfold WhirEnvelopeHeaderV2.decode
  simp only [hnot_trunc, hnot_over, ↓reduceIte, hzk_match, hnot_over_mode, hb2, hb3, hb4, hb5,
    hb10, hb11, hb12, hlogN_rt, hqpow_rt, hcols_rt, hvk_rt, hcl_rt, Hop4Preset.ofCode_roundtrip,
    hgeom, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2, hzkFix, hzkSalt, htrSalt, bne_self_eq_false,
    Bool.false_or, Bool.not_true, Bool.false_eq_true]

/-- Kernel-checked: `WhirEnvelopeHeaderV2.encode` followed by `decode` round-trips bit-for-bit! -/
theorem WhirEnvelopeHeaderV2.encode_decode_roundtrip {h : WhirEnvelopeHeaderV2}
    {enforceProd : Bool} {bs : ByteArray}
    (henc : h.encode enforceProd = .ok bs) :
    WhirEnvelopeHeaderV2.decode bs enforceProd true = .ok h := by
  have hsz := WhirEnvelopeHeaderV2.encode_size henc
  have h := WhirEnvelopeHeaderV2.encode_decode_with_body (body := ByteArray.empty)
    (enforceCap := true) henc (fun _ => by rw [hsz]; cases h.zk <;> decide)
  simpa using h

/-- Kernel-checked: ANY envelope with `bs.size ≥ 560_000` (including exact boundary `560_000`!)
fails closed under `WhirEnvelopeHeaderV2.decode` (`enforceCap = true`). -/
theorem WhirEnvelopeHeaderV2.decode_rejects_oversized (bs : ByteArray)
    (enforceProd : Bool) (hsize : bs.size ≥ whirMaxEnvelopeBytes) :
    (WhirEnvelopeHeaderV2.decode bs enforceProd true).isOk = false := by
  unfold WhirEnvelopeHeaderV2.decode
  have hnotlt : ¬ bs.size < whirHeaderV2Len := by
    have : whirHeaderV2Len ≤ whirMaxEnvelopeBytes := by decide
    omega
  simp [hnotlt, hsize, Except.isOk, Except.toBool]

/-- Kernel-checked: ANY input shorter than `141` bytes fails closed. -/
theorem WhirEnvelopeHeaderV2.decode_rejects_truncated (bs : ByteArray)
    (enforceProd enforceCap : Bool) (hsize : bs.size < whirHeaderV2Len) :
    (WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap).isOk = false := by
  unfold WhirEnvelopeHeaderV2.decode
  simp [hsize, Except.isOk, Except.toBool]

private theorem WhirEnvelopeHeaderV2.decode_ok_invariants {bs : ByteArray}
    {enforceProd enforceCap : Bool} {h : WhirEnvelopeHeaderV2}
    (hok : WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap = .ok h) :
    (byteOrZero bs 0 = 0xF9 ∧ (byteOrZero bs 1 = 0x04 ∨ byteOrZero bs 1 = 0x05)) ∧
    byteOrZero bs 2 = IxVersion.current.major ∧
    byteOrZero bs 3 = IxVersion.current.minor ∧
    (byteOrZero bs 10 &&& (~~~0x0F)) = 0 ∧
    ((byteOrZero bs 10 >>> 1) &&& 0x03) ≠ 3 ∧
    byteOrZero bs 11 = whirEnvelopeVersionV2 ∧
    (enforceCap = true → bs.size < whirMaxEnvelopeBytesForMode h.zk) ∧
    (h.zk = false → h.viaM24Bridge = false) := by
  have hsz : ¬ bs.size < whirHeaderV2Len := by
    intro hlt
    simp [WhirEnvelopeHeaderV2.decode, hlt] at hok
  have hcap : (enforceCap && decide (bs.size ≥ whirMaxEnvelopeBytes)) = false := by
    cases hce : (enforceCap && decide (bs.size ≥ whirMaxEnvelopeBytes))
    · rfl
    · simp [WhirEnvelopeHeaderV2.decode, hsz, hce] at hok
  have hzk : ∃ zk,
      (if byteOrZero bs 0 == 0xF9 && byteOrZero bs 1 == 0x04 then some false
       else if byteOrZero bs 0 == 0xF9 && byteOrZero bs 1 == 0x05 then some true
       else none) = some zk := by
    cases hz :
        (if byteOrZero bs 0 == 0xF9 && byteOrZero bs 1 == 0x04 then some false
         else if byteOrZero bs 0 == 0xF9 && byteOrZero bs 1 == 0x05 then some true
         else none) with
    | none =>
      unfold WhirEnvelopeHeaderV2.decode at hok
      simp only [hsz, hcap, ↓reduceIte, hz] at hok
      cases hok
    | some zk => exact ⟨zk, rfl⟩
  obtain ⟨zk, hzk_eq⟩ := hzk
  have hmodeCap : (enforceCap && decide (bs.size ≥ whirMaxEnvelopeBytesForMode zk)) = false := by
    cases hcm : (enforceCap && decide (bs.size ≥ whirMaxEnvelopeBytesForMode zk))
    · rfl
    · unfold WhirEnvelopeHeaderV2.decode at hok
      simp only [hsz, hcap, ↓reduceIte, hzk_eq, hcm] at hok
      cases hok
  have htag : byteOrZero bs 0 = 0xF9 ∧ (byteOrZero bs 1 = 0x04 ∨ byteOrZero bs 1 = 0x05) := by
    by_cases h04 : (byteOrZero bs 0 == 0xF9 && byteOrZero bs 1 == 0x04) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h04
      exact ⟨h04.1, Or.inl h04.2⟩
    · by_cases h05 : (byteOrZero bs 0 == 0xF9 && byteOrZero bs 1 == 0x05) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h05
        exact ⟨h05.1, Or.inr h05.2⟩
      · simp [h04, h05] at hzk_eq
  have hver : byteOrZero bs 2 = IxVersion.current.major ∧
      byteOrZero bs 3 = IxVersion.current.minor := by
    by_cases hm : byteOrZero bs 2 = IxVersion.current.major
    · by_cases hn : byteOrZero bs 3 = IxVersion.current.minor
      · exact ⟨hm, hn⟩
      · have hverT : (byteOrZero bs 2 != IxVersion.current.major ||
            byteOrZero bs 3 != IxVersion.current.minor) = true := by
          simp [bne_iff_ne, hn]
        unfold WhirEnvelopeHeaderV2.decode at hok
        simp only [hsz, hcap, ↓reduceIte, hzk_eq, hmodeCap, hverT] at hok
        cases hok
    · have hverT : (byteOrZero bs 2 != IxVersion.current.major ||
          byteOrZero bs 3 != IxVersion.current.minor) = true := by
        simp [bne_iff_ne, hm]
      unfold WhirEnvelopeHeaderV2.decode at hok
      simp only [hsz, hcap, ↓reduceIte, hzk_eq, hmodeCap, hverT] at hok
      cases hok
  have hverF : (byteOrZero bs 2 != IxVersion.current.major ||
      byteOrZero bs 3 != IxVersion.current.minor) = false := by
    simp [hver.1, hver.2]
  have hext : byteOrZero bs 4 = whirExtDegreeFp5 := by
    by_cases hgood : byteOrZero bs 4 = whirExtDegreeFp5
    · exact hgood
    · have hT : (byteOrZero bs 4 != whirExtDegreeFp5) = true := by simp [bne_iff_ne, hgood]
      unfold WhirEnvelopeHeaderV2.decode at hok
      simp only [hsz, hcap, ↓reduceIte, hzk_eq, hmodeCap, hverF, hT] at hok
      cases hok
  have hextF : (byteOrZero bs 4 != whirExtDegreeFp5) = false := by simp [hext]
  have hpre : ∃ preset, Hop4Preset.ofCode? (byteOrZero bs 5) = some preset := by
    cases hp : Hop4Preset.ofCode? (byteOrZero bs 5) with
    | none =>
      unfold WhirEnvelopeHeaderV2.decode at hok
      simp only [hsz, hcap, ↓reduceIte, hzk_eq, hmodeCap, hverF, hextF, hp] at hok
      cases hok
    | some preset => exact ⟨preset, rfl⟩
  obtain ⟨preset, hpre_eq⟩ := hpre
  have hres : (byteOrZero bs 10 &&& (~~~0x0F)) = 0 := by
    by_cases hgood : (byteOrZero bs 10 &&& (~~~0x0F)) = 0
    · exact hgood
    · have hT : (byteOrZero bs 10 &&& (~~~0x0F) != 0) = true := by
        simp only [bne_iff_ne]; exact hgood
      unfold WhirEnvelopeHeaderV2.decode at hok
      simp only [hsz, hcap, ↓reduceIte, hzk_eq, hmodeCap, hverF, hextF, hpre_eq, hT] at hok
      cases hok
  have hresF : (byteOrZero bs 10 &&& (~~~0x0F) != 0) = false := by
    simp only [bne_eq_false_iff_eq]; exact hres
  have htier : ∃ t, Hop3Tier.ofCode? ((byteOrZero bs 10 >>> 1) &&& 0x03) = some t := by
    cases ht : Hop3Tier.ofCode? ((byteOrZero bs 10 >>> 1) &&& 0x03) with
    | none =>
      unfold WhirEnvelopeHeaderV2.decode at hok
      simp only [hsz, hcap, ↓reduceIte, hzk_eq, hmodeCap, hverF, hextF, hpre_eq, hresF, ht] at hok
      cases hok
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t, htier_eq⟩ := htier
  have htierNe3 : ((byteOrZero bs 10 >>> 1) &&& 0x03) ≠ 3 := by
    intro h3
    rw [h3] at htier_eq
    cases htier_eq
  have hvv : byteOrZero bs 11 = whirEnvelopeVersionV2 := by
    by_cases hgood : byteOrZero bs 11 = whirEnvelopeVersionV2
    · exact hgood
    · have hT : (byteOrZero bs 11 != whirEnvelopeVersionV2) = true := by simp [bne_iff_ne, hgood]
      unfold WhirEnvelopeHeaderV2.decode at hok
      simp only [hsz, hcap, ↓reduceIte, hzk_eq, hmodeCap, hverF, hextF, hpre_eq, hresF,
        htier_eq, hT] at hok
      cases hok
  have hvvF : (byteOrZero bs 11 != whirEnvelopeVersionV2) = false := by simp [hvv]
  have hgeom : WhirEnvelopeHeaderV2.geometryValid enforceProd zk preset
      (readU16LE bs 6).toNat (byteOrZero bs 9).toNat (byteOrZero bs 8).toNat
      ((byteOrZero bs 10 &&& 0x08) != 0) t = true := by
    cases hg : WhirEnvelopeHeaderV2.geometryValid enforceProd zk preset
        (readU16LE bs 6).toNat (byteOrZero bs 9).toNat (byteOrZero bs 8).toNat
        ((byteOrZero bs 10 &&& 0x08) != 0) t
    · unfold WhirEnvelopeHeaderV2.decode at hok
      simp only [hsz, hcap, ↓reduceIte, hzk_eq, hmodeCap, hverF, hextF, hpre_eq, hresF,
        htier_eq, hvvF, hg, Bool.not_false] at hok
      cases hok
    · rfl
  have hzk_and_bridge : h.zk = zk ∧ h.viaM24Bridge = ((byteOrZero bs 10 &&& 0x08) != 0) := by
    unfold WhirEnvelopeHeaderV2.decode at hok
    simp only [hsz, hcap, ↓reduceIte, hzk_eq, hmodeCap, hverF, hextF, hpre_eq, hresF,
      htier_eq, hvvF, hgeom, Bool.not_true, Bool.false_eq_true] at hok
    split at hok; · cases hok
    split at hok; · cases hok
    split at hok; · cases hok
    cases hd1 : Digest64.ofBytesAt? bs 13 <;> cases hd2 : Digest64.ofBytesAt? bs 77 <;>
      simp [hd1, hd2] at hok
    cases hok
    exact ⟨rfl, rfl⟩
  have hltMode : enforceCap = true → bs.size < whirMaxEnvelopeBytesForMode h.zk := by
    intro hEC
    rw [hzk_and_bridge.1]
    rw [hEC] at hmodeCap
    simp only [Bool.true_and, decide_eq_false_iff_not] at hmodeCap
    omega
  have hnoTrBridge : h.zk = false → h.viaM24Bridge = false := by
    intro hzkF
    rw [hzk_and_bridge.1] at hzkF
    rw [hzk_and_bridge.2]
    exact (geometryValid_bounds hgeom).2.2.2 hzkF
  exact ⟨htag, hver.1, hver.2, hres, htierNe3, hvv, hltMode, hnoTrBridge⟩

/-- Kernel-checked: ANY envelope accepted by `WhirEnvelopeHeaderV2.decode` with `enforceCap = true`
strictly obeys its mode-specific byte cap (`< 512_000` B for `F9 04` Transparent,
`< 560_000` B for `F9 05` ZK). -/
theorem WhirEnvelopeHeaderV2.decode_strict_mode_cap {bs : ByteArray} {enforceProd : Bool}
    {h : WhirEnvelopeHeaderV2}
    (hok : WhirEnvelopeHeaderV2.decode bs enforceProd true = .ok h) :
    bs.size < whirMaxEnvelopeBytesForMode h.zk :=
  (WhirEnvelopeHeaderV2.decode_ok_invariants hok).2.2.2.2.2.2.1 rfl

/-- Kernel-checked: ANY transparent `F9 04` envelope decoded by `WhirEnvelopeHeaderV2.decode`
has `viaM24Bridge = false` (Helium QC P2-2: transparent envelopes reject `flags` bit 3). -/
theorem WhirEnvelopeHeaderV2.decode_rejects_transparent_bridge {bs : ByteArray}
    {enforceProd enforceCap : Bool} {h : WhirEnvelopeHeaderV2}
    (hok : WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap = .ok h)
    (htrans : h.zk = false) :
    h.viaM24Bridge = false :=
  (WhirEnvelopeHeaderV2.decode_ok_invariants hok).2.2.2.2.2.2.2 htrans

/-- Kernel-checked: non-`[0x00, 0x06]` `IxVersion` headers (including dev `0xFF.*` tags)
are rejected fail-closed by `WhirEnvelopeHeaderV2.decode`. -/
theorem WhirEnvelopeHeaderV2.decode_rejects_dev_ix_version (bs : ByteArray)
    (enforceProd enforceCap : Bool)
    (hbad : byteOrZero bs 2 ≠ IxVersion.current.major ∨ byteOrZero bs 3 ≠ IxVersion.current.minor) :
    (WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap).isOk = false := by
  cases hd : WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap with
  | error _ => rfl
  | ok h =>
    have inv := WhirEnvelopeHeaderV2.decode_ok_invariants hd
    rcases hbad with hm | hn
    · exact absurd inv.2.1 hm
    · exact absurd inv.2.2.1 hn

/-- Kernel-checked: any nonzero reserved flag bit (`flags &&& ~~~0x0F ≠ 0`, bits `4..7`) OR
invalid `hop3Tier = 3` (`(flags >>> 1) &&& 0x03 = 3`) fails closed under `WhirEnvelopeHeaderV2.decode`. -/
theorem WhirEnvelopeHeaderV2.decode_rejects_reserved_flags (bs : ByteArray)
    (enforceProd enforceCap : Bool)
    (hbad : (byteOrZero bs 10 &&& (~~~0x0F)) ≠ 0 ∨ ((byteOrZero bs 10 >>> 1) &&& 0x03) = 3) :
    (WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap).isOk = false := by
  cases hd : WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap with
  | error _ => rfl
  | ok h =>
    have inv := WhirEnvelopeHeaderV2.decode_ok_invariants hd
    rcases hbad with hr | h3
    · exact absurd inv.2.2.2.1 hr
    · exact absurd h3 inv.2.2.2.2.1

/-- Kernel-checked: any `envelopeVersion ≠ 2` (including unbound `v1` stubs and dev versions
`0`, `3`, `0xFF`) fails closed under `WhirEnvelopeHeaderV2.decode`. -/
theorem WhirEnvelopeHeaderV2.decode_rejects_non_v2_version (bs : ByteArray)
    (enforceProd enforceCap : Bool)
    (hbad : byteOrZero bs 11 ≠ whirEnvelopeVersionV2) :
    (WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap).isOk = false := by
  cases hd : WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap with
  | error _ => rfl
  | ok h =>
    have inv := WhirEnvelopeHeaderV2.decode_ok_invariants hd
    exact absurd inv.2.2.2.2.2.1 hbad

/-- Kernel-checked: `v1` standalone PCS stubs (`envelopeVersion = 1`) are unconditionally
rejected by `WhirEnvelopeHeaderV2.decode`. -/
theorem WhirEnvelopeHeaderV2.decode_rejects_v1_stub (bs : ByteArray)
    (enforceProd enforceCap : Bool)
    (hv1 : byteOrZero bs 11 = whirEnvelopeVersionV1) :
    (WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap).isOk = false :=
  WhirEnvelopeHeaderV2.decode_rejects_non_v2_version bs enforceProd enforceCap (by rw [hv1]; decide)

/-- Kernel-checked: non-`F9 04`/`F9 05` wire tags (`F9 00`, `F9 02`, `F8 00`, etc.) fail closed. -/
theorem WhirEnvelopeHeaderV2.decode_rejects_non_whir_tags (bs : ByteArray)
    (enforceProd enforceCap : Bool)
    (hnot : ¬ (byteOrZero bs 0 = 0xF9 ∧ (byteOrZero bs 1 = 0x04 ∨ byteOrZero bs 1 = 0x05))) :
    (WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap).isOk = false := by
  cases hd : WhirEnvelopeHeaderV2.decode bs enforceProd enforceCap with
  | error _ => rfl
  | ok h =>
    have inv := WhirEnvelopeHeaderV2.decode_ok_invariants hd
    exact absurd inv.1 hnot

/-- Kernel-checked: trailing bytes past `expLen` fail closed with `.trailingBytes`. -/
theorem unpackHop4InnerEnvelope_rejects_trailing_bytes (inner : ByteArray) (zk : Bool)
    (expLen : Nat) (hmin : 8 ≤ inner.size) (htrail : expLen < inner.size) :
    unpackHop4InnerEnvelope inner zk (some expLen) = .error (.trailingBytes (inner.size - expLen)) := by
  unfold unpackHop4InnerEnvelope
  have hnotlt : ¬ inner.size < 8 := Nat.not_lt.mpr hmin
  simp [hnotlt, htrail]

/-- Kernel-checked: any inner envelope shorter than 8 bytes fails closed. -/
theorem unpackHop4InnerEnvelope_rejects_truncated (inner : ByteArray) (zk : Bool)
    (hshort : inner.size < 8) :
    (unpackHop4InnerEnvelope inner zk).isOk = false := by
  unfold unpackHop4InnerEnvelope
  simp [hshort, Except.isOk, Except.toBool]

/-! ## Axiom Audit Fences -/

/-- info: 'Ix.Cert.Whir.WhirEnvelopeHeaderV2.encode_decode_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.WhirEnvelopeHeaderV2.encode_decode_roundtrip

/-- info: 'Ix.Cert.Whir.WhirEnvelopeHeaderV2.decode_rejects_oversized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.WhirEnvelopeHeaderV2.decode_rejects_oversized

/-- info: 'Ix.Cert.Whir.WhirEnvelopeHeaderV2.decode_rejects_reserved_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.WhirEnvelopeHeaderV2.decode_rejects_reserved_flags

/-- info: 'Ix.Cert.Whir.WhirEnvelopeHeaderV2.decode_rejects_non_v2_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.WhirEnvelopeHeaderV2.decode_rejects_non_v2_version

/-- info: 'Ix.Cert.Whir.PinnedAggrV7Program.vkDigest64_toHex_matches_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.PinnedAggrV7Program.vkDigest64_toHex_matches_keys

end Ix.Cert.Whir
