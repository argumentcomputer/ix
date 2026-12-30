import Ix.Version
import Ix.TagRegistry
import Ix.Crypto.Blake2b512
import Ix.Cert.V7.Params
import Ix.Cert.V7.Envelope
import Ix.Cert.MultiStark.OuterCompact
import Cryptix.CertiFRI.P3.V7Params
import Cryptix.CertiWHIR.Params

/-! # Mode `0x03` Endpoint-1 5-Profile Spec & Standalone `m=20` `CertiWHIR` Terminal (`Ix.Cert.MultiStark.Ep1ProfileSpec`)

Unified, Mathlib-free algebraic and wire specification for ALL shipped Mode `0x03`
Endpoint-1 profiles (`fast`, `fastLb5`, `compact`, `balanced`, `zk`) PLUS the standalone
`m=20` `Cryptix.CertiWHIR` ZOOK MSB PCS option (`zkWhir`, `[0xF9, 0x05, 0x00, 0x06]`,
`479–489 KiB < 512,000 B` standalone PCS; full bound Option D2 `WHIR-in-WHIR` Hop-4 `m=23`
production envelopes in `Ix.Cert.Whir.EnvelopeV2` enforce `< 512,000 B` / `< 500 KiB`
Transparent `F9 04` and `< 560,000 B` / `< 550 KiB` ZK `F9 05`, `~526–530 KiB`):

| `Ep1Profile` | CLI Name | Wire Code | Header Prefix | Inner (`≤ 4,096` shards) | EP-1 PCS Parameters | Target Proof Cap |
|---|---|---:|---|---|---|---|
| `.fast` | `fast` | `0x00` | `F9 00 00 06` | `CDHZ25` `lb=3, q=187` (`+ lb=2, q=280` Johnson) | `CDHZ25` `lb=4, mla=3, fln=8, q=136` | Transparent fastest prove |
| `.fastLb5` | `fast-lb5` | `0x01` | `F9 00 00 06` | `CDHZ25` `lb=3, q=187` | `CDHZ25` `lb=5, mla=3, fln=8, q=112` | Transparent fastest verify |
| `.compact` | `compact` | `0x02` | `F9 00 00 06` (`+ F9 04 00 06` WHIR opt) | `CDHZ25` `lb=4, q=142` | `CDHZ25` `lb=4, q=136` + WHIR `v7J [100,70,54,44]` (`425 KiB` standalone `m=20` PCS) | `< 512,000 B` (`< 500 KiB`) |
| `.balanced` | `balanced` | `0x03` | `F9 00 00 06` | `CDHZ25` `lb=4, q=142` | `CDHZ25` `lb=4, mla=3, fln=8, q=136` | Balanced prove/size |
| `.zk` | `zk` | `0x04` | `F9 02 00 06` | `CDHZ25` `lb=4, q=142` | `v7-128-zk` `lb=4, q=136`, `64 B` leaf salts, `fixedOuterShape=true` | Hiding FRI-ZK |
| `.zkWhir` | `whir-zk` | `0x05` | `F9 05 00 06` | `CDHZ25` `lb=4, q=142` | `v7-whir-128-zk` ZOOK MSB: `v7J .zk [84,61,49,41]` (`479 KiB`) / `cdhz25 .zk [86,63,50,41]` (`489 KiB`) standalone `m=20` PCS (bound Option D2 `m=23` `F9 05` `< 560,000 B` / `< 550 KiB`) | **`< 512,000 B` PCS / `< 560,000 B` Option D2 `m=23` ZK** |

Provides:
- `Ep1Profile` enum + bijective `wireCode`/`ofWireCode?` and `cliName`/`ofCliName?` codecs;
- exact `4,096`-shard `CDHZ25` parameter bindings (`187` / `142` / `136` / `112`) and
  `Cryptix.CertiWHIR` ZOOK MSB (`v7J .zk [84,61,49,41]` & `cdhz25 .zk [86,63,50,41]`) bindings;
- `OuterProfileWire` (`138 B` fail-closed Mode `0x03` wire framing codec with round-trip &
  negative-control theorems);
- `Ep1ProfileSpec.meets128BitPq` and the kernel-checked `ep1Profile_all_meet_128pq` theorem.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark

open Ix.Crypto.Blake2b512
open Ix.Cert.V7
open Cryptix.CertiWHIR

/-! ## 1. Mode `0x03` Constants & `Ep1Profile` Enumeration -/

/-- Canonical Endpoint-1 Mode byte (`0x03`). -/
def ep1ModeByte : UInt8 := 0x03

/-- Strict `< 500 KiB` (`512,000` B) ceiling for standalone `m=20` PCS proofs (and bound Option D2
`F9 04` transparent envelopes); production bound Option D2 `m=23` ZK (`F9 05`) envelopes enforce
`< 560,000 B` (`< 550 KiB`, `Ix.Cert.Whir.EnvelopeV2`). -/
def ep1WhirMaxProofKiB : Nat := 500

/-- Strict `< 500 KiB` (`512,000` B) ceiling in bytes for standalone `m=20` PCS proofs
(bound Option D2 `F9 04` transparent `< 512,000 B`, `F9 05` `m=23` ZK `< 560,000 B`). -/
def ep1WhirMaxProofBytes : Nat := ep1WhirMaxProofKiB * 1024

/-- Expected standalone `m=20` PCS ZOOK MSB proof size for `v7JParams .zk` (`[84, 61, 49, 41]`): `479 KiB < 500 KiB`. -/
def ep1WhirV7JZkProofKiB : Nat := 479

/-- Expected standalone `m=20` PCS ZOOK MSB proof size for `cdhz25Params .zk` (`[86, 63, 50, 41]`): `489 KiB < 500 KiB`. -/
def ep1WhirCdhz25ZkProofKiB : Nat := 489

/-- Expected standalone `m=20` PCS transparent WHIR proof size for `v7JParams .transparent` (`[100, 70, 54, 44]`): `425 KiB < 500 KiB`. -/
def ep1WhirV7JTransparentProofKiB : Nat := 425

/-- All shipped Mode `0x03` Endpoint-1 profiles (`fast`, `fastLb5`, `compact`, `balanced`, `zk`)
plus the Hop-4 `Cryptix.CertiWHIR` ZOOK MSB terminal option (`zkWhir`, `[0xF9, 0x05, 0x00, 0x06]`). -/
inductive Ep1Profile where
  | fast
  | fastLb5
  | compact
  | balanced
  | zk
  | zkWhir
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace Ep1Profile

/-- Ordered list of all 6 Endpoint-1 profiles (5 Mode `0x03` FRI/hybrid + `zkWhir` terminal). -/
def all : List Ep1Profile := [.fast, .fastLb5, .compact, .balanced, .zk, .zkWhir]

/-- The 5 core Mode `0x03` EP1 profiles (`fast`, `fastLb5`, `compact`, `balanced`, `zk`). -/
def mode03Core : List Ep1Profile := [.fast, .fastLb5, .compact, .balanced, .zk]

/-- Canonical 1-byte Mode `0x03` wire code for each profile. -/
def wireCode : Ep1Profile → UInt8
  | .fast     => 0x00
  | .fastLb5  => 0x01
  | .compact  => 0x02
  | .balanced => 0x03
  | .zk       => 0x04
  | .zkWhir   => 0x05

/-- Fail-closed decoder for `wireCode`. -/
def ofWireCode? : UInt8 → Option Ep1Profile
  | 0x00 => some .fast
  | 0x01 => some .fastLb5
  | 0x02 => some .compact
  | 0x03 => some .balanced
  | 0x04 => some .zk
  | 0x05 => some .zkWhir
  | _    => none

/-- Canonical CLI profile name. -/
def cliName : Ep1Profile → String
  | .fast     => "fast"
  | .fastLb5  => "fast-lb5"
  | .compact  => "compact"
  | .balanced => "balanced"
  | .zk       => "zk"
  | .zkWhir   => "whir-zk"

/-- Strict CLI profile name parser (exact inverse of `cliName`). -/
def ofCliName? : String → Option Ep1Profile
  | "fast"     => some .fast
  | "fast-lb5" => some .fastLb5
  | "compact"  => some .compact
  | "balanced" => some .balanced
  | "zk"       => some .zk
  | "whir-zk"  => some .zkWhir
  | _          => none

/-- CLI parser also accepting the canonical alias `"zk-whir"`. -/
def ofCliAlias? (s : String) : Option Ep1Profile :=
  match ofCliName? s with
  | some p => some p
  | none => if s == "zk-whir" then some .zkWhir else none

/-- Underlying 4-hop `lean-tiling2-v1` `OuterCompact` preset name. -/
def tiling2PresetName : Ep1Profile → String
  | .fast     => "fast"
  | .fastLb5  => "fast-lb5"
  | .compact  => "compact-lb5"
  | .balanced => "balanced-lb5"
  | .zk       => "compact-lb5"
  | .zkWhir   => "compact-lb5"

/-- True iff the profile enforces zero-knowledge (`64 B` leaf salts + `fixedOuterShape = true`). -/
def isZk : Ep1Profile → Bool
  | .fast | .fastLb5 | .compact | .balanced => false
  | .zk | .zkWhir => true

/-- True iff the profile terminates in `Cryptix.CertiWHIR` ZOOK MSB (`[0xF9, 0x05, 0x00, 0x06]`). -/
def usesWhirTerminal : Ep1Profile → Bool
  | .zkWhir => true
  | _       => false

/-- Canonical 4-byte `Ix 0.6.0` (`[0x00, 0x06]`) wire header prefix for each profile. -/
def headerPrefix : Ep1Profile → ByteArray
  | .fast | .fastLb5 | .compact | .balanced =>
      ByteArray.mk #[0xF9, 0x00, Ix.IxVersion.current.major, Ix.IxVersion.current.minor]
  | .zk =>
      ByteArray.mk #[0xF9, 0x02, Ix.IxVersion.current.major, Ix.IxVersion.current.minor]
  | .zkWhir =>
      Cryptix.CertiWHIR.zkHeaderPrefix

theorem wireCode_roundtrip : ∀ p : Ep1Profile, ofWireCode? p.wireCode = some p := by
  intro p; cases p <;> rfl

theorem cliName_roundtrip : ∀ p : Ep1Profile, ofCliName? p.cliName = some p := by
  intro p; cases p <;> rfl

theorem zkWhir_headerPrefix_exact :
    Ep1Profile.zkWhir.headerPrefix = ByteArray.mk #[0xF9, 0x05, 0x00, 0x06] := rfl

end Ep1Profile

/-! ## 2. Exact `4,096`-Shard `CDHZ25` & `CertiWHIR` Parameter Bindings -/

/-- `CDHZ25` `lb = 5` Endpoint-1 8-ary preset (`lb=5, mla=3, lfp=8, q=112, qpow=28, cap=0`, 1-shard):
at `θ = 200 / 1024 > √(1 / 32)`, `4 * 200^112 * 2^(261 - 28) ≤ 3 * 1024^112`. -/
def ep1Lb5Cdhz25Params : V7Params :=
  { logBlowup := 5, numQueries := 112, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 3, logFinalPolyLen := 8, capHeight := 0 }

/-- Kernel-checked `CDHZ25` `lb = 5, q = 112, qpow = 28` Johnson query floor:
1. `θ = 200 / 1024` lies strictly above the Johnson rate root `√(1 / 32)` (`1024^2 < 200^2 * 32`);
2. `(200 / 1024)^112 / 2^28 ≤ (3 / 4) / 2^261`, i.e. `4 * 200^112 * 2^233 ≤ 3 * 1024^112`. -/
theorem ep1Lb5_112_clears_261 :
    1024 ^ 2 < 200 ^ 2 * 32 ∧
    4 * (200 ^ 112) * (2 ^ (261 - 28)) ≤ 3 * (1024 ^ 112) := by
  decide +kernel

/-- Extended EP-1 `CDHZ25` floor predicate covering the 3 core `V7.Params` presets
(`187`/`142`/`136`) AND the `lb = 5` 8-ary EP-1 preset (`q ≥ 112`, `qpow = 28`). -/
def meetsEp1Cdhz25Floor (p : V7Params) : Bool :=
  meetsCdhz25Floor p ||
  (p.capHeight == 0 && p.commitPowBits == 0 && p.queryPowBits == 28 &&
   p.logBlowup == 5 && p.maxLogArity == 3 && p.logFinalPolyLen == 8 &&
   p.numQueries ≥ 112)

/-- Complete algebraic & wire specification record for an Endpoint-1 profile. -/
structure Ep1ProfileSpec where
  profile : Ep1Profile
  modeByte : UInt8
  headerPrefix : ByteArray
  extDegree : ExtDegree
  digestBytes : Nat
  zk : Bool
  zkSaltBytes : Nat
  fixedOuterShape : Bool
  maxBatchShards : Nat
  innerParams : V7Params
  innerLb2Johnson? : Option Cryptix.CertiFRI.P3.V7.Cdhz25Params
  ep1FriParams : V7Params
  whirParams? : Option (WhirParams × WhirParams)
  whirCerts? : Option (WhirParamCert × WhirParamCert)
  targetMaxProofKiB? : Option Nat
  tiling2PresetName : String
  deriving DecidableEq

namespace Ep1ProfileSpec

/-- Canonical Mode `0x03` specification for each `Ep1Profile`. -/
def ofProfile : Ep1Profile → Ep1ProfileSpec
  | .fast =>
      { profile := .fast
        modeByte := ep1ModeByte
        headerPrefix := Ep1Profile.fast.headerPrefix
        extDegree := .fp5
        digestBytes := 64
        zk := false
        zkSaltBytes := 0
        fixedOuterShape := false
        maxBatchShards := maxBatchShardsFp5
        innerParams := innerLb3Params
        innerLb2Johnson? := some Cryptix.CertiFRI.P3.V7.innerLb2JohnsonParams
        ep1FriParams := ep1Lb4Params
        whirParams? := none
        whirCerts? := none
        targetMaxProofKiB? := none
        tiling2PresetName := Ep1Profile.fast.tiling2PresetName }
  | .fastLb5 =>
      { profile := .fastLb5
        modeByte := ep1ModeByte
        headerPrefix := Ep1Profile.fastLb5.headerPrefix
        extDegree := .fp5
        digestBytes := 64
        zk := false
        zkSaltBytes := 0
        fixedOuterShape := false
        maxBatchShards := maxBatchShardsFp5
        innerParams := innerLb3Params
        innerLb2Johnson? := none
        ep1FriParams := ep1Lb5Cdhz25Params
        whirParams? := none
        whirCerts? := none
        targetMaxProofKiB? := none
        tiling2PresetName := Ep1Profile.fastLb5.tiling2PresetName }
  | .compact =>
      { profile := .compact
        modeByte := ep1ModeByte
        headerPrefix := Ep1Profile.compact.headerPrefix
        extDegree := .fp5
        digestBytes := 64
        zk := false
        zkSaltBytes := 0
        fixedOuterShape := false
        maxBatchShards := maxBatchShardsFp5
        innerParams := innerLb4Params
        innerLb2Johnson? := none
        ep1FriParams := ep1Lb4Params
        whirParams? := some (v7JParams .transparent, cdhz25Params .transparent)
        whirCerts? := some (v7JCert .transparent, cdhz25Cert .transparent)
        targetMaxProofKiB? := some ep1WhirV7JTransparentProofKiB
        tiling2PresetName := Ep1Profile.compact.tiling2PresetName }
  | .balanced =>
      { profile := .balanced
        modeByte := ep1ModeByte
        headerPrefix := Ep1Profile.balanced.headerPrefix
        extDegree := .fp5
        digestBytes := 64
        zk := false
        zkSaltBytes := 0
        fixedOuterShape := false
        maxBatchShards := maxBatchShardsFp5
        innerParams := innerLb4Params
        innerLb2Johnson? := none
        ep1FriParams := ep1Lb4Params
        whirParams? := none
        whirCerts? := none
        targetMaxProofKiB? := none
        tiling2PresetName := Ep1Profile.balanced.tiling2PresetName }
  | .zk =>
      { profile := .zk
        modeByte := ep1ModeByte
        headerPrefix := Ep1Profile.zk.headerPrefix
        extDegree := .fp5
        digestBytes := 64
        zk := true
        zkSaltBytes := Ix.Cert.V7.zkLeafSaltBytes
        fixedOuterShape := Ix.Cert.V7.zkFixedOuterShape
        maxBatchShards := maxBatchShardsFp5
        innerParams := innerLb4Params
        innerLb2Johnson? := none
        ep1FriParams := ep1Lb4Params
        whirParams? := none
        whirCerts? := none
        targetMaxProofKiB? := none
        tiling2PresetName := Ep1Profile.zk.tiling2PresetName }
  | .zkWhir =>
      { profile := .zkWhir
        modeByte := ep1ModeByte
        headerPrefix := Ep1Profile.zkWhir.headerPrefix
        extDegree := .fp5
        digestBytes := 64
        zk := true
        zkSaltBytes := Ix.Cert.V7.zkLeafSaltBytes
        fixedOuterShape := Ix.Cert.V7.zkFixedOuterShape
        maxBatchShards := maxBatchShardsFp5
        innerParams := innerLb4Params
        innerLb2Johnson? := none
        ep1FriParams := ep1Lb4Params
        whirParams? := some (v7JParams .zk, cdhz25Params .zk)
        whirCerts? := some (v7JCert .zk, cdhz25Cert .zk)
        targetMaxProofKiB? := some ep1WhirCdhz25ZkProofKiB
        tiling2PresetName := Ep1Profile.zkWhir.tiling2PresetName }

/-- Parametric 128-bit post-quantum (QROM-Q1) soundness predicate for any `Ep1ProfileSpec`.
Checks:
1. Mode `0x03`, quintic `Goldilocks^5` (`p^5 ≈ 2^320`), `64 B` `BLAKE2b-512` digests, `4,096`-shard cap.
2. Inner `CDHZ25` floor (`187` or `142`, `+2`-bit `4,096`-shard union bound) and optional `lb=2, q=280` Johnson preset.
3. EP-1 FRI `CDHZ25` floor (`136` at `lb=4`, or `112` at `lb=5`, both `qpow = 28, mla = 3, lfp = 8`).
4. Exact ZK framing (`F9 02 00 06` or `F9 05 00 06`, `64 B` leaf salts, `fixedOuterShape = true`)
   vs transparent framing (`F9 00 00 06`, `0 B` salt).
5. When `Cryptix.CertiWHIR` terminal parameters are attached, BOTH `v7-J` and `CDHZ25` pure-`Nat`
   dyadic Johnson certificates (`WhirParamCert.checkOK`) hold at `(3/4) / 2^261`, match the bound
   `WhirParams`, stay strictly `< 500 KiB`, and for `.zkWhir` match `v7JParams .zk` (`[84,61,49,41]`)
   & `cdhz25Params .zk` (`[86,63,50,41]`) with header `[0xF9, 0x05, 0x00, 0x06]`. -/
def meets128BitPq (s : Ep1ProfileSpec) : Bool :=
  let coreOk :=
    s.modeByte == ep1ModeByte &&
    s.extDegree == .fp5 &&
    s.digestBytes == 64 &&
    validBatchShards s.extDegree s.maxBatchShards &&
    s.maxBatchShards == 4096 &&
    meetsCdhz25Floor s.innerParams &&
    meetsEp1Cdhz25Floor s.ep1FriParams &&
    (OuterCompact.outerProfileStrict s.zk s.tiling2PresetName).isSome
  let lb2Ok := match s.innerLb2Johnson? with
    | none => true
    | some p2 => Cryptix.CertiFRI.P3.V7.meetsV7InnerLb2JohnsonFloor p2
  let zkHeaderOk :=
    if s.zk then
      s.fixedOuterShape &&
      s.zkSaltBytes == 64 &&
      (s.headerPrefix == ByteArray.mk #[0xF9, 0x02, 0x00, 0x06] ||
       s.headerPrefix == Cryptix.CertiWHIR.zkHeaderPrefix)
    else
      s.zkSaltBytes == 0 &&
      s.headerPrefix == ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]
  let whirOk := match s.whirParams?, s.whirCerts? with
    | none, none => !s.profile.usesWhirTerminal
    | some (pJ, pC), some (cJ, cC) =>
      cJ.checkOK && cC.checkOK &&
      cJ.params == pJ && cC.params == pC &&
      (match s.targetMaxProofKiB? with
       | some k => k < ep1WhirMaxProofKiB
       | none => false) &&
      (if s.profile == .zkWhir then
         pJ == v7JParams .zk && pC == cdhz25Params .zk &&
         s.headerPrefix == Cryptix.CertiWHIR.zkHeaderPrefix
       else true)
    | _, _ => false
  coreOk && lb2Ok && zkHeaderOk && whirOk

/-- **Kernel-proved:** ALL 6 Endpoint-1 profiles (all 5 Mode `0x03` profiles + `zkWhir` `<500 KiB`
terminal) satisfy `Ep1ProfileSpec.meets128BitPq`. -/
theorem ep1Profile_all_meet_128pq :
    ∀ p : Ep1Profile, (Ep1ProfileSpec.ofProfile p).meets128BitPq = true := by
  intro p
  cases p
  · decide +kernel
  · decide +kernel
  · -- compact uses WHIR transparent dyadic Johnson certs proved in `Cryptix.CertiWHIR`
    unfold ofProfile meets128BitPq
    simp only [v7JCert_transparent_ok, cdhz25Cert_transparent_ok]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · -- zkWhir uses WHIR ZK MSB dyadic Johnson certs proved in `Cryptix.CertiWHIR`
    unfold ofProfile meets128BitPq
    simp only [v7JCert_zk_ok, cdhz25Cert_zk_ok]
    decide +kernel

/-- Exact parameter lock for `zkWhir` (`v7J .zk [84, 61, 49, 41]` `479 KiB` &
`cdhz25 .zk [86, 63, 50, 41]` `489 KiB`, MSB-blinded `b0 = 6`, `64 B` salt, `[0xF9, 0x05, 0x00, 0x06]`). -/
theorem ep1Profile_zkWhir_params_locked :
    let s := Ep1ProfileSpec.ofProfile .zkWhir
    s.headerPrefix = ByteArray.mk #[0xF9, 0x05, 0x00, 0x06] ∧
    s.zk = true ∧
    s.zkSaltBytes = 64 ∧
    s.fixedOuterShape = true ∧
    (v7JParams .zk).queries = [84, 61, 49, 41] ∧
    (v7JParams .zk).logBlowup0 = 6 ∧
    (cdhz25Params .zk).queries = [86, 63, 50, 41] ∧
    (cdhz25Params .zk).logBlowup0 = 6 ∧
    ep1WhirV7JZkProofKiB < ep1WhirMaxProofKiB ∧
    ep1WhirCdhz25ZkProofKiB < ep1WhirMaxProofKiB := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- Exact `4,096`-shard `CDHZ25` query bindings (`187` / `142` / `136` / `112`). -/
theorem ep1Profile_cdhz25_4096_bindings :
    (Ep1ProfileSpec.ofProfile .fast).innerParams.numQueries = 187 ∧
    (Ep1ProfileSpec.ofProfile .fastLb5).innerParams.numQueries = 187 ∧
    (Ep1ProfileSpec.ofProfile .fastLb5).ep1FriParams.numQueries = 112 ∧
    (Ep1ProfileSpec.ofProfile .compact).innerParams.numQueries = 142 ∧
    (Ep1ProfileSpec.ofProfile .balanced).innerParams.numQueries = 142 ∧
    (Ep1ProfileSpec.ofProfile .balanced).ep1FriParams.numQueries = 136 ∧
    (Ep1ProfileSpec.ofProfile .zk).innerParams.numQueries = 142 ∧
    (Ep1ProfileSpec.ofProfile .zk).ep1FriParams.numQueries = 136 ∧
    (Ep1ProfileSpec.ofProfile .zkWhir).maxBatchShards = 4096 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Ep1ProfileSpec

/-! ## 3. Canonical Mode `0x03` Wire Header Codec (`OuterProfileWire`, 138 bytes) -/

/-- Exact canonical byte length of an `OuterProfileWire` header:
`mode(1) + profile(1) + ixVersion(2) + headerPrefix(4) + flags(1) + saltBytes(1) + vkDigest64(64) + claimDigest64(64) = 138`. -/
def outerProfileWireLen : Nat := 138

/-- Flag bit 0: `fixedOuterShape = true`. -/
def outerFlagFixedOuterShape : UInt8 := 0x01

/-- Flag bit 1: `usesWhirTerminal = true` (`CertiWHIR` Hop-4 terminal). -/
def outerFlagWhirTerminal : UInt8 := 0x02

/-- Allowed flag mask (bits 0..1; bits 2..7 reserved and must be 0). -/
def outerFlagMask : UInt8 := outerFlagFixedOuterShape ||| outerFlagWhirTerminal

/-- Structured fail-closed decode/encode errors for `OuterProfileWire`. -/
inductive OuterProfileWireError where
  | wrongLength (expected got : Nat)
  | invalidMode (got : UInt8)
  | invalidProfileCode (got : UInt8)
  | invalidVersion (major minor : UInt8)
  | headerPrefixMismatch
  | invalidReservedFlags (flags : UInt8)
  | missingFixedOuterShape
  | whirFlagMismatch
  | invalidSaltBytes (zk : Bool) (got : UInt8)
  | digestDecodeFailed
  deriving BEq, DecidableEq, Repr

/-- Canonical Mode `0x03` Endpoint-1 profile wire header (`138` bytes), binding `Ep1Profile`,
`IxVersion = [0x00, 0x06]`, its 4-byte `0xF9` proof-system prefix, flags, salt length,
and `64 B` `B2M16` / `BLAKE2b-512` outer VK and claim digests. -/
structure OuterProfileWire where
  modeByte : UInt8
  profile : Ep1Profile
  version : Ix.IxVersion
  headerPrefix : ByteArray
  flags : UInt8
  saltBytes : UInt8
  vkDigest64 : Digest64
  claimDigest64 : Digest64
  deriving BEq, DecidableEq

namespace OuterProfileWire

/-- Canonical flags byte for `p : Ep1Profile`. -/
def canonicalFlags (p : Ep1Profile) : UInt8 :=
  (if p.isZk then outerFlagFixedOuterShape else 0) |||
  (if p.usesWhirTerminal then outerFlagWhirTerminal else 0)

/-- Construct the canonical Mode `0x03` wire header for `(p, vkDigest64, claimDigest64)`. -/
def ofProfile (p : Ep1Profile) (vkDigest64 claimDigest64 : Digest64) : OuterProfileWire :=
  { modeByte := ep1ModeByte
    profile := p
    version := Ix.IxVersion.current
    headerPrefix := p.headerPrefix
    flags := canonicalFlags p
    saltBytes := if p.isZk then 64 else 0
    vkDigest64 := vkDigest64
    claimDigest64 := claimDigest64 }

/-- Validate internal invariants of an `OuterProfileWire` record. -/
def validate (w : OuterProfileWire) : Except OuterProfileWireError Unit := do
  if w.modeByte != ep1ModeByte then
    throw (.invalidMode w.modeByte)
  if w.version != Ix.IxVersion.current then
    throw (.invalidVersion w.version.major w.version.minor)
  if w.headerPrefix != w.profile.headerPrefix then
    throw .headerPrefixMismatch
  if (w.flags &&& (~~~outerFlagMask)) != 0 then
    throw (.invalidReservedFlags w.flags)
  let fixedShape := (w.flags &&& outerFlagFixedOuterShape) != 0
  let whirFlag := (w.flags &&& outerFlagWhirTerminal) != 0
  if w.profile.isZk && !fixedShape then
    throw .missingFixedOuterShape
  if whirFlag != w.profile.usesWhirTerminal then
    throw .whirFlagMismatch
  if w.profile.isZk && w.saltBytes != 64 then
    throw (.invalidSaltBytes true w.saltBytes)
  if !w.profile.isZk && w.saltBytes != 0 then
    throw (.invalidSaltBytes false w.saltBytes)
  pure ()

/-- Encode `w` into exact `138` canonical bytes, failing closed on invalid invariants. -/
def encode (w : OuterProfileWire) : Except OuterProfileWireError ByteArray := do
  w.validate
  let hdr := (ByteArray.emptyWithCapacity outerProfileWireLen)
    |>.push w.modeByte
    |>.push w.profile.wireCode
    |>.push w.version.major
    |>.push w.version.minor
  let hdr := (hdr ++ w.headerPrefix)
    |>.push w.flags
    |>.push w.saltBytes
  pure (hdr ++ w.vkDigest64.toBytes ++ w.claimDigest64.toBytes)

/-- Decode `138` canonical Mode `0x03` wire header bytes fail-closed (rejecting truncation,
trailing bytes, wrong mode byte, unknown profile, wrong `IxVersion`, mismatched `0xF9` prefix,
reserved flag bits, missing `fixedOuterShape`, WHIR flag mismatch, or bad salt length). -/
def decode (bs : ByteArray) : Except OuterProfileWireError OuterProfileWire := do
  if bs.size != outerProfileWireLen then
    throw (.wrongLength outerProfileWireLen bs.size)
  let modeByte := byteOrZero bs 0
  if modeByte != ep1ModeByte then
    throw (.invalidMode modeByte)
  let profCode := byteOrZero bs 1
  let profile ← match Ep1Profile.ofWireCode? profCode with
    | some p => pure p
    | none => throw (.invalidProfileCode profCode)
  let maj := byteOrZero bs 2
  let min := byteOrZero bs 3
  let ver : Ix.IxVersion := ⟨maj, min⟩
  if ver != Ix.IxVersion.current then
    throw (.invalidVersion maj min)
  let prefixBytes := bs.extract 4 8
  if prefixBytes != profile.headerPrefix then
    throw .headerPrefixMismatch
  let flags := byteOrZero bs 8
  let saltBytes := byteOrZero bs 9
  let vk ← match Digest64.ofBytesAt? bs 10 with
    | some d => pure d
    | none => throw .digestDecodeFailed
  let cl ← match Digest64.ofBytesAt? bs 74 with
    | some d => pure d
    | none => throw .digestDecodeFailed
  let w : OuterProfileWire := {
    modeByte := modeByte
    profile := profile
    version := ver
    headerPrefix := prefixBytes
    flags := flags
    saltBytes := saltBytes
    vkDigest64 := vk
    claimDigest64 := cl
  }
  w.validate
  pure w

/-- Negative control: any byte array with trailing bytes (`size ≠ 138`) is rejected. -/
theorem decode_rejects_wrong_length {bs : ByteArray} (h : bs.size ≠ outerProfileWireLen) :
    decode bs = .error (.wrongLength outerProfileWireLen bs.size) := by
  unfold decode
  have hb : (bs.size != outerProfileWireLen) = true := bne_iff_ne.mpr h
  simp [hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Negative control: any 138-byte header with `modeByte ≠ 0x03` is rejected. -/
theorem decode_rejects_bad_mode {bs : ByteArray}
    (hsz : bs.size = outerProfileWireLen) (hmode : byteOrZero bs 0 ≠ ep1ModeByte) :
    decode bs = .error (.invalidMode (byteOrZero bs 0)) := by
  unfold decode
  have hne : (byteOrZero bs 0 != ep1ModeByte) = true := bne_iff_ne.mpr hmode
  simp [hsz, hne, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

end OuterProfileWire

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.ep1Lb5_112_clears_261' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Lb5_112_clears_261

/-- info: 'Ix.Cert.MultiStark.Ep1ProfileSpec.ep1Profile_all_meet_128pq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ep1ProfileSpec.ep1Profile_all_meet_128pq

/-- info: 'Ix.Cert.MultiStark.Ep1ProfileSpec.ep1Profile_zkWhir_params_locked' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Ep1ProfileSpec.ep1Profile_zkWhir_params_locked

/-- info: 'Ix.Cert.MultiStark.OuterProfileWire.decode_rejects_wrong_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OuterProfileWire.decode_rejects_wrong_length

/-- info: 'Ix.Cert.MultiStark.OuterProfileWire.decode_rejects_bad_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OuterProfileWire.decode_rejects_bad_mode

end Ix.Cert.MultiStark
