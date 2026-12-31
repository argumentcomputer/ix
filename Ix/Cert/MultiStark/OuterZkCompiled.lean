import Ix.Cert.MultiStark.Ep1ProfileSpec
import Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound
import Ix.Cert.MultiStark.Ep1WhirTerminal
import Ix.Cert.ProverV7Zk.Bridge
import CryptixProofs.CertiFRI.Exec.Zk.V6ZkHvzk
import CryptixProofs.CertiFRI.Exec.Zk.V7ZkFp5Hvzk
import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiWHIR.P3.WhirExt5Sound

/-! # Legacy `v6` Mode `0x03` Compiled Outer Verifiers & Genuine Protocol `v7-zk` ROM HVZK (`Ix.Cert.MultiStark.OuterZkCompiled`)

This module separates two distinct layers honestly:

1. **Historical / Retired Protocol `v6` (`Fp^3 + BLAKE3`) 4-Hop `lean-tiling2-v1` Verifiers:**
   - `fastKeyParams`, `fastLb5KeyParams`, `verifyCompactFast32Strict`, `verifyCompactFastLb532Strict`,
     `verifyEp1ClaimTiling2FastLb5Compiled`, `verifyEp1ClaimTiling2ZkCompiled`, and the unified
     key-pinned dispatcher `verifyEp1ClaimTiling2Profile`.
   - These verifiers check **retired Protocol `v6` (`Fp^3 + 32 B BLAKE3`)** compact STARK proofs
     (`OuterCompact.outerAcceptsStrict`), carrying classical `124`-bit / `123.7`-bit ROM soundness
     (`TerminalOuterSoundBits124` / `TerminalOuterZkSoundBits123_7`) and historical `v6` `Fp^3 + Salt32`
     ROM HVZK (`V6Fp3RomHvzkLegacyBundle`).
   - **Fail-closed unpinned rejection:** `tools/ep1-tiling2/manifest.json` commits only `lb = 5`
     4-hop outer keys (no committed 4-hop `lb = 4` `fast` VK pin exists). Accordingly,
     `Ep1Mode03Profile.pinnedVkDigest? .fast = none`, and `verifyEp1ClaimTiling2Profile` **explicitly
     rejects** `.fast` (`false`, fail-closed) — never vacuously accepting an unpinned VK.
   - None of these retired `v6` theorems tack on unrelated Protocol `v7` `meets128BitPq` assertions.

2. **Genuine Protocol `v7-zk` (`Fp5Model + Salt64 (2^512) + Digest64`) & Live Option D2 `WHIR-ZK` (`F9 05`)
   Shipped Unindexed-Leaf ROM HVZK Guarantee (`V7ZkRomHvzkGuarantee`, `v7ZkRomHvzkGuarantee_holds`):**
   - Completely free of retired `v6` `Fp^3 + Salt32` theorems AND completely free of the obsolete
     `hwLo` hypothesis (which `verifyWhirZkWithWeightWith` violates whenever `msbCoord ≠ 0` or
     `msbWeights ≠ 0`) and the indexed-leaf Merkle abstraction (`SaltedMerkleAns`).
   - Bundles:
     1. `F9 02 [0x00, 0x06]` tag binding to `SecurityLevel.qrom128HashOnly` (`ProverV7Zk.Bridge.f902_tag_binding`),
     2. `v7` ↔ `v7-zk` `BLAKE2b-512` 16-byte domain separation (`v7_absorb_squeeze_domains_disjoint`),
     3. Exact `64 B` (`Salt64`, `Fintype.card Salt64 = 2^512`) salt cardinality (`v7Zk_salt64_card`)
        and 512-bit union-bound floor (`hvzk_security_floor_320_bits`),
     4. All 3 shipped **unindexed-leaf** (`UnindexedSaltedAns`, `RO(payload || salt_64B)`) Protocol `v7-zk`
        (`Fp5Model + Salt64 + Digest64`) ROM HVZK theorems (`goldilocksExt5_v7Zk_unindexed_hvzk_salt64`,
        `goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64`, `goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64`
        — `tvDist = 0` algebraic + `≤ 1 / 2^354` unindexed 64B-salt Merkle hiding),
     5. All 8 live `F9 05` **`hwLo`-free unindexed-leaf** `verifyWhirZkWithWeightWith` HVZK theorems
        for BOTH `m = 22` and shipped Option A `m_4 = 23`, BOTH `v7-J` and `CDHZ25`, and BOTH
        `msbCoord ≠ 0` and `msbCoord = 0` (`exec_whir_zk_with_weight_unindexed_hvzk_hop4_{v7J,cdhz25}{,_m23}`
        and `exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_{v7J,cdhz25}{,_m23}`:
        `tvDist = 0` on `SuffixKerSurj` / unconditionally at `msbCoord = 0`, bad-`evalPoint` &
        expected algebraic `tvDist ≤ 1 / 2^315`, `Pr[ρ = 0] ≤ 1 / 2^319`, and unindexed 64B-salt
        Merkle hiding `≤ 1 / 2^355` at `m = 22` / `≤ 1 / 2^354` at Option A `m_4 = 23`),
     6. `(Ep1ProfileSpec.ofProfile .zkWhir).meets128BitPq = true`.
   - **Honest scope:** Covers the idealized ROM/algebraic HVZK security of the Pure-Lean Protocol
     `v7-zk` and Option D2 `WHIR-ZK` (`verifyWhirZkWithWeightWith`) specifications; Rust/CUDA prover
     code-level hiding and side-channel resistance remain outside the formal theorem.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterZkCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Zk
open Cryptix.Merkle.Blake2b8Way (Salt64)
open Cryptix.CertiWHIR.WhirZkWithWeight
open Cryptix.CertiWHIR.P3.WhirExt5Sound
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.ProverV7Zk.Bridge

/-! ## 1. Historical Protocol `v6` (`Fp^3 + BLAKE3`) `fast` & `fast-lb5` `KeyParams` & Pinned 4-Hop Digests -/

/-- Exact key parameters admitted by `OuterCompact.outerAcceptsStrict false "fast"`
(`FriParams.compact400KBFast`: `lb=4, q=62, qpow=24, mla=3, lfp=8, stage1Pinning=false`). -/
def fastKeyParams : KeyParams where
  logBlowup := 4
  capHeight := 0
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 62
  commitPowBits := 0
  queryPowBits := 24
  stage1Pinning := false

/-- Exact key parameters admitted by `OuterCompact.outerAcceptsStrict false "fast-lb5"`
(`FriParams.compact400KBFastLb5`: `lb=5, q=47, qpow=24, mla=3, lfp=8, stage1Pinning=false`). -/
def fastLb5KeyParams : KeyParams where
  logBlowup := 5
  capHeight := 0
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 47
  commitPowBits := 0
  queryPowBits := 24
  stage1Pinning := false

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-fast-lb5.vk`
(`manifest.json` `entries.stark-fast-lb5.vk_blake3`).
Hex: `9d896e43b5b1efe77a3b85b2ece9f791c2dd8cba6edde2b4d6322ad9957a04db`. -/
def pinnedTiling2FastLb5VkDigest : Digest :=
  ⟨0x436e899d, 0xe7efb1b5, 0xb2853b7a, 0x91f7e9ec,
   0xba8cddc2, 0xb4e2dd6e, 0xd92a32d6, 0xdb047a95⟩

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-zk-fast-lb5.vk`
(`manifest.json` `entries.stark-zk-fast-lb5.vk_blake3`).
Hex: `bae32d633ab79527b7bfb042f9fed812c72a153052a5b77dbbb508c5c9b179a3`. -/
def pinnedTiling2ZkFastLb5VkDigest : Digest :=
  ⟨0x632de3ba, 0x2795b73a, 0x42b0bfb7, 0x12d8fef9,
   0x30152ac7, 0x7db7a552, 0xc508b5bb, 0xa379b1c9⟩

-- Pinned-digest hex checks migrated to `Tests/Ix/FormalProdGuards.lean`.

/-! ## 2. Monomorphized Historical Protocol `v6` (`Fp^3 + BLAKE3`) Strict Compiled Twins for `"fast"` & `"fast-lb5"` -/

/-- Historical/retired Protocol `v6` (`Fp^3 + BLAKE3`) strict transparent Endpoint-1 compact outer
verifier for `"fast"` (`COMPACT_400KB_FAST`), enforcing `rejectInactivePreprocessed := true`.
Unpinned helper only (not admitted by the key-pinned `verifyEp1ClaimTiling2Profile`). -/
def verifyCompactFast32Strict (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  verifyCompactWithParams32Strict fastKeyParams vkBytes claimsBytes compactBytes

/-- Historical/retired Protocol `v6` (`Fp^3 + BLAKE3`) strict transparent Endpoint-1 compact outer
verifier for `"fast-lb5"` (`COMPACT_400KB_FAST_LB5`), enforcing `rejectInactivePreprocessed := true`. -/
def verifyCompactFastLb532Strict (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  verifyCompactWithParams32Strict fastLb5KeyParams vkBytes claimsBytes compactBytes

private theorem verifyCompactWithParams32Strict_eq_local
    (wantParams : KeyParams) (fri : FriParams) (listSize : Nat)
    (hsp : wantParams.stage1Pinning = false)
    (hch : wantParams.capHeight = 0)
    (hlb : 1 ≤ wantParams.logBlowup)
    (hmla : wantParams.maxLogArity < 2 ^ 64)
    (hcpw : fri.commitPowBits = 0)
    (hqpow : fri.queryPowBits ≠ 0)
    (hma : 1 < fri.maxLogArity)
    (hfriOf : wantParams.toFriParams = fri)
    (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactWithParams32Strict wantParams vkBytes claimsBytes compactBytes =
      ({ fri := fri, bounds := OuterCompact.outerBounds,
         listSize := listSize, zk := false, rejectInactivePreprocessed := true } : Profile).verifyCompactSingleBytes
        vkBytes claimsBytes compactBytes := by
  unfold verifyCompactWithParams32Strict Profile.verifyCompactSingleBytes decodeKey
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have ⟨hkey, hkeySmall⟩ := readKeyRaw32_eq vkBytes
  rw [hkey]
  cases hk : Decoder.run Wire.key vkBytes with
  | none => rfl
  | some k =>
    dsimp only [Option.map_some]
    have hkp : (ofKey k).params = k.params := rfl
    rw [hkp]
    cases hparB : keyParamsBeq k.params wantParams with
    | true =>
      have hpar : k.params = wantParams := (keyParamsBeq_eq_true_iff _ _).mp hparB
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsmall := hkeySmall k hk
      rw [keyCheck32_eq k hsmall]
      cases hkc : k.check with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [keyToSystem32_eq k]
        cases hs : k.toSystem with
        | none => rfl
        | some sys =>
          dsimp only [Option.map_some]
          have ⟨_, _, _, hfri, _⟩ := key_toSystem_spec hs
          rw [hpar, hfriOf] at hfri
          simp only [hfri, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [decodeClaims32_eq, decodeCompactV6_32_eq k hsmall]
          cases hcl : Wire.decodeClaims claimsBytes with
          | none => rfl
          | some claims =>
            cases hp : Wire.decodeCompactV6 k.compactShape compactBytes with
            | none => rfl
            | some p =>
              dsimp only [Option.map_some]
              have hcpwArr : (ofProof p).openingProof.commitPowWitnesses =
                  p.openingProof.commitPowWitnesses.map ofG := rfl
              rw [hcpwArr, fixedActiveOk32_eq sys claims p]
              simp only [Array.size_map, allClaimsLenLe_eq, allZeroF32Loop_eq]
              unfold Profile.singleCheck Profile.preambleChecks Profile.powWitnessesCanonical
                Profile.verifySingle Profile.multiArity Profile.statementAdmitted
                Admissible.batchCoveredOk Admissible.preambleCoveredOk Wire.oneShardBatch
                OuterCompact.outerBounds
              have hqpowB : (fri.queryPowBits != 0) = true := bne_iff_ne.mpr hqpow
              have hcpwB : (fri.commitPowBits != 0) = false := by simp [hcpw]
              have hmaB : decide (1 < fri.maxLogArity) = true := decide_eq_true hma
              have h11 : decide (0 + 1 ≤ 1) = true := rfl
              have h00 : decide (0 ≤ 0) = true := rfl
              simp only [← Array.all_toList, List.all_cons, List.all_nil,
                Bool.and_true, Bool.not_true, Bool.not_false, Bool.true_or,
                Bool.false_or, hcpwB, hqpowB, hmaB, ↓reduceIte]
              simp only [List.size_toArray, List.length_cons, List.length_nil, h11, h00,
                Bool.and_true, Bool.true_and]
              cases hcs1 : decide (claims.size ≤ 4) with
              | false => simp only [Bool.false_and]
              | true =>
                simp only [Bool.true_and]
                cases hcl64 : claims.toList.all (fun c => decide (c.size ≤ 64)) with
                | false => simp only [Bool.false_and]
                | true =>
                  simp only [Bool.true_and]
                  cases hfa : Admissible.fixedActiveOk sys
                      ⟨#[⟨p.active, p.stage1Commit, p.logDegrees, claims⟩], #[]⟩ with
                  | false => simp only [Bool.false_and]
                  | true =>
                    simp only [Bool.true_and]
                    cases hcp : p.openingProof.commitPowWitnesses.toList.all (· == 0) with
                    | false => simp only [Bool.false_and]
                    | true =>
                      simp only [Bool.true_and]
                      have hsysSmall := key_run_systemSmall vkBytes k sys hk
                        (by rw [hpar]; exact hlb) (by rw [hpar]; exact hmla) hs
                      have hcsLt : claims.size < 2 ^ 64 := by
                        have := of_decide_eq_true hcs1; omega
                      have hclLt : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64 := by
                        intro cl hmem
                        rw [List.all_eq_true] at hcl64
                        have := of_decide_eq_true (hcl64 cl hmem); omega
                      rw [v6SingleInit32_eq]
                      exact verifyTensorMultiArity32_eq (v6SingleInit k) sys claims p hsysSmall hcsLt hclLt
    | false =>
      have hpar : k.params ≠ wantParams := fun heq => by
        have := (keyParamsBeq_eq_true_iff _ _).mpr heq; rw [hparB] at this; cases this
      simp only [Bool.not_false, ↓reduceIte]
      cases k.check with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        cases hs : k.toSystem with
        | none => rfl
        | some sys =>
          have hne : sys.fri ≠ fri := by
            intro heq
            apply hpar
            have ⟨hspF, hcap0, _, hfri, _⟩ := key_toSystem_spec hs
            rw [hfri, ← hfriOf] at heq
            cases hkp' : k.params with
            | mk lb ch lfp mla nq cpb qpb sp =>
              cases hwp' : wantParams with
              | mk lb' ch' lfp' mla' nq' cpb' qpb' sp' =>
                rw [hkp'] at hspF hcap0 heq
                rw [hwp'] at hsp hch heq
                dsimp only at hspF hcap0 hsp hch
                unfold KeyParams.toFriParams at heq
                injection heq with h1 h2 h3 h4 h5 h6
                subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
                rw [hspF, hsp, hcap0, hch]
          dsimp only
          split
          · rfl
          · contradiction

/-- Exact semantic equality of historical Protocol `v6` (`Fp^3 + BLAKE3`)
`verifyCompactFast32Strict` against `OuterCompact.outerAcceptsStrict false "fast"`. -/
theorem verifyCompactFast32Strict_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactFast32Strict vkBytes claimsBytes compactBytes =
      OuterCompact.outerAcceptsStrict false "fast" vkBytes claimsBytes compactBytes := by
  unfold verifyCompactFast32Strict OuterCompact.outerAcceptsStrict
    OuterCompact.outerProfileStrict OuterCompact.outerProfile
  simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
  exact verifyCompactWithParams32Strict_eq_local fastKeyParams FriParams.compact400KBFast
    Preset.fast.listBound rfl rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    vkBytes claimsBytes compactBytes

/-- Exact semantic equality of historical Protocol `v6` (`Fp^3 + BLAKE3`)
`verifyCompactFastLb532Strict` against `OuterCompact.outerAcceptsStrict false "fast-lb5"`. -/
theorem verifyCompactFastLb532Strict_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactFastLb532Strict vkBytes claimsBytes compactBytes =
      OuterCompact.outerAcceptsStrict false "fast-lb5" vkBytes claimsBytes compactBytes := by
  unfold verifyCompactFastLb532Strict OuterCompact.outerAcceptsStrict
    OuterCompact.outerProfileStrict OuterCompact.outerProfile
  simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
  exact verifyCompactWithParams32Strict_eq_local fastLb5KeyParams FriParams.compact400KBFastLb5
    Preset.fastLb5.listBound rfl rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    vkBytes claimsBytes compactBytes

/-! ## 3. Historical Protocol `v6` (`Fp^3 + BLAKE3`) Mode `0x03` Key-Pinned 4-Hop Verifiers -/

/-- Closed 5-variant subtype of `Ep1Profile` for Mode `0x03` 4-hop `lean-tiling2-v1` frames
(`fast`, `fastLb5`, `compact`, `balanced`, `zk`). The Hop-4 `CertiWHIR` ZOOK MSB terminal
profile (`.zkWhir`) is verified via `Ep1WhirTerminal.verifyEp1WhirZkTerminal`. -/
inductive Ep1Mode03Profile where
  | fast
  | fastLb5
  | compact
  | balanced
  | zk
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace Ep1Mode03Profile

def all : List Ep1Mode03Profile := [.fast, .fastLb5, .compact, .balanced, .zk]

def toEp1Profile : Ep1Mode03Profile → Ep1Profile
  | .fast     => .fast
  | .fastLb5  => .fastLb5
  | .compact  => .compact
  | .balanced => .balanced
  | .zk       => .zk

def isZk (p : Ep1Mode03Profile) : Bool := p.toEp1Profile.isZk

def tiling2PresetName (p : Ep1Mode03Profile) : String := p.toEp1Profile.tiling2PresetName

/-- Pinned 4-hop `lean-tiling2-v1` outer VK digest for each Mode `0x03` profile.
`tools/ep1-tiling2/manifest.json` commits only `lb = 5` 4-hop outer keys, so `.fast` (`lb = 4`)
has `pinnedVkDigest? = none` and is **rejected fail-closed** by `verifyEp1ClaimTiling2Profile`
(never vacuously accepted without a pinned VK digest). -/
def pinnedVkDigest? : Ep1Mode03Profile → Option Digest
  | .fast     => none
  | .fastLb5  => some pinnedTiling2FastLb5VkDigest
  | .compact  => some pinnedTiling2CompactVkDigest
  | .balanced => some pinnedTiling2BalancedVkDigest
  | .zk       => some pinnedTiling2ZkCompactVkDigest

end Ep1Mode03Profile

/-- Unpinned historical Protocol `v6` (`Fp^3 + BLAKE3`) helper for `"fast"` (`lb = 4`).
Not dispatched by the key-pinned `verifyEp1ClaimTiling2Profile` because no 4-hop `lb = 4`
`fast` VK digest is pinned in `tools/ep1-tiling2/manifest.json`. -/
def verifyEp1ClaimTiling2FastCompiled (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    verifyCompactFast32Strict vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- Historical Protocol `v6` (`Fp^3 + BLAKE3`) compiled claim- and key-binding 4-hop `"fast-lb5"`
strict verifier (`pinnedTiling2FastLb5VkDigest` + `verifyCompactFastLb532Strict` +
`ep1Tiling2OuterClaims32`). -/
def verifyEp1ClaimTiling2FastLb5Compiled (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2FastLb5VkDigest then false
    else verifyCompactFastLb532Strict vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- Historical Protocol `v6` (`Fp^3 + BLAKE3`) claim- and key-binding 4-hop hiding (`zk`) strict
verifier (`pinnedTiling2ZkCompactVkDigest` + `ep1Tiling2OuterClaims32` +
`outerAcceptsStrict true "compact-lb5"`). -/
def verifyEp1ClaimTiling2ZkCompiled (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2ZkCompactVkDigest then false
    else OuterCompact.outerAcceptsStrict true "compact-lb5"
      vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- Exact semantic equality of historical Protocol `v6` `verifyEp1ClaimTiling2ZkCompiled` with
`verifyEp1ClaimTiling2ZkCompactPinnedSpec`. -/
theorem verifyEp1ClaimTiling2ZkCompiled_eq :
    ∀ bs : ByteArray,
      verifyEp1ClaimTiling2ZkCompiled bs = verifyEp1ClaimTiling2ZkCompactPinnedSpec bs := by
  intro bs
  unfold verifyEp1ClaimTiling2ZkCompiled verifyEp1ClaimTiling2ZkCompactPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, ep1Tiling2OuterClaims32_eq]
    cases (Blake3.hash vkBytes == pinnedTiling2ZkCompactVkDigest) <;> rfl

/-- **Key-pinned historical Protocol `v6` (`Fp^3 + BLAKE3`) Mode `0x03` 4-hop claim-binding
Endpoint-1 verifier** dispatching across `Ep1Mode03Profile`.
Explicitly fails closed (`false`) on `.fast` because `pinnedVkDigest? .fast = none` (no committed
4-hop `lb = 4` `fast` VK pin exists in `tools/ep1-tiling2/manifest.json`), ensuring every accepted
frame is bound to an explicit committed VK digest. -/
def verifyEp1ClaimTiling2Profile : Ep1Mode03Profile → ByteArray → Bool
  | .fast,     _  => false
  | .fastLb5,  bs => verifyEp1ClaimTiling2FastLb5Compiled bs
  | .compact,  bs => verifyEp1ClaimTiling2CompactPinned bs
  | .balanced, bs => verifyEp1ClaimTiling2BalancedPinned bs
  | .zk,       bs => verifyEp1ClaimTiling2ZkCompiled bs

/-! ## 4. Genuine Protocol `v7-zk` (`Fp5Model + Salt64 + Digest64`) & Option D2 `WHIR-ZK` ROM HVZK Guarantee -/

/-- **Historical/retired Protocol `v6` (`Fp^3 + Salt32`) ROM HVZK Legacy Bundle** for compact
8-ary hiding proofs (`Cryptix.CertiFRI.P3.Exec.goldilocksExt3_ultraCompact400KBZk_hvzk_salt32`).
Kept strictly separated from `V7ZkRomHvzkGuarantee` and NEVER labeled as Protocol `v7-zk`. -/
def V6Fp3RomHvzkLegacyBundle : Prop :=
  ∀ (logTraceHeight : ℕ) (_hlogN : 10 ≤ logTraceHeight) (arities : List ℕ)
      (numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth : ℕ)
      (hq1 : 1 ≤ halfQuotientSlices)
      {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
      (pub : V6ZkPublic Fp3Model (ultraCompact400KBZkV6Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (ch : V6ZkChallenges Fp3Model (ultraCompact400KBZkV6Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (_hopen : ch.numOpenings ≤ (ultraCompact400KBZkV6Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries *
        (ultraCompact400KBZkV6Params logTraceHeight arities
          numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity)
      (_hch : ch.Ok)
      (w : V6ZkWitness Fp3Model (ultraCompact400KBZkV6Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch)
      (depth : ℕ) (opened : Finset (Fin L_total))
      (leafRows : V6ZkProverRand Fp3Model (ultraCompact400KBZkV6Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row)
      (openedRowsOf : V6ZkAlgView Fp3Model (ultraCompact400KBZkV6Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch →
        {i : Fin L_total // i ∈ opened} → Row)
      (_hOpenedMatch : ∀ (rand : V6ZkProverRand Fp3Model (ultraCompact400KBZkV6Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
        (i : {i : Fin L_total // i ∈ opened}),
        leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
      (D : V6ZkView Fp3Model (ultraCompact400KBZkV6Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch
        L_total Row Salt32 Digest64 opened →
        OracleComp (SaltedMerkleAns L_total Row Salt32 Digest64) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      |v6ZkRealGame pub ch w depth opened leafRows D -
        v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
        (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 256

/-- Kernel-proved historical Protocol `v6` (`Fp^3 + Salt32`) ROM HVZK witness. -/
theorem v6Fp3RomHvzkLegacyBundle_holds : V6Fp3RomHvzkLegacyBundle :=
  fun logTraceHeight hlogN arities numMainCols numLogupCols numCircuits halfQuotientSlices
      randomizerWidth hq1 _ _ _ _ pub ch hopen hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD =>
    goldilocksExt3_ultraCompact400KBZk_hvzk_salt32 logTraceHeight hlogN arities numMainCols
      numLogupCols numCircuits halfQuotientSlices randomizerWidth hq1 pub ch hopen hch w depth
      opened leafRows openedRowsOf hOpenedMatch D hD

/-- **Genuine Protocol `v7-zk` (`Fp5Model + Salt64 (2^512) + Digest64`) & Live Option D2 `WHIR-ZK`
(`F9 05`, `verifyWhirZkWithWeightWith`) Shipped Unindexed-Leaf ROM HVZK Guarantee**
(zero retired `v6` `Fp^3 + Salt32` theorems, zero obsolete `hwLo` assumptions, 100% shipped
`UnindexedSaltedAns` `RO(payload || salt_64B)` Merkle hiding):
1. Canonical `F9 02 [0x00, 0x06]` tag binding to `SecurityLevel.qrom128HashOnly`;
2. `BLAKE2b-512` `v7` ↔ `v7-zk` 16-byte domain separation (`d1.initState ≠ d2.initState`);
3. Exact `64 B` (`Salt64`, `Fintype.card Salt64 = 2^512`) salt cardinality and 512-bit
   union-bound floor (`∀ nRo ≤ 2^128, unopened ≤ 2^64, nRo * unopened * 2^320 ≤ 2^512`);
4. Generic shipped unindexed-leaf Protocol `v7-zk` (`Fp5Model + Salt64 + Digest64`) ROM HVZK
   (`goldilocksExt5_v7Zk_unindexed_hvzk_salt64`: `tvDist = 0` algebraic +
   `≤ N_RO * L_unopened / 2^512 + L_unopened * (L_total - 1) / 2^512`);
5. Contractive `CDHZ25` Protocol `v7-zk` inner `lb = 3` (`mla = 4, lfp = 8, q = 187`, `logN ≥ 13`)
   shipped unindexed-leaf ROM HVZK (`goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64`:
   `tvDist = 0` + `≤ 1 / 2^354` 64B-salt hiding);
6. Contractive `CDHZ25` Protocol `v7-zk` Endpoint-1 `lb = 4` (`mla = 3, lfp = 8, q = 136`,
   `logN ≥ 12`) shipped unindexed-leaf ROM HVZK (`goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64`:
   `tvDist = 0` + `≤ 1 / 2^354`);
7–10. Live `F9 05` `hwLo`-free unindexed `verifyWhirZkWithWeightWith` HVZK at `m = 22` for BOTH
   `v7-J` and `CDHZ25`, BOTH `msbCoord ≠ 0` and `msbCoord = 0`
   (`exec_whir_zk_with_weight{,_msbZero}_unindexed_hvzk_hop4_{v7J,cdhz25}`:
   `tvDist = 0` on `SuffixKerSurj` / unconditionally at `msbCoord = 0`, bad-`evalPoint` & expected
   algebraic `tvDist ≤ 1/2^315`, `Pr[ρ = 0] ≤ 1/2^319`, unindexed Merkle hiding `≤ 1/2^355`);
11–14. Live `F9 05` `hwLo`-free unindexed `verifyWhirZkWithWeightWith` HVZK at shipped Option A
   `m_4 = 23` for BOTH `v7-J` and `CDHZ25`, BOTH `msbCoord ≠ 0` and `msbCoord = 0`
   (`exec_whir_zk_with_weight{,_msbZero}_unindexed_hvzk_hop4_{v7J,cdhz25}_m23`:
   `tvDist = 0` on `SuffixKerSurj` / unconditionally at `msbCoord = 0`, bad-`evalPoint` & expected
   algebraic `tvDist ≤ 1/2^315`, `Pr[ρ = 0] ≤ 1/2^319`, unindexed Merkle hiding `≤ 1/2^354`);
15. `(Ep1ProfileSpec.ofProfile .zkWhir).meets128BitPq = true`. -/
def V7ZkRomHvzkGuarantee : Prop :=
  (Ix.TagRegistry.ObjectTag.certifriV7_128Zk.wireBytes = [0xF9, 0x02] ∧
   Ix.TagRegistry.ObjectTag.certifriV7_128Zk.securityLevel? = some .qrom128HashOnly) ∧
  (∀ d1 d2 : Blake2bDomain, d1.isV7 = true → d2.isV7Zk = true →
    d1.initState ≠ d2.initState) ∧
  (Fintype.card Salt64 = 2 ^ 512 ∧
   ∀ {nRo unopened : Nat}, nRo ≤ 2 ^ 128 → unopened ≤ 2 ^ 64 →
    nRo * unopened * 2 ^ 320 ≤ zkSaltSpace) ∧
  -- (4) Generic shipped unindexed-leaf Protocol `v7-zk` (`Fp5Model + Salt64 + Digest64`) ROM HVZK
  (∀ {P : V6ZkParams} {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
      (pub : V6ZkPublic Fp5Model P) (ch : V6ZkChallenges Fp5Model P)
      (hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card) (_hch : ch.Ok)
      (w : V6ZkWitness Fp5Model P pub ch) (depth : ℕ) (opened : Finset (Fin L_total))
      (leafRows : V6ZkProverRand Fp5Model P → Fin L_total → Row)
      (openedRowsOf : V6ZkAlgView Fp5Model P ch → {i : Fin L_total // i ∈ opened} → Row)
      (_hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model P) (i : {i : Fin L_total // i ∈ opened}),
        leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
      (D : V6ZkView Fp5Model P ch L_total Row Salt64 Digest64 opened →
        OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hB.1) = 0 ∧
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hB.1 depth opened openedRowsOf D| ≤
        (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
          ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512) ∧
  -- (5) Contractive `v7-zk` inner `lb = 3` (`mla = 4, lfp = 8, q = 187`) unindexed-leaf ROM HVZK
  (∀ (logTraceHeight : ℕ) (_hlogN : 13 ≤ logTraceHeight) (arities : List ℕ)
      (numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth : ℕ)
      (hq1 : 1 ≤ halfQuotientSlices)
      {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
      (pub : V6ZkPublic Fp5Model (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (ch : V6ZkChallenges Fp5Model (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (_hopen : ch.numOpenings ≤ (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries *
        (v7ZkLb3Params logTraceHeight arities
          numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity)
      (_hch : ch.Ok)
      (w : V6ZkWitness Fp5Model (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch)
      (depth : ℕ) (opened : Finset (Fin L_total))
      (leafRows : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row)
      (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch →
        {i : Fin L_total // i ∈ opened} → Row)
      (_hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
        (i : {i : Fin L_total // i ∈ opened}),
        leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
      (D : V6ZkView Fp5Model (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch
        L_total Row Salt64 Digest64 opened →
        OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
        (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
          ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
      (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
        |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
          v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
          1 / (2 : ℝ) ^ 354)) ∧
  -- (6) Contractive `v7-zk` Endpoint-1 `lb = 4` (`mla = 3, lfp = 8, q = 136`) unindexed-leaf ROM HVZK
  (∀ (logTraceHeight : ℕ) (_hlogN : 12 ≤ logTraceHeight) (arities : List ℕ)
      (numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth : ℕ)
      (hq1 : 1 ≤ halfQuotientSlices)
      {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
      (pub : V6ZkPublic Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (ch : V6ZkChallenges Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (_hopen : ch.numOpenings ≤ (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries *
        (v7ZkLb4Ep1Params logTraceHeight arities
          numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity)
      (_hch : ch.Ok)
      (w : V6ZkWitness Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch)
      (depth : ℕ) (opened : Finset (Fin L_total))
      (leafRows : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row)
      (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch →
        {i : Fin L_total // i ∈ opened} → Row)
      (_hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
        (i : {i : Fin L_total // i ∈ opened}),
        leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
      (D : V6ZkView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch
        L_total Row Salt64 Digest64 opened →
        OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
        (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
          ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
      (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
        |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
          v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
          1 / (2 : ℝ) ^ 354)) ∧
  -- (7) Live `F9 05` `Hop 4` `v7-J` (`m = 22`, `msbCoord ≠ 0`) `hwLo`-free unindexed HVZK
  (∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
      {xs : Fin 504 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 504, xs i ≠ 0)
      {msbCoord : Fp5Model} (_hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
      (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
      (∀ evalPoint : Fin 22 → Fp5Model,
        SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR) = 0) ∧
      unifExpect (id : (Fin 22 → Fp5Model) → (Fin 22 → Fp5Model))
        (fun evalPoint =>
          tvDist
            (realZkWithWeightView Fp5Model.embedHom fs xs
              (eqHalfWeights (eqWeights evalPoint) msbCoord)
              (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
            (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
              msbWeights γ ρ round1ToR)) ≤ 1 / (2 : ℝ) ^ 315 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355) ∧
  -- (8) Live `F9 05` `Hop 4` `v7-J` (`m = 22`, `msbCoord = 0`) `hwLo`-free unindexed HVZK
  (∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
      {xs : Fin 504 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 504, xs i ≠ 0)
      (wEval : Fin (2 ^ 22) → Fp5Model) (msbWeights : Fin S → Fp5Model)
      (targets : Fin 20 → Fp5Model)
      (_htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 22), wEval a * Fp5Model.embedHom (fs c a))
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
      (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
          round1ToR) = 0 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355) ∧
  -- (9) Live `F9 05` `Hop 4` `CDHZ25` (`m = 22`, `msbCoord ≠ 0`) `hwLo`-free unindexed HVZK
  (∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
      {xs : Fin 512 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 512, xs i ≠ 0)
      {msbCoord : Fp5Model} (_hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
      (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
      (∀ evalPoint : Fin 22 → Fp5Model,
        SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR) = 0) ∧
      unifExpect (id : (Fin 22 → Fp5Model) → (Fin 22 → Fp5Model))
        (fun evalPoint =>
          tvDist
            (realZkWithWeightView Fp5Model.embedHom fs xs
              (eqHalfWeights (eqWeights evalPoint) msbCoord)
              (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
            (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
              msbWeights γ ρ round1ToR)) ≤ 1 / (2 : ℝ) ^ 315 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355) ∧
  -- (10) Live `F9 05` `Hop 4` `CDHZ25` (`m = 22`, `msbCoord = 0`) `hwLo`-free unindexed HVZK
  (∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
      {xs : Fin 512 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 512, xs i ≠ 0)
      (wEval : Fin (2 ^ 22) → Fp5Model) (msbWeights : Fin S → Fp5Model)
      (targets : Fin 20 → Fp5Model)
      (_htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 22), wEval a * Fp5Model.embedHom (fs c a))
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
      (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
          round1ToR) = 0 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355) ∧
  -- (11) Live `F9 05` Option A `Hop 4` `v7-J` (`m_4 = 23`, `msbCoord ≠ 0`) `hwLo`-free unindexed HVZK
  (∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
      {xs : Fin 520 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 520, xs i ≠ 0)
      {msbCoord : Fp5Model} (_hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
      (depth : ℕ) (rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
      (∀ evalPoint : Fin 23 → Fp5Model,
        SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR) = 0) ∧
      unifExpect (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
        (fun evalPoint =>
          tvDist
            (realZkWithWeightView Fp5Model.embedHom fs xs
              (eqHalfWeights (eqWeights evalPoint) msbCoord)
              (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
            (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
              msbWeights γ ρ round1ToR)) ≤ 1 / (2 : ℝ) ^ 315 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354) ∧
  -- (12) Live `F9 05` Option A `Hop 4` `v7-J` (`m_4 = 23`, `msbCoord = 0`) `hwLo`-free unindexed HVZK
  (∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
      {xs : Fin 520 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 520, xs i ≠ 0)
      (wEval : Fin (2 ^ 23) → Fp5Model) (msbWeights : Fin S → Fp5Model)
      (targets : Fin 20 → Fp5Model)
      (_htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 23), wEval a * Fp5Model.embedHom (fs c a))
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
      (depth : ℕ) (rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
          round1ToR) = 0 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354) ∧
  -- (13) Live `F9 05` Option A `Hop 4` `CDHZ25` (`m_4 = 23`, `msbCoord ≠ 0`) `hwLo`-free unindexed HVZK
  (∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
      {xs : Fin 520 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 520, xs i ≠ 0)
      {msbCoord : Fp5Model} (_hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
      (depth : ℕ) (rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
      (∀ evalPoint : Fin 23 → Fp5Model,
        SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR) = 0) ∧
      unifExpect (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
        (fun evalPoint =>
          tvDist
            (realZkWithWeightView Fp5Model.embedHom fs xs
              (eqHalfWeights (eqWeights evalPoint) msbCoord)
              (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
            (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
              msbWeights γ ρ round1ToR)) ≤ 1 / (2 : ℝ) ^ 315 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354) ∧
  -- (14) Live `F9 05` Option A `Hop 4` `CDHZ25` (`m_4 = 23`, `msbCoord = 0`) `hwLo`-free unindexed HVZK
  (∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
      {xs : Fin 520 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 520, xs i ≠ 0)
      (wEval : Fin (2 ^ 23) → Fp5Model) (msbWeights : Fin S → Fp5Model)
      (targets : Fin 20 → Fp5Model)
      (_htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 23), wEval a * Fp5Model.embedHom (fs c a))
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
      (depth : ℕ) (rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
          round1ToR) = 0 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354) ∧
  (Ep1ProfileSpec.ofProfile .zkWhir).meets128BitPq = true

/-- Kernel-proved genuine Protocol `v7-zk` (`Fp5Model + Salt64 + Digest64`) & live Option D2
`WHIR-ZK` (`F9 05`, `verifyWhirZkWithWeightWith`) shipped unindexed-leaf ROM HVZK guarantee. -/
theorem v7ZkRomHvzkGuarantee_holds : V7ZkRomHvzkGuarantee :=
  ⟨f902_tag_binding,
   v7_absorb_squeeze_domains_disjoint.2.1,
   ⟨v7Zk_salt64_card, fun hq hu => hvzk_security_floor_320_bits hq hu⟩,
   fun pub ch hB hch w depth opened leafRows openedRowsOf hOpenedMatch D hD =>
     goldilocksExt5_v7Zk_unindexed_hvzk_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
       hOpenedMatch D hD,
   fun logTraceHeight hlogN arities numMainCols numLogupCols numCircuits halfQuotientSlices
       randomizerWidth hq1 _ _ _ _ pub ch hopen hch w depth opened leafRows openedRowsOf
       hOpenedMatch D hD =>
     goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64 logTraceHeight hlogN arities numMainCols
       numLogupCols numCircuits halfQuotientSlices randomizerWidth hq1 pub ch hopen hch w depth
       opened leafRows openedRowsOf hOpenedMatch D hD,
   fun logTraceHeight hlogN arities numMainCols numLogupCols numCircuits halfQuotientSlices
       randomizerWidth hq1 _ _ _ _ pub ch hopen hch w depth opened leafRows openedRowsOf
       hOpenedMatch D hD =>
     goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64 logTraceHeight hlogN arities numMainCols
       numLogupCols numCircuits halfQuotientSlices randomizerWidth hq1 pub ch hopen hch w depth
       opened leafRows openedRowsOf hOpenedMatch D hD,
   by
     intro _ _ _ _ _ _ _ _ _ _ hSb hN fs _ hxs hnz _ hmsb msbWeights γ _ hρ
       round1ToR depth rows opened D hD
     have h := exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J hSb hN fs hxs hnz hmsb msbWeights
       γ hρ round1ToR depth rows opened D hD
     exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩,
   by
     intro _ _ _ _ _ _ _ _ _ _ hSb hN fs _ hxs hnz wEval msbWeights targets htargets γ _ hρ
       round1ToR depth rows opened D hD
     have h := exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J hSb hN fs hxs hnz wEval
       msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
     exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩,
   by
     intro _ _ _ _ _ _ _ _ _ _ hSb hN fs _ hxs hnz _ hmsb msbWeights γ _ hρ
       round1ToR depth rows opened D hD
     have h := exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25 hSb hN fs hxs hnz hmsb msbWeights
       γ hρ round1ToR depth rows opened D hD
     exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩,
   by
     intro _ _ _ _ _ _ _ _ _ _ hSb hN fs _ hxs hnz wEval msbWeights targets htargets γ _ hρ
       round1ToR depth rows opened D hD
     have h := exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25 hSb hN fs hxs hnz wEval
       msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
     exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩,
   by
     intro _ _ _ _ _ _ _ _ _ _ hSb hN fs _ hxs hnz _ hmsb msbWeights γ _ hρ
       round1ToR depth rows opened D hD
     have h := exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23 hSb hN fs hxs hnz hmsb msbWeights
       γ hρ round1ToR depth rows opened D hD
     exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩,
   by
     intro _ _ _ _ _ _ _ _ _ _ hSb hN fs _ hxs hnz wEval msbWeights targets htargets γ _ hρ
       round1ToR depth rows opened D hD
     have h := exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J_m23 hSb hN fs hxs hnz wEval
       msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
     exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩,
   by
     intro _ _ _ _ _ _ _ _ _ _ hSb hN fs _ hxs hnz _ hmsb msbWeights γ _ hρ
       round1ToR depth rows opened D hD
     have h := exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23 hSb hN fs hxs hnz hmsb msbWeights
       γ hρ round1ToR depth rows opened D hD
     exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩,
   by
     intro _ _ _ _ _ _ _ _ _ _ hSb hN fs _ hxs hnz wEval msbWeights targets htargets γ _ hρ
       round1ToR depth rows opened D hD
     have h := exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25_m23 hSb hN fs hxs hnz wEval
       msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
     exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩,
   Ep1ProfileSpec.ep1Profile_all_meet_128pq .zkWhir⟩

/-! ## 5. Parametric Historical Protocol `v6` (`Fp^3 + BLAKE3`) Closed EP-1 Soundness Theorem -/

/-- Profile-indexed terminal soundness + legacy `v6` HVZK conclusion for
`verifyEp1ClaimTiling2_profile_closed_ep1` (historical/retired Protocol `v6` `Fp^3 + BLAKE3`):
- Transparent key-pinned profiles (`fastLb5`, `compact`, `balanced`): 124-bit classical ROM
  soundness (`TerminalOuterSoundBits124`);
- Hiding key-pinned profile (`zk`): 123.7-bit classical ROM soundness
  (`TerminalOuterZkSoundBits123_7`) paired with `V6Fp3RomHvzkLegacyBundle` (the historical `v6`
  `Fp^3 + Salt32` HVZK matching `OuterCompact`, NOT mislabeled as `v7-zk`). -/
def Ep1ProfileTerminalConclusion (p : Ep1Mode03Profile)
    (vkBytes claimsBytes compactBytes : ByteArray) : Prop :=
  match p with
  | .zk =>
      TerminalOuterZkSoundBits123_7 p.tiling2PresetName vkBytes claimsBytes compactBytes ∧
      V6Fp3RomHvzkLegacyBundle
  | .fast | .fastLb5 | .compact | .balanced =>
      TerminalOuterSoundBits124 p.tiling2PresetName vkBytes claimsBytes compactBytes

/-- **Parametric Historical Protocol `v6` (`Fp^3 + BLAKE3`) Key-Pinned Mode `0x03` Closed EP-1
Soundness Theorem (`verifyEp1ClaimTiling2_profile_closed_ep1`):**
for EVERY `p : Ep1Mode03Profile` and EVERY frame `bs : ByteArray` accepted by
`verifyEp1ClaimTiling2Profile p bs = true` (which explicitly rejects unpinned `.fast` fail-closed!):
1. `bs` decodes to `(vkBytes, claimBytes, compactBytes)`;
2. **Non-vacuous outer VK digest pinning:** `∃ wantVk, p.pinnedVkDigest? = some wantVk ∧
   Blake3.hash vkBytes = wantVk`;
3. `ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes)` and
   `outerClaimOkTiling2Checked` holds against `pinnedAggrCVkDigest` and `ep1Tiling2HopPins`;
4. `outerAcceptsStrict p.isZk p.tiling2PresetName` accepts `vkBytes`, `ep1Tiling2OuterClaims claimBytes`,
   and `compactBytes`;
5. `Ep1ProfileTerminalConclusion p` holds (historical `v6` 124-bit classical ROM soundness for
   transparent profiles; historical `v6` 123.7-bit soundness + `V6Fp3RomHvzkLegacyBundle` for `.zk`).

Note: this theorem covers the **retired Protocol `v6` (`Fp^3 + BLAKE3`)** compact verifier and
intentionally does NOT tack on unrelated Protocol `v7` `meets128BitPq` assertions. -/
theorem verifyEp1ClaimTiling2_profile_closed_ep1
    (p : Ep1Mode03Profile) (bs : ByteArray)
    (h : verifyEp1ClaimTiling2Profile p bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      (∃ wantVk, p.pinnedVkDigest? = some wantVk ∧ Blake3.hash vkBytes = wantVk) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      outerAcceptsStrict p.isZk p.tiling2PresetName
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      Ep1ProfileTerminalConclusion p vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  cases p with
  | fast =>
    simp [verifyEp1ClaimTiling2Profile] at h
  | fastLb5 =>
    unfold verifyEp1ClaimTiling2Profile verifyEp1ClaimTiling2FastLb5Compiled at h
    cases hdec : decodeEp1Frame bs with
    | none => simp [hdec] at h
    | some triple =>
      rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
      simp only [hdec] at h
      rw [digestBeq_eq, blake3KeyDigest32_eq, ep1Tiling2OuterClaims32_eq,
        verifyCompactFastLb532Strict_eq] at h
      cases hpin : (Blake3.hash vkBytes == pinnedTiling2FastLb5VkDigest) with
      | false => simp [hpin] at h
      | true =>
        simp only [hpin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hdig : Blake3.hash vkBytes = pinnedTiling2FastLb5VkDigest := beq_iff_eq.mp hpin
        refine ⟨vkBytes, claimBytes, compactBytes, rfl,
          ⟨pinnedTiling2FastLb5VkDigest, rfl, hdig⟩,
          ?_, ep1Tiling2OuterClaims_ok claimBytes,
          h, terminalOuterSoundBits124_of_accepts h⟩
        rw [← ep1Tiling2OuterClaims32_eq]; exact ep1Tiling2OuterClaims?_eq_some claimBytes
  | compact =>
    obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, hsound⟩ :=
      verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1 bs h
    exact ⟨vkBytes, claimBytes, compactBytes, hdec,
      ⟨pinnedTiling2CompactVkDigest, rfl, hdig⟩,
      hcl, ep1Tiling2OuterClaims_ok claimBytes, hacc, hsound⟩
  | balanced =>
    obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, hsound⟩ :=
      verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1 bs h
    exact ⟨vkBytes, claimBytes, compactBytes, hdec,
      ⟨pinnedTiling2BalancedVkDigest, rfl, hdig⟩,
      hcl, ep1Tiling2OuterClaims_ok claimBytes, hacc, hsound⟩
  | zk =>
    change verifyEp1ClaimTiling2ZkCompiled bs = true at h
    rw [verifyEp1ClaimTiling2ZkCompiled_eq] at h
    obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, hsound⟩ :=
      verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1 bs h
    exact ⟨vkBytes, claimBytes, compactBytes, hdec,
      ⟨pinnedTiling2ZkCompactVkDigest, rfl, hdig⟩,
      hcl, ep1Tiling2OuterClaims_ok claimBytes, hacc,
      ⟨hsound, v6Fp3RomHvzkLegacyBundle_holds⟩⟩

/-! ## 6. Negative Controls & Pin Isolation -/

/-- Unpinned profiles (`pinnedVkDigest? = none`, specifically `.fast`) are unconditionally
rejected fail-closed by `verifyEp1ClaimTiling2Profile` (never vacuously accepted). -/
theorem verifyEp1ClaimTiling2Profile_rejects_unpinned (p : Ep1Mode03Profile)
    (hnone : p.pinnedVkDigest? = none) (bs : ByteArray) :
    verifyEp1ClaimTiling2Profile p bs = false := by
  cases p with
  | fast => rfl
  | fastLb5 | compact | balanced | zk => simp [Ep1Mode03Profile.pinnedVkDigest?] at hnone

/-- Explicit negative control: `.fast` (which has no committed 4-hop `lb = 4` VK pin in
`tools/ep1-tiling2/manifest.json`) is unconditionally rejected by `verifyEp1ClaimTiling2Profile`. -/
theorem verifyEp1ClaimTiling2Profile_rejects_fast (bs : ByteArray) :
    verifyEp1ClaimTiling2Profile .fast bs = false := rfl

/-- Malformed frames are unconditionally rejected across all Mode `0x03` profiles. -/
theorem verifyEp1ClaimTiling2Profile_rejects_malformed (p : Ep1Mode03Profile) {bs : ByteArray}
    (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimTiling2Profile p bs = false := by
  cases p with
  | fast => rfl
  | fastLb5 => simp [verifyEp1ClaimTiling2Profile, verifyEp1ClaimTiling2FastLb5Compiled, hdec]
  | compact => exact verifyEp1ClaimTiling2CompactPinned_rejects_malformed hdec
  | balanced => exact verifyEp1ClaimTiling2BalancedPinned_rejects_malformed hdec
  | zk => simp [verifyEp1ClaimTiling2Profile, verifyEp1ClaimTiling2ZkCompiled, hdec]

/-- Wrong outer VK digest is unconditionally rejected on every key-pinned Mode `0x03` profile. -/
theorem verifyEp1ClaimTiling2Profile_rejects_wrong_vk (p : Ep1Mode03Profile) {wantVk : Digest}
    (hpin : p.pinnedVkDigest? = some wantVk)
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ wantVk) :
    verifyEp1ClaimTiling2Profile p bs = false := by
  by_cases hacc : verifyEp1ClaimTiling2Profile p bs = true
  · exfalso
    obtain ⟨vk', cl', cp', hdec', ⟨wantVk', hpin', hvk⟩, -⟩ :=
      verifyEp1ClaimTiling2_profile_closed_ep1 p bs hacc
    rw [hdec] at hdec'
    injection hdec' with hpair
    cases hpair
    rw [hpin] at hpin'
    injection hpin' with hw
    exact hne (hvk.trans hw.symm)
  · exact Bool.eq_false_iff.mpr hacc

/-- All 4 key-pinned 4-hop Mode `0x03` outer VK digests (`fastLb5`, `compact`, `balanced`, `zk`)
are pairwise distinct, preventing cross-profile replay. -/
theorem pinnedMode03VkDigests_distinct :
    pinnedTiling2FastLb5VkDigest ≠ pinnedTiling2CompactVkDigest ∧
    pinnedTiling2FastLb5VkDigest ≠ pinnedTiling2BalancedVkDigest ∧
    pinnedTiling2FastLb5VkDigest ≠ pinnedTiling2ZkCompactVkDigest ∧
    pinnedTiling2CompactVkDigest ≠ pinnedTiling2BalancedVkDigest ∧
    pinnedTiling2CompactVkDigest ≠ pinnedTiling2ZkCompactVkDigest ∧
    pinnedTiling2BalancedVkDigest ≠ pinnedTiling2ZkCompactVkDigest := by
  decide

/-! ## 7. Pinned-VK-Discharged Historical Protocol `v6` (`Fp^3 + BLAKE3`) 4-Hop Soundness (Only `hT` + `hRoot` Remain) -/

/-- **Pinned-VK-discharged historical Protocol `v6` (`Fp^3 + BLAKE3`) 124-bit classical ROM
soundness of `verifyEp1ClaimTiling2FastLb5Compiled`** (`R28`):
discharges `outerKeyCheckPinnedVk "fast-lb5"`, `decodeKey`, `toSystem`, and `Blake3.hash`
in-kernel on the committed `tools/ep1-tiling2/outer-stark-fast-lb5.vk` bytes, leaving ONLY
`(T, hT, hRoot)` and the BLAKE3 collision disjunct. -/
theorem verifyEp1ClaimTiling2FastLb5Compiled_sound_pinnedVk_discharged
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2FastLb5Compiled bs = true)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2FastLb5Sys T = true)
    (hRoot : pinnedTiling2FastLb5Key.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2FastLb5Sys T]) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      ((vkBytes = pinnedTiling2FastLb5VkBytes ∧
        ∃ P, outerProfileStrict false "fast-lb5" = some P ∧
          P.verifyCompactSingleBytes pinnedTiling2FastLb5VkBytes
            (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P pinnedTiling2FastLb5VkBytes
            pinnedTiling2FastLb5Key pinnedTiling2FastLb5Sys T) ∨
        (vkBytes ≠ pinnedTiling2FastLb5VkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2FastLb5VkBytes)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, ⟨wantVk, hpin, hdig⟩, hcl, hclOk, hacc, -⟩ :=
    verifyEp1ClaimTiling2_profile_closed_ep1 .fastLb5 bs h
  simp only [Ep1Mode03Profile.pinnedVkDigest?, Option.some.injEq] at hpin
  subst hpin
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hcl, hclOk,
    outerVerify_strict_sound_pinnedTiling2FastLb5_discharged hacc hdig T hT hRoot⟩

/-- **Pinned-VK-discharged historical Protocol `v6` (`Fp^3 + BLAKE3`) 123.7-bit classical ROM
soundness + legacy `v6` `Fp^3 + Salt32` HVZK of `verifyEp1ClaimTiling2ZkCompiled`** (`R30`):
discharges `outerZkKeyCheckPinnedVk "compact-lb5"`, `decodeZkKey`, `toSystem`, and `Blake3.hash`
in-kernel on the committed `tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk` bytes, leaving ONLY
`(T, hT, hRoot)` and the BLAKE3 collision disjunct. (Genuine Protocol `v7-zk` `Fp^5 + Salt64`
& Option D2 WHIR-ZK ROM HVZK is proved separately in `v7ZkRomHvzkGuarantee_holds`.) -/
theorem verifyEp1ClaimTiling2ZkCompiled_sound_pinnedVk_discharged
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkCompiled bs = true)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk pinnedTiling2ZkCompactSys T = true)
    (hRoot : pinnedTiling2ZkCompactKey.key.preprocessedCommit =
      some #[KeygenZk.fixedRootZk pinnedTiling2ZkCompactSys T]) :
    V6Fp3RomHvzkLegacyBundle ∧
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      ((vkBytes = pinnedTiling2ZkCompactVkBytes ∧
        ∃ P, outerProfileStrict true "compact-lb5" = some P ∧
          P.verifyCompactZkBytes pinnedTiling2ZkCompactVkBytes
            (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P pinnedTiling2ZkCompactVkBytes
            pinnedTiling2ZkCompactKey pinnedTiling2ZkCompactSys T) ∨
        (vkBytes ≠ pinnedTiling2ZkCompactVkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2ZkCompactVkBytes)) := by
  rw [verifyEp1ClaimTiling2ZkCompiled_eq] at h
  exact ⟨v6Fp3RomHvzkLegacyBundle_holds,
    verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_pinnedVk_discharged bs h T hT hRoot⟩

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyCompactFast32Strict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactFast32Strict_eq

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyCompactFastLb532Strict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactFastLb532Strict_eq

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2ZkCompiled_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkCompiled_eq

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.v6Fp3RomHvzkLegacyBundle_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v6Fp3RomHvzkLegacyBundle_holds

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7ZkRomHvzkGuarantee_holds

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2_profile_closed_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2_profile_closed_ep1

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2Profile_rejects_unpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2Profile_rejects_unpinned

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2Profile_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2Profile_rejects_wrong_vk

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2FastLb5Compiled_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2FastLb5Compiled_sound_pinnedVk_discharged

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2ZkCompiled_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkCompiled_sound_pinnedVk_discharged

end Ix.Cert.MultiStark.OuterZkCompiled
