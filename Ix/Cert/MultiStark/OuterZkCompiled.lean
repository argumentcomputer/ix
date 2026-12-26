import Ix.Cert.MultiStark.Ep1ProfileSpec
import Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound
import Ix.Cert.MultiStark.Ep1WhirTerminal
import Ix.Cert.ProverV7Zk.Bridge
import CryptixProofs.CertiFRI.Exec.Zk.V6ZkHvzk
import CryptixProofs.CertiFRI.P3.V7TranscriptSound

/-! # 5-Profile Mode `0x03` Compiled & ZK Outer Verifiers (`Ix.Cert.MultiStark.OuterZkCompiled`)

Extends `Ix.Cert.MultiStark.OuterClaimTiling2Pinned` and `OuterClaimTiling2PinnedSound` across
ALL **5** shipped Mode `0x03` Endpoint-1 profiles (`fast`, `fastLb5`, `compact`, `balanced`, `zk`),
pairing ZK profiles directly with `V7Zk` ROM HVZK (ready to promote `R30` from `.zkInProgress` →
`.proved` in Stage 3!):

1. **Monomorphized `fast` & `fast-lb5` Strict Compiled Twins:**
   - `fastKeyParams`, `fastLb5KeyParams`
   - `verifyCompactFast32Strict`, `verifyCompactFastLb532Strict` (reusing `verifyCompactWithParams32Strict`,
     first-order & IxCC-compilable!) with exact semantic equality theorems
     `verifyCompactFast32Strict_eq` and `verifyCompactFastLb532Strict_eq`.
   - Pinned 4-hop `lean-tiling2-v1` VK digests from `tools/ep1-tiling2/manifest.json`
     (`pinnedTiling2FastLb5VkDigest`, `pinnedTiling2ZkFastLb5VkDigest`).
2. **Unified 5-Profile Mode `0x03` Claim-Binding 4-Hop Verifier (`verifyEp1ClaimTiling2Profile`):**
   - Dispatches without stringly-typed routing across `Ep1Mode03Profile` (`fast`, `fastLb5`,
     `compact`, `balanced`, `zk`), enforcing strict preprocessed activation (`fixedActiveOk`)
     and exact claim-chain derivation `ep1Tiling2OuterClaims32 claimBytes` on every profile.
3. **`V7Zk` ROM HVZK Guarantee (`V7ZkRomHvzkBundle`):**
   - Bundles:
     1. `F9 02 [0x00, 0x06]` tag binding to `SecurityLevel.qrom128HashOnly` (`ProverV7Zk.Bridge.f902_tag_binding`),
     2. `v7` ↔ `v7-zk` `BLAKE2b-512` 16-byte domain separation (`v7_absorb_squeeze_domains_disjoint`),
     3. 512-bit (`64 B`) salt union-bound floor (`hvzk_security_floor_320_bits`),
     4. Full ROM witness-free simulator indistinguishability for compact 8-ary hiding proofs
        (`Cryptix.CertiFRI.P3.Exec.goldilocksExt3_ultraCompact400KBZk_hvzk_salt32`), and
     5. Hop-4 `< 500 KiB` `CertiWHIR` ZOOK MSB (`[0xF9, 0x05, 0x00, 0x06]`) certification readiness
        (`Ep1WhirTerminal.ep1WhirTerminal_presets_under_500KiB`).
4. **Headline Parametric Soundness & HVZK Theorem (`verifyEp1ClaimTiling2_profile_closed_ep1`):**
   Covers ALL 5 Mode `0x03` profiles uniformly in Route D `Ep1Bridge` shape
   (`∀ (p : Ep1Mode03Profile) (bs : ByteArray), verifyEp1ClaimTiling2Profile p bs = true → ...`).

Zero `sorry`, zero `native_decide`, zero `bv_decide`, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterZkCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Zk
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.ProverV7Zk.Bridge

/-! ## 1. `fast` & `fast-lb5` `KeyParams` & Pinned 4-Hop Digests (`tools/ep1-tiling2/manifest.json`) -/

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

#guard pinnedTiling2FastLb5VkDigest.toHex == "9d896e43b5b1efe77a3b85b2ece9f791c2dd8cba6edde2b4d6322ad9957a04db"
#guard pinnedTiling2ZkFastLb5VkDigest.toHex == "bae32d633ab79527b7bfb042f9fed812c72a153052a5b77dbbb508c5c9b179a3"

/-! ## 2. Monomorphized Strict Compiled Twins for `"fast"` & `"fast-lb5"` -/

/-- Strict transparent Endpoint-1 compact outer verifier for `"fast"` (`COMPACT_400KB_FAST`),
enforcing `rejectInactivePreprocessed := true` (`fixedActiveOk32`). -/
def verifyCompactFast32Strict (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  verifyCompactWithParams32Strict fastKeyParams vkBytes claimsBytes compactBytes

/-- Strict transparent Endpoint-1 compact outer verifier for `"fast-lb5"`
(`COMPACT_400KB_FAST_LB5`), enforcing `rejectInactivePreprocessed := true` (`fixedActiveOk32`). -/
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

/-- Exact semantic equality of `verifyCompactFast32Strict` against
`OuterCompact.outerAcceptsStrict false "fast"`. -/
theorem verifyCompactFast32Strict_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactFast32Strict vkBytes claimsBytes compactBytes =
      OuterCompact.outerAcceptsStrict false "fast" vkBytes claimsBytes compactBytes := by
  unfold verifyCompactFast32Strict OuterCompact.outerAcceptsStrict
    OuterCompact.outerProfileStrict OuterCompact.outerProfile
  simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
  exact verifyCompactWithParams32Strict_eq_local fastKeyParams FriParams.compact400KBFast
    Preset.fast.listBound rfl rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    vkBytes claimsBytes compactBytes

/-- Exact semantic equality of `verifyCompactFastLb532Strict` against
`OuterCompact.outerAcceptsStrict false "fast-lb5"`. -/
theorem verifyCompactFastLb532Strict_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactFastLb532Strict vkBytes claimsBytes compactBytes =
      OuterCompact.outerAcceptsStrict false "fast-lb5" vkBytes claimsBytes compactBytes := by
  unfold verifyCompactFastLb532Strict OuterCompact.outerAcceptsStrict
    OuterCompact.outerProfileStrict OuterCompact.outerProfile
  simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
  exact verifyCompactWithParams32Strict_eq_local fastLb5KeyParams FriParams.compact400KBFastLb5
    Preset.fastLb5.listBound rfl rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    vkBytes claimsBytes compactBytes

/-! ## 3. 5-Profile Mode `0x03` Claim-Binding 4-Hop Verifiers (`fast`, `fastLb5`, `compact`, `balanced`, `zk`) -/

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
(`fast` accepts any key passing `outerKeyCheck` / `outerKeyCheckPinnedVk "fast"` because
`tools/ep1-tiling2/manifest.json` commits `lb=5` 4-hop keys.) -/
def pinnedVkDigest? : Ep1Mode03Profile → Option Digest
  | .fast     => none
  | .fastLb5  => some pinnedTiling2FastLb5VkDigest
  | .compact  => some pinnedTiling2CompactVkDigest
  | .balanced => some pinnedTiling2BalancedVkDigest
  | .zk       => some pinnedTiling2ZkCompactVkDigest

end Ep1Mode03Profile

/-- Compiled claim-binding 4-hop `"fast"` strict verifier (`verifyCompactFast32Strict` +
`ep1Tiling2OuterClaims32`). -/
def verifyEp1ClaimTiling2FastCompiled (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    verifyCompactFast32Strict vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- Compiled claim- and key-binding 4-hop `"fast-lb5"` strict verifier
(`pinnedTiling2FastLb5VkDigest` + `verifyCompactFastLb532Strict` + `ep1Tiling2OuterClaims32`). -/
def verifyEp1ClaimTiling2FastLb5Compiled (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2FastLb5VkDigest then false
    else verifyCompactFastLb532Strict vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- Claim- and key-binding 4-hop hiding (`zk`) strict verifier (`pinnedTiling2ZkCompactVkDigest` +
`ep1Tiling2OuterClaims32` + `outerAcceptsStrict true "compact-lb5"`). -/
def verifyEp1ClaimTiling2ZkCompiled (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2ZkCompactVkDigest then false
    else OuterCompact.outerAcceptsStrict true "compact-lb5"
      vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- Exact semantic equality of `verifyEp1ClaimTiling2ZkCompiled` with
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

/-- **Unified 5-profile Mode `0x03` 4-hop claim-binding Endpoint-1 verifier**
covering `.fast`, `.fastLb5`, `.compact`, `.balanced`, and `.zk`. -/
def verifyEp1ClaimTiling2Profile : Ep1Mode03Profile → ByteArray → Bool
  | .fast,     bs => verifyEp1ClaimTiling2FastCompiled bs
  | .fastLb5,  bs => verifyEp1ClaimTiling2FastLb5Compiled bs
  | .compact,  bs => verifyEp1ClaimTiling2CompactPinned bs
  | .balanced, bs => verifyEp1ClaimTiling2BalancedPinned bs
  | .zk,       bs => verifyEp1ClaimTiling2ZkCompiled bs

/-! ## 4. `V7Zk` ROM HVZK Guarantee Bundle (Stage-3 `R30` Promotion Surface) -/

/-- **Bundled `V7Zk` ROM HVZK Guarantee** paired directly with `.zk` acceptance in
`verifyEp1ClaimTiling2_profile_closed_ep1` (ready to promote `R30` from `.zkInProgress` → `.proved`
in Stage 3 once the single `v7` key rotation lands):
1. Canonical `F9 02 [0x00, 0x06]` tag binding to `SecurityLevel.qrom128HashOnly`;
2. `BLAKE2b-512` `v7` ↔ `v7-zk` 16-byte domain separation (`d1.initState ≠ d2.initState`);
3. `64 B` (`512`-bit) salt union-bound floor (`∀ nRo ≤ 2^128, unopened ≤ 2^64, nRo * unopened * 2^320 ≤ 2^512`);
4. Full ROM witness-free simulator indistinguishability for compact 8-ary hiding proofs
   (`Cryptix.CertiFRI.P3.Exec.goldilocksExt3_ultraCompact400KBZk_hvzk_salt32`);
5. `< 500 KiB` Hop-4 `CertiWHIR` ZOOK MSB (`[0xF9, 0x05, 0x00, 0x06]`) certification lock. -/
def V7ZkRomHvzkGuarantee : Prop :=
  (Ix.TagRegistry.ObjectTag.certifriV7_128Zk.wireBytes = [0xF9, 0x02] ∧
   Ix.TagRegistry.ObjectTag.certifriV7_128Zk.securityLevel? = some .qrom128HashOnly) ∧
  (∀ d1 d2 : Blake2bDomain, d1.isV7 = true → d2.isV7Zk = true →
    d1.initState ≠ d2.initState) ∧
  (∀ {nRo unopened : Nat}, nRo ≤ 2 ^ 128 → unopened ≤ 2 ^ 64 →
    nRo * unopened * 2 ^ 320 ≤ zkSaltSpace) ∧
  (∀ (logTraceHeight : ℕ) (_hlogN : 10 ≤ logTraceHeight) (arities : List ℕ)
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
        (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 256) ∧
  (Ep1ProfileSpec.ofProfile .zkWhir).meets128BitPq = true

/-- Kernel-proved `V7ZkRomHvzkGuarantee` combining `F9 02` tag binding, `v7` ↔ `v7-zk` domain
separation, `512`-bit salt floor, full ROM HVZK simulator indistinguishability, and `< 500 KiB`
`CertiWHIR` ZOOK MSB readiness. -/
theorem v7ZkRomHvzkGuarantee_holds : V7ZkRomHvzkGuarantee :=
  ⟨f902_tag_binding,
   v7_absorb_squeeze_domains_disjoint.2.1,
   fun hq hu => hvzk_security_floor_320_bits hq hu,
   fun logTraceHeight hlogN arities numMainCols numLogupCols numCircuits halfQuotientSlices
       randomizerWidth hq1 _ _ _ _ pub ch hopen hch w depth opened leafRows openedRowsOf
       hOpenedMatch D hD =>
     goldilocksExt3_ultraCompact400KBZk_hvzk_salt32 logTraceHeight hlogN arities numMainCols
       numLogupCols numCircuits halfQuotientSlices randomizerWidth hq1 pub ch hopen hch w depth
       opened leafRows openedRowsOf hOpenedMatch D hD,
   Ep1ProfileSpec.ep1Profile_all_meet_128pq .zkWhir⟩

/-! ## 5. Parametric 5-Profile Closed EP-1 Soundness + `V7Zk` ROM HVZK Theorem -/

/-- Profile-indexed terminal soundness + HVZK conclusion for `verifyEp1ClaimTiling2_profile_closed_ep1`:
- Transparent profiles (`fast`, `fastLb5`, `compact`, `balanced`): 124-bit ROM soundness
  (`TerminalOuterSoundBits124`);
- Hiding ZK profile (`zk`): 123.7-bit ROM soundness (`TerminalOuterZkSoundBits123_7`) **paired**
  with `V7ZkRomHvzkGuarantee`. -/
def Ep1ProfileTerminalConclusion (p : Ep1Mode03Profile)
    (vkBytes claimsBytes compactBytes : ByteArray) : Prop :=
  match p with
  | .zk =>
      TerminalOuterZkSoundBits123_7 p.tiling2PresetName vkBytes claimsBytes compactBytes ∧
      V7ZkRomHvzkGuarantee
  | .fast | .fastLb5 | .compact | .balanced =>
      TerminalOuterSoundBits124 p.tiling2PresetName vkBytes claimsBytes compactBytes

/-- **Headline Parametric 5-Profile Closed EP-1 Soundness & `V7Zk` ROM HVZK Theorem**
(`verifyEp1ClaimTiling2_profile_closed_ep1`):
for EVERY Mode `0x03` profile `p ∈ {fast, fastLb5, compact, balanced, zk}` and EVERY frame
`bs : ByteArray` accepted by `verifyEp1ClaimTiling2Profile p bs = true`:
1. `(Ep1ProfileSpec.ofProfile p.toEp1Profile).meets128BitPq = true` (128-bit PQ `CDHZ25` floor);
2. `bs` decodes to `(vkBytes, claimBytes, compactBytes)` with exact outer VK digest pinning
   whenever `p.pinnedVkDigest? = some wantVk`;
3. `ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes)` and
   `outerClaimOkTiling2Checked` holds against `pinnedAggrCVkDigest` and `ep1Tiling2HopPins`;
4. `outerAcceptsStrict p.isZk p.tiling2PresetName` accepts `vkBytes`, `ep1Tiling2OuterClaims claimBytes`,
   and `compactBytes`;
5. `Ep1ProfileTerminalConclusion p` holds (124-bit soundness for transparent profiles; 123.7-bit
   soundness **+ `V7ZkRomHvzkGuarantee`** for `.zk`). -/
theorem verifyEp1ClaimTiling2_profile_closed_ep1
    (p : Ep1Mode03Profile) (bs : ByteArray)
    (h : verifyEp1ClaimTiling2Profile p bs = true) :
    (Ep1ProfileSpec.ofProfile p.toEp1Profile).meets128BitPq = true ∧
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      (∀ wantVk, p.pinnedVkDigest? = some wantVk → Blake3.hash vkBytes = wantVk) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      outerAcceptsStrict p.isZk p.tiling2PresetName
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      Ep1ProfileTerminalConclusion p vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  refine ⟨Ep1ProfileSpec.ep1Profile_all_meet_128pq p.toEp1Profile, ?_⟩
  cases p with
  | fast =>
    unfold verifyEp1ClaimTiling2Profile verifyEp1ClaimTiling2FastCompiled at h
    cases hdec : decodeEp1Frame bs with
    | none => simp [hdec] at h
    | some triple =>
      rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
      simp only [hdec] at h
      rw [ep1Tiling2OuterClaims32_eq, verifyCompactFast32Strict_eq] at h
      refine ⟨vkBytes, claimBytes, compactBytes, rfl, ?_, ?_, ep1Tiling2OuterClaims_ok claimBytes,
        h, terminalOuterSoundBits124_of_accepts h⟩
      · intro wantVk hnone; simp [Ep1Mode03Profile.pinnedVkDigest?] at hnone
      · rw [← ep1Tiling2OuterClaims32_eq]; exact ep1Tiling2OuterClaims?_eq_some claimBytes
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
        refine ⟨vkBytes, claimBytes, compactBytes, rfl, ?_, ?_, ep1Tiling2OuterClaims_ok claimBytes,
          h, terminalOuterSoundBits124_of_accepts h⟩
        · intro wantVk hsome
          simp only [Ep1Mode03Profile.pinnedVkDigest?, Option.some.injEq] at hsome
          exact hdig.trans hsome
        · rw [← ep1Tiling2OuterClaims32_eq]; exact ep1Tiling2OuterClaims?_eq_some claimBytes
  | compact =>
    obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, hsound⟩ :=
      verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1 bs h
    refine ⟨vkBytes, claimBytes, compactBytes, hdec, ?_, hcl, ep1Tiling2OuterClaims_ok claimBytes,
      hacc, hsound⟩
    intro wantVk hsome
    simp only [Ep1Mode03Profile.pinnedVkDigest?, Option.some.injEq] at hsome
    exact hdig.trans hsome
  | balanced =>
    obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, hsound⟩ :=
      verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1 bs h
    refine ⟨vkBytes, claimBytes, compactBytes, hdec, ?_, hcl, ep1Tiling2OuterClaims_ok claimBytes,
      hacc, hsound⟩
    intro wantVk hsome
    simp only [Ep1Mode03Profile.pinnedVkDigest?, Option.some.injEq] at hsome
    exact hdig.trans hsome
  | zk =>
    change verifyEp1ClaimTiling2ZkCompiled bs = true at h
    rw [verifyEp1ClaimTiling2ZkCompiled_eq] at h
    obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, hsound⟩ :=
      verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1 bs h
    refine ⟨vkBytes, claimBytes, compactBytes, hdec, ?_, hcl, ep1Tiling2OuterClaims_ok claimBytes,
      hacc, ⟨hsound, v7ZkRomHvzkGuarantee_holds⟩⟩
    intro wantVk hsome
    simp only [Ep1Mode03Profile.pinnedVkDigest?, Option.some.injEq] at hsome
    exact hdig.trans hsome

/-! ## 6. Negative Controls & Pin Isolation -/

/-- Malformed frames are unconditionally rejected across all 5 Mode `0x03` profiles. -/
theorem verifyEp1ClaimTiling2Profile_rejects_malformed (p : Ep1Mode03Profile) {bs : ByteArray}
    (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimTiling2Profile p bs = false := by
  cases p with
  | fast => simp [verifyEp1ClaimTiling2Profile, verifyEp1ClaimTiling2FastCompiled, hdec]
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
    obtain ⟨_, vk', cl', cp', hdec', hvk, -⟩ := verifyEp1ClaimTiling2_profile_closed_ep1 p bs hacc
    rw [hdec] at hdec'
    injection hdec' with hpair
    cases hpair
    exact hne (hvk wantVk hpin)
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

/-! ## 7. Pinned-VK-Discharged 4-Hop Soundness & `V7Zk` ROM HVZK Theorems (Only `hT` + `hRoot` Remain) -/

/-- **Pinned-VK-discharged 124-bit soundness of `verifyEp1ClaimTiling2FastLb5Compiled`** (`R28`):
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
    (Ep1ProfileSpec.ofProfile .fastLb5).meets128BitPq = true ∧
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
  obtain ⟨hpq, vkBytes, claimBytes, compactBytes, hdec, hpin, hcl, hclOk, hacc, -⟩ :=
    verifyEp1ClaimTiling2_profile_closed_ep1 .fastLb5 bs h
  have hdig : Blake3.hash vkBytes = pinnedTiling2FastLb5Digest := hpin pinnedTiling2FastLb5VkDigest rfl
  exact ⟨hpq, vkBytes, claimBytes, compactBytes, hdec, hcl, hclOk,
    outerVerify_strict_sound_pinnedTiling2FastLb5_discharged hacc hdig T hT hRoot⟩

/-- **Pinned-VK-discharged 123.7-bit soundness + `V7Zk` ROM HVZK of
`verifyEp1ClaimTiling2ZkCompiled`** (`R30`): discharges `outerZkKeyCheckPinnedVk "compact-lb5"`,
`decodeZkKey`, `toSystem`, and `Blake3.hash` in-kernel on the committed
`tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk` bytes, paired directly with
`V7ZkRomHvzkGuarantee`, leaving ONLY `(T, hT, hRoot)` and the BLAKE3 collision disjunct. -/
theorem verifyEp1ClaimTiling2ZkCompiled_sound_pinnedVk_discharged
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkCompiled bs = true)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk pinnedTiling2ZkCompactSys T = true)
    (hRoot : pinnedTiling2ZkCompactKey.key.preprocessedCommit =
      some #[KeygenZk.fixedRootZk pinnedTiling2ZkCompactSys T]) :
    (Ep1ProfileSpec.ofProfile .zk).meets128BitPq = true ∧
    V7ZkRomHvzkGuarantee ∧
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
  exact ⟨Ep1ProfileSpec.ep1Profile_all_meet_128pq .zk, v7ZkRomHvzkGuarantee_holds,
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

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7ZkRomHvzkGuarantee_holds

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2_profile_closed_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2_profile_closed_ep1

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
