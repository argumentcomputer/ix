import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.Ep1ClaimWire
import Ix.Cert.MultiStark.OuterClaimPinned
import Ix.Cert.MultiStark.OuterClaimPinnedSound
import Ix.Cert.MultiStark.OuterClaimTiling2Pinned
import Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtractAuto
import IxCCAiur.Compression.Refine.EndToEnd.SegFirstHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.MultiHopRelExtract

/-! # Claim-Binding Standalone Endpoint 1 Verifiers → Compiled-IxVM Outer Extraction
(`Refine.EndToEnd.CompiledIxVMOuterEp1Claim`)

Bridges the claim-binding, key-pinning standalone Endpoint 1 verifiers
- 1-hop transparent `"compact"` (`OuterCompiled.verifyEp1ClaimCompactPinned`) and `"balanced"`
  (`OuterCompiled.verifyEp1ClaimBalancedPinned`), and
- 4-hop `lean-tiling2-v1` transparent `"compact-lb5"`
  (`OuterCompiled.verifyEp1ClaimTiling2CompactPinned`) and `"balanced-lb5"`
  (`OuterCompiled.verifyEp1ClaimTiling2BalancedPinned`)

directly into the live-pin (`rowCap = 2^39`), `frontAutoCertified`, per-chip fused/stream-eliminated
single-final-proof recursive extraction capstones in
`Refine.EndToEnd.CompiledIxVMOuterExtractAuto` and `Refine.EndToEnd.CompiledIxVMOuterExtract`.

## Contents
1. **Strict-acceptance, profile, and key-check bridges (`Section 1`):**
   - `outerAcceptsStrict_implies_verifyCompactSingleBytesOf` and `verifyCompactSingleBytesOf_of_strict`
     (factoring `rejectInactivePreprocessed := true` via
     `OuterCompact.verifyCompactSingleBytesOf_strict_eq_and_fixedActiveOk` and
     `Profile.verifyCompactSingleBytesOf_keyedDigest`);
   - `outerKeyCheck_implies_imported_hypotheses` (extracting the `keyChecksOneShardImported` fields
     expected by `CompiledIxVMOuterExtractAuto` from `OuterCompact.outerKeyCheck`);
   - exact profile equalities for `"compact"`, `"balanced"`, `"compact-lb5"`, and `"balanced-lb5"`;
   - pure-BLAKE3 and `Aggr.allowedOfDigests` bridges for `ep1Allowed`, `ep1Statement`, and
     `ep1Statement (Ix.Claim.ser (.checkEnv ctx root asm))`.
2. **Claim-equality bridges (`Section 2`):**
   - 1-hop: `batchClaimsFp_compactSingleOf_ep1OuterClaims`, `Ep1ExtractedInnerValid`, and
     `ep1ExtractedInnerValid_of_not_outerExtractedInnerFails`, connecting
     `Ep1Claim.ep1OuterClaims claimBytes` (`ep1RecursionEntryIndex = 0`, `pinnedAggrCVkDigest`,
     `ep1Statement claimBytes`) to `OuterExtractedInnerFails` and `OuterCompactStepWitnessed`;
   - 1-hop frame-level ROM extraction bound `ep1SingleHopFrame_prob_bound_of_conclusion` (plus
     `.checkEnv` specialization) for adversaries emitting raw EP1 frames `frameOf a`;
   - 4-hop: `ep1Tiling2Pins` (`List.ofFn ep1Tiling2Pins = ep1Tiling2HopPins`), `ep1Tiling2VkDig`,
     `ep1Tiling2HopClaims` (exact intermediate hop claims with sizes `160, 160, 216, 216 < 2^35`),
     `ep1Tiling2OuterClaims_liveClaimHolds_mixed` / `_single` (discharging
     `ShippedFinalOnlyLiveClaimHolds`), and `ep1Tiling2_4hop_extract_transparent_final_of_leaf`
     (exposing `outerTransparentImportedSpec` directly for the terminal hop).
3. **1-hop EP1 claim extraction corollaries (`Section 3`):**
   - Universe-polymorphic corollaries for `"compact"` and `"balanced"` (`vset_no_False` and
     `sharded_topoOrdered`) delegating directly to `CompiledIxVMOuterExtractAuto`;
   - Route-D `Ep1Bridge`-shaped theorems (`∀ (bs : ByteArray), verifyEp1Claim...Pinned bs = true → P`,
     zero universe parameters, zero preceding binders).
4. **4-hop tiling2 EP1 claim extraction corollaries (`Section 4`):**
   - Universe-polymorphic corollaries for `"compact-lb5"` and `"balanced-lb5"` (`vset_no_False` and
     `sharded_topoOrdered`) delegating directly to `CompiledIxVMOuterExtractAuto` and pairing them
     with the transparent-`specFinal` strict-frame probability bound;
   - Route-D `Ep1Bridge`-shaped theorems (`∀ (bs : ByteArray), verifyEp1ClaimTiling2...Pinned bs = true → P`).
5. **Negative controls and boundary theorems (`Section 5`):**
   - `ep1OuterClaims_eq_implies_eq_or_blake3_collision` and `ep1OuterClaims_ne_of_ne_no_collision`;
   - `ep1Tiling2OuterClaims_eq_implies_eq_or_blake3_collision`;
   - unpinned-key rejection wrappers for all four entry points;
   - `#guard_msgs in #print axioms` fences strictly within `[propext, Classical.choice, Quot.sound]`.

## Explicit Trust Boundary & `lb = 5` / `MultiHopExtractConclusion` Notes
- **`ChildKnowledgeAfter` remains explicit** inside both `SingleHopTransparentExtractConclusion` /
  `Ep1SingleHopFrameExtractBound` and `MultiHopExtractConclusion` /
  `Ep1Tiling2FrameExtractBound` until wired onto a relativized-ROM recursive extraction engine.
- **Concrete oracle vs. ROM oracle:** `verifyEp1Claim*Pinned` executes `outerAcceptsStrict` against
  the concrete `Cryptix.CertiFRI.P3.keyedDigest` (plain/keyed BLAKE3). The frame-acceptance theorems hold
  unconditionally for that executed verifier; the probability bounds bind the oracle-parametric
  verifier `verifyCompactSingleBytesOf G` at any oracle `G` agreeing with the ROM log `l` (which
  recovers `outerAcceptsStrict` at `G = keyedDigest` via `outerAcceptsStrict_implies_verifyCompactSingleBytesOf`).
- **4-hop `lb = 5` (`"compact-lb5"` / `"balanced-lb5"`) support:** `OuterCompact.outerProfile false`,
  `OuterCompact.outerProfileStrict false`, `OuterCompact.outerPreset`,
  `OuterCompact.outerPreset_cases`, `OuterTiling2Sound.outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124`,
  `OuterTiling2Sound.outerVerify_tiling2Single_obs_sound_bits_124`, `ShippedNarrowHop`, and
  `shippedNarrowHop_toExtractPackage` all support `"compact-lb5"` (`.ultraZkLb5`) and
  `"balanced-lb5"` (`.balancedLb5`) directly.
- **`MultiHopExtractConclusion` `specFinal` opacity & deployed 4-hop shape alignment:**
  `CompiledIxVMOuterExtract.MultiHopExtractConclusion` existentially quantifies `specFinal` and
  exports only `setupQ_eq`, `verifyQ_eq`, and `stmt_eq` (not `specFinal.OuterAccepts`,
  `specFinal.vkBytesO`, or `specFinal.setupO`). Consequently, the legacy 4-hop corollaries below
  retain the exact `MultiHopExtractConclusion` from `CompiledIxVMOuterExtractAuto` (over
  `Fin 4 → ShippedNarrowHop`, `stage1Pinning = false`) and pair it with
  `Ep1Tiling2FrameExtractBound`, while the deployed-shape 4-hop model (`DeployedTiling2MidHops`,
  `DeployedTiling2TerminalAligned`, `ep1Tiling2DeployedShapeMatches`,
  `Ep1Tiling2DeployedFrameExtractBound`, `Ep1Tiling2DeployedCombinedConclusion`) matches
  `tools/ep1-tiling2/outer-meta.json` directly: wide `CompressWrap` hop 1 (`ShippedSegPinnedHop`,
  `SegOuterLink`, `stage1Pinning = true`, `tiling2_claim_shape = null`, channel `1`,
  `entry_fn_index = 0`) + chunked `FixedHop` hops 2–3 (`ShippedMixedStrictPinnedHop`,
  `stage1Pinning = true`, `shard_width = 12`, channels `2^34 + 1`, `2^35 + 1`) + width-20
  transparent terminal `FixedHop` hop 4 (`stage1Pinning = false`, `"compact-lb5"` /
  `"balanced-lb5"`), discharging `PinnedMultiHopExtractedChainValid` with zero `stage1Pinning`
  mismatch on hops 1–3. Structural hypotheses (`OuterLink`, `SegOuterLink`, `OuterTiling2*Link`,
  fixed-root commitments, `InnerAggrKeyBound`, `frontAutoCertified`, `linkTypedWithEnv`,
  `buildFromExportPerChip`, `ep1Allowed` key-digest equalities, and `Ep1Tiling2TerminalRootSpec`)
  stay completely explicit.
- **Inner aggregation-root semantics:** `Ep1ExtractedInnerValid` and `MultiHopExtractedChainValid`
  extract `rootInner = (encodeKey kA, ep1Statement claimBytes, pb)` with an active
  `preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf (ep1Statement claimBytes))` witness and
  `¬ InnerFails` on the depth-`d` tree (up to target-scoped BLAKE3 second-preimage collisions).
  Linking that `ix_aggr` execution further to `verifyAggregateRoot = 1`, claim decoding, and
  `ClaimPolicy` checks on `claimBytes` stays outside these standalone-verifier theorems.

Zero section `variable`s, `set_option autoImplicit false`, zero `sorry`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, zero warnings. -/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterEp1Claim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.Encoding (keyedDigest)
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.ByteFaithful
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement
  (packDigest8V05 addressV05_blake3Pure_size packDigest8V05_inj)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontAutoCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B IxVMCompiledConclusion)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.Outer (OuterMirrorLenientHolds)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops)
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
open Refine.EndToEnd.CompiledIxVMOuterExtract
open Refine.EndToEnd.CompiledIxVMOuterExtractAuto
open Refine.EndToEnd.SegFirstHopE2E (CompressWrapSegPinnedHop ShippedSegPinnedHop)
open Refine.EndToEnd.MultiHopRelExtract
  (MidHopPinnedSpec PinnedMidKeysBindPins PinnedMultiHopExtractedChainValid
   PinnedMultiHopExtractedFails not_pinnedMultiHopExtractedFails_of_valid)

universe u

/-! ## Section 1: Strict-Acceptance, Profile, Key-Check, and Pure-BLAKE3 Bridges -/

/-- Transparent 1-hop Endpoint 1 `"compact"` outer FRI profile (`ULTRA_COMPACT_400KB_ZK`). -/
abbrev ep1CompactProfile : Profile :=
  { fri := FriParams.ultraCompact400KBZk
    bounds := outerBounds
    listSize := Preset.ultraZk.listBound
    zk := false }

/-- Transparent 1-hop Endpoint 1 `"balanced"` outer FRI profile (`COMPACT_400KB_BALANCED`). -/
abbrev ep1BalancedProfile : Profile :=
  { fri := FriParams.compact400KBBalanced
    bounds := outerBounds
    listSize := Preset.balanced.listBound
    zk := false }

/-- Transparent 4-hop Endpoint 1 `"compact-lb5"` outer FRI profile (blowup `32`). -/
abbrev ep1CompactLb5Profile : Profile :=
  { fri := FriParams.ultraCompact400KBZkLb5
    bounds := outerBounds
    listSize := Preset.ultraZkLb5.listBound
    zk := false }

/-- Strict (`rejectInactivePreprocessed := true`) `"compact-lb5"` outer FRI profile. -/
abbrev ep1CompactLb5ProfileStrict : Profile :=
  { ep1CompactLb5Profile with rejectInactivePreprocessed := true }

/-- Transparent 4-hop Endpoint 1 `"balanced-lb5"` outer FRI profile (blowup `32`). -/
abbrev ep1BalancedLb5Profile : Profile :=
  { fri := FriParams.compact400KBBalancedLb5
    bounds := outerBounds
    listSize := Preset.balancedLb5.listBound
    zk := false }

/-- Strict (`rejectInactivePreprocessed := true`) `"balanced-lb5"` outer FRI profile. -/
abbrev ep1BalancedLb5ProfileStrict : Profile :=
  { ep1BalancedLb5Profile with rejectInactivePreprocessed := true }

theorem outerProfile_compact : outerProfile false "compact" = some ep1CompactProfile := rfl
theorem outerPreset_compact : outerPreset "compact" = some .ultraZk := rfl
theorem outerProfile_balanced : outerProfile false "balanced" = some ep1BalancedProfile := rfl
theorem outerPreset_balanced : outerPreset "balanced" = some .balanced := rfl
theorem outerProfile_compactLb5 :
    outerProfile false "compact-lb5" = some ep1CompactLb5Profile := rfl
theorem outerProfileStrict_compactLb5 :
    outerProfileStrict false "compact-lb5" = some ep1CompactLb5ProfileStrict := rfl
theorem outerPreset_compactLb5 : outerPreset "compact-lb5" = some .ultraZkLb5 := rfl
theorem outerProfile_balancedLb5 :
    outerProfile false "balanced-lb5" = some ep1BalancedLb5Profile := rfl
theorem outerProfileStrict_balancedLb5 :
    outerProfileStrict false "balanced-lb5" = some ep1BalancedLb5ProfileStrict := rfl
theorem outerPreset_balancedLb5 : outerPreset "balanced-lb5" = some .balancedLb5 := rfl

/-- Setting `rejectInactivePreprocessed := true` implies both non-strict
`Profile.verifyCompactSingleBytesOf G` and `outerFixedActiveOk` at every oracle `G`. -/
theorem verifyCompactSingleBytesOf_of_strict
    {Pf : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (hStrict : ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf
      G vkBytes claimsBytes compactBytes = true) :
    Pf.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes = true ∧
    outerFixedActiveOk vkBytes compactBytes = true := by
  rw [verifyCompactSingleBytesOf_strict_eq_and_fixedActiveOk, Bool.and_eq_true] at hStrict
  exact hStrict

/-- **Strict-acceptance bridge:** `outerAcceptsStrict false profile` implies both non-strict and
strict `Profile.verifyCompactSingleBytesOf keyedDigest` as well as `outerFixedActiveOk`, via
`OuterCompact.verifyCompactSingleBytesOf_strict_eq_and_fixedActiveOk`. -/
theorem outerAcceptsStrict_implies_verifyCompactSingleBytesOf
    {profile : String} {Pf : Profile} {vkBytes claimsBytes compactBytes : ByteArray}
    (hP : outerProfile false profile = some Pf)
    (hAcc : outerAcceptsStrict false profile vkBytes claimsBytes compactBytes = true) :
    Pf.verifyCompactSingleBytesOf keyedDigest vkBytes claimsBytes compactBytes = true ∧
    ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf
      keyedDigest vkBytes claimsBytes compactBytes = true ∧
    outerFixedActiveOk vkBytes compactBytes = true := by
  unfold outerAcceptsStrict outerProfileStrict at hAcc
  simp only [hP, Option.map_some, Bool.false_eq_true, ↓reduceIte] at hAcc
  rw [← Profile.verifyCompactSingleBytesOf_keyedDigest] at hAcc
  obtain ⟨hPlain, hAct⟩ := verifyCompactSingleBytesOf_of_strict hAcc
  exact ⟨hPlain, hAcc, hAct⟩

/-- Strict transparent acceptance lifts to an oracle-parametric acceptance witness against any ROM
log `l` consistent with `keyedDigest`. -/
theorem outerAccepts_witness_of_outerAcceptsStrict
    {profile : String} {Pf : Profile} {keyO : Key} {dO : Digest}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (hP : outerProfile false profile = some Pf)
    (hAcc : outerAcceptsStrict false profile vkBytes claimsBytes compactBytes = true)
    (hvk : vkBytes = encodeKey (keyWith keyO dO))
    {l : Log ByteAns} (hLog : ∀ x y, l.dlookup x = some y → keyedDigest x = y) :
    ∃ G : DomainSep.KeyedInput → Digest,
      (∀ x y, l.dlookup x = some y → G x = y) ∧
      Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO dO)) claimsBytes compactBytes = true := by
  subst hvk
  exact ⟨keyedDigest, hLog, (outerAcceptsStrict_implies_verifyCompactSingleBytesOf hP hAcc).1⟩

private theorem keyWith_check_of_commit {k : Key} {r : Digest}
    (hroot : k.preprocessedCommit = some #[r]) (hck : k.check = true) (d : Digest) :
    (keyWith k d).check = true := by
  have h1 : (keyWith k d).check = (keyWith k r).check := rfl
  rw [h1, VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
  exact hck

/-- Canonical round-trip decoding of `encodeKey (keyWith keyO d)` for any wire-valid, checked key
carrying a single preprocessed-trace Merkle root. -/
theorem decodeKey_encodeKey_keyWith {keyO : Key} {r : Digest}
    (hroot : keyO.preprocessedCommit = some #[r])
    (hck : keyO.check = true) (hw : keyO.wireOk = true) (d : Digest) :
    decodeKey (encodeKey (keyWith keyO d)) = some (keyWith keyO d) :=
  VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
    (keyWith_check_of_commit hroot hck default) d

/-- Unpacks `OuterCompact.outerKeyCheck false profile vkBytes fixed = true` (when `keyO` commits to
fixed traces `TO`) into the exact imported-key hypotheses consumed by `CompiledIxVMOuterExtractAuto`. -/
theorem outerKeyCheck_implies_imported_hypotheses
    {profile : String} {Pf : Profile} {pre : Preset}
    {vkBytes fixed : ByteArray} {keyO : Key} {TO : FixedTrace Goldilocks}
    (hP : outerProfile false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    (hk : outerKeyCheck false profile vkBytes fixed = true)
    (hdec : decodeKey vkBytes = some keyO)
    (hfixed : fixedTraceOfBytes fixed = some TO)
    (hhas : keyO.preprocessedCommit.isSome = true) :
    ∃ sysO : System Goldilocks Digest,
      keyO.toSystem = some sysO ∧
      keyO.check = true ∧
      keyO.wireOk = true ∧
      keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO] ∧
      Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true := by
  unfold outerKeyCheck at hk
  have hnotNone : keyO.preprocessedCommit.isNone = false := by
    cases hc : keyO.preprocessedCommit with
    | none => simp [hc] at hhas
    | some _ => rfl
  simp only [Bool.not_false, Bool.true_and, hP, hpre, hdec, hnotNone, Bool.false_eq_true, ↓reduceIte,
    hfixed] at hk
  obtain ⟨k', sysO, hdec', hsysO, hwO, hckO, -, hrootO, -⟩ :=
    KeyChecked.keyChecksOneShardImported_spec hk
  rw [hdec] at hdec'
  cases hdec'
  have hdecEnc : decodeKey (encodeKey keyO) = some keyO := by
    have hself := VerifyBytesUnpinnedBase.keyWith_eq_self hrootO
    simpa [hself] using decodeKey_encodeKey_keyWith hrootO hckO hwO (FixedKeygen.fixedRoot sysO TO)
  have hkcEnc : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true := by
    unfold Profile.keyChecksOneShardImported at hk ⊢
    rw [hdec] at hk
    rw [hdecEnc]
    exact hk
  exact ⟨sysO, hsysO, hckO, hwO, hrootO, hkcEnc⟩

/-- Helper turning equality of a 32-byte digest under `AddressV05.blake3Pure` into `AddressV05` equality. -/
private theorem address_eq_of_hash_eq {a b : _root_.AddressV05} (h : a.hash = b.hash) : a = b := by
  cases a; cases b; exact congrArg _root_.AddressV05.mk h

/-- Lifts `Blake3.Pure.hash bs = digestToBlake3Hash d` to
`(_root_.AddressV05.blake3Pure bs).hash = digestBytes d`. -/
theorem address_blake3Pure_hash_of_pure_eq {bs : ByteArray} {d : Digest}
    (h : Blake3.Pure.hash bs = digestToBlake3Hash d) :
    (_root_.AddressV05.blake3Pure bs).hash = digestBytes d := by
  dsimp only [_root_.AddressV05.blake3Pure]
  rw [h]
  rfl

/-- When `vkV` and `encodeKey kA` hash under `Address.b2m16Pure` to `pinnedIxvmCVkB2m16` and
`pinnedAggrCVkB2m16`, `ep1Allowed` coincides with `_root_.Aggr.allowedOfDigests` on those keys. -/
theorem ep1Allowed_eq_pinned_of_keys {vkV : ByteArray} {kA : Key}
    (hkV : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16)
    (hkA : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16) :
    ep1Allowed =
      _root_.Aggr.allowedOfDigests
        (_root_.Address.b2m16Pure vkV).hash 0
        (_root_.Address.b2m16Pure (encodeKey kA)).hash 0 := by
  rw [hkV, hkA, allowedOfDigests_eq_ep1Allowed]

/-- Pure-`B2M16` and pinned-identity characterization of `ep1Statement (Ix.Claim.ser (.checkEnv ctx root asm))`. -/
theorem ep1Statement_checkEnv_spec (ctx : Ix.ClaimContext) (root : _root_.Address)
    (asm : Option _root_.Address) :
    ep1Statement (Ix.Claim.ser (.checkEnv ctx root asm)) =
      ep1StatementWith (fun bs => (Cryptix.B2M16.root bs).toBytes) ep1Allowed 0
        (Ix.Claim.ser (.checkEnv ctx root asm)) ∧
    ep1Statement (Ix.Claim.ser (.checkEnv ctx root asm)) =
      ep1StatementWith (fun bs => (_root_.Address.b2m16Pure bs).hash) ep1Allowed 0
        (Ix.Claim.ser (.checkEnv ctx root asm)) ∧
    (ep1Statement (Ix.Claim.ser (.checkEnv ctx root asm))).size = 160 :=
  ⟨ep1Statement_pure_eq _, ep1Statement_addressPure_eq _, ep1Statement_size _⟩

/-! ## Section 2: 1-Hop and 4-Hop Claim-Equality Bridges -/

private theorem goldilocks_ofNat_val_toNat_eq {w : Nat} (hw : w < Goldilocks.order) :
    (Goldilocks.ofNat w).val.toNat = w := by
  have hp : Goldilocks.order < 2 ^ 64 := by decide
  have hlt64 : w < 2 ^ 64 := Nat.lt_trans hw hp
  have hv : (UInt64.ofNat w).toNat = w := UInt64.toNat_ofNat_of_lt' hlt64
  have hltP : UInt64.ofNat w < 0xFFFFFFFF00000001 := by
    rw [UInt64.lt_iff_toNat_lt, hv]
    exact hw
  unfold Goldilocks.ofNat Goldilocks.ofUInt64
  simp only [Nat.toUInt64_eq, Nat.mod_eq_of_lt hw, hltP, ↓reduceDIte, hv]

/-- Unpacking `OuterCompact.digestWords d` into `Fp` agrees elementwise with
`List.ofFn (packDigest8V05 ⟨d⟩)`. -/
theorem digestWords_map_natCast (d : ByteArray) :
    (digestWords d).map (Nat.cast : Nat → Fp) = List.ofFn (packDigest8V05 ⟨d⟩) := by
  apply List.ext_getElem
  · simp [digestWords_length]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi2
    simp only [List.getElem_map, List.getElem_ofFn, packDigest8V05]
    congr 1
    have hget : ∀ k, d.get! k = d.data.getD k 0 := fun k => by
      simp [ByteArray.get!, Array.getElem!_eq_getD]; rfl
    have hdw : (digestWords d)[i]'(by simpa [digestWords_length] using hi2) =
        (List.range 4).foldr (fun j acc => acc * 256 + (d.get! (4 * i + j)).toNat) 0 := by
      simp [digestWords, List.getElem_range]
    rw [hdw]
    have hr : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hr]
    simp only [List.foldr_cons, List.foldr_nil, hget, Nat.add_zero]
    omega

private theorem digestWords_inj_of_size {a b : ByteArray}
    (ha : a.size = 32) (hb : b.size = 32)
    (h : digestWords a = digestWords b) : a = b := by
  have hfp : List.ofFn (packDigest8V05 ⟨a⟩) = List.ofFn (packDigest8V05 ⟨b⟩) := by
    rw [← digestWords_map_natCast a, ← digestWords_map_natCast b, h]
  have hp : packDigest8V05 ⟨a⟩ = packDigest8V05 ⟨b⟩ := List.ofFn_inj.mp hfp
  exact congrArg _root_.AddressV05.hash (packDigest8V05_inj ha hb hp)

/-- **1-hop `ep1OuterClaims` → `batchClaimsFp` bridge:** whenever `verifyCompactSingleBytesOf G`
accepts `(ep1OuterClaims claimBytes, compactBytes)` under `encodeKey (keyWith keyO dO)`, the
decoded single-shard batch preamble carries the exact 18-word claim at `recursionEntryIndex = 0`
for `pinnedAggrCVkDigest` and `Address.blake3Pure (ep1Statement claimBytes)`. -/
theorem batchClaimsFp_compactSingleOf_ep1OuterClaims
    {Pf : Profile} {G : DomainSep.KeyedInput → Digest} {keyO : Key} {dO : Digest}
    {claimBytes compactBytes : ByteArray}
    (hdecK : decodeKey (encodeKey (keyWith keyO dO)) = some (keyWith keyO dO))
    (hacc : Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO dO))
      (ep1OuterClaims claimBytes) compactBytes = true) :
    batchClaimsFp (compactSingleOf (keyWith keyO default).compactShape
      (ep1OuterClaims claimBytes) compactBytes).preamble =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (packDigest8V05 ⟨digestBytes pinnedAggrCVkDigest⟩) ++
         List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (ep1Statement claimBytes))))] := by
  rw [batchClaimsFp_compactSingleOf_of_verifyCompactSingleBytesOf hdecK hacc
    (decodeClaims_ep1OuterClaims claimBytes)]
  have hmap_dw : ∀ bs : ByteArray,
      (digestWords bs).map (fun x => Goldilocks.toZMod (Goldilocks.ofNat x)) =
        (digestWords bs).map (Nat.cast : Nat → Fp) := fun bs => by
    apply List.map_congr_left
    intro w hw
    show ((Goldilocks.ofNat w).val.toNat : Fp) = (w : Fp)
    rw [goldilocks_ofNat_val_toNat_eq (digestWords_lt_order bs hw)]
  have h1 : Goldilocks.toZMod (Goldilocks.ofNat 1) = (1 : Fp) := by
    show ((Goldilocks.ofNat 1).val.toNat : Fp) = (1 : Fp)
    rw [goldilocks_ofNat_val_toNat_eq (by decide), Nat.cast_one]
  have h0 : Goldilocks.toZMod (Goldilocks.ofNat ep1RecursionEntryIndex) =
      (recursionEntryIndex : Fp) := by
    show ((Goldilocks.ofNat 0).val.toNat : Fp) = (0 : Fp)
    rw [goldilocks_ofNat_val_toNat_eq (by decide), Nat.cast_zero]
  have haddr : (⟨Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)⟩ : _root_.AddressV05) =
      _root_.AddressV05.blake3Pure (ep1Statement claimBytes) :=
    address_eq_of_hash_eq (blake3_eq_addressPure_hash (ep1Statement claimBytes))
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.map_map, Function.comp_def, List.map_append, h1, h0, hmap_dw, digestWords_map_natCast,
    haddr]
  rfl

/-- Variant of `batchClaimsFp_compactSingleOf_ep1OuterClaims` keyed directly by `encodeKey kA`
when `(_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest`. -/
theorem batchClaimsFp_compactSingleOf_ep1OuterClaims_of_kA
    {Pf : Profile} {G : DomainSep.KeyedInput → Digest} {keyO kA : Key} {dO : Digest}
    {claimBytes compactBytes : ByteArray}
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hdecK : decodeKey (encodeKey (keyWith keyO dO)) = some (keyWith keyO dO))
    (hacc : Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO dO))
      (ep1OuterClaims claimBytes) compactBytes = true) :
    batchClaimsFp (compactSingleOf (keyWith keyO default).compactShape
      (ep1OuterClaims claimBytes) compactBytes).preamble =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey kA))) ++
         List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (ep1Statement claimBytes))))] := by
  rw [batchClaimsFp_compactSingleOf_ep1OuterClaims hdecK hacc]
  have haddr : (⟨digestBytes pinnedAggrCVkDigest⟩ : _root_.AddressV05) =
      _root_.AddressV05.blake3Pure (encodeKey kA) := address_eq_of_hash_eq hkA.symm
  rw [haddr]

/-- **1-hop Endpoint 1 extracted inner-root validity:** there exists an extracted inner aggregation
root `rootInner` (`ch l n₀ = [.inner rootInner]`, `Valid l (.inner rootInner)`) witnessing
`OuterCompactStepWitnessed`, such that either:
- `rootInner` carries `encodeKey kA` and `ep1Statement claimBytes` verbatim, passes
  `verifyMultiStarkProofPureF = 1`, is an active aggregator node (`IsAggrNode kA kV rootInner ∧
  ¬ IsVmNode kA kV rootInner`), and has an active accepting `MultiStark::ix_aggr` execution on
  `argsOf (ep1Statement claimBytes)` matching `projectInnerCh ch l rootInner`, or
- a concrete target-scoped BLAKE3 second preimage exists for `encodeKey kA` or
  `ep1Statement claimBytes`;
and `¬ InnerFails (projectInnerCh ch) rootInner d l` holds. -/
def Ep1ExtractedInnerValid {progA : Aiur.Modules.Program Fp}
    (preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) (claimBytes : ByteArray)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (Valid : Log ByteAns → OuterExtractNode → Prop)
    (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode)
    (n₀ : OuterExtractNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  match n₀ with
  | .outer _ cp =>
    ∃ rootInner : ByteNode,
      ch l n₀ = [.inner rootInner] ∧
      Valid l (.inner rootInner) ∧
      OuterCompactStepWitnessed preambleOf cp rootInner ∧
      ((rootInner.1 = encodeKey kA ∧
        rootInner.2.1 = ep1Statement claimBytes ∧
        IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner ∧
        (∃ (fuel : Nat) (sd cd : StarkWire.Digest32Words),
          digest8OfWords sd = packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey kA)) ∧
          digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (ep1Statement claimBytes)) ∧
          verifyMultiStarkProofPureF fuel sd cd
            (WireBridge.ofBytes (encodeKey kA).data.toList)
            (WireBridge.ofBytes (ep1Statement claimBytes).data.toList)
            (WireBridge.ofBytes rootInner.2.2.data.toList) = 1) ∧
        (∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
           (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
          preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf (ep1Statement claimBytes))
            value heap calls ∧
          execChildren calls (projectInnerCh ch l rootInner))) ∨
       (∃ x : ByteArray, x ≠ encodeKey kA ∧
         _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (encodeKey kA)) ∨
       (∃ x : ByteArray, x ≠ ep1Statement claimBytes ∧
         _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (ep1Statement claimBytes))) ∧
      ¬ InnerFails (projectInnerCh ch) rootInner d l
  | .inner _ => False

/-- Deterministic bridge turning `¬ OuterExtractedInnerFails` plus the `ep1OuterClaims` acceptance
into `Ep1ExtractedInnerValid` (discharging `(ep1Statement claimBytes).size = 160 < 2^35`). -/
theorem ep1ExtractedInnerValid_of_not_outerExtractedInnerFails
    {progA : Aiur.Modules.Program Fp} {Pf : Profile} {G : DomainSep.KeyedInput → Digest}
    {keyO kA kV : Key} {dO : Digest} {claimBytes compactBytes : ByteArray}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {d : ℕ} {l : Log ByteAns}
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hdecK : decodeKey (encodeKey (keyWith keyO dO)) = some (keyWith keyO dO))
    (hacc : Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO dO))
      (ep1OuterClaims claimBytes) compactBytes = true)
    (hNotFails : ¬ OuterExtractedInnerFails
      (fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
      preparedA argsOf execChildren kA kV InnerFails Valid ch
      (.outer dO (ep1OuterClaims claimBytes, compactBytes)) d l) :
    Ep1ExtractedInnerValid
      (fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
      preparedA argsOf execChildren kA kV claimBytes InnerFails Valid ch
      (.outer dO (ep1OuterClaims claimBytes, compactBytes)) d l := by
  unfold OuterExtractedInnerFails at hNotFails
  rw [Classical.not_not] at hNotFails
  obtain ⟨rootInner, hch, hVal, hStep, hActive, hNotIn⟩ := hNotFails
  have hcl := batchClaimsFp_compactSingleOf_ep1OuterClaims_of_kA hkA hdecK hacc
  have hsz : (ep1Statement claimBytes).size < 2 ^ 35 := by
    rw [ep1Statement_size]; decide
  refine ⟨rootInner, hch, hVal, hStep, ?_, hNotIn⟩
  rcases outerCompactStepWitnessed_knownTarget hStep hsz hcl with
    ⟨hr1, hr2, hver⟩ | hColK | hColS
  · rcases hActive _ hcl with ⟨_, hAggr, hNotVm, hObs⟩ | hColK
    · rw [hr2] at hObs
      exact Or.inl ⟨hr1, hr2, hAggr, hNotVm, hver, hObs⟩
    · exact Or.inr (Or.inl hColK)
  · exact Or.inr (Or.inl hColK)
  · exact Or.inr (Or.inr hColS)

/-- Extracts the derived 1-hop outer `(claimsBytes, compactBytes)` pair from a raw EP1 frame. -/
def ep1FrameOutput {A : Type} (frameOf : A → ByteArray) (a : A) : ByteArray × ByteArray :=
  match decodeEp1Frame (frameOf a) with
  | some (_, claimBytes, compactBytes) => (ep1OuterClaims claimBytes, compactBytes)
  | none => (ByteArray.empty, ByteArray.empty)

/-- **1-hop strict-frame ROM extraction bound:** for any adversary outputting a raw EP1 frame
`frameOf a`, the probability that the frame decodes to
`(encodeKey (keyWith keyO dO), claimBytes, compactBytes)` with strict
`verifyCompactSingleBytesOf G` accepting `(ep1OuterClaims claimBytes, compactBytes)` against some
oracle `G` extending the ROM log `l` while `Ep1ExtractedInnerValid` fails is at most
`workO / 2^124 + ∑ κ` (and `2^123`, `2^122`). -/
def Ep1SingleHopFrameExtractBound
    (Pf : Profile) (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idxV rowCap : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
  let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
    fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble
  ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
        OracleComp ByteAns Bool)
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO),
    let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → OuterExtractNode → List OuterExtractNode)
      (calls : Log ByteAns → OuterExtractNode → OuterExtractNode → Log ByteAns),
      let R := outerExtractRecSystem specO hvO children calls
      ∀ (Class : AdversaryClass ByteAns Digest OuterExtractNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter specO.setupO R Class
        (OuterExtractLeaf kA kV)
        (OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV)
        (OuterInnerWitnessedRel preambleOf preparedA argsOf execChildren kA kV) κ →
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ (frameOf : A → ByteArray),
        Class A (fun ko => adv (specO.vkBytesO ko))
          (fun p => .outer p.1 (ep1FrameOutput frameOf p.2)) →
        ∀ d : ℕ,
        let workO : ℝ := (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → OuterExtractNode → Prop)
          (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode),
          (∀ l n, Valid l n → ¬ OuterExtractLeaf kA kV n →
            OuterInnerWitnessedRel preambleOf preparedA argsOf execChildren kA kV n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ OuterExtractLeaf kA kV n →
            ch l n = R.children l n) ∧
          (∀ l n, OuterExtractLeaf kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              ∃ claimBytes compactBytes,
                decodeEp1Frame (frameOf out.1.2) =
                  some (encodeKey (keyWith keyO out.1.1), claimBytes, compactBytes) ∧
                (∃ G : DomainSep.KeyedInput → Digest,
                  (∀ x y, l.dlookup x = some y → G x = y) ∧
                  ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                    (encodeKey (keyWith keyO out.1.1))
                    (ep1OuterClaims claimBytes) compactBytes = true) ∧
                ¬ Ep1ExtractedInnerValid preambleOf preparedA argsOf execChildren kA kV
                    claimBytes InnerFails Valid ch
                    (.outer out.1.1 (ep1OuterClaims claimBytes, compactBytes)) d l)
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (ep1FrameOutput frameOf p.2))) []
          p ≤ workO / 2 ^ 124 + ∑ k : Fin (1 + d), κ k Q ∧
          p ≤ workO / 2 ^ 123 + ∑ k : Fin (1 + d), κ k Q ∧
          p ≤ workO / 2 ^ 122 + ∑ k : Fin (1 + d), κ k Q

/-- Polymorphic lift from `SingleHopTransparentExtractConclusion` to `Ep1SingleHopFrameExtractBound`
(covers `vset_no_False`, `sharded_topoOrdered`, `catalog`, `dynamicLink`, and `linkedCheckEnv`). -/
theorem ep1SingleHopFrame_prob_bound_of_conclusion
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    {idxV rowCap : Nat}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hConc : SingleHopTransparentExtractConclusion Pf keyO sysO TO progA kA kV sysV TV
      idxV rowCap InnerFails) :
    Ep1SingleHopFrameExtractBound Pf keyO sysO TO progA kA kV sysV TV idxV rowCap InnerFails := by
  obtain ⟨-, vO, hvO, hBody⟩ := hConc
  refine ⟨vO, hvO, ?_⟩
  intro specO preparedA argsOf execChildren children calls R Class κ hCK A adv Q WO hQ hWO
    frameOf hCl d workO
  obtain ⟨Valid, ch, hW, hG, hL, h124, h123, h122⟩ :=
    hBody preparedA argsOf execChildren children calls Class κ hCK A adv Q WO hQ hWO
      (ep1FrameOutput frameOf) hCl d
  have hmono :
      prob (fun out l =>
          ∃ claimBytes compactBytes,
            decodeEp1Frame (frameOf out.1.2) =
              some (encodeKey (keyWith keyO out.1.1), claimBytes, compactBytes) ∧
            (∃ G : DomainSep.KeyedInput → Digest,
              (∀ x y, l.dlookup x = some y → G x = y) ∧
              ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                (encodeKey (keyWith keyO out.1.1))
                (ep1OuterClaims claimBytes) compactBytes = true) ∧
            ¬ Ep1ExtractedInnerValid
                (fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
                preparedA argsOf execChildren kA kV claimBytes InnerFails Valid ch
                (.outer out.1.1 (ep1OuterClaims claimBytes, compactBytes)) d l)
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => specO.attemptO p.1 (ep1FrameOutput frameOf p.2))) [] ≤
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (ep1FrameOutput frameOf out.1.2) l ∧
          OuterExtractedInnerFails
            (fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
            preparedA argsOf execChildren kA kV InnerFails Valid ch
            (.outer out.1.1 (ep1FrameOutput frameOf out.1.2)) d l)
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => specO.attemptO p.1 (ep1FrameOutput frameOf p.2))) [] := by
    apply prob_mono
    rintro out l ⟨claimBytes, compactBytes, hdecF, ⟨G, hGlog, hStrict⟩, hNotEp1⟩
    have hout : ep1FrameOutput frameOf out.1.2 = (ep1OuterClaims claimBytes, compactBytes) := by
      simp [ep1FrameOutput, hdecF]
    have hPlain := (verifyCompactSingleBytesOf_of_strict hStrict).1
    have hdecK := decodeKey_encodeKey_keyWith hrootO hckO hwO out.1.1
    rw [hout]
    refine ⟨⟨G, hGlog, hPlain⟩, fun hWit => ?_⟩
    exact hNotEp1 (ep1ExtractedInnerValid_of_not_outerExtractedInnerFails hkA hdecK hPlain
      (not_not.mpr hWit))
  exact ⟨Valid, ch, hW, hG, hL, hmono.trans h124, hmono.trans h123, hmono.trans h122⟩

/-- Exact `.checkEnv` specialization of the inner probability event of
`Ep1SingleHopFrameExtractBound` (for a caller-chosen `Ix.Claim.ser (.checkEnv ctx root asm)`). -/
theorem ep1SingleHopFrame_prob_bound_checkEnv
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    {hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {A : Type} {adv : ByteArray → OracleComp ByteAns A}
    {frameOf : A → ByteArray} {d : ℕ}
    (ctx : Ix.ClaimContext) (root : _root_.Address) (asm : Option _root_.Address)
    (hBound : ℝ)
    (hp : prob (fun out l =>
        ∃ claimBytes compactBytes,
          decodeEp1Frame (frameOf out.1.2) =
            some (encodeKey (keyWith keyO out.1.1), claimBytes, compactBytes) ∧
          (∃ G : DomainSep.KeyedInput → Digest,
            (∀ x y, l.dlookup x = some y → G x = y) ∧
            ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
              (encodeKey (keyWith keyO out.1.1))
              (ep1OuterClaims claimBytes) compactBytes = true) ∧
          ¬ Ep1ExtractedInnerValid
              (fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
              preparedA argsOf execChildren kA kV claimBytes InnerFails Valid ch
              (.outer out.1.1 (ep1OuterClaims claimBytes, compactBytes)) d l)
      (byteExperiment vO
        ((outerTransparentImportedSpec Pf keyO sysO TO hvO).setupO.bind fun ko =>
          (adv ((outerTransparentImportedSpec Pf keyO sysO TO hvO).vkBytesO ko)).bind fun a =>
            .pure (ko, a))
        (fun p => (outerTransparentImportedSpec Pf keyO sysO TO hvO).attemptO
          p.1 (ep1FrameOutput frameOf p.2))) [] ≤ hBound) :
    let claimBytes := Ix.Claim.ser (.checkEnv ctx root asm)
    prob (fun out l =>
        ∃ compactBytes,
          decodeEp1Frame (frameOf out.1.2) =
            some (encodeKey (keyWith keyO out.1.1), claimBytes, compactBytes) ∧
          (∃ G : DomainSep.KeyedInput → Digest,
            (∀ x y, l.dlookup x = some y → G x = y) ∧
            ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
              (encodeKey (keyWith keyO out.1.1))
              (ep1OuterClaims claimBytes) compactBytes = true) ∧
          ¬ Ep1ExtractedInnerValid
              (fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
              preparedA argsOf execChildren kA kV claimBytes InnerFails Valid ch
              (.outer out.1.1 (ep1OuterClaims claimBytes, compactBytes)) d l)
      (byteExperiment vO
        ((outerTransparentImportedSpec Pf keyO sysO TO hvO).setupO.bind fun ko =>
          (adv ((outerTransparentImportedSpec Pf keyO sysO TO hvO).vkBytesO ko)).bind fun a =>
            .pure (ko, a))
        (fun p => (outerTransparentImportedSpec Pf keyO sysO TO hvO).attemptO
          p.1 (ep1FrameOutput frameOf p.2))) [] ≤ hBound := by
  exact (prob_mono (fun _ _ ⟨cb, h⟩ => ⟨Ix.Claim.ser (.checkEnv ctx root asm), cb, h⟩) _ _).trans hp

/-- Concrete-oracle equivalence: whenever `verifyEp1ClaimCompactPinned` accepts `frame` at
`vkBytes = encodeKey (keyWith keyO dO)` and the ROM log `l` agrees with `keyedDigest`, the exact
acceptance predicate inside `Ep1SingleHopFrameExtractBound` holds (with `vkBytes` pinned to
`pinnedCompactVkHash`). -/
theorem ep1ClaimCompact_frame_satisfies_rom_accept
    {frame vkBytes claimBytes compactBytes : ByteArray} {keyO : Key} {dO : Digest}
    (hAcc : verifyEp1ClaimCompactPinned frame = true)
    (hdec : decodeEp1Frame frame = some (vkBytes, claimBytes, compactBytes))
    (hvk : vkBytes = encodeKey (keyWith keyO dO))
    {l : Log ByteAns} (hLog : ∀ x y, l.dlookup x = some y → keyedDigest x = y) :
    Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
    decodeEp1Frame frame = some (encodeKey (keyWith keyO dO), claimBytes, compactBytes) ∧
    (∃ G : DomainSep.KeyedInput → Digest,
      (∀ x y, l.dlookup x = some y → G x = y) ∧
      ({ ep1CompactProfile with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
        (encodeKey (keyWith keyO dO)) (ep1OuterClaims claimBytes) compactBytes = true) := by
  obtain ⟨v', c', p', hdec', hpure, -, hstrict⟩ := verifyEp1ClaimCompactPinned_frame_accepts_pure hAcc
  rw [hdec] at hdec'
  rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hdec'
  rcases hdec' with ⟨rfl, rfl, rfl⟩
  obtain ⟨-, hS, -⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_compact hstrict
  rw [hvk] at hS
  exact ⟨hpure, by simpa [hvk] using hdec, ⟨keyedDigest, hLog, hS⟩⟩

/-- Balanced counterpart of `ep1ClaimCompact_frame_satisfies_rom_accept`. -/
theorem ep1ClaimBalanced_frame_satisfies_rom_accept
    {frame vkBytes claimBytes compactBytes : ByteArray} {keyO : Key} {dO : Digest}
    (hAcc : verifyEp1ClaimBalancedPinned frame = true)
    (hdec : decodeEp1Frame frame = some (vkBytes, claimBytes, compactBytes))
    (hvk : vkBytes = encodeKey (keyWith keyO dO))
    {l : Log ByteAns} (hLog : ∀ x y, l.dlookup x = some y → keyedDigest x = y) :
    Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
    decodeEp1Frame frame = some (encodeKey (keyWith keyO dO), claimBytes, compactBytes) ∧
    (∃ G : DomainSep.KeyedInput → Digest,
      (∀ x y, l.dlookup x = some y → G x = y) ∧
      ({ ep1BalancedProfile with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
        (encodeKey (keyWith keyO dO)) (ep1OuterClaims claimBytes) compactBytes = true) := by
  obtain ⟨v', c', p', hdec', hpure, -, hstrict⟩ := verifyEp1ClaimBalancedPinned_frame_accepts_pure hAcc
  rw [hdec] at hdec'
  rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hdec'
  rcases hdec' with ⟨rfl, rfl, rfl⟩
  obtain ⟨-, hS, -⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_balanced hstrict
  rw [hvk] at hS
  exact ⟨hpure, by simpa [hvk] using hdec, ⟨keyedDigest, hLog, hS⟩⟩

/-! ### 4-Hop `lean-tiling2-v1` Pin Chain and Live-Claim Bridge -/

/-- Canonical `Fin 3 → OuterHopPin` indexing of `OuterCompiled.ep1Tiling2HopPins`. -/
def ep1Tiling2Pins : Fin 3 → OuterHopPin
  | 0 => { vkDigest := digestBytes ep1Tiling2Hop1VkDigest
           entryCallChannel := 1
           entryFnIndex := 0
           tiling2Spec? := none }
  | 1 => { vkDigest := digestBytes ep1Tiling2Hop2VkDigest
           entryCallChannel := ep1Tiling2Chunk0Channel
           entryFnIndex := 0
           tiling2Spec? := some ep1Tiling2IntermediateSpec }
  | 2 => { vkDigest := digestBytes ep1Tiling2Hop3VkDigest
           entryCallChannel := ep1Tiling2Chunk0Channel
           entryFnIndex := 0
           tiling2Spec? := some ep1Tiling2IntermediateSpec }

theorem list_ofFn_ep1Tiling2Pins : List.ofFn ep1Tiling2Pins = ep1Tiling2HopPins := rfl

theorem pins_eq_ep1Tiling2Pins {pins : Fin 3 → OuterHopPin}
    (h : List.ofFn pins = ep1Tiling2HopPins) : pins = ep1Tiling2Pins :=
  List.ofFn_inj.mp h

/-- Exact deployed 4-hop `lean-tiling2-v1` claim-shape invariants matching
`tools/ep1-tiling2/outer-meta.json`:
- hop 1 (`ep1Tiling2Pins 0`): wide `CompressWrap` (`entryCallChannel = 1`, `entryFnIndex = 0`,
  `tiling2Spec? = none`);
- hops 2–3 (`ep1Tiling2Pins 1`, `ep1Tiling2Pins 2`): chunked `FixedHop` (`shardWidth = 12`,
  channels `2 ^ 34 + 1` and `2 ^ 35 + 1`, `entryFnIndex = 0`, `ep1Tiling2IntermediateSpec`);
- hop 4 (`ep1Tiling2TerminalSpec`): width-20 terminal `FixedHop` (`shardWidth = 20`, single row,
  channel `1`, `entryFnIndex = 0`). -/
def Ep1Tiling2DeployedShapeMatches : Prop :=
  (ep1Tiling2Pins 0).entryCallChannel = 1 ∧
  (ep1Tiling2Pins 0).entryFnIndex = 0 ∧
  (ep1Tiling2Pins 0).tiling2Spec? = none ∧
  (ep1Tiling2Pins 1).entryCallChannel = 2 ^ 34 + 1 ∧
  (ep1Tiling2Pins 1).entryFnIndex = 0 ∧
  (ep1Tiling2Pins 1).tiling2Spec? = some ep1Tiling2IntermediateSpec ∧
  (ep1Tiling2Pins 2).entryCallChannel = 2 ^ 34 + 1 ∧
  (ep1Tiling2Pins 2).entryFnIndex = 0 ∧
  (ep1Tiling2Pins 2).tiling2Spec? = some ep1Tiling2IntermediateSpec ∧
  ep1Tiling2IntermediateSpec.shardWidth = 12 ∧
  ep1Tiling2IntermediateSpec.requestTemplate.size = 2 ∧
  (ep1Tiling2IntermediateSpec.requestTemplate.getD 0 #[]).getD 0 0 = 2 ^ 34 + 1 ∧
  (ep1Tiling2IntermediateSpec.requestTemplate.getD 1 #[]).getD 0 0 = 2 ^ 35 + 1 ∧
  ep1Tiling2TerminalSpec.shardWidth = 20 ∧
  ep1Tiling2TerminalSpec.requestTemplate.size = 1 ∧
  (ep1Tiling2TerminalSpec.requestTemplate.getD 0 #[]).getD 0 0 = 1 ∧
  (ep1Tiling2TerminalSpec.requestTemplate.getD 0 #[]).getD 1 0 = 0

theorem ep1Tiling2DeployedShapeMatches : Ep1Tiling2DeployedShapeMatches := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Construct a `MidHopPinnedSpec` from any segmented wide `CompressWrapSegPinnedHop`
(`stage1Pinning = true`, `Pf.bounds.shards ≤ 2 ^ 16`, `pre ∈ {.balanced, .ultraZk}`). -/
def midHopPinnedSpec_of_segPinned (h : CompressWrapSegPinnedHop) : MidHopPinnedSpec where
  P := h.Pf
  pre := h.pre
  hpre := h.hpre
  hS := h.hS16
  balance := h.balance
  vkBytes := h.vkBytes
  key := h.key
  sys := h.sys
  T := h.T
  hdec := h.hdec
  hsys := h.hsys
  hkc := h.hkc

/-- Construct a `MidHopPinnedSpec` from the shipped wide segmented hop-1 package
`ShippedSegPinnedHop` (`MultiStark.compressWrapProgram`, `SegOuterLink`). -/
def midHopPinnedSpec_of_shippedSegPinned (h : ShippedSegPinnedHop) : MidHopPinnedSpec :=
  midHopPinnedSpec_of_segPinned h.toSegPinnedHop

/-- **Exact deployed 3-hop stage-1-pinned intermediate ladder matching `tools/ep1-tiling2/outer-meta.json`:**
- `hop1`: wide `CompressWrap::verify_root` segmented pinned hop (`ShippedSegPinnedHop`,
  `SegOuterLink`, `stage1Pinning = true`, `tiling2_claim_shape = null`, channel `1`, `idx = 0`);
- `hop2`: chunked `FixedHop::verify_root` pinned hop on `hop1.vkBytes`
  (`ShippedMixedStrictPinnedHop`, `stage1Pinning = true`, `shard_width = 12`,
  `ep1Tiling2IntermediateSpec`);
- `hop3`: chunked `FixedHop::verify_root` pinned hop on `hop2.vkBytes`
  (`ShippedMixedStrictPinnedHop`, `stage1Pinning = true`, `shard_width = 12`,
  `ep1Tiling2IntermediateSpec`). -/
structure DeployedTiling2MidHops where
  hop1 : ShippedSegPinnedHop
  hop1_idx : hop1.idx = 0
  hop2 : ShippedMixedStrictPinnedHop
  hsz2 : hop1.vkBytes.size < 2 ^ 64
  hop2_prog : hop2.outerProg = .fixedHop hop1.vkBytes hsz2
  hop2_claimSpec :
    Tiling2ClaimSpecMatches hop2.LO.base.S hop2.LO.base.idOf hop2.outerProg.entry 16
      ep1Tiling2IntermediateSpec
  hop3 : ShippedMixedStrictPinnedHop
  hsz3 : hop2.vkBytes.size < 2 ^ 64
  hop3_prog : hop3.outerProg = .fixedHop hop2.vkBytes hsz3
  hop3_claimSpec :
    Tiling2ClaimSpecMatches hop3.LO.base.S hop3.LO.base.idOf hop3.outerProg.entry 16
      ep1Tiling2IntermediateSpec

namespace DeployedTiling2MidHops

/-- Project the deployed 3 intermediate hops to `Fin 3 → MidHopPinnedSpec` (`stage1Pinning = true`,
`lb = 4`): hop 1 via `midHopPinnedSpec_of_shippedSegPinned`, hops 2–3 via
`MidHopPinnedSpec.ofShippedPinned`. -/
def toMid (d : DeployedTiling2MidHops) : Fin 3 → MidHopPinnedSpec
  | 0 => midHopPinnedSpec_of_shippedSegPinned d.hop1
  | 1 => MidHopPinnedSpec.ofShippedPinned (.mixedStrictPinned d.hop2)
  | 2 => MidHopPinnedSpec.ofShippedPinned (.mixedStrictPinned d.hop3)

/-- The verifying key bytes of the three deployed intermediate hops. -/
def vkBytes (d : DeployedTiling2MidHops) : Fin 3 → ByteArray :=
  fun i => (d.toMid i).vkBytes

theorem vkBytes_zero (d : DeployedTiling2MidHops) : d.vkBytes 0 = d.hop1.vkBytes := rfl
theorem vkBytes_one (d : DeployedTiling2MidHops) : d.vkBytes 1 = d.hop2.vkBytes := rfl
theorem vkBytes_two (d : DeployedTiling2MidHops) : d.vkBytes 2 = d.hop3.vkBytes := rfl

/-- The deployed intermediate hops bind `pins` against `ep1Tiling2HopPins` (exact VK digests and
deployed claim shapes). -/
def bindsPins (d : DeployedTiling2MidHops) (pins : Fin 3 → OuterHopPin) : Prop :=
  List.ofFn pins = ep1Tiling2HopPins ∧ PinnedMidKeysBindPins d.vkBytes pins

/-- Every deployed intermediate hop aligned to `pins` matches its exact `outer-meta.json` pin
shape (`none` + channel `1` + `idx = 0` for wide hop 1; `ep1Tiling2IntermediateSpec` width `12`
for chunked `FixedHop` hops 2–3) and chains each `FixedHop` program to the predecessor's key bytes. -/
theorem bindsPins_shape_aligned (d : DeployedTiling2MidHops) {pins : Fin 3 → OuterHopPin}
    (h : d.bindsPins pins) :
    pins = ep1Tiling2Pins ∧
    Ep1Tiling2DeployedShapeMatches ∧
    (_root_.AddressV05.blake3Pure d.hop1.vkBytes).hash = (pins 0).vkDigest ∧
    (pins 0).tiling2Spec? = none ∧
    (pins 0).entryCallChannel = 1 ∧
    (pins 0).entryFnIndex = d.hop1.idx ∧
    (_root_.AddressV05.blake3Pure d.hop2.vkBytes).hash = (pins 1).vkDigest ∧
    (pins 1).tiling2Spec? = some ep1Tiling2IntermediateSpec ∧
    Tiling2ClaimSpecMatches d.hop2.LO.base.S d.hop2.LO.base.idOf d.hop2.outerProg.entry 16
      ep1Tiling2IntermediateSpec ∧
    (_root_.AddressV05.blake3Pure d.hop3.vkBytes).hash = (pins 2).vkDigest ∧
    (pins 2).tiling2Spec? = some ep1Tiling2IntermediateSpec ∧
    Tiling2ClaimSpecMatches d.hop3.LO.base.S d.hop3.LO.base.idOf d.hop3.outerProg.entry 16
      ep1Tiling2IntermediateSpec := by
  have hpEq := pins_eq_ep1Tiling2Pins h.1
  refine ⟨hpEq, ep1Tiling2DeployedShapeMatches, h.2 0, ?_, ?_, ?_, h.2 1, ?_, d.hop2_claimSpec,
    h.2 2, ?_, d.hop3_claimSpec⟩
  · rw [hpEq]; rfl
  · rw [hpEq]; rfl
  · rw [hpEq, d.hop1_idx]; rfl
  · rw [hpEq]; rfl
  · rw [hpEq]; rfl

end DeployedTiling2MidHops

/-- Terminal hop-4 program alignment to the deployed 4-hop ladder: hop 4 executes
`FixedHop::verify_root` pinned to `deployed.hop3.vkBytes` (matching `outer-meta.json`'s
`"entrypoint": "FixedHop::verify_root"`). -/
def DeployedTiling2TerminalAligned (deployed : DeployedTiling2MidHops)
    (hLast : ShippedNarrowHop) : Prop :=
  ∃ hsz4, shippedNarrowHopOuterProg hLast = .fixedHop deployed.hop3.vkBytes hsz4

/-- The four pinned 32-byte VK digests along the shipped 4-hop `lean-tiling2-v1` ladder:
`[aggregation-c, hop 1, hop 2, hop 3]`. -/
def ep1Tiling2VkDig : Fin 4 → ByteArray
  | 0 => digestBytes pinnedAggrCVkDigest
  | 1 => digestBytes ep1Tiling2Hop1VkDigest
  | 2 => digestBytes ep1Tiling2Hop2VkDigest
  | 3 => digestBytes ep1Tiling2Hop3VkDigest

theorem ep1Tiling2VkDig_zero : ep1Tiling2VkDig 0 = digestBytes pinnedAggrCVkDigest := rfl

theorem ep1Tiling2VkDig_step (i : Fin 3) :
    ep1Tiling2VkDig i.succ = (ep1Tiling2Pins i).vkDigest := by
  fin_cases i <;> rfl

theorem ep1Tiling2Pins_vkDigest_size (i : Fin 3) :
    (ep1Tiling2Pins i).vkDigest.size = 32 := by
  fin_cases i <;> exact digestBytes_size _

/-- Exact serialized claims-byte vectors `(cb 0, cb 1, cb 2, cb 3)` chained from
`cb 0 = ep1Statement claimBytes` through `ep1Tiling2Pins`. -/
def ep1Tiling2HopClaims (claimBytes : ByteArray) : Fin 4 → ByteArray :=
  let cb0 := ep1Statement claimBytes
  let cb1 := (outerHopPinClaimsBytes (ep1Tiling2Pins 0) (ep1Tiling2VkDig 0)
    (Cryptix.CertiFRI.P3.blake3 cb0)).getD ByteArray.empty
  let cb2 := (outerHopPinClaimsBytes (ep1Tiling2Pins 1) (ep1Tiling2VkDig 1)
    (Cryptix.CertiFRI.P3.blake3 cb1)).getD ByteArray.empty
  let cb3 := (outerHopPinClaimsBytes (ep1Tiling2Pins 2) (ep1Tiling2VkDig 2)
    (Cryptix.CertiFRI.P3.blake3 cb2)).getD ByteArray.empty
  fun i => match i.val with
    | 0 => cb0
    | 1 => cb1
    | 2 => cb2
    | _ => cb3

private theorem u64_size_8 (n : Nat) : (u64leBytes n).size = 8 := u64leBytes_size n

private theorem foldl_u64le_size (init : ByteArray) (ws : List Nat) :
    (ws.foldl (fun acc w => acc ++ u64leBytes w) init).size = init.size + 8 * ws.length := by
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, u64_size_8, List.length_cons]
    omega

private theorem serializeSingleClaimWords_size (words : List Nat) :
    (serializeSingleClaimWords words).size = 16 + 8 * words.length := by
  change (words.foldl (fun acc w => acc ++ u64leBytes w)
    (u64leBytes 1 ++ u64leBytes words.length)).size = _
  rw [foldl_u64le_size, ByteArray.size_append, u64_size_8, u64_size_8]

private theorem serializeMultiClaimWords_size_two (r0 r1 : Array Nat) :
    (serializeMultiClaimWords #[r0, r1]).size = 24 + 8 * r0.size + 8 * r1.size := by
  change ((#[r0, r1] : Array (Array Nat)).foldl (fun acc row =>
    row.foldl (fun a w => a ++ u64leBytes w) (acc ++ u64leBytes row.size))
    (u64leBytes 2)).size = _
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, ← Array.foldl_toList, foldl_u64le_size,
    ByteArray.size_append, u64_size_8, Array.length_toList]
  omega

private theorem tiling2EncodeClaims_intermediate_exact (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) :
    tiling2EncodeClaims ep1Tiling2IntermediateSpec
      [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7] =
      some #[
        #[ep1Tiling2Chunk0Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, w0, w1],
        #[ep1Tiling2Chunk1Channel, 0, w2, w3, w4, w5, w6, w7, 0, 0, 0, 0]] := by
  unfold tiling2EncodeClaims ep1Tiling2IntermediateSpec ep1Tiling2ChunkedSpec
    ep1Tiling2Chunk0Channel ep1Tiling2Chunk1Channel outerBounds
  simp [splitChunksAux]
  decide

private theorem tiling2EncodeClaims_terminal_exact (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) :
    tiling2EncodeClaims ep1Tiling2TerminalSpec
      [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7] =
      some #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7, 0, 0, 0]] := by
  unfold tiling2EncodeClaims ep1Tiling2TerminalSpec
  simp

private theorem digestWords_eq_eight (d : ByteArray) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, digestWords d = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  have hlen : (digestWords d).length = 8 := digestWords_length d
  cases h0 : digestWords d with
  | nil => simp [h0] at hlen
  | cons w0 r1 =>
    cases r1 with
    | nil => simp [h0] at hlen
    | cons w1 r2 =>
      cases r2 with
      | nil => simp [h0] at hlen
      | cons w2 r3 =>
        cases r3 with
        | nil => simp [h0] at hlen
        | cons w3 r4 =>
          cases r4 with
          | nil => simp [h0] at hlen
          | cons w4 r5 =>
            cases r5 with
            | nil => simp [h0] at hlen
            | cons w5 r6 =>
              cases r6 with
              | nil => simp [h0] at hlen
              | cons w6 r7 =>
                cases r7 with
                | nil => simp [h0] at hlen
                | cons w7 r8 =>
                  cases r8 with
                  | nil => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
                  | cons _ _ => simp [h0] at hlen

private theorem intermediateSpec_canon :
    (ep1Tiling2IntermediateSpec.requestTemplate.all fun row =>
      row.all fun w => w < Goldilocks.order) = true := by
  simp [ep1Tiling2IntermediateSpec, ep1Tiling2ChunkedSpec, Goldilocks.order]

private theorem intermediate_pin_ok (vkDig curVk curClaimsDig : ByteArray) :
    ∃ rows : Array (Array Nat),
      rows.size = 2 ∧
      (∀ r ∈ rows, r.size = 12) ∧
      tiling2EncodeClaims ep1Tiling2IntermediateSpec
        (compressWrapStatementArgs curVk curClaimsDig) = some rows ∧
      outerHopPinClaimsBytes
        { vkDigest := vkDig
          entryCallChannel := ep1Tiling2Chunk0Channel
          entryFnIndex := 0
          tiling2Spec? := some ep1Tiling2IntermediateSpec }
        curVk curClaimsDig = some (serializeMultiClaimWords rows) ∧
      (serializeMultiClaimWords rows).size = 216 := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hdw⟩ :=
    digestWords_eq_eight (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ curVk ++ curClaimsDig))
  have hargs : compressWrapStatementArgs curVk curClaimsDig =
      [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7] := by
    unfold compressWrapStatementArgs
    dsimp only
    rw [hdw]
    rfl
  have henc := tiling2EncodeClaims_intermediate_exact w0 w1 w2 w3 w4 w5 w6 w7
  rw [← hargs] at henc
  refine ⟨_, rfl, ?_, henc, ?_, ?_⟩
  · intro r hrm
    simp only [← Array.mem_toList_iff, List.mem_cons, List.not_mem_nil,
      or_false] at hrm
    rcases hrm with rfl | rfl <;> rfl
  · unfold outerHopPinClaimsBytes
    dsimp only
    have hcanon := intermediateSpec_canon
    have hne : ep1Tiling2IntermediateSpec.requestTemplate.isEmpty = false := rfl
    have hw0 : (ep1Tiling2IntermediateSpec.requestTemplate.getD 0 #[]).getD 0 0 =
        ep1Tiling2Chunk0Channel := rfl
    have hw1 : (ep1Tiling2IntermediateSpec.requestTemplate.getD 0 #[]).getD 1 0 = 0 := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hcanon, Bool.not_true, Bool.false_or, hw0, hw1,
      bne_self_eq_false, henc, Option.map_some]
  · rw [serializeMultiClaimWords_size_two]
    rfl

private theorem wide_pin_ok (curVk curClaimsDig : ByteArray) :
    let cb := serializeSingleClaimWords ([1, 0] ++ compressWrapStatementArgs curVk curClaimsDig)
    outerHopPinClaimsBytes (ep1Tiling2Pins 0) curVk curClaimsDig = some cb ∧ cb.size = 160 := by
  refine ⟨?_, ?_⟩
  · unfold outerHopPinClaimsBytes ep1Tiling2Pins
    have h1 : ¬ (Goldilocks.order ≤ 1) := by decide
    have h0 : ¬ (Goldilocks.order ≤ 0) := by decide
    simp [h1, h0]
  · rw [serializeSingleClaimWords_size]
    simp [compressWrapStatementArgs, digestWords_length]

theorem ep1Tiling2HopClaims_zero (claimBytes : ByteArray) :
    ep1Tiling2HopClaims claimBytes 0 = ep1Statement claimBytes := rfl

private theorem ep1Tiling2HopClaims_one (claimBytes : ByteArray) :
    ep1Tiling2HopClaims claimBytes 1 =
      (outerHopPinClaimsBytes (ep1Tiling2Pins 0) (ep1Tiling2VkDig 0)
        (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 0))).getD ByteArray.empty := rfl

private theorem ep1Tiling2HopClaims_two (claimBytes : ByteArray) :
    ep1Tiling2HopClaims claimBytes 2 =
      (outerHopPinClaimsBytes (ep1Tiling2Pins 1) (ep1Tiling2VkDig 1)
        (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 1))).getD ByteArray.empty := rfl

private theorem ep1Tiling2HopClaims_three (claimBytes : ByteArray) :
    ep1Tiling2HopClaims claimBytes 3 =
      (outerHopPinClaimsBytes (ep1Tiling2Pins 2) (ep1Tiling2VkDig 2)
        (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 2))).getD ByteArray.empty := rfl

/-- Each step `i : Fin 3` of `outerHopPinClaimsBytes` succeeds and matches `ep1Tiling2HopClaims`. -/
theorem ep1Tiling2HopClaims_step (claimBytes : ByteArray) (i : Fin 3) :
    outerHopPinClaimsBytes (ep1Tiling2Pins i) (ep1Tiling2VkDig i.castSucc)
      (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes i.castSucc)) =
      some (ep1Tiling2HopClaims claimBytes i.succ) := by
  have hget : ∀ {o : Option ByteArray} {x : ByteArray}, o = some x → o = some (o.getD ByteArray.empty) :=
    fun h => by rw [h]; rfl
  rcases i with ⟨i, hi⟩
  interval_cases i
  · obtain ⟨h, -⟩ := wide_pin_ok (ep1Tiling2VkDig 0)
      (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 0))
    rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, show (0 : Fin 3).castSucc = 0 from rfl,
        show (0 : Fin 3).succ = 1 from rfl, ep1Tiling2HopClaims_one]
    exact hget h
  · obtain ⟨_, -, -, -, h, -⟩ := intermediate_pin_ok (digestBytes ep1Tiling2Hop2VkDigest)
      (ep1Tiling2VkDig 1) (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 1))
    rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
        show (1 : Fin 3).succ = 2 from rfl, ep1Tiling2HopClaims_two]
    have hpin1 : ep1Tiling2Pins 1 =
        { vkDigest := digestBytes ep1Tiling2Hop2VkDigest
          entryCallChannel := ep1Tiling2Chunk0Channel
          entryFnIndex := 0
          tiling2Spec? := some ep1Tiling2IntermediateSpec } := rfl
    rw [hpin1]
    exact hget h
  · obtain ⟨_, -, -, -, h, -⟩ := intermediate_pin_ok (digestBytes ep1Tiling2Hop3VkDigest)
      (ep1Tiling2VkDig 2) (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 2))
    rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, show (2 : Fin 3).castSucc = 2 from rfl,
        show (2 : Fin 3).succ = 3 from rfl, ep1Tiling2HopClaims_three]
    have hpin2 : ep1Tiling2Pins 2 =
        { vkDigest := digestBytes ep1Tiling2Hop3VkDigest
          entryCallChannel := ep1Tiling2Chunk0Channel
          entryFnIndex := 0
          tiling2Spec? := some ep1Tiling2IntermediateSpec } := rfl
    rw [hpin2]
    exact hget h

private theorem ep1Tiling2Pins_one :
    ep1Tiling2Pins 1 =
      { vkDigest := digestBytes ep1Tiling2Hop2VkDigest
        entryCallChannel := ep1Tiling2Chunk0Channel
        entryFnIndex := 0
        tiling2Spec? := some ep1Tiling2IntermediateSpec } := rfl

private theorem ep1Tiling2Pins_two :
    ep1Tiling2Pins 2 =
      { vkDigest := digestBytes ep1Tiling2Hop3VkDigest
        entryCallChannel := ep1Tiling2Chunk0Channel
        entryFnIndex := 0
        tiling2Spec? := some ep1Tiling2IntermediateSpec } := rfl

private theorem ep1Tiling2_step0 (cb : ByteArray) :
    outerHopPinClaimsBytes (ep1Tiling2Pins 0) (ep1Tiling2VkDig 0)
      (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims cb 0)) = some (ep1Tiling2HopClaims cb 1) :=
  ep1Tiling2HopClaims_step cb 0

private theorem ep1Tiling2_step1 (cb : ByteArray) :
    outerHopPinClaimsBytes
      { vkDigest := digestBytes ep1Tiling2Hop2VkDigest
        entryCallChannel := ep1Tiling2Chunk0Channel
        entryFnIndex := 0
        tiling2Spec? := some ep1Tiling2IntermediateSpec }
      (ep1Tiling2VkDig 1) (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims cb 1)) =
      some (ep1Tiling2HopClaims cb 2) :=
  ep1Tiling2HopClaims_step cb 1

private theorem ep1Tiling2_step2 (cb : ByteArray) :
    outerHopPinClaimsBytes
      { vkDigest := digestBytes ep1Tiling2Hop3VkDigest
        entryCallChannel := ep1Tiling2Chunk0Channel
        entryFnIndex := 0
        tiling2Spec? := some ep1Tiling2IntermediateSpec }
      (ep1Tiling2VkDig 2) (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims cb 2)) =
      some (ep1Tiling2HopClaims cb 3) :=
  ep1Tiling2HopClaims_step cb 2

/-- Exact byte sizes (`160`, `160`, `216`, `216`) of all four `ep1Tiling2HopClaims` entries. -/
theorem ep1Tiling2HopClaims_size (claimBytes : ByteArray) :
    (ep1Tiling2HopClaims claimBytes 0).size = 160 ∧
    (ep1Tiling2HopClaims claimBytes 1).size = 160 ∧
    (ep1Tiling2HopClaims claimBytes 2).size = 216 ∧
    (ep1Tiling2HopClaims claimBytes 3).size = 216 := by
  refine ⟨ep1Statement_size claimBytes, ?_, ?_, ?_⟩
  · have ⟨h, hsz⟩ := wide_pin_ok (ep1Tiling2VkDig 0)
      (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 0))
    rw [ep1Tiling2HopClaims_one, h, Option.getD_some]
    exact hsz
  · have ⟨_, _, _, _, h, hsz⟩ := intermediate_pin_ok (digestBytes ep1Tiling2Hop2VkDigest)
      (ep1Tiling2VkDig 1) (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 1))
    rw [ep1Tiling2HopClaims_two, ep1Tiling2Pins_one, h, Option.getD_some]
    exact hsz
  · have ⟨_, _, _, _, h, hsz⟩ := intermediate_pin_ok (digestBytes ep1Tiling2Hop3VkDigest)
      (ep1Tiling2VkDig 2) (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 2))
    rw [ep1Tiling2HopClaims_three, ep1Tiling2Pins_two, h, Option.getD_some]
    exact hsz

theorem ep1Tiling2HopClaims_size_lt (claimBytes : ByteArray) (i : Fin 4) :
    (ep1Tiling2HopClaims claimBytes i).size < 2 ^ 35 := by
  obtain ⟨h0, h1, h2, h3⟩ := ep1Tiling2HopClaims_size claimBytes
  rcases i with ⟨i, hi⟩
  interval_cases i
  · change (ep1Tiling2HopClaims claimBytes 0).size < 2 ^ 35; rw [h0]; decide
  · change (ep1Tiling2HopClaims claimBytes 1).size < 2 ^ 35; rw [h1]; decide
  · change (ep1Tiling2HopClaims claimBytes 2).size < 2 ^ 35; rw [h2]; decide
  · change (ep1Tiling2HopClaims claimBytes 3).size < 2 ^ 35; rw [h3]; decide

/-- Terminal hop-4 `Tiling2RootSpec` alignment predicate against `ep1Tiling2TerminalSpec` and
`(ep1Tiling2VkDig 3, ep1Tiling2HopClaims claimBytes 3)`. -/
def Ep1Tiling2TerminalRootSpec (hLast : ShippedNarrowHop) (claimBytes : ByteArray)
    (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base) : Prop :=
  R_final.name = hLast.toCompressWrapNarrowHop.extName ∧
  Tiling2ClaimSpecMatches hLast.toCompressWrapNarrowHop.base.S
    hLast.toCompressWrapNarrowHop.base.idOf R_final.root.channel 16 ep1Tiling2TerminalSpec ∧
  R_final.args =
    [IxVM.Refinement.digest8Value zeroDigest8,
     IxVM.Refinement.digest8Value
       (compressWrapStmtDigest (ep1Tiling2VkDig (Fin.last 3))
         (ep1Tiling2HopClaims claimBytes (Fin.last 3)))] ∧
  R_final.root.args.flatMap WireValue.words ++ R_final.root.result.words =
    (compressWrapStatementArgs (ep1Tiling2VkDig (Fin.last 3))
      (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes (Fin.last 3)))).map
      (Nat.cast : Nat → Fp)

private theorem ep1Tiling2OuterClaims_liveClaimHolds_core
    {kA key : Key} {dO : Digest} {Pf : Profile} {G : DomainSep.KeyedInput → Digest}
    {hLast : ShippedNarrowHop} {pins : Fin 3 → OuterHopPin}
    {claimBytes outerClaims compactBytes : ByteArray}
    {R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base}
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hpreEq : ∀ cp, hLast.toCompressWrapNarrowHop.preambleOf cp =
      (compactSingleOf (keyWith key default).compactShape cp.1 cp.2).preamble)
    (hdecK : decodeKey (encodeKey (keyWith key dO)) = some (keyWith key dO))
    (hacc : Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key dO))
      outerClaims compactBytes = true)
    (hclaim : outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
      outerClaims (digestBytes pinnedAggrCVkDigest)
      (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true)
    (hRootSpec : Ep1Tiling2TerminalRootSpec hLast claimBytes R_final) :
    ShippedFinalOnlyLiveClaimHolds kA hLast (outerClaims, compactBytes)
      pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final := by
  have hpEq := pins_eq_ep1Tiling2Pins hpins
  subst hpEq
  refine ⟨hkA.symm, ep1Tiling2Pins_vkDigest_size, ep1Tiling2VkDig_step,
    ep1Tiling2HopClaims_step claimBytes, ep1Tiling2HopClaims_size_lt claimBytes,
    hRootSpec.1, hRootSpec.2.2.1, ?_⟩
  have hok : outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true (List.ofFn ep1Tiling2Pins)
      outerClaims (ep1Tiling2VkDig 0)
      (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes 0)) = true := by
    rw [list_ofFn_ep1Tiling2Pins, ep1Tiling2VkDig_zero, ep1Tiling2HopClaims_zero]
    exact hclaim
  exact ShippedFinalOnlyClaimWitness.single
    (P := Pf) (G := G) (k := key) (d := dO) (spec := ep1Tiling2TerminalSpec)
    (hpreEq (outerClaims, compactBytes)) hdecK hacc hok
    hRootSpec.2.1 hRootSpec.2.2.2

/-- Discharges `ShippedFinalOnlyLiveClaimHolds` for an Option B (`mixedStrictTransparent`) terminal
hop on `ep1Tiling2OuterClaims claimBytes`. -/
theorem ep1Tiling2OuterClaims_liveClaimHolds_mixed
    {kA : Key} {dO : Digest} {G : DomainSep.KeyedInput → Digest}
    {h : ShippedMixedStrictTransparentHop} {pins : Fin 3 → OuterHopPin}
    {claimBytes compactBytes : ByteArray}
    {R_final : Tiling2RootSpec (ShippedNarrowHop.mixedStrictTransparent h).toCompressWrapNarrowHop.base}
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hacc : h.Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith h.key dO))
      (ep1Tiling2OuterClaims claimBytes) compactBytes = true)
    (hRootSpec : Ep1Tiling2TerminalRootSpec (.mixedStrictTransparent h) claimBytes R_final) :
    ShippedFinalOnlyLiveClaimHolds kA (.mixedStrictTransparent h)
      (ep1Tiling2OuterClaims claimBytes, compactBytes)
      pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final := by
  obtain ⟨_, _, k', _, _, _, hdec', _, hw, hck, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
  rw [h.hdec] at hdec'; cases hdec'
  exact ep1Tiling2OuterClaims_liveClaimHolds_core
    (key := h.key) (dO := dO) (Pf := h.Pf) (G := G)
    (outerClaims := ep1Tiling2OuterClaims claimBytes)
    hpins hkA (fun _ => rfl) (decodeKey_encodeKey_keyWith h.hRoot hck hw dO)
    hacc (ep1Tiling2OuterClaims_ok claimBytes) hRootSpec

/-- Discharges `ShippedFinalOnlyLiveClaimHolds` for an Option C (`singleTransparent`) terminal hop
on `ep1Tiling2OuterClaims claimBytes`. -/
theorem ep1Tiling2OuterClaims_liveClaimHolds_single
    {kA : Key} {dO : Digest} {G : DomainSep.KeyedInput → Digest}
    {h : ShippedSingleTransparentHop} {pins : Fin 3 → OuterHopPin}
    {claimBytes compactBytes : ByteArray}
    {R_final : Tiling2RootSpec (ShippedNarrowHop.singleTransparent h).toCompressWrapNarrowHop.base}
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hacc : h.Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith h.key dO))
      (ep1Tiling2OuterClaims claimBytes) compactBytes = true)
    (hRootSpec : Ep1Tiling2TerminalRootSpec (.singleTransparent h) claimBytes R_final) :
    ShippedFinalOnlyLiveClaimHolds kA (.singleTransparent h)
      (ep1Tiling2OuterClaims claimBytes, compactBytes)
      pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final := by
  obtain ⟨_, _, k', _, _, _, hdec', _, hw, hck, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
  rw [h.hdec] at hdec'; cases hdec'
  exact ep1Tiling2OuterClaims_liveClaimHolds_core
    (key := h.key) (dO := dO) (Pf := h.Pf) (G := G)
    (outerClaims := ep1Tiling2OuterClaims claimBytes)
    hpins hkA (fun _ => rfl) (decodeKey_encodeKey_keyWith h.hRoot hck hw dO)
    hacc (ep1Tiling2OuterClaims_ok claimBytes) hRootSpec

/-- Unpacks `MultiHopExtractedChainValid` at `ep1Tiling2HopPins` to state explicitly that the
extracted `rootInner` sits at path `[0, 0, 0, 0]`, matches `(encodeKey kA, ep1Statement claimBytes)`
with an active `MultiStark::ix_aggr` execution (up to `MultiHopExtractSecondPreimage`), and
satisfies `¬ InnerFails`. -/
theorem multiHopExtractedChainValid_ep1_spec
    {progA : Aiur.Modules.Program Fp} {hops : Fin compactFourHops → ShippedNarrowHop}
    {pins : Fin 3 → OuterHopPin} {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {claimBytes : ByteArray}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode 3 → Prop}
    {ch : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3)}
    {n₀ : MultiHopExtractNode 3} {d : ℕ} {l : Log ByteAns}
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hValid : MultiHopExtractedChainValid hops pins preparedA argsOf execChildren kA kV
      ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) InnerFails Valid ch n₀ d l) :
    HopChainValid ep1Tiling2HopPins (digestBytes pinnedAggrCVkDigest)
      (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes))
      (digestBytes ep1Tiling2Hop3VkDigest)
      (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes (Fin.last 3))) ∧
    ∃ rootInner : ByteNode,
      nodeAt ch l n₀ [0, 0, 0, 0] = some (.inner rootInner) ∧
      Valid l (.inner rootInner) ∧
      ((rootInner.1 = encodeKey kA ∧
        rootInner.2.1 = ep1Statement claimBytes ∧
        IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner ∧
        (∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
           (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
          preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf (ep1Statement claimBytes))
            value heap calls ∧
          execChildren calls (projectMultiHopInnerCh ch l rootInner))) ∨
       MultiHopExtractSecondPreimage hops kA ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes)) ∧
      ¬ InnerFails (projectMultiHopInnerCh ch) rootInner d l := by
  obtain ⟨-, -, -, hHop, -, -, rootInner, hpath, hVal, hCore, hNotIn⟩ := hValid
  rw [hpins] at hHop
  refine ⟨hHop, rootInner, hpath, hVal, ?_, hNotIn⟩
  rcases hCore with ⟨-, hr1, -, hr2, hAggr, hNotVm, hObs⟩ | hCol
  · rw [ep1Tiling2HopClaims_zero] at hr2
    rw [hr2] at hObs
    exact Or.inl ⟨hr1, hr2, hAggr, hNotVm, hObs⟩
  · exact Or.inr hCol

/-- Extracts the derived 4-hop `lean-tiling2-v1` terminal outer `(claimsBytes, compactBytes)` pair
from a raw EP1 frame. -/
def ep1Tiling2FrameOutput {A : Type} (frameOf : A → ByteArray) (a : A) : ByteArray × ByteArray :=
  match decodeEp1Frame (frameOf a) with
  | some (_, claimBytes, compactBytes) => (ep1Tiling2OuterClaims claimBytes, compactBytes)
  | none => (ByteArray.empty, ByteArray.empty)

/-- **Transparent-`specFinal` 4-hop strict-frame ROM extraction bound:** complements
`MultiHopExtractConclusion` (whose `specFinal` is existentially hidden) by exposing
`outerTransparentImportedSpec Pf keyO sysO TO hvO` explicitly and bounding the probability that an
adversary outputting a raw EP1 frame `frameOf a` produces a strict-accepting terminal frame for any
(adaptively chosen) `claimBytes` and matching `R_final` while `MultiHopExtractedChainValid` fails. -/
def Ep1Tiling2FrameExtractBound
    (Pf : Profile) (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idxV rowCap : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  let hLast := hops (Fin.last 3)
  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
  ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
        OracleComp ByteAns Bool)
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO),
    let specFinal := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds
        hLast.toCompressWrapNarrowHop.extName hLast.toCompressWrapNarrowHop.base
        (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3))
      (calls : Log ByteAns → MultiHopExtractNode 3 → MultiHopExtractNode 3 → Log ByteAns),
      let R := multiHopExtractRecSystem 3 specFinal hvO children calls
      ∀ (Class : AdversaryClass ByteAns Digest (MultiHopExtractNode 3)) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter specFinal.setupO R Class
        (MultiHopExtractLeaf 3 kA kV)
        (MultiHopExtractHoldsWithCap 3 rowCap kA kV sysV TV idxV)
        (MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV) κ →
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ (frameOf : A → ByteArray),
        Class A (fun ko => adv (specFinal.vkBytesO ko))
          (fun p => .finalHop p.1 (ep1Tiling2FrameOutput frameOf p.2)) →
        ∀ d : ℕ,
        let workFinal : ℝ := (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → MultiHopExtractNode 3 → Prop)
          (ch : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3)),
          (∀ l n, Valid l n → ¬ MultiHopExtractLeaf 3 kA kV n →
            MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ MultiHopExtractLeaf 3 kA kV n →
            ch l n = R.children l n) ∧
          (∀ l n, MultiHopExtractLeaf 3 kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              ∃ (claimBytes compactBytes : ByteArray)
                (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
                decodeEp1Frame (frameOf out.1.2) =
                  some (encodeKey (keyWith keyO out.1.1), claimBytes, compactBytes) ∧
                (∃ G : DomainSep.KeyedInput → Digest,
                  (∀ x y, l.dlookup x = some y → G x = y) ∧
                  ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                    (encodeKey (keyWith keyO out.1.1))
                    (ep1Tiling2OuterClaims claimBytes) compactBytes = true) ∧
                Ep1Tiling2TerminalRootSpec hLast claimBytes R_final ∧
                ¬ MultiHopExtractedChainValid hops pins preparedA argsOf execChildren kA kV
                    ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) InnerFails Valid ch
                    (.finalHop out.1.1 (ep1Tiling2OuterClaims claimBytes, compactBytes)) d l)
            (byteExperiment specFinal.verifyO
              (specFinal.setupO.bind fun ko =>
                (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specFinal.attemptO p.1 (ep1Tiling2FrameOutput frameOf p.2))) []
          p ≤ workFinal / 2 ^ 124 + ∑ k : Fin (4 + d), κ k Q ∧
          p ≤ workFinal / 2 ^ 123 + ∑ k : Fin (4 + d), κ k Q ∧
          p ≤ workFinal / 2 ^ 122 + ∑ k : Fin (4 + d), κ k Q

private theorem ep1Tiling2_4hop_not_fails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {hops : Fin compactFourHops → ShippedNarrowHop} {pins : Fin 3 → OuterHopPin}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {idxV : Nat}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    (d : ℕ)
    (Valid' : Log ByteAns → MultiHopExtractNode 3 → Prop)
    (ch' : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3))
    (l' : Log ByteAns) (n₀ : MultiHopExtractNode 3)
    (hall : ∀ p n, p.length ≤ 4 + d → nodeAt ch' l' n₀ p = some n → Valid' l' n)
    (hleafV : ∀ l'' n, Valid' l'' n → MultiHopExtractLeaf 3 kA kV n →
      MultiHopExtractLeafValidFullVSet 3 hΩ kA kV idxV n)
    (hwit : ∀ l'' n, Valid' l'' n → ¬ MultiHopExtractLeaf 3 kA kV n →
      MultiHopWitnessedRel (hops (Fin.last 3)) pins preparedA argsOf execChildren kA kV n (ch' l'' n))
    (hprune : ∀ l'' n, MultiHopExtractLeaf 3 kA kV n → ch' l'' n = []) :
    ¬ (∃ (claimBytes : ByteArray)
        (R_final : Tiling2RootSpec (hops (Fin.last 3)).toCompressWrapNarrowHop.base),
        MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
          ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final InnerFails Valid' ch'
          n₀ d l') := by
  rintro ⟨claimBytes, R_final, hMF⟩
  cases n₀ with
  | finalHop _ _ =>
    exact not_multiHopExtractedFails_of_valid hΩ hAggrKey hHopsPins hImp hall hleafV hwit hprune hMF
  | midHop _ _ => exact hMF
  | inner _ => exact hMF

private theorem ep1Tiling2_frame_event_imp
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {hops : Fin compactFourHops → ShippedNarrowHop} {pins : Fin 3 → OuterHopPin}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hpreEq : ∀ cp, (hops (Fin.last 3)).toCompressWrapNarrowHop.preambleOf cp =
      (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith keyO d)) = some (keyWith keyO d))
    {S' : Digest → ByteArray × ByteArray → Prop}
    {vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
    {Valid : Log ByteAns → MultiHopExtractNode 3 → Prop}
    {ch : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3)}
    {dO : Digest} {claimBytes compactBytes : ByteArray}
    {R_final : Tiling2RootSpec (hops (Fin.last 3)).toCompressWrapNarrowHop.base}
    {d : ℕ} {l : Log ByteAns}
    {G : DomainSep.KeyedInput → Digest}
    (hGlog : ∀ x y, l.dlookup x = some y → G x = y)
    (hStrict : ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
      (encodeKey (keyWith keyO dO)) (ep1Tiling2OuterClaims claimBytes) compactBytes = true)
    (hRS : Ep1Tiling2TerminalRootSpec (hops (Fin.last 3)) claimBytes R_final)
    (hNotValid : ¬ MultiHopExtractedChainValid hops pins preparedA argsOf execChildren kA kV
      ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) InnerFails Valid ch
      (.finalHop dO (ep1Tiling2OuterClaims claimBytes, compactBytes)) d l) :
    ((outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt S').OuterAccepts
      dO (ep1Tiling2OuterClaims claimBytes, compactBytes) l ∧
    ∃ (cb : ByteArray) (Rf : Tiling2RootSpec (hops (Fin.last 3)).toCompressWrapNarrowHop.base),
      MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
        ep1Tiling2VkDig (ep1Tiling2HopClaims cb) Rf InnerFails Valid ch
        (.finalHop dO (ep1Tiling2OuterClaims claimBytes, compactBytes)) d l := by
  have hPlain := (verifyCompactSingleBytesOf_of_strict hStrict).1
  have hok := ep1Tiling2OuterClaims_ok claimBytes
  generalize ep1Tiling2OuterClaims claimBytes = oc at hPlain hok hNotValid ⊢
  dsimp only [ThreeStageOuterSpec.withStmt, outerTransparentImportedSpec, MultiHopExtractedFails]
  exact ⟨⟨G, hGlog, hPlain⟩, claimBytes, R_final,
    ep1Tiling2OuterClaims_liveClaimHolds_core
      (key := keyO) (dO := dO) (Pf := Pf) (G := G) (outerClaims := oc)
      hpins hkA hpreEq (hdecK dO) hPlain hok hRS,
    hNotValid⟩

private theorem ep1Tiling2_4hop_extract_transparent_final_of_leaf
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {hops : Fin compactFourHops → ShippedNarrowHop} {pins : Fin 3 → OuterHopPin}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV rowCap : Nat}
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (hpreEq : ∀ cp, (hops (Fin.last 3)).toCompressWrapNarrowHop.preambleOf cp =
      (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith keyO d)) = some (keyWith keyO d))
    (hsysK : ∀ d, (keyWith keyO d).toSystem = some (sysO.withFixedCommit d))
    (hOuter :
      let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
            OracleComp ByteAns Bool),
        ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2CompressWrapMirrorLenientHolds
                    (hops (Fin.last 3)).toCompressWrapNarrowHop.extName
                    (hops (Fin.last 3)).toCompressWrapNarrowHop.base
                    (compactSingleOf (keyWith keyO default).compactShape
                      (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment vO (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ) / 2 ^ 124)
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Ep1Tiling2FrameExtractBound Pf keyO sysO TO hops pins progA kA kV sysV TV idxV rowCap InnerFails := by
  unfold Ep1Tiling2FrameExtractBound
  intro hLast NTO NO
  obtain ⟨vO, hvO, hSound⟩ := hOuter
  refine ⟨vO, hvO, ?_⟩
  intro specFinal preparedA argsOf execChildren children calls R Class κ hCK A adv Q WO hQ hWO
    frameOf hCl d workFinal
  have hLeafValid : ∀ n, MultiHopExtractLeaf 3 kA kV n →
      MultiHopExtractHoldsWithCap 3 rowCap kA kV sysV TV idxV n →
      MultiHopExtractLeafValidFullVSet 3 hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | finalHop _ _ => exact False.elim hL
    | midHop _ _ => exact False.elim hL
    | inner bn => exact hLeafSound bn hL hH
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun Valid' ch' n₀ _ l =>
        ∃ (claimBytes : ByteArray) (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
          MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
            ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final InnerFails Valid' ch'
            n₀ d l)
      (4 + d) (ep1Tiling2_4hop_not_fails hΩ hAggrKey hHopsPins hImp d)
      (fun ko => adv (specFinal.vkBytesO ko)) (fun ko => hQ (specFinal.vkBytesO ko))
      (fun p => .finalHop p.1 (ep1Tiling2FrameOutput frameOf p.2)) hCl
      (fun r l => specFinal.OuterAccepts r.1.1 (ep1Tiling2FrameOutput frameOf r.1.2) l)
      (hSound A adv Q WO hQ hWO (ep1Tiling2FrameOutput frameOf))
      (fun _ _ hout hAcc =>
        outerTransparent_outcome_accepts_implies_true hdecK hsysK hvO adv
          (ep1Tiling2FrameOutput frameOf) hout hAcc)
  have h124 :
      prob (fun out l =>
          ∃ (claimBytes compactBytes : ByteArray)
            (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
            decodeEp1Frame (frameOf out.1.2) =
              some (encodeKey (keyWith keyO out.1.1), claimBytes, compactBytes) ∧
            (∃ G : DomainSep.KeyedInput → Digest,
              (∀ x y, l.dlookup x = some y → G x = y) ∧
              ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                (encodeKey (keyWith keyO out.1.1))
                (ep1Tiling2OuterClaims claimBytes) compactBytes = true) ∧
            Ep1Tiling2TerminalRootSpec hLast claimBytes R_final ∧
            ¬ MultiHopExtractedChainValid hops pins preparedA argsOf execChildren kA kV
                ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) InnerFails Valid ch
                (.finalHop out.1.1 (ep1Tiling2OuterClaims claimBytes, compactBytes)) d l)
        (byteExperiment specFinal.verifyO
          (specFinal.setupO.bind fun ko =>
            (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => specFinal.attemptO p.1 (ep1Tiling2FrameOutput frameOf p.2))) [] ≤
      workFinal / 2 ^ 124 + ∑ k : Fin (4 + d), κ k Q :=
    le_trans (prob_mono
      (fun out l ⟨claimBytes, compactBytes, R_final, hdecF, ⟨G, hGlog, hStrict⟩, hRS, hNotValid⟩ => by
        have hout : ep1Tiling2FrameOutput frameOf out.1.2 =
            (ep1Tiling2OuterClaims claimBytes, compactBytes) := by
          dsimp only [ep1Tiling2FrameOutput]; rw [hdecF]
        rw [hout]
        exact ep1Tiling2_frame_event_imp hpins hkA hpreEq hdecK hvO hGlog hStrict hRS hNotValid)
      _ []) hProb
  obtain ⟨h124_1237, h1237_123, h123_122⟩ := outer_div_bits_chain (Nat.cast_nonneg _)
  have h124_123 := h124_1237.trans h1237_123
  exact ⟨Valid, ch, hW, hG, hL, h124,
    h124.trans (add_le_add h124_123 le_rfl),
    h124.trans (add_le_add (h124_123.trans h123_122) le_rfl)⟩

private theorem outer_bound_of_mixed_strict (h : ShippedMixedStrictTransparentHop) :
    let NTO := fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
    let NO := ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool),
      ComputesByteVerifier (fixedSingleCheckOf h.Pf h.key h.sys h.T) (NTO + NO) vO ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                h.Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith h.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2CompressWrapMirrorLenientHolds
                  h.outerProg.entry h.LO.base
                  (compactSingleOf (keyWith h.key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment vO (keyedAdversary h.key h.sys h.T adv)
              fun p => (p.1, compactSingleOf (keyWith h.key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124
      h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  let prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
  exact ⟨vO, hvO, fun A adv Q WO hQ hWO output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
        h.prep prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _).trans
      (hObs A adv Q WO hQ hWO output)⟩

private theorem outer_bound_of_single_transparent (h : ShippedSingleTransparentHop) :
    let NTO := fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
    let NO := ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool),
      ComputesByteVerifier (fixedSingleCheckOf h.Pf h.key h.sys h.T) (NTO + NO) vO ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                h.Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith h.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2CompressWrapMirrorLenientHolds
                  h.outerProg.entry h.LO.base
                  (compactSingleOf (keyWith h.key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment vO (keyedAdversary h.key h.sys h.T adv)
              fun p => (p.1, compactSingleOf (keyWith h.key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Single_obs_sound_bits_124
      h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  let prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
  exact ⟨vO, hvO, fun A adv Q WO hQ hWO output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
        h.prep prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _).trans
      (hObs A adv Q WO hQ hWO output)⟩

private theorem ep1Tiling2_strict_profile_of_mixed {profile : String} {Pf0 : Profile}
    (h : ShippedMixedStrictTransparentHop)
    (hP0 : outerProfile false profile = some Pf0) (hprof : h.profile = profile) :
    h.Pf = { Pf0 with rejectInactivePreprocessed := true } := by
  have h1 := h.hP
  rw [hprof, outerProfileStrict, hP0] at h1
  exact (Option.some.inj h1).symm

private theorem ep1Tiling2_strict_profile_of_single {profile : String} {Pf0 : Profile}
    (h : ShippedSingleTransparentHop)
    (hP0 : outerProfile false profile = some Pf0)
    (hprof : h.profile = profile) (hbal : h.balance = false) :
    { h.Pf with rejectInactivePreprocessed := true } =
      { Pf0 with rejectInactivePreprocessed := true } := by
  have h1 := h.hP
  rw [hprof, hbal, outerTiling2Profile, hP0] at h1
  have hPf := (Option.some.inj h1).symm
  rw [hPf]
  cases Pf0 with
  | mk fri bounds listSize zk rej pin stmt =>
    have hP0' := hP0
    unfold outerProfile at hP0'
    split at hP0' <;> simp at hP0' <;>
      (rcases hP0' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)

/-! ## Section 3: 1-Hop EP1 Claim Extraction Corollaries (`"compact"` & `"balanced"`) -/

/-- Shared 1-hop Endpoint 1 extraction conclusion pairing concrete strict-frame acceptance,
pinned `ep1Allowed` / `ep1Statement` / `batchClaimsFp` facts, the exact
`CompiledIxVMOuterExtractAuto` conclusion, and the strict-frame ROM extraction bound
`Ep1SingleHopFrameExtractBound`. -/
def Ep1SingleHopCombinedConclusion
    (profile : String) (Pf : Profile) (pinnedVkHash : Blake3.Blake3Hash)
    (bs : ByteArray)
    (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idxV : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (vkV : ByteArray) : Prop :=
  ∃ vkBytes claimBytes compactBytes,
    decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
    Blake3.Pure.hash vkBytes = pinnedVkHash ∧
    outerAcceptsStrict false profile vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
    Pf.verifyCompactSingleBytesOf keyedDigest vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
    outerFixedActiveOk vkBytes compactBytes = true ∧
    outerClaimOkWideWithEntry ep1RecursionEntryIndex (ep1OuterClaims claimBytes)
      (digestBytes pinnedAggrCVkDigest) (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
    outerClaimOk (ep1OuterClaims claimBytes)
      (digestBytes pinnedAggrCVkDigest) (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
    ep1Allowed =
      _root_.Aggr.allowedOfDigests
        (_root_.Address.b2m16Pure vkV).hash 0
        (_root_.Address.b2m16Pure (encodeKey kA)).hash 0 ∧
    ep1Statement claimBytes =
      ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0 claimBytes ∧
    (∀ dO : Digest, vkBytes = encodeKey (keyWith keyO dO) →
      batchClaimsFp (compactSingleOf (keyWith keyO default).compactShape
        (ep1OuterClaims claimBytes) compactBytes).preamble =
        [(1 : Fp) :: (recursionEntryIndex : Fp) ::
          (List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey kA))) ++
           List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (ep1Statement claimBytes))))] ∧
      (∀ l : Log ByteAns, (∀ x y, l.dlookup x = some y → keyedDigest x = y) →
        ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO dO))
            (ep1OuterClaims claimBytes) compactBytes = true)) ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA kA kV sysV TV idxV (2 ^ 39)
      InnerFails ∧
    Ep1SingleHopFrameExtractBound Pf keyO sysO TO progA kA kV sysV TV idxV (2 ^ 39) InnerFails

private theorem mk_ep1_1hop_combined
    {profile : String} {Pf : Profile} {pinnedVkHash : Blake3.Blake3Hash}
    {bs vkBytes claimBytes compactBytes vkV : ByteArray}
    {keyO kA kV : Key} {sysO sysV : System Goldilocks Digest} {TO TV : FixedTrace Goldilocks}
    {progA : Aiur.Modules.Program Fp} {idxV : Nat}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hP : outerProfile false profile = some Pf)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hpure : Blake3.Pure.hash vkBytes = pinnedVkHash)
    (hacc : outerAcceptsStrict false profile vkBytes (ep1OuterClaims claimBytes) compactBytes = true)
    (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16)
    (hConc : SingleHopTransparentExtractConclusion Pf keyO sysO TO progA kA kV sysV TV
      idxV (2 ^ 39) InnerFails) :
    Ep1SingleHopCombinedConclusion profile Pf pinnedVkHash bs keyO sysO TO progA kA kV sysV TV
      idxV InnerFails vkV := by
  obtain ⟨hPlain, -, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf hP hacc
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hacc, hPlain, hAct,
    ep1OuterClaims_eq_outerCompact claimBytes, ep1OuterClaims_outerClaimOk claimBytes,
    ep1Allowed_eq_pinned_of_keys hkVPin hkAB2m16, ep1Statement_pure_eq claimBytes, ?_, hConc,
    ep1SingleHopFrame_prob_bound_of_conclusion hckO hwO hrootO hkA hConc⟩
  intro dO hvk
  have hdecK := decodeKey_encodeKey_keyWith hrootO hckO hwO dO
  have hPlain' : Pf.verifyCompactSingleBytesOf keyedDigest (encodeKey (keyWith keyO dO))
      (ep1OuterClaims claimBytes) compactBytes = true := by rwa [← hvk]
  exact ⟨batchClaimsFp_compactSingleOf_ep1OuterClaims_of_kA hkA hdecK hPlain',
    fun _ hLog => outerAccepts_witness_of_outerAcceptsStrict hP hacc hvk hLog⟩

/-- **1-hop `"compact"` (`verifyEp1ClaimCompactPinned`) → `fixed_ixvm_aggr` → `VSet.{u}` `no-False`
extraction corollary** (live-pin `rowCap = 2^39`, `frontAutoCertified`, per-chip fused/streamed). -/
theorem compiled_ixvm_ep1_claim_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimCompactPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : ep1CompactProfile.keyChecksOneShardImported .ultraZk (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1SingleHopCombinedConclusion "compact" ep1CompactProfile pinnedCompactVkHash bs
      keyO sysO TO progA kA kV sysV TV idxV
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hConc⟩ :=
    compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto
      hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      outerProfile_compact outerPreset_compact LO hret hsysO hckO hwO hrootO hkcO hprog hAggrKey
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimCompactPinned_frame_accepts_pure hbs
  exact ⟨h1, h2, h3, h4, h5, h6,
    mk_ep1_1hop_combined outerProfile_compact hdec hpure hacc hckO hwO hrootO hkA hkAB2m16 hkVPin hConc⟩

/-- **1-hop `"compact"` (`verifyEp1ClaimCompactPinned`) → `fixed_ixvm_aggr` → `TopoShardOrdered`
sharded `CheckEnv` extraction corollary.** -/
theorem compiled_ixvm_ep1_claim_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimCompactPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : ep1CompactProfile.keyChecksOneShardImported .ultraZk (encodeKey keyO) TO false true = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1SingleHopCombinedConclusion "compact" ep1CompactProfile pinnedCompactVkHash bs
      keyO sysO TO progA kA kV sysV TV idxV
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) vkV := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hConc⟩ :=
    compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
      hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      outerProfile_compact outerPreset_compact LO hret hsysO hckO hwO hrootO hkcO
      (cfg := cfg) (view := view) (hashedBlobs := hashedBlobs) (refs := refs)
      (b₀ := b₀) (entries := entries) (Dep := Dep) hprog hAggrKey
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimCompactPinned_frame_accepts_pure hbs
  exact ⟨h1, h2, h3, h4, h5, h6,
    mk_ep1_1hop_combined outerProfile_compact hdec hpure hacc hckO hwO hrootO hkA hkAB2m16 hkVPin hConc⟩

/-- **1-hop `"balanced"` (`verifyEp1ClaimBalancedPinned`) → `fixed_ixvm_aggr` → `VSet.{u}` `no-False`
extraction corollary.** -/
theorem compiled_ixvm_ep1_claim_balanced_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimBalancedPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : ep1BalancedProfile.keyChecksOneShardImported .balanced (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1SingleHopCombinedConclusion "balanced" ep1BalancedProfile pinnedBalancedVkHash bs
      keyO sysO TO progA kA kV sysV TV idxV
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hConc⟩ :=
    compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto
      hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      outerProfile_balanced outerPreset_balanced LO hret hsysO hckO hwO hrootO hkcO hprog hAggrKey
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimBalancedPinned_frame_accepts_pure hbs
  exact ⟨h1, h2, h3, h4, h5, h6,
    mk_ep1_1hop_combined outerProfile_balanced hdec hpure hacc hckO hwO hrootO hkA hkAB2m16 hkVPin hConc⟩

/-- **1-hop `"balanced"` (`verifyEp1ClaimBalancedPinned`) → `fixed_ixvm_aggr` → `TopoShardOrdered`
sharded `CheckEnv` extraction corollary.** -/
theorem compiled_ixvm_ep1_claim_balanced_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimBalancedPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : ep1BalancedProfile.keyChecksOneShardImported .balanced (encodeKey keyO) TO false true = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1SingleHopCombinedConclusion "balanced" ep1BalancedProfile pinnedBalancedVkHash bs
      keyO sysO TO progA kA kV sysV TV idxV
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) vkV := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hConc⟩ :=
    compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
      hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      outerProfile_balanced outerPreset_balanced LO hret hsysO hckO hwO hrootO hkcO
      (cfg := cfg) (view := view) (hashedBlobs := hashedBlobs) (refs := refs)
      (b₀ := b₀) (entries := entries) (Dep := Dep) hprog hAggrKey
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimBalancedPinned_frame_accepts_pure hbs
  exact ⟨h1, h2, h3, h4, h5, h6,
    mk_ep1_1hop_combined outerProfile_balanced hdec hpure hacc hckO hwO hrootO hkA hkAB2m16 hkVPin hConc⟩

/-- **Route D `Ep1Bridge`-shaped 1-hop `"compact"` extraction theorem** (literal top-level type
`∀ (bs : ByteArray), verifyEp1ClaimCompactPinned bs = true → P`, zero universe parameters, zero
preceding binders). Unconditionally extracts the decoded frame, pinned `Blake3.Pure.hash`,
strict/non-strict `verifyCompactSingleBytesOf`, and `ep1OuterClaims` / `ep1Statement` facts
(including `Ix.Claim.ser (.checkEnv ...)`), and conditionally on the explicit circuit-link,
fixed-root, and `ChildKnowledgeAfter` hypotheses yields the full `VSet.{0}` extraction conclusion
and strict-frame ROM probability bound. -/
theorem verifyEp1ClaimCompactPinned_extract_fixed_ixvm_aggr_vset_ep1
    (bs : ByteArray) (hbs : verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1CompactProfile.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0]
          ++ digestWords (digestBytes pinnedAggrCVkDigest)
          ++ digestWords (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes))) ∧
      ep1Statement claimBytes =
        ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0 claimBytes ∧
      (∀ (ctx : Ix.ClaimContext) (root : _root_.Address) (asm : Option _root_.Address),
        claimBytes = Ix.Claim.ser (.checkEnv ctx root asm) →
        ep1Statement claimBytes =
          ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0
            (Ix.Claim.ser (.checkEnv ctx root asm))) ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0}) (kA : Key)
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (fixed : ByteArray) (keyO : Key) (sysO : System Goldilocks Digest)
          (TO : FixedTrace Goldilocks),
        outerKeyCheck false "compact" vkBytes fixed = true →
        decodeKey vkBytes = some keyO →
        keyO.toSystem = some sysO →
        fixedTraceOfBytes fixed = some TO →
        keyO.preprocessedCommit.isSome = true →
        ∀ (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
          (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))),
        retainedOkB retainedNamesRec LO.cert = true →
        ∀ (progA : Aiur.Modules.Program Fp),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1SingleHopCombinedConclusion "compact" ep1CompactProfile pinnedCompactVkHash bs
          keyO sysO TO progA kA kV sysV TV idxV
          (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimCompactPinned_frame_accepts_pure hbs
  obtain ⟨hPlain, -, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_compact hacc
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, hPlain, hAct,
    rfl, ep1Statement_pure_eq claimBytes, fun ctx root asm hce => by
      rw [hce]; exact ep1Statement_pure_eq _, ?_⟩
  intro hΩ kA bytes roots limits noInlineAddrs frontOpts fr hFrontDrv
    env? rootIdx sched compression fuelErase fuelEraseMin deadFieldErase constFold
    partialEvalTargeted profileRows l hLinkDrv hStrict manifestRoot transCIds hBind hRunTrans
    hLinked groupsV exV pCfg idV pcV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    fixed keyO sysO TO hkO hdecO hsysO hfixedO hhasO LO hret progA hprog hAggrKey hkA hkAB2m16 hkVPin
  obtain ⟨sysO', hsysO', hckO, hwO, hrootO, hkcO⟩ :=
    outerKeyCheck_implies_imported_hypotheses outerProfile_compact outerPreset_compact
      hkO hdecO hfixedO hhasO
  rw [hsysO] at hsysO'; cases hsysO'
  exact (compiled_ixvm_ep1_claim_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
    bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    LO hret hsysO hckO hwO hrootO hkcO hprog hAggrKey hkA hkAB2m16 hkVPin).2.2.2.2.2.2

/-- **Route D `Ep1Bridge`-shaped 1-hop `"balanced"` extraction theorem** (literal top-level type
`∀ (bs : ByteArray), verifyEp1ClaimBalancedPinned bs = true → P`, zero universe parameters, zero
preceding binders). -/
theorem verifyEp1ClaimBalancedPinned_extract_fixed_ixvm_aggr_vset_ep1
    (bs : ByteArray) (hbs : verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1BalancedProfile.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0]
          ++ digestWords (digestBytes pinnedAggrCVkDigest)
          ++ digestWords (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes))) ∧
      ep1Statement claimBytes =
        ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0 claimBytes ∧
      (∀ (ctx : Ix.ClaimContext) (root : _root_.Address) (asm : Option _root_.Address),
        claimBytes = Ix.Claim.ser (.checkEnv ctx root asm) →
        ep1Statement claimBytes =
          ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0
            (Ix.Claim.ser (.checkEnv ctx root asm))) ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0}) (kA : Key)
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (fixed : ByteArray) (keyO : Key) (sysO : System Goldilocks Digest)
          (TO : FixedTrace Goldilocks),
        outerKeyCheck false "balanced" vkBytes fixed = true →
        decodeKey vkBytes = some keyO →
        keyO.toSystem = some sysO →
        fixedTraceOfBytes fixed = some TO →
        keyO.preprocessedCommit.isSome = true →
        ∀ (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
          (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))),
        retainedOkB retainedNamesRec LO.cert = true →
        ∀ (progA : Aiur.Modules.Program Fp),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1SingleHopCombinedConclusion "balanced" ep1BalancedProfile pinnedBalancedVkHash bs
          keyO sysO TO progA kA kV sysV TV idxV
          (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimBalancedPinned_frame_accepts_pure hbs
  obtain ⟨hPlain, -, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_balanced hacc
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, hPlain, hAct,
    rfl, ep1Statement_pure_eq claimBytes, fun ctx root asm hce => by
      rw [hce]; exact ep1Statement_pure_eq _, ?_⟩
  intro hΩ kA bytes roots limits noInlineAddrs frontOpts fr hFrontDrv
    env? rootIdx sched compression fuelErase fuelEraseMin deadFieldErase constFold
    partialEvalTargeted profileRows l hLinkDrv hStrict manifestRoot transCIds hBind hRunTrans
    hLinked groupsV exV pCfg idV pcV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    fixed keyO sysO TO hkO hdecO hsysO hfixedO hhasO LO hret progA hprog hAggrKey hkA hkAB2m16 hkVPin
  obtain ⟨sysO', hsysO', hckO, hwO, hrootO, hkcO⟩ :=
    outerKeyCheck_implies_imported_hypotheses outerProfile_balanced outerPreset_balanced
      hkO hdecO hfixedO hhasO
  rw [hsysO] at hsysO'; cases hsysO'
  exact (compiled_ixvm_ep1_claim_balanced_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
    bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    LO hret hsysO hckO hwO hrootO hkcO hprog hAggrKey hkA hkAB2m16 hkVPin).2.2.2.2.2.2

/-! ## Section 4: 4-Hop Tiling2 EP1 Claim Extraction Corollaries (`"compact-lb5"` & `"balanced-lb5"`) -/

/-- Shared 4-hop `lean-tiling2-v1` Endpoint 1 extraction conclusion pairing:
1. concrete strict-frame acceptance and `outerClaimOkTiling2Checked` against `ep1Tiling2HopPins`,
2. the exact `MultiHopExtractConclusion` returned by `CompiledIxVMOuterExtractAuto`, and
3. explicit transparent-`specFinal` `ShippedFinalOnlyLiveClaimHolds` + `Ep1Tiling2FrameExtractBound`
   for both Option B (`mixedStrictTransparent`) and Option C (`singleTransparent`, `balance = false`)
   terminal hops at the pinned `lb = 5` profile. -/
def Ep1Tiling2CombinedConclusion
    (profile : String) (Pf0 : Profile) (pinnedVkHash : Blake3.Blake3Hash)
    (bs : ByteArray)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idxV : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (vkV : ByteArray) : Prop :=
  let PfStrict : Profile := { Pf0 with rejectInactivePreprocessed := true }
  ∃ vkBytes claimBytes compactBytes,
    decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
    Blake3.Pure.hash vkBytes = pinnedVkHash ∧
    outerAcceptsStrict false profile vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
    Pf0.verifyCompactSingleBytesOf keyedDigest
      vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
    PfStrict.verifyCompactSingleBytesOf keyedDigest
      vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
    outerFixedActiveOk vkBytes compactBytes = true ∧
    outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true (List.ofFn pins)
      (ep1Tiling2OuterClaims claimBytes)
      (_root_.AddressV05.blake3Pure (encodeKey kA)).hash
      (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
    ep1Allowed =
      _root_.Aggr.allowedOfDigests
        (_root_.Address.b2m16Pure vkV).hash 0
        (_root_.Address.b2m16Pure (encodeKey kA)).hash 0 ∧
    ep1Statement claimBytes =
      ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0 claimBytes ∧
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV (2 ^ 39) InnerFails ∧
    (∀ (h : ShippedMixedStrictTransparentHop),
      hops (Fin.last 3) = .mixedStrictTransparent h →
      h.profile = profile →
      h.Pf = PfStrict ∧
      (∀ (dO : Digest) (R_final : Tiling2RootSpec (hops (Fin.last 3)).toCompressWrapNarrowHop.base),
        vkBytes = encodeKey (keyWith h.key dO) →
        Ep1Tiling2TerminalRootSpec (hops (Fin.last 3)) claimBytes R_final →
        ShippedFinalOnlyLiveClaimHolds kA (hops (Fin.last 3))
          (ep1Tiling2OuterClaims claimBytes, compactBytes)
          pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final) ∧
      Ep1Tiling2FrameExtractBound PfStrict h.key h.sys h.T hops pins progA kA kV sysV TV
        idxV (2 ^ 39) InnerFails) ∧
    (∀ (h : ShippedSingleTransparentHop),
      hops (Fin.last 3) = .singleTransparent h →
      h.profile = profile →
      h.balance = false →
      { h.Pf with rejectInactivePreprocessed := true } = PfStrict ∧
      (∀ (dO : Digest) (R_final : Tiling2RootSpec (hops (Fin.last 3)).toCompressWrapNarrowHop.base),
        vkBytes = encodeKey (keyWith h.key dO) →
        Ep1Tiling2TerminalRootSpec (hops (Fin.last 3)) claimBytes R_final →
        ShippedFinalOnlyLiveClaimHolds kA (hops (Fin.last 3))
          (ep1Tiling2OuterClaims claimBytes, compactBytes)
          pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final) ∧
      Ep1Tiling2FrameExtractBound h.Pf h.key h.sys h.T hops pins progA kA kV sysV TV
        idxV (2 ^ 39) InnerFails)

private theorem preambleOf_mixed (h : ShippedMixedStrictTransparentHop)
    (cp : ByteArray × ByteArray) :
    (ShippedNarrowHop.mixedStrictTransparent h).toCompressWrapNarrowHop.preambleOf cp =
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble := rfl

private theorem preambleOf_single (h : ShippedSingleTransparentHop)
    (cp : ByteArray × ByteArray) :
    (ShippedNarrowHop.singleTransparent h).toCompressWrapNarrowHop.preambleOf cp =
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble := rfl

private theorem mk_ep1_4hop_combined
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf0 : Profile} {pinnedVkHash : Blake3.Blake3Hash}
    {bs vkBytes claimBytes compactBytes vkV : ByteArray}
    {hops : Fin compactFourHops → ShippedNarrowHop} {pins : Fin 3 → OuterHopPin}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV : Nat}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hP0 : outerProfile false profile = some Pf0)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hpure : Blake3.Pure.hash vkBytes = pinnedVkHash)
    (hacc : outerAcceptsStrict false profile vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true)
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16)
    (hLeaf : ∀ {pre : BatchPreamble Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      IxVMCompiledConclusion Ix.Kernel.VSet.{u} d)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    (hMH : MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV (2 ^ 39) InnerFails) :
    Ep1Tiling2CombinedConclusion profile Pf0 pinnedVkHash bs hops pins progA kA kV sysV TV
      idxV InnerFails vkV := by
  obtain ⟨hPlain, hStrict, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf hP0 hacc
  have hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn := fun _ _ hH hVm dd hcl =>
    ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hLeaf (hH hVm dd hcl))
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hacc, hPlain, hStrict, hAct,
    by rw [hpins, hkA]; exact ep1Tiling2OuterClaims_ok claimBytes,
    ep1Allowed_eq_pinned_of_keys hkVPin hkAB2m16, ep1Statement_pure_eq claimBytes, hMH, ?_, ?_⟩
  · intro h hLast hprof
    obtain ⟨_, _, k', _, _, _, hdec', _, hw, hck, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hPfEq := ep1Tiling2_strict_profile_of_mixed h hP0 hprof
    refine ⟨hPfEq, ?_, ?_⟩
    · intro dO R_final hvk hRS
      have hacc' : h.Pf.verifyCompactSingleBytesOf keyedDigest (encodeKey (keyWith h.key dO))
          (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
        rw [hPfEq, ← hvk]; exact hStrict
      exact ep1Tiling2OuterClaims_liveClaimHolds_core
        (key := h.key) (dO := dO) (Pf := h.Pf) (G := keyedDigest)
        (outerClaims := ep1Tiling2OuterClaims claimBytes)
        hpins hkA (fun cp => by rw [hLast]; exact preambleOf_mixed h cp)
        (decodeKey_encodeKey_keyWith h.hRoot hck hw dO)
        hacc' (ep1Tiling2OuterClaims_ok claimBytes) hRS
    · have hBound := ep1Tiling2_4hop_extract_transparent_final_of_leaf hΩ hpins hkA hAggrKey hHopsPins
        (fun cp => by rw [hLast]; exact preambleOf_mixed h cp)
        (decodeKey_encodeKey_keyWith h.hRoot hck hw)
        (VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot)
        (by rw [hLast]; exact outer_bound_of_mixed_strict h)
        hLeafSound hImp
      rwa [hPfEq] at hBound
  · intro h hLast hprof hbal
    obtain ⟨_, _, k', _, _, _, hdec', _, hw, hck, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hPfEq := ep1Tiling2_strict_profile_of_single h hP0 hprof hbal
    refine ⟨hPfEq, ?_, ?_⟩
    · intro dO R_final hvk hRS
      have hStrict' : ({ h.Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf
          keyedDigest (encodeKey (keyWith h.key dO))
          (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
        rw [hPfEq, ← hvk]; exact hStrict
      have hacc' := (verifyCompactSingleBytesOf_of_strict hStrict').1
      exact ep1Tiling2OuterClaims_liveClaimHolds_core
        (key := h.key) (dO := dO) (Pf := h.Pf) (G := keyedDigest)
        (outerClaims := ep1Tiling2OuterClaims claimBytes)
        hpins hkA (fun cp => by rw [hLast]; exact preambleOf_single h cp)
        (decodeKey_encodeKey_keyWith h.hRoot hck hw dO)
        hacc' (ep1Tiling2OuterClaims_ok claimBytes) hRS
    · exact ep1Tiling2_4hop_extract_transparent_final_of_leaf hΩ hpins hkA hAggrKey hHopsPins
        (fun cp => by rw [hLast]; exact preambleOf_single h cp)
        (decodeKey_encodeKey_keyWith h.hRoot hck hw)
        (VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot)
        (by rw [hLast]; exact outer_bound_of_single_transparent h)
        hLeafSound hImp

/-- **4-hop `"compact-lb5"` (`verifyEp1ClaimTiling2CompactPinned`) → `fixed_ixvm_aggr` → `VSet.{u}`
`no-False` extraction corollary** (live-pin `rowCap = 2^39`, `frontAutoCertified`). -/
theorem compiled_ixvm_ep1_claim_tiling2_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2CompactPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2CombinedConclusion "compact-lb5" ep1CompactLb5Profile pinnedTiling2CompactVkHash bs
      hops pins progA kA kV sysV TV idxV
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨h1, h2, h3, h4, h5, h6, hMH⟩ :=
    compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto
      hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      hprog hAggrKey hops pins hHopsPins
  obtain ⟨-, -, -, -, hLeaf⟩ := compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto
    Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimTiling2CompactPinned_frame_accepts hbs
  exact ⟨h1, h2, h3, h4, h5, h6,
    mk_ep1_4hop_combined hΩ outerProfile_compactLb5 hdec
      hpure hacc hpins hAggrKey hHopsPins hkA hkAB2m16 hkVPin
      hLeaf (fun _ _ _ _ h => h) hMH⟩

/-- **4-hop `"compact-lb5"` (`verifyEp1ClaimTiling2CompactPinned`) → `fixed_ixvm_aggr` →
`TopoShardOrdered` sharded `CheckEnv` extraction corollary.** -/
theorem compiled_ixvm_ep1_claim_tiling2_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2CompactPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2CombinedConclusion "compact-lb5" ep1CompactLb5Profile pinnedTiling2CompactVkHash bs
      hops pins progA kA kV sysV TV idxV
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) vkV := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨h1, h2, h3, h4, h5, h6, hMH⟩ :=
    compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
      hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      (cfg := cfg) (view := view) (hashedBlobs := hashedBlobs) (refs := refs)
      (b₀ := b₀) (entries := entries) (Dep := Dep) hprog hAggrKey hops pins hHopsPins
  obtain ⟨-, -, -, -, hLeaf⟩ := compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto
    Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimTiling2CompactPinned_frame_accepts hbs
  exact ⟨h1, h2, h3, h4, h5, h6,
    mk_ep1_4hop_combined hΩ outerProfile_compactLb5 hdec
      hpure hacc hpins hAggrKey hHopsPins hkA hkAB2m16 hkVPin
      hLeaf (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h) hMH⟩

/-- **4-hop `"balanced-lb5"` (`verifyEp1ClaimTiling2BalancedPinned`) → `fixed_ixvm_aggr` → `VSet.{u}`
`no-False` extraction corollary.** -/
theorem compiled_ixvm_ep1_claim_tiling2_balanced_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2BalancedPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2CombinedConclusion "balanced-lb5" ep1BalancedLb5Profile pinnedTiling2BalancedVkHash bs
      hops pins progA kA kV sysV TV idxV
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨h1, h2, h3, h4, h5, h6, hMH⟩ :=
    compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto
      hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      hprog hAggrKey hops pins hHopsPins
  obtain ⟨-, -, -, -, hLeaf⟩ := compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto
    Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimTiling2BalancedPinned_frame_accepts hbs
  exact ⟨h1, h2, h3, h4, h5, h6,
    mk_ep1_4hop_combined hΩ outerProfile_balancedLb5 hdec
      hpure hacc hpins hAggrKey hHopsPins hkA hkAB2m16 hkVPin
      hLeaf (fun _ _ _ _ h => h) hMH⟩

/-- **4-hop `"balanced-lb5"` (`verifyEp1ClaimTiling2BalancedPinned`) → `fixed_ixvm_aggr` →
`TopoShardOrdered` sharded `CheckEnv` extraction corollary.** -/
theorem compiled_ixvm_ep1_claim_tiling2_balanced_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2BalancedPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2CombinedConclusion "balanced-lb5" ep1BalancedLb5Profile pinnedTiling2BalancedVkHash bs
      hops pins progA kA kV sysV TV idxV
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) vkV := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨h1, h2, h3, h4, h5, h6, hMH⟩ :=
    compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
      hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      (cfg := cfg) (view := view) (hashedBlobs := hashedBlobs) (refs := refs)
      (b₀ := b₀) (entries := entries) (Dep := Dep) hprog hAggrKey hops pins hHopsPins
  obtain ⟨-, -, -, -, hLeaf⟩ := compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto
    Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimTiling2BalancedPinned_frame_accepts hbs
  exact ⟨h1, h2, h3, h4, h5, h6,
    mk_ep1_4hop_combined hΩ outerProfile_balancedLb5 hdec
      hpure hacc hpins hAggrKey hHopsPins hkA hkAB2m16 hkVPin
      hLeaf (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h) hMH⟩

/-- **Route D `Ep1Bridge`-shaped 4-hop `"compact-lb5"` extraction theorem** (literal top-level type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2CompactPinned bs = true → P`, zero universe parameters,
zero preceding binders). -/
theorem verifyEp1ClaimTiling2CompactPinned_extract_fixed_ixvm_aggr_vset_ep1
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2CompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      outerAcceptsStrict false "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      ep1CompactLb5ProfileStrict.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      TerminalOuterSoundBits124 "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0}) (kA : Key)
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (progA : Aiur.Modules.Program Fp),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        ∀ (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin),
        List.ofFn pins = ep1Tiling2HopPins →
        ShippedHopsBindPins kA hops pins →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1Tiling2CombinedConclusion "compact-lb5" ep1CompactLb5Profile pinnedTiling2CompactVkHash bs
          hops pins progA kA kV sysV TV idxV
          (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, -, hacc, hterm⟩ :=
    verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1 bs hbs
  have hok := ep1Tiling2OuterClaims_ok claimBytes
  obtain ⟨-, hS, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_compactLb5 hacc
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, hS, hAct, hok, hterm,
    fun hΩ _ _ _ _ _ _ _ hFrontDrv _ _ _ _ _ _ _ _ _ profileRows _ hLinkDrv hStrict
        _ _ hBind hRunTrans hLinked _ _ _ _ _ _ _ _ _ _ _ _ _ hbV hkV hsV hdecV hfixedV hrootV hpinV
        hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom _ hprog hAggrKey hops pins hpins
        hHopsPins hkA hkAB2m16 hkVPin =>
      (compiled_ixvm_ep1_claim_tiling2_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
        bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
        hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
        hprog hAggrKey hops pins hpins hHopsPins hkA hkAB2m16 hkVPin).2.2.2.2.2.2⟩

/-- **Route D `Ep1Bridge`-shaped 4-hop `"balanced-lb5"` extraction theorem** (literal top-level type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2BalancedPinned bs = true → P`, zero universe parameters,
zero preceding binders). -/
theorem verifyEp1ClaimTiling2BalancedPinned_extract_fixed_ixvm_aggr_vset_ep1
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2BalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      ep1BalancedLb5ProfileStrict.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      TerminalOuterSoundBits124 "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0}) (kA : Key)
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (progA : Aiur.Modules.Program Fp),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        ∀ (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin),
        List.ofFn pins = ep1Tiling2HopPins →
        ShippedHopsBindPins kA hops pins →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1Tiling2CombinedConclusion "balanced-lb5" ep1BalancedLb5Profile pinnedTiling2BalancedVkHash bs
          hops pins progA kA kV sysV TV idxV
          (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, -, hacc, hterm⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1 bs hbs
  have hok := ep1Tiling2OuterClaims_ok claimBytes
  obtain ⟨-, hS, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_balancedLb5 hacc
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, hS, hAct, hok, hterm,
    fun hΩ _ _ _ _ _ _ _ hFrontDrv _ _ _ _ _ _ _ _ _ profileRows _ hLinkDrv hStrict
        _ _ hBind hRunTrans hLinked _ _ _ _ _ _ _ _ _ _ _ _ _ hbV hkV hsV hdecV hfixedV hrootV hpinV
        hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom _ hprog hAggrKey hops pins hpins
        hHopsPins hkA hkAB2m16 hkVPin =>
      (compiled_ixvm_ep1_claim_tiling2_balanced_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
        bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
        hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
        hprog hAggrKey hops pins hpins hHopsPins hkA hkAB2m16 hkVPin).2.2.2.2.2.2⟩

/-! ### Deployed-Shape 4-Hop EP1 Claim Extraction (`DeployedTiling2MidHops` + Terminal `FixedHop`) -/

/-- **Deployed-shape transparent-`specFinal` 4-hop strict-frame ROM extraction bound:**
matches `tools/ep1-tiling2/outer-meta.json` directly by replacing the legacy homogeneous
`Fin 4 → ShippedNarrowHop` (`stage1Pinning = false`) parameter with `deployed : DeployedTiling2MidHops`
(stage-1-pinned wide `CompressWrap` hop 1 + chunked `FixedHop` hops 2–3) paired with a transparent
width-20 terminal `FixedHop` hop 4 (`hLast` with `DeployedTiling2TerminalAligned deployed hLast`),
extracting `PinnedMultiHopExtractedChainValid deployed.vkBytes pins`. -/
def Ep1Tiling2DeployedFrameExtractBound
    (Pf : Profile) (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (deployed : DeployedTiling2MidHops) (hLast : ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idxV rowCap : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
  ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
        OracleComp ByteAns Bool)
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO),
    let specFinal := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds
        hLast.toCompressWrapNarrowHop.extName hLast.toCompressWrapNarrowHop.base
        (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3))
      (calls : Log ByteAns → MultiHopExtractNode 3 → MultiHopExtractNode 3 → Log ByteAns),
      let R := multiHopExtractRecSystem 3 specFinal hvO children calls
      ∀ (Class : AdversaryClass ByteAns Digest (MultiHopExtractNode 3)) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter specFinal.setupO R Class
        (MultiHopExtractLeaf 3 kA kV)
        (MultiHopExtractHoldsWithCap 3 rowCap kA kV sysV TV idxV)
        (MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV) κ →
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ (frameOf : A → ByteArray),
        Class A (fun ko => adv (specFinal.vkBytesO ko))
          (fun p => .finalHop p.1 (ep1Tiling2FrameOutput frameOf p.2)) →
        ∀ d : ℕ,
        let workFinal : ℝ := (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → MultiHopExtractNode 3 → Prop)
          (ch : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3)),
          (∀ l n, Valid l n → ¬ MultiHopExtractLeaf 3 kA kV n →
            MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ MultiHopExtractLeaf 3 kA kV n →
            ch l n = R.children l n) ∧
          (∀ l n, MultiHopExtractLeaf 3 kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              ∃ (claimBytes compactBytes : ByteArray)
                (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
                decodeEp1Frame (frameOf out.1.2) =
                  some (encodeKey (keyWith keyO out.1.1), claimBytes, compactBytes) ∧
                (∃ G : DomainSep.KeyedInput → Digest,
                  (∀ x y, l.dlookup x = some y → G x = y) ∧
                  ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                    (encodeKey (keyWith keyO out.1.1))
                    (ep1Tiling2OuterClaims claimBytes) compactBytes = true) ∧
                Ep1Tiling2TerminalRootSpec hLast claimBytes R_final ∧
                ¬ PinnedMultiHopExtractedChainValid deployed.vkBytes pins preparedA argsOf
                    execChildren kA kV ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes)
                    InnerFails Valid ch
                    (.finalHop out.1.1 (ep1Tiling2OuterClaims claimBytes, compactBytes)) d l)
            (byteExperiment specFinal.verifyO
              (specFinal.setupO.bind fun ko =>
                (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specFinal.attemptO p.1 (ep1Tiling2FrameOutput frameOf p.2))) []
          p ≤ workFinal / 2 ^ 124 + ∑ k : Fin (4 + d), κ k Q ∧
          p ≤ workFinal / 2 ^ 123 + ∑ k : Fin (4 + d), κ k Q ∧
          p ≤ workFinal / 2 ^ 122 + ∑ k : Fin (4 + d), κ k Q

private theorem ep1Tiling2_deployed_4hop_not_fails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {deployed : DeployedTiling2MidHops} {hLast : ShippedNarrowHop} {pins : Fin 3 → OuterHopPin}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {idxV : Nat}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hBindPins : PinnedMidKeysBindPins deployed.vkBytes pins)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    (d : ℕ)
    (Valid' : Log ByteAns → MultiHopExtractNode 3 → Prop)
    (ch' : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3))
    (l' : Log ByteAns) (n₀ : MultiHopExtractNode 3)
    (hall : ∀ p n, p.length ≤ 4 + d → nodeAt ch' l' n₀ p = some n → Valid' l' n)
    (hleafV : ∀ l'' n, Valid' l'' n → MultiHopExtractLeaf 3 kA kV n →
      MultiHopExtractLeafValidFullVSet 3 hΩ kA kV idxV n)
    (hwit : ∀ l'' n, Valid' l'' n → ¬ MultiHopExtractLeaf 3 kA kV n →
      MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch' l'' n))
    (hprune : ∀ l'' n, MultiHopExtractLeaf 3 kA kV n → ch' l'' n = []) :
    ¬ (∃ (claimBytes : ByteArray)
        (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
        PinnedMultiHopExtractedFails deployed.vkBytes hLast pins preparedA argsOf execChildren
          kA kV ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final InnerFails Valid' ch'
          n₀ d l') := by
  rintro ⟨claimBytes, R_final, hMF⟩
  cases n₀ with
  | finalHop _ _ =>
    exact not_pinnedMultiHopExtractedFails_of_valid hΩ hAggrKey hBindPins hImp hall hleafV hwit
      hprune hMF
  | midHop _ _ => exact hMF
  | inner _ => exact hMF

private theorem ep1Tiling2_deployed_frame_event_imp
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {deployed : DeployedTiling2MidHops} {hLast : ShippedNarrowHop} {pins : Fin 3 → OuterHopPin}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hpreEq : ∀ cp, hLast.toCompressWrapNarrowHop.preambleOf cp =
      (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith keyO d)) = some (keyWith keyO d))
    {S' : Digest → ByteArray × ByteArray → Prop}
    {vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
    {Valid : Log ByteAns → MultiHopExtractNode 3 → Prop}
    {ch : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3)}
    {dO : Digest} {claimBytes compactBytes : ByteArray}
    {R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base}
    {d : ℕ} {l : Log ByteAns}
    {G : DomainSep.KeyedInput → Digest}
    (hGlog : ∀ x y, l.dlookup x = some y → G x = y)
    (hStrict : ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
      (encodeKey (keyWith keyO dO)) (ep1Tiling2OuterClaims claimBytes) compactBytes = true)
    (hRS : Ep1Tiling2TerminalRootSpec hLast claimBytes R_final)
    (hNotValid : ¬ PinnedMultiHopExtractedChainValid deployed.vkBytes pins preparedA argsOf
      execChildren kA kV ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) InnerFails Valid ch
      (.finalHop dO (ep1Tiling2OuterClaims claimBytes, compactBytes)) d l) :
    ((outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt S').OuterAccepts
      dO (ep1Tiling2OuterClaims claimBytes, compactBytes) l ∧
    ∃ (cb : ByteArray) (Rf : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
      PinnedMultiHopExtractedFails deployed.vkBytes hLast pins preparedA argsOf execChildren kA kV
        ep1Tiling2VkDig (ep1Tiling2HopClaims cb) Rf InnerFails Valid ch
        (.finalHop dO (ep1Tiling2OuterClaims claimBytes, compactBytes)) d l := by
  have hPlain := (verifyCompactSingleBytesOf_of_strict hStrict).1
  have hok := ep1Tiling2OuterClaims_ok claimBytes
  generalize ep1Tiling2OuterClaims claimBytes = oc at hPlain hok hNotValid ⊢
  dsimp only [ThreeStageOuterSpec.withStmt, outerTransparentImportedSpec,
    PinnedMultiHopExtractedFails]
  exact ⟨⟨G, hGlog, hPlain⟩, claimBytes, R_final,
    ep1Tiling2OuterClaims_liveClaimHolds_core
      (key := keyO) (dO := dO) (Pf := Pf) (G := G) (outerClaims := oc)
      hpins hkA hpreEq (hdecK dO) hPlain hok hRS,
    hNotValid⟩

private theorem ep1Tiling2_deployed_4hop_extract_transparent_final_of_leaf
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {deployed : DeployedTiling2MidHops} {hLast : ShippedNarrowHop} {pins : Fin 3 → OuterHopPin}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV rowCap : Nat}
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hBindPins : PinnedMidKeysBindPins deployed.vkBytes pins)
    (hpreEq : ∀ cp, hLast.toCompressWrapNarrowHop.preambleOf cp =
      (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith keyO d)) = some (keyWith keyO d))
    (hsysK : ∀ d, (keyWith keyO d).toSystem = some (sysO.withFixedCommit d))
    (hOuter :
      let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
            OracleComp ByteAns Bool),
        ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2CompressWrapMirrorLenientHolds
                    hLast.toCompressWrapNarrowHop.extName
                    hLast.toCompressWrapNarrowHop.base
                    (compactSingleOf (keyWith keyO default).compactShape
                      (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment vO (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ) / 2 ^ 124)
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Ep1Tiling2DeployedFrameExtractBound Pf keyO sysO TO deployed hLast pins progA kA kV sysV TV
      idxV rowCap InnerFails := by
  unfold Ep1Tiling2DeployedFrameExtractBound
  intro NTO NO
  obtain ⟨vO, hvO, hSound⟩ := hOuter
  refine ⟨vO, hvO, ?_⟩
  intro specFinal preparedA argsOf execChildren children calls R Class κ hCK A adv Q WO hQ hWO
    frameOf hCl d workFinal
  have hLeafValid : ∀ n, MultiHopExtractLeaf 3 kA kV n →
      MultiHopExtractHoldsWithCap 3 rowCap kA kV sysV TV idxV n →
      MultiHopExtractLeafValidFullVSet 3 hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | finalHop _ _ => exact False.elim hL
    | midHop _ _ => exact False.elim hL
    | inner bn => exact hLeafSound bn hL hH
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun Valid' ch' n₀ _ l =>
        ∃ (claimBytes : ByteArray) (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
          PinnedMultiHopExtractedFails deployed.vkBytes hLast pins preparedA argsOf execChildren
            kA kV ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final InnerFails Valid' ch'
            n₀ d l)
      (4 + d) (ep1Tiling2_deployed_4hop_not_fails hΩ hAggrKey hBindPins hImp d)
      (fun ko => adv (specFinal.vkBytesO ko)) (fun ko => hQ (specFinal.vkBytesO ko))
      (fun p => .finalHop p.1 (ep1Tiling2FrameOutput frameOf p.2)) hCl
      (fun r l => specFinal.OuterAccepts r.1.1 (ep1Tiling2FrameOutput frameOf r.1.2) l)
      (hSound A adv Q WO hQ hWO (ep1Tiling2FrameOutput frameOf))
      (fun _ _ hout hAcc =>
        outerTransparent_outcome_accepts_implies_true hdecK hsysK hvO adv
          (ep1Tiling2FrameOutput frameOf) hout hAcc)
  have h124 :
      prob (fun out l =>
          ∃ (claimBytes compactBytes : ByteArray)
            (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
            decodeEp1Frame (frameOf out.1.2) =
              some (encodeKey (keyWith keyO out.1.1), claimBytes, compactBytes) ∧
            (∃ G : DomainSep.KeyedInput → Digest,
              (∀ x y, l.dlookup x = some y → G x = y) ∧
              ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                (encodeKey (keyWith keyO out.1.1))
                (ep1Tiling2OuterClaims claimBytes) compactBytes = true) ∧
            Ep1Tiling2TerminalRootSpec hLast claimBytes R_final ∧
            ¬ PinnedMultiHopExtractedChainValid deployed.vkBytes pins preparedA argsOf execChildren
                kA kV ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) InnerFails Valid ch
                (.finalHop out.1.1 (ep1Tiling2OuterClaims claimBytes, compactBytes)) d l)
        (byteExperiment specFinal.verifyO
          (specFinal.setupO.bind fun ko =>
            (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => specFinal.attemptO p.1 (ep1Tiling2FrameOutput frameOf p.2))) [] ≤
      workFinal / 2 ^ 124 + ∑ k : Fin (4 + d), κ k Q :=
    le_trans (prob_mono
      (fun out l ⟨claimBytes, compactBytes, R_final, hdecF, ⟨G, hGlog, hStrict⟩, hRS, hNotValid⟩ => by
        have hout : ep1Tiling2FrameOutput frameOf out.1.2 =
            (ep1Tiling2OuterClaims claimBytes, compactBytes) := by
          dsimp only [ep1Tiling2FrameOutput]; rw [hdecF]
        rw [hout]
        exact ep1Tiling2_deployed_frame_event_imp hpins hkA hpreEq hdecK hvO hGlog hStrict hRS
          hNotValid)
      _ []) hProb
  obtain ⟨h124_1237, h1237_123, h123_122⟩ := outer_div_bits_chain (Nat.cast_nonneg _)
  have h124_123 := h124_1237.trans h1237_123
  exact ⟨Valid, ch, hW, hG, hL, h124,
    h124.trans (add_le_add h124_123 le_rfl),
    h124.trans (add_le_add (h124_123.trans h123_122) le_rfl)⟩

/-- **Deployed-shape 4-hop `lean-tiling2-v1` Endpoint 1 extraction conclusion:**
aligns the 4-hop EP1 statement directly with `tools/ep1-tiling2/outer-meta.json` (wide
`CompressWrap` hop 1 + chunked `FixedHop` hops 2–3 + width-20 transparent terminal `FixedHop`
hop 4 chained to `deployed.hop3.vkBytes`), eliminating the legacy `Fin 4 → ShippedNarrowHop`
(`stage1Pinning = false`) mismatch on hops 1–3. -/
def Ep1Tiling2DeployedCombinedConclusion
    (profile : String) (Pf0 : Profile) (pinnedVkHash : Blake3.Blake3Hash)
    (bs : ByteArray)
    (deployed : DeployedTiling2MidHops) (pins : Fin 3 → OuterHopPin)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idxV : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (vkV : ByteArray) : Prop :=
  let PfStrict : Profile := { Pf0 with rejectInactivePreprocessed := true }
  ∃ vkBytes claimBytes compactBytes,
    decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
    Blake3.Pure.hash vkBytes = pinnedVkHash ∧
    Ep1Tiling2DeployedShapeMatches ∧
    outerAcceptsStrict false profile vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
    Pf0.verifyCompactSingleBytesOf keyedDigest
      vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
    PfStrict.verifyCompactSingleBytesOf keyedDigest
      vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
    outerFixedActiveOk vkBytes compactBytes = true ∧
    outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true (List.ofFn pins)
      (ep1Tiling2OuterClaims claimBytes)
      (_root_.AddressV05.blake3Pure (encodeKey kA)).hash
      (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
    ep1Allowed =
      _root_.Aggr.allowedOfDigests
        (_root_.Address.b2m16Pure vkV).hash 0
        (_root_.Address.b2m16Pure (encodeKey kA)).hash 0 ∧
    ep1Statement claimBytes =
      ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0 claimBytes ∧
    (∀ (h : ShippedMixedStrictTransparentHop),
      DeployedTiling2TerminalAligned deployed (.mixedStrictTransparent h) →
      h.profile = profile →
      h.Pf = PfStrict ∧
      (∀ (dO : Digest)
         (R_final : Tiling2RootSpec (ShippedNarrowHop.mixedStrictTransparent h).toCompressWrapNarrowHop.base),
        vkBytes = encodeKey (keyWith h.key dO) →
        Ep1Tiling2TerminalRootSpec (.mixedStrictTransparent h) claimBytes R_final →
        ShippedFinalOnlyLiveClaimHolds kA (.mixedStrictTransparent h)
          (ep1Tiling2OuterClaims claimBytes, compactBytes)
          pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final) ∧
      Ep1Tiling2DeployedFrameExtractBound PfStrict h.key h.sys h.T deployed
        (.mixedStrictTransparent h) pins progA kA kV sysV TV idxV (2 ^ 39) InnerFails) ∧
    (∀ (h : ShippedSingleTransparentHop),
      DeployedTiling2TerminalAligned deployed (.singleTransparent h) →
      h.profile = profile →
      h.balance = false →
      { h.Pf with rejectInactivePreprocessed := true } = PfStrict ∧
      (∀ (dO : Digest)
         (R_final : Tiling2RootSpec (ShippedNarrowHop.singleTransparent h).toCompressWrapNarrowHop.base),
        vkBytes = encodeKey (keyWith h.key dO) →
        Ep1Tiling2TerminalRootSpec (.singleTransparent h) claimBytes R_final →
        ShippedFinalOnlyLiveClaimHolds kA (.singleTransparent h)
          (ep1Tiling2OuterClaims claimBytes, compactBytes)
          pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final) ∧
      Ep1Tiling2DeployedFrameExtractBound h.Pf h.key h.sys h.T deployed
        (.singleTransparent h) pins progA kA kV sysV TV idxV (2 ^ 39) InnerFails)

private theorem mk_ep1_deployed_4hop_combined
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf0 : Profile} {pinnedVkHash : Blake3.Blake3Hash}
    {bs vkBytes claimBytes compactBytes vkV : ByteArray}
    {deployed : DeployedTiling2MidHops} {pins : Fin 3 → OuterHopPin}
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV : Nat}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hP0 : outerProfile false profile = some Pf0)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hpure : Blake3.Pure.hash vkBytes = pinnedVkHash)
    (hacc : outerAcceptsStrict false profile vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true)
    (hDeployedPins : deployed.bindsPins pins)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16)
    (hLeaf : ∀ {pre : BatchPreamble Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      IxVMCompiledConclusion Ix.Kernel.VSet.{u} d)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Ep1Tiling2DeployedCombinedConclusion profile Pf0 pinnedVkHash bs deployed pins progA kA kV
      sysV TV idxV InnerFails vkV := by
  obtain ⟨hpins, hBindPins⟩ := hDeployedPins
  obtain ⟨hPlain, hStrict, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf hP0 hacc
  have hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn := fun _ _ hH hVm dd hcl =>
    ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hLeaf (hH hVm dd hcl))
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, ep1Tiling2DeployedShapeMatches,
    hacc, hPlain, hStrict, hAct,
    by rw [hpins, hkA]; exact ep1Tiling2OuterClaims_ok claimBytes,
    ep1Allowed_eq_pinned_of_keys hkVPin hkAB2m16, ep1Statement_pure_eq claimBytes, ?_, ?_⟩
  · intro h _ hprof
    obtain ⟨_, _, k', _, _, _, hdec', _, hw, hck, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hPfEq := ep1Tiling2_strict_profile_of_mixed h hP0 hprof
    refine ⟨hPfEq, ?_, ?_⟩
    · intro dO R_final hvk hRS
      exact ep1Tiling2OuterClaims_liveClaimHolds_mixed hpins hkA
        (by rw [hPfEq, ← hvk]; exact hStrict) hRS
    · have hBound := ep1Tiling2_deployed_4hop_extract_transparent_final_of_leaf
        (hLast := .mixedStrictTransparent h) hΩ hpins hkA hAggrKey hBindPins
        (preambleOf_mixed h) (decodeKey_encodeKey_keyWith h.hRoot hck hw)
        (VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot)
        (outer_bound_of_mixed_strict h) hLeafSound hImp
      rwa [hPfEq] at hBound
  · intro h _ hprof hbal
    obtain ⟨_, _, k', _, _, _, hdec', _, hw, hck, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hPfEq := ep1Tiling2_strict_profile_of_single h hP0 hprof hbal
    refine ⟨hPfEq, ?_, ?_⟩
    · intro dO R_final hvk hRS
      have hStrict' : ({ h.Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf
          keyedDigest (encodeKey (keyWith h.key dO))
          (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
        rw [hPfEq, ← hvk]; exact hStrict
      exact ep1Tiling2OuterClaims_liveClaimHolds_single hpins hkA
        (verifyCompactSingleBytesOf_of_strict hStrict').1 hRS
    · exact ep1Tiling2_deployed_4hop_extract_transparent_final_of_leaf
        (hLast := .singleTransparent h) hΩ hpins hkA hAggrKey hBindPins
        (preambleOf_single h) (decodeKey_encodeKey_keyWith h.hRoot hck hw)
        (VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot)
        (outer_bound_of_single_transparent h) hLeafSound hImp

/-- **Deployed-shape 4-hop `"compact-lb5"` (`verifyEp1ClaimTiling2CompactPinned`) extraction
corollary** aligned with `tools/ep1-tiling2/outer-meta.json` (wide `CompressWrap` hop 1 + chunked
`FixedHop` hops 2–3 + width-20 terminal `FixedHop` hop 4). -/
theorem compiled_ixvm_ep1_claim_tiling2_compact_deployed_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2CompactPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (deployed : DeployedTiling2MidHops) (pins : Fin 3 → OuterHopPin)
    (hDeployedPins : deployed.bindsPins pins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2DeployedCombinedConclusion "compact-lb5" ep1CompactLb5Profile
      pinnedTiling2CompactVkHash bs deployed pins progA kA kV sysV TV idxV
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hArt, hPinFacts, hClaimLen, hchkV, hLeaf⟩ :=
    compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto
      Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimTiling2CompactPinned_frame_accepts hbs
  exact ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
    Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
    hArt, hPinFacts, hClaimLen, hchkV,
    mk_ep1_deployed_4hop_combined hΩ outerProfile_compactLb5 hdec hpure hacc hDeployedPins
      hAggrKey hkA hkAB2m16 hkVPin hLeaf (fun _ _ _ _ h => h)⟩

/-- **Deployed-shape 4-hop `"balanced-lb5"` (`verifyEp1ClaimTiling2BalancedPinned`) extraction
corollary** aligned with `tools/ep1-tiling2/outer-meta.json`. -/
theorem compiled_ixvm_ep1_claim_tiling2_balanced_deployed_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2BalancedPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (deployed : DeployedTiling2MidHops) (pins : Fin 3 → OuterHopPin)
    (hDeployedPins : deployed.bindsPins pins)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2DeployedCombinedConclusion "balanced-lb5" ep1BalancedLb5Profile
      pinnedTiling2BalancedVkHash bs deployed pins progA kA kV sysV TV idxV
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) vkV := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hArt, hPinFacts, hClaimLen, hchkV, hLeaf⟩ :=
    compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto
      Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimTiling2BalancedPinned_frame_accepts hbs
  exact ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
    Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
    hArt, hPinFacts, hClaimLen, hchkV,
    mk_ep1_deployed_4hop_combined hΩ outerProfile_balancedLb5 hdec hpure hacc hDeployedPins
      hAggrKey hkA hkAB2m16 hkVPin hLeaf (fun _ _ _ _ h => h)⟩

/-! ## Section 5: Negative Controls & Claim-Binding Collision Reductions -/

/-- Explicit target-pair `Blake3.Pure.hash` collision predicate. -/
def Blake3CollisionAt (x y : ByteArray) : Prop :=
  x ≠ y ∧ Blake3.Pure.hash x = Blake3.Pure.hash y

/-- Explicit target-pair 256-bit truncated `B2M16` (`digest64First32 ∘ Cryptix.B2M16.root`)
collision predicate matching `ep1Statement`'s packed digest words. -/
def B2m16First32CollisionAt (x y : ByteArray) : Prop :=
  x ≠ y ∧ digest64First32 (Cryptix.B2M16.root x) = digest64First32 (Cryptix.B2M16.root y)

private theorem blake3_pure_hash_eq_of_certifri {x y : ByteArray}
    (h : Cryptix.CertiFRI.P3.blake3 x = Cryptix.CertiFRI.P3.blake3 y) :
    Blake3.Pure.hash x = Blake3.Pure.hash y := by
  apply Subtype.ext
  rwa [← blake3_eq_pure_hash_val x, ← blake3_eq_pure_hash_val y]

private theorem serializeSingleClaimWords_inj {ws₁ ws₂ : List Nat}
    (hl₁ : ws₁.length < 2 ^ 64) (hl₂ : ws₂.length < 2 ^ 64)
    (hc₁ : ∀ w ∈ ws₁, w < Goldilocks.order) (hc₂ : ∀ w ∈ ws₂, w < Goldilocks.order)
    (h : serializeSingleClaimWords ws₁ = serializeSingleClaimWords ws₂) :
    ws₁ = ws₂ := by
  have hd := congrArg Cryptix.CertiFRI.P3.Wire.decodeClaims h
  rw [decodeClaims_serializeSingleClaimWords ws₁ hl₁ hc₁,
      decodeClaims_serializeSingleClaimWords ws₂ hl₂ hc₂] at hd
  have ha := congrArg (fun a => a.toList.map fun g => g.val.toNat)
    (List.cons.inj (Array.toList_inj.mpr (Option.some.inj hd))).1
  simp only [List.map_map, Function.comp_def] at ha
  have hclean : ∀ (ws : List Nat), (∀ w ∈ ws, w < Goldilocks.order) →
      ws.map (fun x => (Goldilocks.ofNat x).val.toNat) = ws := fun ws hc => by
    conv_rhs => rw [← List.map_id ws]
    exact List.map_congr_left fun w hw => goldilocks_ofNat_val_toNat_eq (hc w hw)
  rwa [hclean ws₁ hc₁, hclean ws₂ hc₂] at ha

private theorem digestPair_claim_words_lt {d0 d1 : ByteArray} (entry : Nat)
    (he : entry < Goldilocks.order) :
    ∀ w ∈ ([1, entry] ++ digestWords d0 ++ digestWords d1), w < Goldilocks.order := by
  intro w hw
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | rfl | hw | hw
  · decide
  · exact he
  · exact digestWords_lt_order d0 hw
  · exact digestWords_lt_order d1 hw

/-- If `ep1Statement` agrees on two claim payloads, either the payloads are equal or they form a
256-bit truncated `B2M16` collision (`B2m16First32CollisionAt`). -/
theorem ep1Statement_eq_implies_eq_or_b2m16_collision
    {claimBytes₁ claimBytes₂ : ByteArray}
    (h : ep1Statement claimBytes₁ = ep1Statement claimBytes₂) :
    claimBytes₁ = claimBytes₂ ∨ B2m16First32CollisionAt claimBytes₁ claimBytes₂ := by
  by_cases heq : claimBytes₁ = claimBytes₂
  · exact Or.inl heq
  · right
    unfold ep1Statement ep1StatementWith at h
    have hws := serializeSingleClaimWords_inj
      (by simp [digestWords_length]) (by simp [digestWords_length])
      (digestPair_claim_words_lt 0 (by decide)) (digestPair_claim_words_lt 0 (by decide)) h
    have hdw : digestWords (Cryptix.B2M16.root claimBytes₁).toBytes =
        digestWords (Cryptix.B2M16.root claimBytes₂).toBytes := by
      simpa using hws
    rw [digestWords_digest64_eq, digestWords_digest64_eq] at hdw
    have hb := digestWords_inj_of_size (digestBytes_size _) (digestBytes_size _) hdw
    exact ⟨heq, DomainSep.digest_toBytes_injective hb⟩

/-- **1-hop claim-binding negative control:** if `ep1OuterClaims claimBytes₁ = ep1OuterClaims claimBytes₂`,
then either `claimBytes₁ = claimBytes₂` or an explicit `Blake3.Pure.hash` collision occurred on the
statement bytes or a 256-bit truncated `B2M16` collision occurred on the claim bytes. -/
theorem ep1OuterClaims_eq_implies_eq_or_blake3_collision
    {claimBytes₁ claimBytes₂ : ByteArray}
    (h : ep1OuterClaims claimBytes₁ = ep1OuterClaims claimBytes₂) :
    claimBytes₁ = claimBytes₂ ∨
    Blake3CollisionAt (ep1Statement claimBytes₁) (ep1Statement claimBytes₂) ∨
    B2m16First32CollisionAt claimBytes₁ claimBytes₂ := by
  unfold ep1OuterClaims at h
  have hws := serializeSingleClaimWords_inj
    (by simp [digestWords_length]) (by simp [digestWords_length])
    (digestPair_claim_words_lt 0 (by decide)) (digestPair_claim_words_lt 0 (by decide)) h
  have hdw : digestWords (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes₁)) =
      digestWords (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes₂)) := by
    simpa using hws
  have hb : Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes₁) =
      Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes₂) :=
    digestWords_inj_of_size
      (by rw [blake3_eq_pure_hash_val]; exact (Blake3.Pure.hash _).property)
      (by rw [blake3_eq_pure_hash_val]; exact (Blake3.Pure.hash _).property)
      hdw
  by_cases hs : ep1Statement claimBytes₁ = ep1Statement claimBytes₂
  · rcases ep1Statement_eq_implies_eq_or_b2m16_collision hs with rfl | hcol
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hcol)
  · exact Or.inr (Or.inl ⟨hs, blake3_pure_hash_eq_of_certifri hb⟩)

/-- Contrapositive of `ep1OuterClaims_eq_implies_eq_or_blake3_collision`: changing `claimBytes`
strictly changes `ep1OuterClaims claimBytes` absent a concrete BLAKE3 or truncated `B2M16` collision. -/
theorem ep1OuterClaims_ne_of_ne_no_collision
    {claimBytes₁ claimBytes₂ : ByteArray}
    (hne : claimBytes₁ ≠ claimBytes₂)
    (hNoStmt : ¬ Blake3CollisionAt (ep1Statement claimBytes₁) (ep1Statement claimBytes₂))
    (hNoClaim : ¬ B2m16First32CollisionAt claimBytes₁ claimBytes₂) :
    ep1OuterClaims claimBytes₁ ≠ ep1OuterClaims claimBytes₂ := fun heq => by
  rcases ep1OuterClaims_eq_implies_eq_or_blake3_collision heq with h | h | h
  · exact hne h
  · exact hNoStmt h
  · exact hNoClaim h

private theorem u64leBytes_toList_eq_encU64' (n : Nat) :
    (u64leBytes n).data.toList = encU64 n := by
  have h1 : (u64leBytes n).data.toList =
      [UInt8.ofNat ((n >>> 0) % 256), UInt8.ofNat ((n >>> 8) % 256),
       UInt8.ofNat ((n >>> 16) % 256), UInt8.ofNat ((n >>> 24) % 256),
       UInt8.ofNat ((n >>> 32) % 256), UInt8.ofNat ((n >>> 40) % 256),
       UInt8.ofNat ((n >>> 48) % 256), UInt8.ofNat ((n >>> 56) % 256)] := by
    simp [u64leBytes, List.range_succ]
  have hmod : ∀ k, UInt8.ofNat ((n >>> k) % 256) = UInt8.ofNat (n / 2 ^ k) := fun k => by
    apply UInt8.toNat_inj.mp
    simp [UInt8.ofNat, UInt8.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h8 : (2 : Nat) ^ 8 = 256 := by decide
  have h16 : (2 : Nat) ^ 16 = 256 * 256 := by decide
  have h24 : (2 : Nat) ^ 24 = 256 * 256 * 256 := by decide
  have h32 : (2 : Nat) ^ 32 = 256 * 256 * 256 * 256 := by decide
  have h40 : (2 : Nat) ^ 40 = 256 * 256 * 256 * 256 * 256 := by decide
  have h48 : (2 : Nat) ^ 48 = 256 * 256 * 256 * 256 * 256 * 256 := by decide
  have h56 : (2 : Nat) ^ 56 = 256 * 256 * 256 * 256 * 256 * 256 * 256 := by decide
  rw [h1]
  simp only [hmod, encU64, encLE, Nat.div_div_eq_div_mul, Nat.pow_zero, Nat.div_one,
    h8, h16, h24, h32, h40, h48, h56]

private theorem serializeMultiClaimWords_inj {rows₁ rows₂ : Array (Array Nat)}
    (hs₁ : rows₁.size < 2 ^ 64) (hs₂ : rows₂.size < 2 ^ 64)
    (hr₁ : ∀ r ∈ rows₁, r.size < 2 ^ 64) (hr₂ : ∀ r ∈ rows₂, r.size < 2 ^ 64)
    (hc₁ : ∀ r ∈ rows₁, ∀ w ∈ r, w < Goldilocks.order)
    (hc₂ : ∀ r ∈ rows₂, ∀ w ∈ r, w < Goldilocks.order)
    (h : serializeMultiClaimWords rows₁ = serializeMultiClaimWords rows₂) :
    rows₁ = rows₂ := by
  have hdec : ∀ (rows : Array (Array Nat)), rows.size < 2 ^ 64 →
      (∀ r ∈ rows, r.size < 2 ^ 64) → (∀ r ∈ rows, ∀ w ∈ r, w < Goldilocks.order) →
      Cryptix.CertiFRI.P3.Wire.decodeClaims (serializeMultiClaimWords rows) =
        some (rows.map fun r => r.map Goldilocks.ofNat) := by
    intro rows hs hr hc
    have hfold : ∀ (init : ByteArray) (ws : List Nat),
        (ws.foldl (fun a w => a ++ u64leBytes w) init).data.toList =
          init.data.toList ++ ws.flatMap encU64 := by
      intro init ws
      induction ws generalizing init with
      | nil => simp
      | cons w ws ih =>
        simp only [List.foldl_cons, ih, ByteArray.toList_data_append, u64leBytes_toList_eq_encU64',
          List.flatMap_cons, List.append_assoc]
    have hrows : ∀ (acc : ByteArray) (rs : List (Array Nat)),
        (rs.foldl (fun a row =>
          row.foldl (fun b w => b ++ u64leBytes w) (a ++ u64leBytes row.size)) acc).data.toList =
        acc.data.toList ++ rs.flatMap (fun row => encU64 row.size ++ row.toList.flatMap encU64) := by
      intro acc rs
      induction rs generalizing acc with
      | nil => simp
      | cons r rs ih =>
        rw [List.foldl_cons, ih, ← Array.foldl_toList, hfold, ByteArray.toList_data_append,
          u64leBytes_toList_eq_encU64', List.flatMap_cons]
        simp only [List.append_assoc]
    let cs := rows.map fun r => r.map Goldilocks.ofNat
    have henc : serializeMultiClaimWords rows = encodeClaims cs := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      change (rows.foldl (fun a row =>
          row.foldl (fun b w => b ++ u64leBytes w) (a ++ u64leBytes row.size))
          (u64leBytes rows.size)).data.toList =
        encU64 cs.size ++
          cs.toList.flatMap (fun row => encU64 row.size ++ row.toList.flatMap encFelt)
      rw [← Array.foldl_toList, hrows, u64leBytes_toList_eq_encU64']
      have hcs : cs.size = rows.size := Array.size_map ..
      rw [hcs]
      congr 1
      simp only [cs, Array.toList_map, List.flatMap_map]
      apply List.flatMap_congr
      intro r hrm
      simp only [Array.size_map]
      congr 1
      apply List.flatMap_congr
      intro w hwm
      simp only [encFelt, goldilocks_ofNat_val_toNat_eq
        (hc r (Array.mem_toList_iff.mp hrm) w (Array.mem_toList_iff.mp hwm))]
    rw [henc]
    refine decodeClaims_encodeClaims cs ⟨by simpa [cs] using hs, fun c hcm => ?_⟩
    simp only [cs, Array.mem_map] at hcm
    obtain ⟨r, hrm, rfl⟩ := hcm
    simpa using hr r hrm
  have hd := congrArg Cryptix.CertiFRI.P3.Wire.decodeClaims h
  rw [hdec rows₁ hs₁ hr₁ hc₁, hdec rows₂ hs₂ hr₂ hc₂] at hd
  have hclean : ∀ (rows : Array (Array Nat)), (∀ r ∈ rows, ∀ w ∈ r, w < Goldilocks.order) →
      (rows.map fun r => r.map Goldilocks.ofNat).map (fun r => r.map fun x => x.val.toNat) = rows := by
    intro rows hc
    apply Array.ext'
    simp only [Array.toList_map, List.map_map]
    conv_rhs => rw [← List.map_id rows.toList]
    apply List.map_congr_left
    intro r hrm
    apply Array.ext'
    simp only [Function.comp_apply, id_eq, Array.toList_map, List.map_map]
    conv_rhs => rw [← List.map_id r.toList]
    apply List.map_congr_left
    intro w hwm
    exact goldilocks_ofNat_val_toNat_eq
      (hc r (Array.mem_toList_iff.mp hrm) w (Array.mem_toList_iff.mp hwm))
  have hm := congrArg (fun a => a.map fun r => r.map fun x => x.val.toNat) (Option.some.inj hd)
  rwa [hclean rows₁ hc₁, hclean rows₂ hc₂] at hm

private theorem compressWrap_digestWords_eq_step {vkDig cb₁ cb₂ : ByteArray}
    (h : digestWords (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ vkDig ++ Cryptix.CertiFRI.P3.blake3 cb₁)) =
         digestWords (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ vkDig ++ Cryptix.CertiFRI.P3.blake3 cb₂))) :
    cb₁ = cb₂ ∨
    Blake3CollisionAt
      (compressWrapStatementDomain ++ vkDig ++ Cryptix.CertiFRI.P3.blake3 cb₁)
      (compressWrapStatementDomain ++ vkDig ++ Cryptix.CertiFRI.P3.blake3 cb₂) ∨
    Blake3CollisionAt cb₁ cb₂ := by
  have hb := digestWords_inj_of_size
    (by rw [blake3_eq_pure_hash_val]; exact (Blake3.Pure.hash _).property)
    (by rw [blake3_eq_pure_hash_val]; exact (Blake3.Pure.hash _).property) h
  by_cases hp : compressWrapStatementDomain ++ vkDig ++ Cryptix.CertiFRI.P3.blake3 cb₁ =
      compressWrapStatementDomain ++ vkDig ++ Cryptix.CertiFRI.P3.blake3 cb₂
  · have hl := congrArg (fun b : ByteArray => b.data.toList) hp
    simp only [ByteArray.toList_data_append, List.append_cancel_left_eq] at hl
    have hc := ByteArray.ext (Array.toList_inj.mp hl)
    by_cases hcb : cb₁ = cb₂
    · exact Or.inl hcb
    · exact Or.inr (Or.inr ⟨hcb, blake3_pure_hash_eq_of_certifri hc⟩)
  · exact Or.inr (Or.inl ⟨hp, blake3_pure_hash_eq_of_certifri hb⟩)

private theorem ep1Tiling2_intermediate_eq_digestWords
    {vkDig curVk d₁ d₂ cb₁ cb₂ : ByteArray}
    (h₁ : outerHopPinClaimsBytes
        { vkDigest := vkDig, entryCallChannel := ep1Tiling2Chunk0Channel, entryFnIndex := 0,
          tiling2Spec? := some ep1Tiling2IntermediateSpec } curVk d₁ = some cb₁)
    (h₂ : outerHopPinClaimsBytes
        { vkDigest := vkDig, entryCallChannel := ep1Tiling2Chunk0Channel, entryFnIndex := 0,
          tiling2Spec? := some ep1Tiling2IntermediateSpec } curVk d₂ = some cb₂)
    (heq : cb₁ = cb₂) :
    digestWords (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ curVk ++ d₁)) =
    digestWords (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ curVk ++ d₂)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha⟩ :=
    digestWords_eq_eight (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ curVk ++ d₁))
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb⟩ :=
    digestWords_eq_eight (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ curVk ++ d₂))
  have hltA : ∀ w ∈ [a0, a1, a2, a3, a4, a5, a6, a7], w < Goldilocks.order := by
    rw [← ha]; exact fun w hw => digestWords_lt_order _ hw
  have hltB : ∀ w ∈ [b0, b1, b2, b3, b4, b5, b6, b7], w < Goldilocks.order := by
    rw [← hb]; exact fun w hw => digestWords_lt_order _ hw
  have hcanon := intermediateSpec_canon
  have hne : ep1Tiling2IntermediateSpec.requestTemplate.isEmpty = false := rfl
  have hw0 : (ep1Tiling2IntermediateSpec.requestTemplate.getD 0 #[]).getD 0 0 =
      ep1Tiling2Chunk0Channel := rfl
  have hw1 : (ep1Tiling2IntermediateSpec.requestTemplate.getD 0 #[]).getD 1 0 = 0 := rfl
  have hr1 : cb₁ = serializeMultiClaimWords #[
      #[ep1Tiling2Chunk0Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, a0, a1],
      #[ep1Tiling2Chunk1Channel, 0, a2, a3, a4, a5, a6, a7, 0, 0, 0, 0]] := by
    unfold outerHopPinClaimsBytes at h₁
    dsimp only at h₁
    have hargs : compressWrapStatementArgs curVk d₁ =
        [0, 0, 0, 0, 0, 0, 0, 0, a0, a1, a2, a3, a4, a5, a6, a7] := by
      unfold compressWrapStatementArgs; dsimp only; rw [ha]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hcanon, Bool.not_true, Bool.false_or, hw0, hw1,
      bne_self_eq_false, hargs, tiling2EncodeClaims_intermediate_exact, Option.map_some,
      Option.some.injEq] at h₁
    exact h₁.symm
  have hr2 : cb₂ = serializeMultiClaimWords #[
      #[ep1Tiling2Chunk0Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, b0, b1],
      #[ep1Tiling2Chunk1Channel, 0, b2, b3, b4, b5, b6, b7, 0, 0, 0, 0]] := by
    unfold outerHopPinClaimsBytes at h₂
    dsimp only at h₂
    have hargs : compressWrapStatementArgs curVk d₂ =
        [0, 0, 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, b6, b7] := by
      unfold compressWrapStatementArgs; dsimp only; rw [hb]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hcanon, Bool.not_true, Bool.false_or, hw0, hw1,
      bne_self_eq_false, hargs, tiling2EncodeClaims_intermediate_exact, Option.map_some,
      Option.some.injEq] at h₂
    exact h₂.symm
  rw [hr1, hr2] at heq
  have hcheck : ∀ x0 x1 x2 x3 x4 x5 x6 x7,
      (∀ w ∈ [x0, x1, x2, x3, x4, x5, x6, x7], w < Goldilocks.order) →
      ∀ r ∈ (#[#[ep1Tiling2Chunk0Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, x0, x1],
               #[ep1Tiling2Chunk1Channel, 0, x2, x3, x4, x5, x6, x7, 0, 0, 0, 0]] :
              Array (Array Nat)),
        ∀ w ∈ r, w < Goldilocks.order := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 hx r hr w hw
    simp only [← Array.mem_toList_iff, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [← Array.mem_toList_iff, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (apply hx; simp)
  have hsz : ∀ x0 x1 x2 x3 x4 x5 x6 x7,
      ∀ r ∈ (#[#[ep1Tiling2Chunk0Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, x0, x1],
               #[ep1Tiling2Chunk1Channel, 0, x2, x3, x4, x5, x6, x7, 0, 0, 0, 0]] :
              Array (Array Nat)), r.size < 2 ^ 64 := by
    intro _ _ _ _ _ _ _ _ r hr
    simp only [← Array.mem_toList_iff, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  have hrows := serializeMultiClaimWords_inj (by simp) (by simp)
    (hsz a0 a1 a2 a3 a4 a5 a6 a7) (hsz b0 b1 b2 b3 b4 b5 b6 b7)
    (hcheck a0 a1 a2 a3 a4 a5 a6 a7 hltA) (hcheck b0 b1 b2 b3 b4 b5 b6 b7 hltB) heq
  rw [ha, hb]
  simp only [Array.mk.injEq, List.cons.injEq, and_true, true_and] at hrows
  rcases hrows with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  rfl

/-- **4-hop claim-binding negative control:** if
`ep1Tiling2OuterClaims claimBytes₁ = ep1Tiling2OuterClaims claimBytes₂`, then either
`claimBytes₁ = claimBytes₂` or an explicit `Blake3.Pure.hash` collision occurred on `claimBytes`
or on one of the 4 chained `CompressWrap` statement preimages / hop-claim byte vectors. -/
theorem ep1Tiling2OuterClaims_eq_implies_eq_or_blake3_collision
    {claimBytes₁ claimBytes₂ : ByteArray}
    (h : ep1Tiling2OuterClaims claimBytes₁ = ep1Tiling2OuterClaims claimBytes₂) :
    claimBytes₁ = claimBytes₂ ∨
    (∃ i : Fin 4,
      Blake3CollisionAt
        (compressWrapStatementDomain ++ ep1Tiling2VkDig i ++
          Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₁ i))
        (compressWrapStatementDomain ++ ep1Tiling2VkDig i ++
          Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₂ i)) ∨
      Blake3CollisionAt
        (ep1Tiling2HopClaims claimBytes₁ i)
        (ep1Tiling2HopClaims claimBytes₂ i)) ∨
    B2m16First32CollisionAt claimBytes₁ claimBytes₂ := by
  have hterm : ∀ cb : ByteArray, ∀ w0 w1 w2 w3 w4 w5 w6 w7,
      digestWords (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ ep1Tiling2VkDig 3 ++
        Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims cb 3))) = [w0, w1, w2, w3, w4, w5, w6, w7] →
      ep1Tiling2OuterClaims cb =
        serializeMultiClaimWords
          #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7, 0, 0, 0]] := by
    intro cb w0 w1 w2 w3 w4 w5 w6 w7 hdw
    obtain ⟨args, rows, hargs, henc, hser⟩ := ep1Tiling2OuterClaims_spec cb
    have hexp := tiling2ExpectedArgs_ofFn_eq ep1Tiling2Pins ep1Tiling2VkDig
      (ep1Tiling2HopClaims cb) (digestBytes_size _) ep1Tiling2Pins_vkDigest_size
      ep1Tiling2VkDig_step (ep1Tiling2HopClaims_step cb)
    rw [list_ofFn_ep1Tiling2Pins] at hexp
    have hargsEq : args = [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7] := by
      have h1 := Option.some.inj (hargs.symm.trans hexp)
      rw [h1]
      unfold compressWrapStatementArgs
      dsimp only
      exact congrArg (List.replicate 8 0 ++ ·) hdw
    rw [hargsEq, tiling2EncodeClaims_terminal_exact] at henc
    rw [hser, Option.some.inj henc]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha⟩ := digestWords_eq_eight
    (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ ep1Tiling2VkDig 3 ++
      Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₁ 3)))
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb⟩ := digestWords_eq_eight
    (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ ep1Tiling2VkDig 3 ++
      Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₂ 3)))
  rw [hterm claimBytes₁ a0 a1 a2 a3 a4 a5 a6 a7 ha,
      hterm claimBytes₂ b0 b1 b2 b3 b4 b5 b6 b7 hb] at h
  have hchk : ∀ x0 x1 x2 x3 x4 x5 x6 x7,
      (∀ w ∈ [x0, x1, x2, x3, x4, x5, x6, x7], w < Goldilocks.order) →
      ∀ r ∈ (#[#[1, 0, 0, 0, 0, 0, 0, 0, 0, x0, x1, x2, x3, x4, x5, x6, x7, 0, 0, 0]] :
              Array (Array Nat)), ∀ w ∈ r, w < Goldilocks.order := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 hx r hr w hw
    simp only [← Array.mem_toList_iff, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    simp only [← Array.mem_toList_iff, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (apply hx; simp)
  have hltA : ∀ w ∈ [a0, a1, a2, a3, a4, a5, a6, a7], w < Goldilocks.order := by
    rw [← ha]; exact fun w hw => digestWords_lt_order _ hw
  have hltB : ∀ w ∈ [b0, b1, b2, b3, b4, b5, b6, b7], w < Goldilocks.order := by
    rw [← hb]; exact fun w hw => digestWords_lt_order _ hw
  have hrows := serializeMultiClaimWords_inj (by simp) (by simp)
    (fun r hr => by simp at hr; subst hr; simp)
    (fun r hr => by simp at hr; subst hr; simp)
    (hchk _ _ _ _ _ _ _ _ hltA) (hchk _ _ _ _ _ _ _ _ hltB) h
  have hdw3 :
      digestWords (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ ep1Tiling2VkDig 3 ++
        Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₁ 3))) =
      digestWords (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ ep1Tiling2VkDig 3 ++
        Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₂ 3))) := by
    rw [ha, hb]
    simp only [Array.mk.injEq, List.cons.injEq, and_true, true_and] at hrows
    rcases hrows with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  rcases compressWrap_digestWords_eq_step hdw3 with hcb3 | hcol
  · have hdw2 := ep1Tiling2_intermediate_eq_digestWords
      (ep1Tiling2_step2 claimBytes₁) (ep1Tiling2_step2 claimBytes₂) hcb3
    rcases compressWrap_digestWords_eq_step hdw2 with hcb2 | hcol
    · have hdw1 := ep1Tiling2_intermediate_eq_digestWords
        (ep1Tiling2_step1 claimBytes₁) (ep1Tiling2_step1 claimBytes₂) hcb2
      rcases compressWrap_digestWords_eq_step hdw1 with hcb1 | hcol
      · obtain ⟨hw1, -⟩ := wide_pin_ok (ep1Tiling2VkDig 0) (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes₁))
        obtain ⟨hw2, -⟩ := wide_pin_ok (ep1Tiling2VkDig 0) (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes₂))
        have hs1 : ep1Tiling2HopClaims claimBytes₁ 1 =
            serializeSingleClaimWords ([1, 0] ++
              compressWrapStatementArgs (ep1Tiling2VkDig 0) (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes₁))) :=
          Option.some.inj ((ep1Tiling2_step0 claimBytes₁).symm.trans hw1)
        have hs2 : ep1Tiling2HopClaims claimBytes₂ 1 =
            serializeSingleClaimWords ([1, 0] ++
              compressWrapStatementArgs (ep1Tiling2VkDig 0) (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes₂))) :=
          Option.some.inj ((ep1Tiling2_step0 claimBytes₂).symm.trans hw2)
        rw [hs1, hs2] at hcb1
        have hwlt : ∀ cb : ByteArray, ∀ w ∈ ([1, 0] ++
            compressWrapStatementArgs (ep1Tiling2VkDig 0) (Cryptix.CertiFRI.P3.blake3 (ep1Statement cb))),
            w < Goldilocks.order := by
          intro cb w hw
          simp only [compressWrapStatementArgs, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_replicate] at hw
          rcases hw with (rfl | rfl) | ⟨-, rfl⟩ | hw
          · decide
          · decide
          · decide
          · exact digestWords_lt_order _ hw
        have hws0 := serializeSingleClaimWords_inj
          (by simp [compressWrapStatementArgs, digestWords_length])
          (by simp [compressWrapStatementArgs, digestWords_length])
          (hwlt claimBytes₁) (hwlt claimBytes₂) hcb1
        have hdw0 :
            digestWords (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ ep1Tiling2VkDig 0 ++
              Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₁ 0))) =
            digestWords (Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ ep1Tiling2VkDig 0 ++
              Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₂ 0))) := by
          simpa [compressWrapStatementArgs, ep1Tiling2HopClaims_zero] using hws0
        rcases compressWrap_digestWords_eq_step hdw0 with hcb0 | hcol
        · rcases ep1Statement_eq_implies_eq_or_b2m16_collision hcb0 with rfl | hcolC
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hcolC)
        · exact Or.inr (Or.inl ⟨0, hcol⟩)
      · exact Or.inr (Or.inl ⟨1, hcol⟩)
    · exact Or.inr (Or.inl ⟨2, hcol⟩)
  · exact Or.inr (Or.inl ⟨3, hcol⟩)

/-- Negative control: `verifyEp1ClaimCompactPinned` rejects `encodeKey (keyWith keyO dO)` whenever
its `Blake3.Pure.hash` differs from `pinnedCompactVkHash`. -/
theorem verifyEp1ClaimCompactPinned_rejects_unpinned_key
    {bs claimBytes compactBytes : ByteArray} {keyO : Key} {dO : Digest}
    (hdec : decodeEp1Frame bs = some (encodeKey (keyWith keyO dO), claimBytes, compactBytes))
    (hne : Blake3.Pure.hash (encodeKey (keyWith keyO dO)) ≠ pinnedCompactVkHash) :
    verifyEp1ClaimCompactPinned bs = false :=
  verifyEp1ClaimCompactPinned_rejects_wrong_vk_pure hdec hne

/-- Negative control: `verifyEp1ClaimBalancedPinned` rejects `encodeKey (keyWith keyO dO)` whenever
its `Blake3.Pure.hash` differs from `pinnedBalancedVkHash`. -/
theorem verifyEp1ClaimBalancedPinned_rejects_unpinned_key
    {bs claimBytes compactBytes : ByteArray} {keyO : Key} {dO : Digest}
    (hdec : decodeEp1Frame bs = some (encodeKey (keyWith keyO dO), claimBytes, compactBytes))
    (hne : Blake3.Pure.hash (encodeKey (keyWith keyO dO)) ≠ pinnedBalancedVkHash) :
    verifyEp1ClaimBalancedPinned bs = false :=
  verifyEp1ClaimBalancedPinned_rejects_wrong_vk_pure hdec hne

/-- Negative control: `verifyEp1ClaimTiling2CompactPinned` rejects `encodeKey (keyWith keyO dO)`
whenever its `Blake3.Pure.hash` differs from `pinnedTiling2CompactVkHash`. -/
theorem verifyEp1ClaimTiling2CompactPinned_rejects_unpinned_key
    {bs claimBytes compactBytes : ByteArray} {keyO : Key} {dO : Digest}
    (hdec : decodeEp1Frame bs = some (encodeKey (keyWith keyO dO), claimBytes, compactBytes))
    (hne : Blake3.Pure.hash (encodeKey (keyWith keyO dO)) ≠ pinnedTiling2CompactVkHash) :
    verifyEp1ClaimTiling2CompactPinned bs = false :=
  verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure hdec hne

/-- Negative control: `verifyEp1ClaimTiling2BalancedPinned` rejects `encodeKey (keyWith keyO dO)`
whenever its `Blake3.Pure.hash` differs from `pinnedTiling2BalancedVkHash`. -/
theorem verifyEp1ClaimTiling2BalancedPinned_rejects_unpinned_key
    {bs claimBytes compactBytes : ByteArray} {keyO : Key} {dO : Digest}
    (hdec : decodeEp1Frame bs = some (encodeKey (keyWith keyO dO), claimBytes, compactBytes))
    (hne : Blake3.Pure.hash (encodeKey (keyWith keyO dO)) ≠ pinnedTiling2BalancedVkHash) :
    verifyEp1ClaimTiling2BalancedPinned bs = false :=
  verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure hdec hne

/-! ## Axiom Guards -/

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.outerAcceptsStrict_implies_verifyCompactSingleBytesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerAcceptsStrict_implies_verifyCompactSingleBytesOf

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_balanced_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_balanced_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_balanced_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_balanced_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.verifyEp1ClaimCompactPinned_extract_fixed_ixvm_aggr_vset_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_extract_fixed_ixvm_aggr_vset_ep1

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.verifyEp1ClaimBalancedPinned_extract_fixed_ixvm_aggr_vset_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_extract_fixed_ixvm_aggr_vset_ep1

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_tiling2_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_tiling2_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_tiling2_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_tiling2_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_tiling2_balanced_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_tiling2_balanced_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_tiling2_balanced_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_tiling2_balanced_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.verifyEp1ClaimTiling2CompactPinned_extract_fixed_ixvm_aggr_vset_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_extract_fixed_ixvm_aggr_vset_ep1

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.verifyEp1ClaimTiling2BalancedPinned_extract_fixed_ixvm_aggr_vset_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_extract_fixed_ixvm_aggr_vset_ep1

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.ep1OuterClaims_eq_implies_eq_or_blake3_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims_eq_implies_eq_or_blake3_collision

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.ep1Tiling2OuterClaims_eq_implies_eq_or_blake3_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims_eq_implies_eq_or_blake3_collision

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.ep1Tiling2DeployedShapeMatches' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2DeployedShapeMatches

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.DeployedTiling2MidHops.bindsPins_shape_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeployedTiling2MidHops.bindsPins_shape_aligned

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_tiling2_compact_deployed_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_tiling2_compact_deployed_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterEp1Claim.compiled_ixvm_ep1_claim_tiling2_balanced_deployed_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_claim_tiling2_balanced_deployed_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_auto

end Refine.EndToEnd.CompiledIxVMOuterEp1Claim
