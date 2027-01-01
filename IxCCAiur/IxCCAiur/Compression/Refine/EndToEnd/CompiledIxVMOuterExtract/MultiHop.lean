import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract.CoreAndSteps

/-!
# Multi-Hop (`m + 1` Hops, `1..=8` Hops) Shipped `CompressWrap`/`FixedHop` Recursive Extraction
(`Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHop`)

Single-final-proof outer-to-inner recursive knowledge extraction for arbitrary `(m + 1)`-hop
(`1`-, `4`-, & RC2 `8`-hop) shipped `CompressWrap`/`FixedHop` chains → `fixed_ixvm_aggr` &
handwritten `MultiStark.aggregateProgram` → compiled IxVM `VSet.{u}` `no-False` and all 4
production shapes (`Catalog`, `DynamicLink`, `LinkedCheckEnv`, `TopoShardOrdered`), including
Section 4B per-chip fused + stream-eliminated capstones.

Parallel sibling to `SingleHop.lean` depending only on `CoreAndSteps.lean`.
Split from `CompiledIxVMOuterExtract.lean` (Section 4).
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterExtract

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch
   compactSingleOf decodeKey_encodeKey)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement
  (packDigest8V05 addressV05_blake3Pure_size packDigest8V05_inj certifri_blake3_eq_address_blake3Pure)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.MultiStarkAggrPcd (AggrWitnessedRelFor)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.Outer
  (RecursionEntryMirrorLenient OuterMirrorLenientHolds outerVerify_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops maxAiurHops)
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E


universe u

/-! ## Section 4: Multi-Hop (`m + 1` Hops, `1..=8` Hops) Shipped `CompressWrap`/`FixedHop` Recursive Extraction (`VSet.{u}` `no-False` + All 4 Shapes, 122–123b ROM Bounds) -/

section MultiHopShippedExtract

/-- **Verified single-final-hop extraction package for any `ShippedNarrowHop`** (transparent or
pinned-VK `--stark-zk`, Option B or Option C, `CompressWrap::verify_root` or
`FixedHop::verify_root`): bundles the outer `ThreeStageOuterSpec`, `ComputesByteVerifier`,
unconditional `OuterAccepts → out.2 = true` bridge, and exact 124b / 123.7b ROM soundness bounds. -/
structure ShippedFinalHopExtractPackage (hLast : ShippedNarrowHop) where
  spec : ThreeStageOuterSpec Digest hLast.toCompressWrapNarrowHop.AttO
  V : (DomainSep.KeyedInput → Digest) → hLast.toCompressWrapNarrowHop.AttO → Bool
  hv : ComputesByteVerifier V spec.queryBoundVerifyO spec.verifyO
  setupQ_eq : spec.queryBoundSetupO = hLast.toCompressWrapNarrowHop.setupQueries
  verifyQ_eq : spec.queryBoundVerifyO = hLast.toCompressWrapNarrowHop.verifyQueries
  stmt_eq : spec.OuterStmt = fun _ cp =>
    OuterTiling2CompressWrapMirrorLenientHolds
      hLast.toCompressWrapNarrowHop.extName hLast.toCompressWrapNarrowHop.base
      (hLast.toCompressWrapNarrowHop.preambleOf cp)
  acc_implies_true :
    ∀ {A : Type} (adv : ByteArray → OracleComp ByteAns A)
      (output : A → ByteArray × ByteArray) {out : (Digest × A) × Bool} {l : Log ByteAns},
      Outcome (byteExperiment spec.verifyO
        (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
        (fun p => spec.attemptO p.1 (output p.2))) [] out l →
      spec.OuterAccepts out.1.1 (output out.1.2) l → out.2 = true
  sound_124_of_transparent :
    hLast.isTransparent = true →
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((hLast.toCompressWrapNarrowHop.setupQueries + Q) +
            hLast.toCompressWrapNarrowHop.verifyQueries + W : ℕ) : ℝ) / 2 ^ 124
  sound_123_7 :
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((hLast.toCompressWrapNarrowHop.setupQueries + Q) +
            hLast.toCompressWrapNarrowHop.verifyQueries +
            (if hLast.isTransparent then W else 0) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ)

/-- Every concrete `ShippedNarrowHop` (all 4 modes × `CompressWrap`/`FixedHop`) constructively
admits a `ShippedFinalHopExtractPackage`. -/
theorem shippedNarrowHop_toExtractPackage (hLast : ShippedNarrowHop) :
    Nonempty (ShippedFinalHopExtractPackage hLast) := by
  cases hLast with
  | singleTransparent h =>
    obtain ⟨vO, hvO, hObs⟩ :=
      outerVerify_tiling2Single_obs_sound_bits_124 h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
    obtain ⟨P', pre', k', sys', hP', hpre', hdec', hsys', hw, hck, -, -, -⟩ :=
      outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hdecK : ∀ d, decodeKey (encodeKey (keyWith h.key d)) = some (keyWith h.key d) :=
      VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
        (Internal.keyWith_check_of_root h.hRoot hck default)
    have hsysK : ∀ d, (keyWith h.key d).toSystem = some (h.sys.withFixedCommit d) :=
      VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot
    let prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
    let specO := (outerTransparentImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
      (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.outerProg.entry h.LO.base
        (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble)
    have h124 :
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                specO.OuterAccepts out.1.1 (output out.1.2) l ∧
                ¬ specO.OuterStmt out.1.1 (output out.1.2))
              (byteExperiment specO.verifyO
                (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
                (fun p => specO.attemptO p.1 (output p.2))) [] ≤
              (((ShippedNarrowHop.singleTransparent h).toCompressWrapNarrowHop.setupQueries + Q +
                (ShippedNarrowHop.singleTransparent h).toCompressWrapNarrowHop.verifyQueries + W : ℕ) : ℝ) /
                2 ^ 124 := by
      intro A adv Q W hQ hW output
      refine le_trans ?_ (hObs A adv Q W hQ hW output)
      exact prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
          h.prep prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
    exact ⟨{
      spec := specO
      V := fixedSingleCheckOf h.Pf h.key h.sys h.T
      hv := hvO
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      acc_implies_true := fun {_} adv output {_ _} hout hAcc =>
        outerTransparent_outcome_accepts_implies_true hdecK hsysK hvO adv output hout hAcc
      sound_124_of_transparent := fun _ => h124
      sound_123_7 := fun A adv Q W hQ hW output =>
        (h124 A adv Q W hQ hW output).trans (outer_div_bits_chain (Nat.cast_nonneg _)).1
    }⟩
  | mixedStrictTransparent h =>
    obtain ⟨vO, hvO, hObs⟩ :=
      outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124
        h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
    obtain ⟨P', pre', k', sys', hP', hpre', hdec', hsys', hw, hck, -, -, -⟩ :=
      outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hdecK : ∀ d, decodeKey (encodeKey (keyWith h.key d)) = some (keyWith h.key d) :=
      VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
        (Internal.keyWith_check_of_root h.hRoot hck default)
    have hsysK : ∀ d, (keyWith h.key d).toSystem = some (h.sys.withFixedCommit d) :=
      VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot
    let prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
    let specO := (outerTransparentImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
      (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.outerProg.entry h.LO.base
        (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble)
    have h124 :
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                specO.OuterAccepts out.1.1 (output out.1.2) l ∧
                ¬ specO.OuterStmt out.1.1 (output out.1.2))
              (byteExperiment specO.verifyO
                (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
                (fun p => specO.attemptO p.1 (output p.2))) [] ≤
              (((ShippedNarrowHop.mixedStrictTransparent h).toCompressWrapNarrowHop.setupQueries + Q +
                (ShippedNarrowHop.mixedStrictTransparent h).toCompressWrapNarrowHop.verifyQueries + W : ℕ) : ℝ) /
                2 ^ 124 := by
      intro A adv Q W hQ hW output
      refine le_trans ?_ (hObs A adv Q W hQ hW output)
      exact prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
          h.prep prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
    exact ⟨{
      spec := specO
      V := fixedSingleCheckOf h.Pf h.key h.sys h.T
      hv := hvO
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      acc_implies_true := fun {_} adv output {_ _} hout hAcc =>
        outerTransparent_outcome_accepts_implies_true hdecK hsysK hvO adv output hout hAcc
      sound_124_of_transparent := fun _ => h124
      sound_123_7 := fun A adv Q W hQ hW output =>
        (h124 A adv Q W hQ hW output).trans (outer_div_bits_chain (Nat.cast_nonneg _)).1
    }⟩
  | singleZkPinnedVk h =>
    obtain ⟨Pf, hP, _, vO, hvO, hObs⟩ :=
      outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7
        h.LO h.hacc h.hk h.hdec h.hsys h.hT h.hRoot
    obtain ⟨_, _, k', _, _, hdec', _, hw, hrw, hml, hck, -, -, -, -⟩ :=
      outerZkKeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hckDef : (KeygenZk.zkKeyWith h.key default).check = true :=
      Internal.zkKeyWith_check_of_root h.hRoot hck default
    have hsysK : ∀ d, (KeygenZk.zkKeyWith h.key d).toSystem = some (h.sys.withFixedCommit d) :=
      VerifyBytesZkSingleImported.toSystem_zkKeyWith h.hsys h.hRoot
    let prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
    let specO := (outerZkImportedSpec Pf h.key h.sys h.T hvO).withStmt
      (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.outerProg.entry h.LO.base
        (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble)
    exact ⟨{
      spec := specO
      V := fixedSingleCheckZkOf Pf h.key h.sys h.T
      hv := hvO
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      acc_implies_true := fun {_} adv output {_ _} hout hAcc =>
        outerZk_outcome_accepts_implies_true hw hrw hml hckDef hsysK hvO adv output hout hAcc
      sound_124_of_transparent := fun ht => by simp [ShippedNarrowHop.isTransparent] at ht
      sound_123_7 := fun A adv Q _ hQ _ output => by
        dsimp only [ShippedNarrowHop.isTransparent, ShippedNarrowHop.toCompressWrapNarrowHop,
          CompressWrapNarrowHop.setupQueries, CompressWrapNarrowHop.verifyQueries]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        refine le_trans ?_ (hObs A adv Q hQ output)
        exact prob_mono (fun out l hE =>
          ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
            h.prep prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
    }⟩
  | mixedStrictZkPinnedVk h =>
    obtain ⟨Pf, hP, _, vO, hvO, hObs⟩ :=
      outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7
        h.LO h.hacc h.hk h.hdec h.hsys h.hT h.hRoot
    obtain ⟨_, _, k', _, _, hdec', _, hw, hrw, hml, hck, -, -, -, -⟩ :=
      outerZkKeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hckDef : (KeygenZk.zkKeyWith h.key default).check = true :=
      Internal.zkKeyWith_check_of_root h.hRoot hck default
    have hsysK : ∀ d, (KeygenZk.zkKeyWith h.key d).toSystem = some (h.sys.withFixedCommit d) :=
      VerifyBytesZkSingleImported.toSystem_zkKeyWith h.hsys h.hRoot
    let prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
    let specO := (outerZkImportedSpec Pf h.key h.sys h.T hvO).withStmt
      (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.outerProg.entry h.LO.base
        (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble)
    exact ⟨{
      spec := specO
      V := fixedSingleCheckZkOf Pf h.key h.sys h.T
      hv := hvO
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      acc_implies_true := fun {_} adv output {_ _} hout hAcc =>
        outerZk_outcome_accepts_implies_true hw hrw hml hckDef hsysK hvO adv output hout hAcc
      sound_124_of_transparent := fun ht => by simp [ShippedNarrowHop.isTransparent] at ht
      sound_123_7 := fun A adv Q _ hQ _ output => by
        dsimp only [ShippedNarrowHop.isTransparent, ShippedNarrowHop.toCompressWrapNarrowHop,
          CompressWrapNarrowHop.setupQueries, CompressWrapNarrowHop.verifyQueries]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        refine le_trans ?_ (hObs A adv Q hQ output)
        exact prob_mono (fun out l hE =>
          ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
            h.prep prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
    }⟩

/-- **Single-final-proof `(m + 1)`-hop recursive extraction conclusion
(`MultiHopExtractConclusion`):**
adversary receives ONLY the final hop VK `specFinal.vkBytesO ko` and outputs ONLY the single final
outer STARK proof `output a : ByteArray × ByteArray` (NO intermediate `hopOut i` and NO `rootI`!).
Carries BOTH `InnerAggrKeyBound progA kA` AND `ShippedHopsBindPins kA hops pins` (zero dead hops,
zero unbound keys), and extracts ALL `m + 1` hops inductively down to `rootInner` (with
`Valid l (.inner rootInner)`, `rootInner.1 = encodeKey kA`, `IsAggrNode kA kV rootInner ∧
¬ IsVmNode kA kV rootInner`, and active `MultiStark::ix_aggr` execution) and into the depth-`d`
inner aggregation tree + compiled-IxVM `VSet.{u}` leaves, with explicit `123.7` / `123` / `122`-bit
(and `124`-bit when final hop is transparent) classical ROM bounds! -/
def MultiHopExtractConclusion {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop)
    (pins : Fin m → OuterHopPin)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idxV rowCap : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  let hLast := hops (Fin.last m)
  InnerAggrKeyBound progA kA ∧
  ShippedHopsBindPins kA hops pins ∧
  ∃ (specFinal : ThreeStageOuterSpec Digest hLast.toCompressWrapNarrowHop.AttO)
    (V : (DomainSep.KeyedInput → Digest) → hLast.toCompressWrapNarrowHop.AttO → Bool)
    (hvFinal : ComputesByteVerifier V specFinal.queryBoundVerifyO specFinal.verifyO),
    specFinal.queryBoundSetupO = hLast.toCompressWrapNarrowHop.setupQueries ∧
    specFinal.queryBoundVerifyO = hLast.toCompressWrapNarrowHop.verifyQueries ∧
    (specFinal.OuterStmt = fun _ cp =>
      OuterTiling2CompressWrapMirrorLenientHolds
        hLast.toCompressWrapNarrowHop.extName hLast.toCompressWrapNarrowHop.base
        (hLast.toCompressWrapNarrowHop.preambleOf cp)) ∧
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
      (calls : Log ByteAns → MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns),
      let R := multiHopExtractRecSystem m specFinal hvFinal children calls
      ∀ (Class : AdversaryClass ByteAns Digest (MultiHopExtractNode m)) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter specFinal.setupO R Class
        (MultiHopExtractLeaf m kA kV)
        (MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV)
        (MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV) κ →
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ (output : A → ByteArray × ByteArray),
        Class A (fun ko => adv (specFinal.vkBytesO ko)) (fun p => .finalHop p.1 (output p.2)) →
        ∀ (vkDig cb : Fin (m + 1) → ByteArray)
          (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base) (d : ℕ),
        let workFinal : ℝ :=
          (((hLast.toCompressWrapNarrowHop.setupQueries + Q) +
            hLast.toCompressWrapNarrowHop.verifyQueries +
            (if hLast.isTransparent then WO else 0) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
          (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)),
          (∀ l n, Valid l n → ¬ MultiHopExtractLeaf m kA kV n →
            MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ MultiHopExtractLeaf m kA kV n →
            ch l n = R.children l n) ∧
          (∀ l n, MultiHopExtractLeaf m kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              specFinal.OuterAccepts out.1.1 (output out.1.2) l ∧
              MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
                vkDig cb R_final InnerFails Valid ch
                (.finalHop out.1.1 (output out.1.2)) d l)
            (byteExperiment specFinal.verifyO
              (specFinal.setupO.bind fun ko => (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specFinal.attemptO p.1 (output p.2))) []
          (hLast.isTransparent = true →
            p ≤ workFinal / 2 ^ 124 + ∑ k : Fin ((m + 1) + d), κ k Q) ∧
          p ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + ∑ k : Fin ((m + 1) + d), κ k Q ∧
          p ≤ workFinal / 2 ^ 123 + ∑ k : Fin ((m + 1) + d), κ k Q ∧
          p ≤ workFinal / 2 ^ 122 + ∑ k : Fin ((m + 1) + d), κ k Q

/-- Internal shared arbitrary-`(m + 1)`-hop shipped `CompressWrap`/`FixedHop` extraction core
parameterized over any leaf soundness implication `hLeafSound`. -/
private theorem shipped_multihop_extract_innerFails_of_leaf
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV rowCap : Nat}
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap InnerFails := by
  let hLast := hops (Fin.last m)
  obtain ⟨pkg⟩ := shippedNarrowHop_toExtractPackage hLast
  refine ⟨hAggrKey, hHopsPins, pkg.spec, pkg.V, pkg.hv, pkg.setupQ_eq, pkg.verifyQ_eq, pkg.stmt_eq, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hCK A adv Q WO hQ hWO
    output hCl vkDig cb R_final d workFinal
  have hLeafValid : ∀ n, MultiHopExtractLeaf m kA kV n →
      MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV n →
      MultiHopExtractLeafValidFullVSet m hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | finalHop _ _ => exact False.elim hL
    | midHop _ _ => exact False.elim hL
    | inner bn => exact hLeafSound bn hL hH
  have hNotFails :
      ∀ (Valid' : Log ByteAns → MultiHopExtractNode m → Prop)
        (ch' : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
        (l' : Log ByteAns) (n₀ : MultiHopExtractNode m),
        (∀ p n, p.length ≤ (m + 1) + d → nodeAt ch' l' n₀ p = some n → Valid' l' n) →
        (∀ l'' n, Valid' l'' n → MultiHopExtractLeaf m kA kV n →
          MultiHopExtractLeafValidFullVSet m hΩ kA kV idxV n) →
        (∀ l'' n, Valid' l'' n → ¬ MultiHopExtractLeaf m kA kV n →
          MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch' l'' n)) →
        (∀ l'' n, MultiHopExtractLeaf m kA kV n → ch' l'' n = []) →
        ¬ MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
            vkDig cb R_final InnerFails Valid' ch' n₀ d l' := by
    intro Valid' ch' l' n₀ hall hleafV hwit hprune
    cases n₀ with
    | finalHop ko cp =>
      exact not_multiHopExtractedFails_of_valid hΩ hAggrKey hHopsPins hImp hall hleafV hwit hprune
    | midHop _ _ => exact id
    | inner _ => exact id
  have hAccTrue : ∀ r l,
      Outcome (experiment R.verifier
        (afterSetup pkg.spec.setupO (fun ko => adv (pkg.spec.vkBytesO ko)))
        (fun p => .finalHop p.1 (output p.2))) [] r l →
      pkg.spec.OuterAccepts r.1.1 (output r.1.2) l → r.2 = true :=
    fun _ _ hout hAcc => pkg.acc_implies_true adv output hout hAcc
  have hOuterErr :
      prob (fun out l =>
          pkg.spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ R.Good l (.finalHop out.1.1 (output out.1.2)))
        (experiment R.verifier
          (afterSetup pkg.spec.setupO (fun ko => adv (pkg.spec.vkBytesO ko)))
          (fun p => .finalHop p.1 (output p.2))) [] ≤
      (if (hops (Fin.last m)).isTransparent then workFinal / 2 ^ 124
       else workFinal / (2 : ℝ) ^ (123.7 : ℝ)) := by
    by_cases ht : (hops (Fin.last m)).isTransparent = true
    · simp only [ht, ↓reduceIte, workFinal]
      exact pkg.sound_124_of_transparent ht A adv Q WO hQ hWO output
    · have hf : (hops (Fin.last m)).isTransparent = false := Bool.eq_false_iff.mpr ht
      have h := pkg.sound_123_7 A adv Q WO hQ hWO output
      dsimp only [hLast] at h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, workFinal] at h ⊢
      exact h
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun Valid' ch' n₀ _ l => MultiHopExtractedFails hops pins preparedA argsOf execChildren
        kA kV vkDig cb R_final InnerFails Valid' ch' n₀ d l)
      ((m + 1) + d) hNotFails
      (fun ko => adv (pkg.spec.vkBytesO ko)) (fun ko => hQ (pkg.spec.vkBytesO ko))
      (fun p => .finalHop p.1 (output p.2)) hCl
      (fun r l => pkg.spec.OuterAccepts r.1.1 (output r.1.2) l)
      hOuterErr hAccTrue
  have hWorkNN : 0 ≤ workFinal := Nat.cast_nonneg _
  obtain ⟨h124_1237, h1237_123, h123_122⟩ := outer_div_bits_chain hWorkNN
  have h1237 :
      prob (fun out l =>
          pkg.spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
            vkDig cb R_final InnerFails Valid ch
            (.finalHop out.1.1 (output out.1.2)) d l)
        (byteExperiment pkg.spec.verifyO
          (pkg.spec.setupO.bind fun ko => (adv (pkg.spec.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => pkg.spec.attemptO p.1 (output p.2))) [] ≤
      workFinal / (2 : ℝ) ^ (123.7 : ℝ) + ∑ k : Fin ((m + 1) + d), κ k Q := by
    by_cases ht : (hops (Fin.last m)).isTransparent = true
    · simp only [ht, ↓reduceIte] at hProb
      exact hProb.trans (add_le_add h124_1237 le_rfl)
    · simp only [ht] at hProb
      exact hProb
  refine ⟨Valid, ch, hW, hG, hL, fun ht => ?_, h1237,
    h1237.trans (add_le_add h1237_123 le_rfl),
    h1237.trans (add_le_add (h1237_123.trans h123_122) le_rfl)⟩
  simp only [ht, ↓reduceIte] at hProb
  exact hProb

/-- **Master Arbitrary-`(m + 1)`-Hop (`1..=8` and Arbitrary `m + 1` Hops) Shipped
`CompressWrap`/`FixedHop` Recursive Extraction Combinator:**
adversary outputs **ONLY** the single final outer STARK proof at hop `Fin.last m` (NO intermediate
`hopOut i` and NO `rootI`!). Strictly binds `InnerAggrKeyBound progA kA` and
`ShippedHopsBindPins kA hops pins` (binding ALL `hops 0 .. hops (m - 1)` to `pins 0 .. pins (m - 1)`
and `kA`), and extracts EVERY hop `m .. 0` down to `rootInner` (with `Valid l (.inner rootInner)`
and active `IsAggrNode kA kV rootInner`) and into the depth-`d` inner aggregation tree +
compiled-IxVM `VSet.{u}` leaves (`fixed_ixvm_aggr` or handwritten `MultiStark.aggregateProgram`,
and ANY `InnerFails` ruled out by `¬ CompiledIxVMVSetFullConsumerFails`)! -/
theorem shipped_multihop_extract_innerFails_core
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap InnerFails :=
  shipped_multihop_extract_innerFails_of_leaf hΩ hops pins hAggrKey hHopsPins
    (fun _ _ hH hVm dd hcl => by
      let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      exact ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hH hVm dd hcl)))
    InnerFails hImp

/-- **`WO`-Free Pure-ZK Final-Hop Specialization:** when the final outer hop `hops (Fin.last m)` is
hiding (`--stark-zk`, `(hops (Fin.last m)).isTransparent = false`), eliminates the `WO`
transcript-load hypothesis entirely from any `MultiHopExtractConclusion`! -/
theorem shipped_multihop_zk_extract_of_conclusion
    {m : ℕ} {hops : Fin (m + 1) → ShippedNarrowHop}
    (hZk : (hops (Fin.last m)).isTransparent = false)
    {pins : Fin m → OuterHopPin} {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV rowCap : Nat}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hConc : MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap InnerFails) :
    let hLast := hops (Fin.last m)
    InnerAggrKeyBound progA kA ∧
    ShippedHopsBindPins kA hops pins ∧
    ∃ (specFinal : ThreeStageOuterSpec Digest hLast.toCompressWrapNarrowHop.AttO)
      (V : (DomainSep.KeyedInput → Digest) → hLast.toCompressWrapNarrowHop.AttO → Bool)
      (hvFinal : ComputesByteVerifier V specFinal.queryBoundVerifyO specFinal.verifyO),
      specFinal.queryBoundSetupO = hLast.toCompressWrapNarrowHop.setupQueries ∧
      specFinal.queryBoundVerifyO = hLast.toCompressWrapNarrowHop.verifyQueries ∧
      (specFinal.OuterStmt = fun _ cp =>
        OuterTiling2CompressWrapMirrorLenientHolds
          hLast.toCompressWrapNarrowHop.extName hLast.toCompressWrapNarrowHop.base
          (hLast.toCompressWrapNarrowHop.preambleOf cp)) ∧
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
        (calls : Log ByteAns → MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns),
        let R := multiHopExtractRecSystem m specFinal hvFinal children calls
        ∀ (Class : AdversaryClass ByteAns Digest (MultiHopExtractNode m)) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter specFinal.setupO R Class
          (MultiHopExtractLeaf m kA kV)
          (MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV)
          (MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ (output : A → ByteArray × ByteArray),
          Class A (fun ko => adv (specFinal.vkBytesO ko)) (fun p => .finalHop p.1 (output p.2)) →
          ∀ (vkDig cb : Fin (m + 1) → ByteArray)
            (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base) (d : ℕ),
          let workFinal : ℝ :=
            (((hLast.toCompressWrapNarrowHop.setupQueries + Q) +
              hLast.toCompressWrapNarrowHop.verifyQueries : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
            (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)),
            (∀ l n, Valid l n → ¬ MultiHopExtractLeaf m kA kV n →
              MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ MultiHopExtractLeaf m kA kV n →
              ch l n = R.children l n) ∧
            (∀ l n, MultiHopExtractLeaf m kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specFinal.OuterAccepts out.1.1 (output out.1.2) l ∧
                MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
                  vkDig cb R_final InnerFails Valid ch
                  (.finalHop out.1.1 (output out.1.2)) d l)
              (byteExperiment specFinal.verifyO
                (specFinal.setupO.bind fun ko => (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
                (fun p => specFinal.attemptO p.1 (output p.2))) []
            p ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + ∑ k : Fin ((m + 1) + d), κ k Q ∧
            p ≤ workFinal / 2 ^ 123 + ∑ k : Fin ((m + 1) + d), κ k Q ∧
            p ≤ workFinal / 2 ^ 122 + ∑ k : Fin ((m + 1) + d), κ k Q := by
  obtain ⟨hAggrKey, hHopsPins, specFinal, V, hvFinal, hSQ, hVQ, hSt, hBody⟩ := hConc
  refine ⟨hAggrKey, hHopsPins, specFinal, V, hvFinal, hSQ, hVQ, hSt,
    fun preparedA argsOf execChildren children calls Class κ hCK A adv Q hQ output hCl
      vkDig cb R_final d => ?_⟩
  have hWO : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) (Q * 2) :=
    fun vk => (hQ vk).queryCost (fun x => transcriptLoad_le .v6Single 2 x)
  obtain ⟨Valid, ch, hW, hG, hL, -, hp1, hp2, hp3⟩ :=
    hBody preparedA argsOf execChildren children calls Class κ hCK A adv Q (Q * 2) hQ hWO
      output hCl vkDig cb R_final d
  simp only [hZk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp1 hp2 hp3
  exact ⟨Valid, ch, hW, hG, hL, hp1, hp2, hp3⟩

/-! ### Multi-Hop (`m + 1`, `1`-, `4`-, & RC2 `8`-Hop) Shipped `CompressWrap`/`FixedHop` Capstones (`fixed_ixvm_aggr`, Handwritten Aggr, `VSet.{u}` `no-False`, & All 4 Production Shapes) -/

section MultiHopCapstones



/-- **Arbitrary-`(m + 1)`-Hop (`1..=8` and Arbitrary `m + 1`) Single-Final-Proof Shipped
`CompressWrap`/`FixedHop` → `fixed_ixvm_aggr` → Compiled IxVM `VSet.{u}` `no-False` E2E Capstone.** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (encodeKey kV) = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
     hbV hexV hkV hsV hrootV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- **Arbitrary-`(m + 1)`-Hop Single-Final-Proof Shipped `CompressWrap`/`FixedHop` → Handwritten
`MultiStark.aggregateProgram` → Compiled IxVM `VSet.{u}` `no-False` E2E Capstone.** -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
     hbV hexV hkV hsV hrootV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- **`1`-Hop Single-Final-Proof Shipped `CompressWrap`/`FixedHop` → `fixed_ixvm_aggr` → `VSet.{u}`
`no-False` E2E Capstone.** -/
theorem compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (encodeKey kV) = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hrootV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- **`4`-Hop (`compactFourHops = 4`) Single-Final-Proof Shipped `CompressWrap`/`FixedHop` →
`fixed_ixvm_aggr` → `VSet.{u}` `no-False` E2E Capstone (ZERO intermediate `hopOut 0..2`, ZERO `rootI`).** -/
theorem compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (encodeKey kV) = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hrootV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- **RC2 `8`-Hop (`maxAiurHops = 8`) Single-Final-Proof Shipped `CompressWrap`/`FixedHop` →
`fixed_ixvm_aggr` → `VSet.{u}` `no-False` E2E Capstone (ZERO intermediate `hopOut 0..6`, ZERO `rootI`).** -/
theorem compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (encodeKey kV) = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin maxAiurHops → ShippedNarrowHop) (pins : Fin 7 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hrootV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- **Shape-16 `Catalog` (`.ixc`) Multi-Hop (`m + 1`, `1..=8`) Single-Final-Proof Shipped
Extraction Capstone (`fixed_ixvm_aggr`).** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (encodeKey kV) = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
     hbV hexV hkV hsV hrootV hDepthCap hHfuel
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails hΩ hWf hStep h)⟩

/-- **Shape-17 `DynamicLink` (DLCs) Multi-Hop (`m + 1`, `1..=8`) Single-Final-Proof Shipped
Extraction Capstone (`fixed_ixvm_aggr`).** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (encodeKey kV) = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
     hbV hexV hkV hsV hrootV hDepthCap hHfuel
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails hΩ hDLTrace h)⟩

/-- **Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` Multi-Hop (`m + 1`, `1..=8`) Single-Final-Proof
Shipped Extraction Capstone (`fixed_ixvm_aggr`).** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (encodeKey kV) = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
     hbV hexV hkV hsV hrootV hDepthCap hHfuel
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails hΩ hWf hStep h)⟩

/-- **`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` Multi-Hop (`m + 1`, `1..=8`)
Single-Final-Proof Shipped Extraction Capstone (`fixed_ixvm_aggr`).** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (encodeKey kV) = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
     hbV hexV hkV hsV hrootV hDepthCap hHfuel
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

end MultiHopCapstones

/-! ### Section 4B: Shipped Per-Chip Fused + Stream-Eliminated Multi-Hop & `--1hop` `CompressWrap`/`FixedHop` Extraction Capstones (`IX-1` + `IX-6`)

Lifts `CompiledIxVMAggrE2E`'s shipped per-chip fused + stream-eliminated leaf soundness
(`buildFromExportPerChip` + `formalKeyOfCertPerChip` + `checkCompiledIxVMKeyPinPerChip` +
`rootChecksFields16B` + `CertifiedIxVMLinkedBelowStream`) through `ShippedNarrowHop`
(covering BOTH transparent and pinned-VK `--stark-zk`, Option B & Option C, `CompressWrap` &
`FixedHop`) for arbitrary `(m + 1)` hops AND dedicated `--1hop` (`Fin 1` / `Fin 0`) single-final-proof
capstones across all 5 production headline shapes (`vset_no_False`, `sharded_topoOrdered`, `catalog`,
`dynamicLink`, `linkedCheckEnv`) × both production aggregators (`handwritten_aggr` & `fixed_ixvm_aggr`). -/

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop (`1..=8` and Arbitrary `m + 1`) `CompressWrap`/`FixedHop`
Recursive Extraction Combinator (ZERO explicit `hopOut i`, ZERO explicit `rootI`).** -/
theorem shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap InnerFails := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hLeafFn⟩ :=
    compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  exact ⟨hMod, hpinF, hclV, hchkV,
    shipped_multihop_extract_innerFails_of_leaf hΩ hops pins hAggrKey hHopsPins
      (fun _ _ hH hVm dd hcl =>
        ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hLeafFn (hH hVm dd hcl)))
      InnerFails hImp⟩

section MultiHopPerChipCapstones



/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → Handwritten Aggr → `VSet.{u}` `no-False`.** -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → `fixed_ixvm_aggr` → `VSet.{u}` `no-False`.** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → Handwritten Aggr → `TopoShardOrdered` Sharded `CheckEnv`.** -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → `fixed_ixvm_aggr` → `TopoShardOrdered` Sharded `CheckEnv`.** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → Handwritten Aggr → Shape-16 `Catalog`.** -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails hΩ hWf hStep h)⟩

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → `fixed_ixvm_aggr` → Shape-16 `Catalog`.** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails hΩ hWf hStep h)⟩

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → Handwritten Aggr → Shape-17 `DynamicLink`.** -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails hΩ hDLTrace h)⟩

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → `fixed_ixvm_aggr` → Shape-17 `DynamicLink`.** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails hΩ hDLTrace h)⟩

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → Handwritten Aggr → Shape-18 `LinkedCheckEnv`.** -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails hΩ hWf hStep h)⟩

/-- **Shipped Per-Chip Arbitrary-`(m + 1)`-Hop Single-Final-Proof Extraction → `fixed_ixvm_aggr` → Shape-18 `LinkedCheckEnv`.** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails hΩ hWf hStep h)⟩

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → Handwritten Aggr → `VSet.{u}` `no-False`.** -/
theorem compiled_ixvm_shipped_1hop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hAggrKey hops pins hHopsPins

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → `fixed_ixvm_aggr` → `VSet.{u}` `no-False`.** -/
theorem compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → Handwritten Aggr → `TopoShardOrdered` Sharded `CheckEnv`.** -/
theorem compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hAggrKey hops pins hHopsPins

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → `fixed_ixvm_aggr` → `TopoShardOrdered` Sharded `CheckEnv`.** -/
theorem compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → Handwritten Aggr → Shape-16 `Catalog`.** -/
theorem compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hWf hStep hAggrKey hops pins hHopsPins

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → `fixed_ixvm_aggr` → Shape-16 `Catalog`.** -/
theorem compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hWf hStep hprog hAggrKey hops pins hHopsPins

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → Handwritten Aggr → Shape-17 `DynamicLink`.** -/
theorem compiled_ixvm_shipped_1hop_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hDLTrace hAggrKey hops pins hHopsPins

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → `fixed_ixvm_aggr` → Shape-17 `DynamicLink`.** -/
theorem compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hDLTrace hprog hAggrKey hops pins hHopsPins

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → Handwritten Aggr → Shape-18 `LinkedCheckEnv`.** -/
theorem compiled_ixvm_shipped_1hop_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hWf hStep hAggrKey hops pins hHopsPins

/-- **Shipped Per-Chip `--1hop` Single-Final-Proof Extraction → `fixed_ixvm_aggr` → Shape-18 `LinkedCheckEnv`.** -/
theorem compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hWf hStep hprog hAggrKey hops pins hHopsPins

end MultiHopPerChipCapstones

end MultiHopShippedExtract

end Refine.EndToEnd.CompiledIxVMOuterExtract
