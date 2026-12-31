import IxCCAiur.Compression.Refine.EndToEnd.FrontendOuterE2E

/-!
# Full 4-Stage Constructive, Bridge-Free `Frontend → IxonLite → Compiled IxVM → Aggregation → LeanTiling2V1 Outer STARK → VSet.{u}` E2E Soundness (`Refine.EndToEnd.FrontendTiling2E2E`)

Composes the complete 4-stage proof stack over **ONE shared lazily sampled `ByteAns` random oracle**
(`frontendOuterJointExp`) with **ZERO `OuterTiling2*MirrorBridge` hypothesis structure**, uniting:
1. 124-bit compiled frontend (`verifyElabIxonLitePure`, `CompiledEndToEnd`),
2. Constructive bridge-free `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`)
   narrow-lenient refinement (`OuterTiling2NarrowMirrorLenientHolds` via
   `outerTiling2{Single,Mixed}SourceObsHolds_to_narrow_lenient`), across BOTH transparent (124-bit)
   AND pinned-VK hiding `--stark-zk` (123.7-bit) Option C (`SingleCircuit`, unguarded) and Option B
   (`MixedCompact`, strict unguarded),
3. 123-bit production recursive aggregation — BOTH `handwritten_aggr` (`MultiStark.aggregateProgram`)
   AND `fixed_ixvm_aggr` (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) — and
4. Driver-certified compiled `IxVM` leaves (`strictOk = true`, parametric `rowCapV ≤ 2^39`) across
   BOTH `hCoh`-free `TopoShardOrdered` sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`)
   AND multi-member Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) in concrete `VSet.{u}`.

## Contents
1. **Section 1 — Constructive Bridge-Free `LeanTiling2V1` Narrow-Lenient Outer Soundness & Generic
   4-Stage Shared-Oracle Combinators:**
   - `outerVerify_tiling2Single_narrow_lenient_bits_124` (transparent Option C, polymorphic `balance`/`rejectInactive`);
   - `outerVerify_tiling2Mixed_strict_narrow_lenient_bits_124` (transparent Option B, `outerProfileStrict false`);
   - `outerVerify_tiling2Single_of_outerVerify_narrow_lenient_bits_124` &
     `outerVerify_tiling2Mixed_of_outerVerifyStrict_narrow_lenient_bits_124` (live `outerKeyCheck` variants);
   - `outerVerify_zk_tiling2Single_pinnedVk_narrow_lenient_bits_123_7` &
     `outerVerify_zk_tiling2Mixed_pinnedVkStrict_narrow_lenient_bits_123_7` (pinned-VK `--stark-zk`);
   - `prob_frontendOuterJoint_generic_union_le`, `fourStage_transparent_combine`, and
     `fourStage_zk_combine`.
2. **Section 2 — 4-Stage Transparent `LeanTiling2V1` × Sharded `TopoShardOrdered` Capstones (122–123 bits):**
   Options C (`Single`) & B (`MixedStrict`) × `handwritten_aggr` & `fixed_ixvm_aggr` (4 headlines).
3. **Section 3 — 4-Stage Pinned-VK `--stark-zk` `LeanTiling2V1` × Sharded `TopoShardOrdered` Capstones (121–123 bits):**
   Options C (`Single`) & B (`MixedStrict`) × `handwritten_aggr` & `fixed_ixvm_aggr` (4 headlines).
4. **Section 4 — 4-Stage `LeanTiling2V1` × Multi-Member Shape-16 `Catalog` (`.ixc`) Capstones:**
   Transparent & pinned-VK `--stark-zk` × Options C & B × `handwritten_aggr` & `fixed_ixvm_aggr` (8 headlines).
5. **Section 5 — Mechanical `#guard_msgs` Axiom Audit Fences:**
   strictly `[propext, Classical.choice, Quot.sound]` on all 25 public theorems, zero `sorry`,
   zero `admit`, zero `native_decide`, zero `bv_decide`, zero custom axioms, zero warnings.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.FrontendTiling2E2E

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
open Cryptix.CertiFRI.P3.Wire (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (AcceptedBatchInWithCap rootChecksFields16B)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   compiled_frontend_elab_ixon_lite_certified_bits_124_withCap)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.FrontendOuterE2E

universe u

/-! ## Section 1: Constructive Bridge-Free `LeanTiling2V1` Narrow-Lenient Outer Soundness & Generic 4-Stage Combinators -/

section NarrowTiling2OuterAndCombinators

/-- **Constructive bridge-free 124-bit transparent Option C (`SingleCircuit`, unguarded) narrow-lenient
outer soundness:** composes `outerVerify_tiling2Single_obs_sound_bits_124` with
`outerTiling2SingleSourceObsHolds_to_narrow_lenient` directly to `OuterTiling2NarrowMirrorLenientHolds LO.base`
with ZERO `OuterTiling2SingleMirrorBridge` hypothesis. -/
theorem outerVerify_tiling2Single_narrow_lenient_bits_124
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO]) :
    let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
    ∃ vO, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                (compactSingleOf (keyWith keyO default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment vO (keyedAdversary keyO sysO TO adv)
              fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NTO + Q) + (NTO + NO) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Single_obs_sound_bits_124 hP hpre LO hdecO hsysO hkO hTO hRootO
  exact ⟨vO, hvO, fun A adv Q W hQ hW output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO
        hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q W hQ hW output)⟩

/-- **Constructive bridge-free 124-bit transparent Option B (`MixedCompact`, strict unguarded
`outerProfileStrict false`) narrow-lenient outer soundness:** ZERO `OuterTiling2MixedMirrorBridge`. -/
theorem outerVerify_tiling2Mixed_strict_narrow_lenient_bits_124
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO]) :
    let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
    ∃ vO, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                (compactSingleOf (keyWith keyO default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment vO (keyedAdversary keyO sysO TO adv)
              fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NTO + Q) + (NTO + NO) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124 hP hpre LO hdecO hsysO hkO
      hTO hRootO
  exact ⟨vO, hvO, fun A adv Q W hQ hW output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO
        hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q W hQ hW output)⟩

/-- **Constructive bridge-free 124-bit live-`outerKeyCheck` transparent Option C (`SingleCircuit`,
unguarded) narrow-lenient outer soundness** (no offline `hTO`/`hRootO` hypotheses). -/
theorem outerVerify_tiling2Single_of_outerVerify_narrow_lenient_bits_124
    {profile : String} {vkBytesO claims proof fixed : ByteArray}
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts false profile vkBytesO claims proof = true)
    (hkO : outerKeyCheck false profile vkBytesO fixed = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hfixedO : fixedTraceOfBytes fixed = some TO) :
    ∃ Pf, outerProfile false profile = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytesO claims proof = true ∧
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ vO, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                  (compactSingleOf (keyWith keyO default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment vO (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NTO + Q) + (NTO + NO) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Single_obs_sound_of_outerVerify_bits_124 LO hacc hkO hdecO hsysO hfixedO
  exact ⟨Pf, hP, hv, vO, hvO, fun A adv Q W hQ hW output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO
        hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q W hQ hW output)⟩

/-- **Constructive bridge-free 124-bit live-`outerKeyCheck` transparent Option B (`MixedCompact`,
strict unguarded) narrow-lenient outer soundness** (no offline `hTO`/`hRootO` hypotheses). -/
theorem outerVerify_tiling2Mixed_of_outerVerifyStrict_narrow_lenient_bits_124
    {profile : String} {vkBytesO claims proof fixed : ByteArray}
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict false profile vkBytesO claims proof = true)
    (hkO : outerKeyCheck false profile vkBytesO fixed = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hfixedO : fixedTraceOfBytes fixed = some TO) :
    ∃ Pf, outerProfileStrict false profile = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytesO claims proof = true ∧
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ vO, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                  (compactSingleOf (keyWith keyO default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment vO (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NTO + Q) + (NTO + NO) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_124 LO hacc hkO hdecO hsysO hfixedO
  exact ⟨Pf, hP, hv, vO, hvO, fun A adv Q W hQ hW output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO
        hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q W hQ hW output)⟩

/-- **Constructive bridge-free 123.7-bit pinned-VK hiding (`--stark-zk`) Option C (`SingleCircuit`,
unguarded) narrow-lenient outer soundness:** ZERO `OuterTiling2SingleMirrorBridge`. -/
theorem outerVerify_zk_tiling2Single_pinnedVk_narrow_lenient_bits_123_7
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
      let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
      ∃ vO, ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NTO + NO) vO ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                  (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment vO (keyedAdversaryZk keyO sysO TO adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NTO + Q) + (NTO + NO) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterObs⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, vO, hvO, fun A adv Q hQ output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO
        hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q hQ output)⟩

/-- **Constructive bridge-free 123.7-bit pinned-VK hiding (`--stark-zk`) Option B (`MixedCompact`,
strict unguarded `outerProfileStrict true`) narrow-lenient outer soundness:** ZERO `OuterTiling2MixedMirrorBridge`. -/
theorem outerVerify_zk_tiling2Mixed_pinnedVkStrict_narrow_lenient_bits_123_7
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO]) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
      let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
      ∃ vO, ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NTO + NO) vO ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                  (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment vO (keyedAdversaryZk keyO sysO TO adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NTO + Q) + (NTO + NO) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterObs⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, vO, hvO, fun A adv Q hQ output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO
        hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q hQ output)⟩

/-- **Generic 4-stage shared-oracle ROM union bound:** splits joint 4-stage bad acceptance
(outer failure OR frontend failure OR any composed tree-wide `JointFails` event while frontend,
outer, AND inner verifiers all accept) into the exact 3-way sum of the frontend, outer, and inner
marginal errors over ONE shared `ByteAns` random oracle. -/
theorem prob_frontendOuterJoint_generic_union_le
    {KAV KO A AttO : Type}
    (rowCapF : ℕ) (keyF : Key) (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    (setupAV : OracleComp ByteAns KAV)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns ByteNode)
    (rootI : KAV × (((Digest × KO) × A) × (Bool × Bool)) → ByteNode)
    (entryIdxF : ℕ)
    (InnerFails : ByteNode → Log ByteAns → Prop)
    (JointFails : ByteArray → ByteNode → Log ByteAns → Prop)
    (hCompose : ∀ claimsF n₀ l,
      (∀ dF : Digest16, ClaimsFor entryIdxF dF claimsF → CompiledElabIxonLiteConclusion dF) →
      ¬ InnerFails n₀ l → ¬ JointFails claimsF n₀ l) :
    prob (fun out l =>
        AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
        specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        out.2 = true ∧
        (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
          (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
            ¬ CompiledElabIxonLiteConclusion dF) ∨
          JointFails (outF (out.1.1, out.1.2.1.2)).1 (rootI out.1) l))
      (frontendOuterJointExp setupAV (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut V_I rootI) [] ≤
    prob (fun r l =>
        AcceptedBatchInWithCap rowCapF keyF l r.1.1 (outF (r.1.2.1, r.1.2.2.2)) ∧
        ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (r.1.2.1, r.1.2.2.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF)
      (byteExperiment verifyMF
        (keyedAdversary keyF sysF TF (frontendJointFrontAdv setupAV specO adv))
        (fun p => (p.1, pinnedBatchOf (outF (p.2.1, p.2.2.2)).2.2))) [] +
    prob (fun out l =>
        specO.OuterAccepts out.1.1 (outerOut (out.1.2.1.1, out.1.2.2.1)) l ∧
        ¬ specO.OuterStmt out.1.1 (outerOut (out.1.2.1.1, out.1.2.2.1)))
      (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko =>
          (frontendJointOuterAdv setupAV (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF adv outF (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
        (fun p => specO.attemptO p.1 (outerOut (p.2.1.1, p.2.2.1)))) [] +
    prob (fun r l => r.2 = true ∧ InnerFails (rootI r.1) l)
      (Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV (frontendJointInnerAdv (keygenRoot sysF TF)
          (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut))
        rootI) [] := by
  let E_F := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
    ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
      ¬ CompiledElabIxonLiteConclusion dF
  let E_O := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
    ¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2))
  let E_I := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    out.2 = true ∧ InnerFails (rootI out.1) l
  have hSplit1 := prob_le_add_of_outcome
    (E := fun out l =>
      AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
      specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      out.2 = true ∧
      (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
        (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF) ∨
        JointFails (outF (out.1.1, out.1.2.1.2)).1 (rootI out.1) l))
    (E₁ := fun out l => E_F out l ∨ E_O out l) (E₂ := E_I)
    (c := frontendOuterJointExp setupAV (keygenRoot sysF TF)
      (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI)
    (l := []) fun out l _ ⟨hAccF, hAccO, hAccI, hDisj⟩ => by
      by_cases hFBad : ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF
      · exact Or.inl (Or.inl ⟨hAccF, hFBad⟩)
      · rcases hDisj with hNotO | hFBad' | hTreeBad
        · exact Or.inl (Or.inr ⟨hAccO, hNotO⟩)
        · exact False.elim (hFBad hFBad')
        · refine Or.inr ⟨hAccI, Classical.byContradiction fun hInnerOk => ?_⟩
          have hFrontOk : ∀ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 →
              CompiledElabIxonLiteConclusion dF :=
            fun dF hcl => Classical.byContradiction fun hnot => hFBad ⟨dF, hcl, hnot⟩
          exact hCompose (outF (out.1.1, out.1.2.1.2)).1 (rootI out.1) l hFrontOk hInnerOk hTreeBad
  have hSplit2 := prob_le_add_of_outcome
    (E := fun out l => E_F out l ∨ E_O out l) (E₁ := E_F) (E₂ := E_O)
    (c := frontendOuterJointExp setupAV (keygenRoot sysF TF)
      (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI)
    (l := []) fun _ _ _ h => h
  have hF := prob_frontendOuterJoint_frontend_le rowCapF keyF sysF TF setupAV verifyMF specO adv
    outF outerOut V_I rootI (fun o => ∃ dF : Digest16, ClaimsFor entryIdxF dF o.1 ∧
      ¬ CompiledElabIxonLiteConclusion dF)
  have hO := prob_frontendOuterJoint_outer_le setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI
  have hI := prob_frontendOuterJoint_inner_le setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI InnerFails
  exact hSplit1.trans (add_le_add (hSplit2.trans (add_le_add hF hO)) hI)

/-- **Master inner-agnostic 4-stage transparent combiner (`124 / 124 / 123` → `123` sum / `122` max):**
glues ANY 124-bit compiled frontend, ANY 124-bit transparent imported outer verifier + `OuterStmt`,
and ANY 123-bit inner two-key PCD bound (`handwritten_aggr`, `fixed_ixvm_aggr`, sharded, catalog,
etc.) over ONE shared `ByteAns` random oracle with zero bit loss. -/
theorem fourStage_transparent_combine
    {rowCapF rowCapV entryIdxF idxV : ℕ}
    {keyF : Key} {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvF : ComputesByteVerifier (fixedCheckOf (aiurProfile keyF) keyF sysF TF)
      (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards)
      verifyMF)
    (hFront124 :
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCapF keyF l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdxF d (out r.1.2).1 ∧
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyMF (keyedAdversary keyF sysF TF adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            (((NTF + Q) + (NTF + NF) + W : ℕ) : ℝ) / 2 ^ 124)
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    {vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
    (hOuter124 :
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterStmt
                (compactSingleOf (keyWith keyO default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment vO (keyedAdversary keyO sysO TO adv)
              fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NTO + Q) + (NTO + NO) + W : ℕ) : ℝ) / 2 ^ 124)
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (AggrRel : ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (JointFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop)
    (hCompose : ∀ claimsF ch n₀ d l,
      (∀ dF : Digest16, ClaimsFor entryIdxF dF claimsF → CompiledElabIxonLiteConclusion dF) →
      ¬ InnerFails ch n₀ d l → ¬ JointFails claimsF ch n₀ d l)
    (hpcd :
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV) AggrRel κ →
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
        (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
        Class A adv root →
        ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n → AggrRel n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          prob (fun r l => r.2 = true ∧ InnerFails ch (root r.1) d l)
            (Ix.Cert.Aggr.Recursion.experiment R.verifier (afterSetup
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
              root) [] ≤
            work / 2 ^ 123 + ∑ k : Fin d, κ k Q) :
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
      hvA hvV children calls
    let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterStmt (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
    ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
    ChildKnowledgeAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
      Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV) AggrRel κ →
    ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
      (Q WF WO : ℕ),
      (∀ p, (adv p).QueryBound Q) →
      (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
      (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
      ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
        (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
        (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
      Class (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI →
      ∀ WI : Bool → ℕ,
      (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
      ∀ d : ℕ,
      let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
      let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
      let W_in : Bool → ℕ := fun b =>
        (NTF + NTO + (NTF + NF) + (NTO + NO)) *
          ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
      let workF : ℝ :=
        (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
      let workO : ℝ :=
        (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
          ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
      let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
      ∃ (Valid : Log ByteAns → ByteNode → Prop)
        (ch : Log ByteAns → ByteNode → List ByteNode),
        (∀ l n, Valid l n → ¬ IsVmNode kA kV n → AggrRel n (ch l n)) ∧
        (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
        (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
        let p := prob (fun out l =>
            AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
            specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
            out.2 = true ∧
            (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
              (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                ¬ CompiledElabIxonLiteConclusion dF) ∨
              JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
          (frontendOuterJointExp
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF specO adv outF outerOut R.verifier rootI) []
        p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
        p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
        p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  intro profF NF NTF R specO Class κ hK A adv Q WF WO hQ hWF hWO
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  have hSF_QB : (keygenRoot sysF TF).QueryBound NTF :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * (profF.bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))
  have hOuterProb := hOuter124 (((Digest × Digest) × Digest) × (A × Bool))
    (frontendJointOuterAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
    (NS + NTF + Q + (NTF + NF))
    ((NS + NTF + (NTF + NF)) * 2 + WO)
    (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
    (frontendJointOuterAdv_queryCost_v6Single hNS_QB hSF_QB _ hvF.queryBound hWO outF)
    (fun p => outerOut (p.1.1, p.2.1))
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_generic_union_le rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI entryIdxF
      (InnerFails ch · d ·) (JointFails · ch · d ·)
      (fun claimsF n₀ l => hCompose claimsF ch n₀ d l)
    calc _ ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h122⟩ := front124_outer124_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h122 le_rfl)⟩

/-- **Master inner-agnostic 4-stage hiding / ZK (`--stark-zk`) combiner (`124 / 123.7 / 123` →
`123` sum / `121` max):** glues ANY 124-bit compiled frontend, ANY 123.7-bit hiding `--stark-zk`
imported outer verifier + `OuterStmt`, and ANY 123-bit inner two-key PCD bound over ONE shared
`ByteAns` random oracle. -/
theorem fourStage_zk_combine
    {rowCapF rowCapV entryIdxF idxV : ℕ}
    {keyF : Key} {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvF : ComputesByteVerifier (fixedCheckOf (aiurProfile keyF) keyF sysF TF)
      (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards)
      verifyMF)
    (hFront124 :
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCapF keyF l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdxF d (out r.1.2).1 ∧
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyMF (keyedAdversary keyF sysF TF adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            (((NTF + Q) + (NTF + NF) + W : ℕ) : ℝ) / 2 ^ 124)
    {Pf : Profile} {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    {vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
      (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
    (hOuter1237 :
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
      let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterStmt
                (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment vO (keyedAdversaryZk keyO sysO TO adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NTO + Q) + (NTO + NO) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ))
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (AggrRel : ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (JointFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop)
    (hCompose : ∀ claimsF ch n₀ d l,
      (∀ dF : Digest16, ClaimsFor entryIdxF dF claimsF → CompiledElabIxonLiteConclusion dF) →
      ¬ InnerFails ch n₀ d l → ¬ JointFails claimsF ch n₀ d l)
    (hpcd :
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV) AggrRel κ →
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
        (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
        Class A adv root →
        ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n → AggrRel n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          prob (fun r l => r.2 = true ∧ InnerFails ch (root r.1) d l)
            (Ix.Cert.Aggr.Recursion.experiment R.verifier (afterSetup
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
              root) [] ≤
            work / 2 ^ 123 + ∑ k : Fin d, κ k Q) :
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
      hvA hvV children calls
    let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterStmt
        (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
    ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
    ChildKnowledgeAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
      Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV) AggrRel κ →
    ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
      (Q WF : ℕ),
      (∀ p, (adv p).QueryBound Q) →
      (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
      ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
        (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
        (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
      Class (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI →
      ∀ WI : Bool → ℕ,
      (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
      ∀ d : ℕ,
      let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
      let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
      let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
      let W_in : Bool → ℕ := fun b =>
        (NTF + NTO + (NTF + NF) + (NTO + NO)) *
          ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
      let workF : ℝ :=
        (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
      let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
      let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
      ∃ (Valid : Log ByteAns → ByteNode → Prop)
        (ch : Log ByteAns → ByteNode → List ByteNode),
        (∀ l n, Valid l n → ¬ IsVmNode kA kV n → AggrRel n (ch l n)) ∧
        (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
        (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
        let p := prob (fun out l =>
            AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
            specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
            out.2 = true ∧
            (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
              (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                ¬ CompiledElabIxonLiteConclusion dF) ∨
              JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
          (frontendOuterJointExp
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF specO adv outF outerOut R.verifier rootI) []
        p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
        p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
        p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  intro profF NF NTF R specO Class κ hK A adv Q WF hQ hWF
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  have hSF_QB : (keygenRoot sysF TF).QueryBound NTF :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * (profF.bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))
  have hOuterProb := hOuter1237 (((Digest × Digest) × Digest) × (A × Bool))
    (frontendJointOuterAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
    (NS + NTF + Q + (NTF + NF))
    (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
    (fun p => outerOut (p.1.1, p.2.1))
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_generic_union_le rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI entryIdxF
      (InnerFails ch · d ·) (JointFails · ch · d ·)
      (fun claimsF n₀ l => hCompose claimsF ch n₀ d l)
    calc _ ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h121⟩ := front124_outer123_7_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h121 le_rfl)⟩

end NarrowTiling2OuterAndCombinators

/-! ## Section 2: 4-Stage Constructive Bridge-Free Transparent `LeanTiling2V1` × Sharded `TopoShardOrdered` Capstones (122–123 Bits) -/

section ShardedTopoHeadlines

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
  (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
  (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
  (Dep : _root_.Address → _root_.Address → Prop)
  -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
  {rowCapF : Nat} {frontF : Front} {idxF : Nat}
  (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
    (fun d => (List.ofFn d).map .field))
  {ptrSlopeF ptrSlackF : Nat}
  (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
    cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
  {groupsF : List (String × List String)}
  {idF : String → Except String Nat}
  {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
  {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
  {keyF : Key} {sysF : System Goldilocks Digest}
  {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hbaseF : Pinned.keyedBaseOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
  (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
  (hTF : fixedTraceOk sysF
    (FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
  (hDepthCapF :
    groupedCallDepth rowCapF
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF :
    checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
      0 = true)
  (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
  (hqpowF : keyF.params.queryPowBits = 20)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
  hDepthCapF hHfuelF hblF hqnF hqpowF

section TransparentSingleSharded

variable
  {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
  (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
  (hpre : outerPreset profile = some pre)
  {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
  {TO : FixedTrace Goldilocks}
  (LO : OuterTiling2SingleLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
  (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
  (hTO : KeyChecks.fixedTraceOk sysO TO = true)
  (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])

include hP hpre prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO

/-- **4-Stage Constructive Bridge-Free Transparent Option C (`SingleCircuit`, unguarded)
`LeanTiling2V1` → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) →
Driver-Certified Compiled `IxVM` + Compiled Frontend (`verifyElabIxonLitePure`) +
`hCoh`-Free `TopoShardOrdered` Sharded Gluing in `VSet.{u}` (122–123 bits):**
ZERO `OuterTiling2SingleMirrorBridge` hypothesis! -/
theorem compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuter124⟩ :=
    outerVerify_tiling2Single_narrow_lenient_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO
      hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV,
    fun preparedA argsOf execChildren children calls =>
      fourStage_transparent_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter124 hvA hvV children calls
        (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
        (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdShardedTopoFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

/-- **4-Stage Constructive Bridge-Free Transparent Option C (`SingleCircuit`, unguarded)
`LeanTiling2V1` → Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled `IxVM`
+ Compiled Frontend (`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered` Sharded Gluing in
`VSet.{u}` (122–123 bits):** ZERO `OuterTiling2SingleMirrorBridge` hypothesis! -/
theorem compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuter124⟩ :=
    outerVerify_tiling2Single_narrow_lenient_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO
      hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV,
    fun preparedA argsOf execChildren children calls =>
      fourStage_transparent_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter124 hvA hvV children calls
        (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
        (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdShardedTopoFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

end TransparentSingleSharded

section TransparentMixedStrictSharded

variable
  {profile : String} {Pf : Profile} {pre : Preset}
  (hP : outerProfileStrict false profile = some Pf)
  (hpre : outerPreset profile = some pre)
  {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
  {TO : FixedTrace Goldilocks}
  (LO : OuterTiling2MixedLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
  (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
  (hTO : KeyChecks.fixedTraceOk sysO TO = true)
  (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])

include hP hpre prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO

/-- **4-Stage Constructive Bridge-Free Transparent Option B (`MixedCompact`, strict unguarded
`outerProfileStrict false`) `LeanTiling2V1` → Production Handwritten Aggregator
(`MultiStark.aggregateProgram`) → Driver-Certified Compiled `IxVM` + Compiled Frontend
(`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered` Sharded Gluing in `VSet.{u}`
(122–123 bits):** ZERO `OuterTiling2MixedMirrorBridge` hypothesis! -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuter124⟩ :=
    outerVerify_tiling2Mixed_strict_narrow_lenient_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO
      hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV,
    fun preparedA argsOf execChildren children calls =>
      fourStage_transparent_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter124 hvA hvV children calls
        (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
        (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdShardedTopoFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

/-- **4-Stage Constructive Bridge-Free Transparent Option B (`MixedCompact`, strict unguarded
`outerProfileStrict false`) `LeanTiling2V1` → Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled `IxVM`
+ Compiled Frontend (`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered` Sharded Gluing in
`VSet.{u}` (122–123 bits):** ZERO `OuterTiling2MixedMirrorBridge` hypothesis! -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuter124⟩ :=
    outerVerify_tiling2Mixed_strict_narrow_lenient_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO
      hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV,
    fun preparedA argsOf execChildren children calls =>
      fourStage_transparent_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter124 hvA hvV children calls
        (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
        (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdShardedTopoFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

end TransparentMixedStrictSharded

/-! ## Section 3: 4-Stage Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` × Sharded `TopoShardOrdered` Capstones (121–123 Bits) -/

section ZkPinnedVkSingleSharded

variable
  {profile : String} {vkBytesO claims proof : ByteArray}
  {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
  (LO : OuterTiling2SingleLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hacc : outerAccepts true profile vkBytesO claims proof = true)
  (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
  (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
  (hTO : fixedTraceOkZk sysO TO = true)
  (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])

include prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO

/-- **4-Stage Constructive Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option C (`SingleCircuit`,
unguarded) `LeanTiling2V1` → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) →
Driver-Certified Compiled `IxVM` + Compiled Frontend (`verifyElabIxonLitePure`) +
`hCoh`-Free `TopoShardOrdered` Sharded Gluing in `VSet.{u}`:**
ZERO `OuterTiling2SingleMirrorBridge` hypothesis! -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
        (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
            (Q WF : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
            ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
              (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
            Class (((Digest × Digest) × A) × (Bool × Bool))
              (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              (NTF + NTO + (NTF + NF) + (NTO + NO)) *
                ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
            let workF : ℝ :=
              (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
            let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                  specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                      ¬ CompiledElabIxonLiteConclusion dF) ∨
                    FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                      entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
                (frontendOuterJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                  verifyMF specO adv outF outerOut R.verifier rootI) []
              p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, vO, hvO, hOuter1237⟩ :=
    outerVerify_zk_tiling2Single_pinnedVk_narrow_lenient_bits_123_7 LO prepO hmO hsrcO hfindO hresO
      hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO,
    vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls =>
      fourStage_zk_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter1237 hvA hvV children calls
        (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
        (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdShardedTopoFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

/-- **4-Stage Constructive Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option C (`SingleCircuit`,
unguarded) `LeanTiling2V1` → Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled `IxVM`
+ Compiled Frontend (`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered` Sharded Gluing in
`VSet.{u}`:** ZERO `OuterTiling2SingleMirrorBridge` hypothesis! -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
        (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared progA)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
            (Q WF : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
            ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
              (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
            Class (((Digest × Digest) × A) × (Bool × Bool))
              (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              (NTF + NTO + (NTF + NF) + (NTO + NO)) *
                ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
            let workF : ℝ :=
              (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
            let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                  specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                      ¬ CompiledElabIxonLiteConclusion dF) ∨
                    FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                      entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
                (frontendOuterJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                  verifyMF specO adv outF outerOut R.verifier rootI) []
              p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, vO, hvO, hOuter1237⟩ :=
    outerVerify_zk_tiling2Single_pinnedVk_narrow_lenient_bits_123_7 LO prepO hmO hsrcO hfindO hresO
      hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO,
    vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls =>
      fourStage_zk_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter1237 hvA hvV children calls
        (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
        (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdShardedTopoFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

end ZkPinnedVkSingleSharded

section ZkPinnedVkMixedStrictSharded

variable
  {profile : String} {vkBytesO claims proof : ByteArray}
  {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
  (LO : OuterTiling2MixedLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
  (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
  (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
  (hTO : fixedTraceOkZk sysO TO = true)
  (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])

include prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO

/-- **4-Stage Constructive Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option B (`MixedCompact`,
strict unguarded `outerProfileStrict true`) `LeanTiling2V1` → Production Handwritten Aggregator
(`MultiStark.aggregateProgram`) → Driver-Certified Compiled `IxVM` + Compiled Frontend
(`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered` Sharded Gluing in `VSet.{u}`:**
ZERO `OuterTiling2MixedMirrorBridge` hypothesis! -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
        (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
            (Q WF : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
            ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
              (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
            Class (((Digest × Digest) × A) × (Bool × Bool))
              (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              (NTF + NTO + (NTF + NF) + (NTO + NO)) *
                ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
            let workF : ℝ :=
              (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
            let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                  specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                      ¬ CompiledElabIxonLiteConclusion dF) ∨
                    FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                      entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
                (frontendOuterJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                  verifyMF specO adv outF outerOut R.verifier rootI) []
              p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, vO, hvO, hOuter1237⟩ :=
    outerVerify_zk_tiling2Mixed_pinnedVkStrict_narrow_lenient_bits_123_7 LO prepO hmO hsrcO hfindO hresO
      hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO,
    vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls =>
      fourStage_zk_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter1237 hvA hvV children calls
        (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
        (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdShardedTopoFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

/-- **4-Stage Constructive Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option B (`MixedCompact`,
strict unguarded `outerProfileStrict true`) `LeanTiling2V1` → Production Fixed-Leaf-VK Handwritten
Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified
Compiled `IxVM` + Compiled Frontend (`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered`
Sharded Gluing in `VSet.{u}`:** ZERO `OuterTiling2MixedMirrorBridge` hypothesis! -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
        (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared progA)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
            (Q WF : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
            ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
              (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
            Class (((Digest × Digest) × A) × (Bool × Bool))
              (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              (NTF + NTO + (NTF + NF) + (NTO + NO)) *
                ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
            let workF : ℝ :=
              (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
            let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                  specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                      ¬ CompiledElabIxonLiteConclusion dF) ∨
                    FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                      entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
                (frontendOuterJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                  verifyMF specO adv outF outerOut R.verifier rootI) []
              p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, vO, hvO, hOuter1237⟩ :=
    outerVerify_zk_tiling2Mixed_pinnedVkStrict_narrow_lenient_bits_123_7 LO prepO hmO hsrcO hfindO hresO
      hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO,
    vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls =>
      fourStage_zk_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter1237 hvA hvV children calls
        (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
        (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdShardedTopoFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

end ZkPinnedVkMixedStrictSharded

end ShardedTopoHeadlines

/-! ## Section 4: 4-Stage Constructive Bridge-Free `LeanTiling2V1` × Multi-Member Shape-16 `Catalog` (`.ixc`) Capstones -/

section CatalogHeadlines

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
  -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
  {rowCapF : Nat} {frontF : Front} {idxF : Nat}
  (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
    (fun d => (List.ofFn d).map .field))
  {ptrSlopeF ptrSlackF : Nat}
  (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
    cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
  {groupsF : List (String × List String)}
  {idF : String → Except String Nat}
  {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
  {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
  {keyF : Key} {sysF : System Goldilocks Digest}
  {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hbaseF : Pinned.keyedBaseOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
  (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
  (hTF : fixedTraceOk sysF
    (FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
  (hDepthCapF :
    groupedCallDepth rowCapF
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF :
    checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
      0 = true)
  (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
  (hqpowF : keyF.params.queryPowBits = 20)

include hWf hStep cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
  hDepthCapF hHfuelF hblF hqnF hqpowF

section TransparentSingleCatalog

variable
  {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
  (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
  (hpre : outerPreset profile = some pre)
  {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
  {TO : FixedTrace Goldilocks}
  (LO : OuterTiling2SingleLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
  (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
  (hTO : KeyChecks.fixedTraceOk sysO TO = true)
  (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])

include hP hpre prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO

/-- **4-Stage Constructive Bridge-Free Transparent Option C (`SingleCircuit`, unguarded)
`LeanTiling2V1` → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) →
Driver-Certified Compiled `IxVM` + Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member
Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` Capstone (122–123 bits):**
ZERO `OuterTiling2SingleMirrorBridge` hypothesis! -/
theorem compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuter124⟩ :=
    outerVerify_tiling2Single_narrow_lenient_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO
      hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV,
    fun preparedA argsOf execChildren children calls =>
      fourStage_transparent_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter124 hvA hvV children calls
        (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
        (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdCatalogVSetFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

/-- **4-Stage Constructive Bridge-Free Transparent Option C (`SingleCircuit`, unguarded)
`LeanTiling2V1` → Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled `IxVM`
+ Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog` (`.ixc`) +
`VSet.{u}` Capstone (122–123 bits):** ZERO `OuterTiling2SingleMirrorBridge` hypothesis! -/
theorem compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuter124⟩ :=
    outerVerify_tiling2Single_narrow_lenient_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO
      hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV,
    fun preparedA argsOf execChildren children calls =>
      fourStage_transparent_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter124 hvA hvV children calls
        (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
        (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdCatalogVSetFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

end TransparentSingleCatalog

section TransparentMixedStrictCatalog

variable
  {profile : String} {Pf : Profile} {pre : Preset}
  (hP : outerProfileStrict false profile = some Pf)
  (hpre : outerPreset profile = some pre)
  {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
  {TO : FixedTrace Goldilocks}
  (LO : OuterTiling2MixedLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
  (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
  (hTO : KeyChecks.fixedTraceOk sysO TO = true)
  (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])

include hP hpre prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO

/-- **4-Stage Constructive Bridge-Free Transparent Option B (`MixedCompact`, strict unguarded
`outerProfileStrict false`) `LeanTiling2V1` → Production Handwritten Aggregator
(`MultiStark.aggregateProgram`) → Driver-Certified Compiled `IxVM` + Compiled Frontend
(`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` Capstone
(122–123 bits):** ZERO `OuterTiling2MixedMirrorBridge` hypothesis! -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuter124⟩ :=
    outerVerify_tiling2Mixed_strict_narrow_lenient_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO
      hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV,
    fun preparedA argsOf execChildren children calls =>
      fourStage_transparent_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter124 hvA hvV children calls
        (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
        (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdCatalogVSetFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

/-- **4-Stage Constructive Bridge-Free Transparent Option B (`MixedCompact`, strict unguarded
`outerProfileStrict false`) `LeanTiling2V1` → Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled `IxVM`
+ Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog` (`.ixc`) +
`VSet.{u}` Capstone (122–123 bits):** ZERO `OuterTiling2MixedMirrorBridge` hypothesis! -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuter124⟩ :=
    outerVerify_tiling2Mixed_strict_narrow_lenient_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO
      hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV,
    fun preparedA argsOf execChildren children calls =>
      fourStage_transparent_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter124 hvA hvV children calls
        (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
        (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdCatalogVSetFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

end TransparentMixedStrictCatalog

section ZkPinnedVkSingleCatalog

variable
  {profile : String} {vkBytesO claims proof : ByteArray}
  {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
  (LO : OuterTiling2SingleLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hacc : outerAccepts true profile vkBytesO claims proof = true)
  (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
  (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
  (hTO : fixedTraceOkZk sysO TO = true)
  (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])

include prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO

/-- **4-Stage Constructive Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option C (`SingleCircuit`,
unguarded) `LeanTiling2V1` → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) →
Driver-Certified Compiled `IxVM` + Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member
Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` Capstone:**
ZERO `OuterTiling2SingleMirrorBridge` hypothesis! -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
        (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
            (Q WF : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
            ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
              (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
            Class (((Digest × Digest) × A) × (Bool × Bool))
              (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              (NTF + NTO + (NTF + NF) + (NTO + NO)) *
                ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
            let workF : ℝ :=
              (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
            let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                  specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                      ¬ CompiledElabIxonLiteConclusion dF) ∨
                    FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                      entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
                (frontendOuterJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                  verifyMF specO adv outF outerOut R.verifier rootI) []
              p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, vO, hvO, hOuter1237⟩ :=
    outerVerify_zk_tiling2Single_pinnedVk_narrow_lenient_bits_123_7 LO prepO hmO hsrcO hfindO hresO
      hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO,
    vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls =>
      fourStage_zk_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter1237 hvA hvV children calls
        (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
        (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdCatalogVSetFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

/-- **4-Stage Constructive Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option C (`SingleCircuit`,
unguarded) `LeanTiling2V1` → Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled `IxVM`
+ Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog` (`.ixc`) +
`VSet.{u}` Capstone:** ZERO `OuterTiling2SingleMirrorBridge` hypothesis! -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
        (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared progA)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
            (Q WF : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
            ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
              (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
            Class (((Digest × Digest) × A) × (Bool × Bool))
              (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              (NTF + NTO + (NTF + NF) + (NTO + NO)) *
                ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
            let workF : ℝ :=
              (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
            let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                  specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                      ¬ CompiledElabIxonLiteConclusion dF) ∨
                    FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                      entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
                (frontendOuterJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                  verifyMF specO adv outF outerOut R.verifier rootI) []
              p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, vO, hvO, hOuter1237⟩ :=
    outerVerify_zk_tiling2Single_pinnedVk_narrow_lenient_bits_123_7 LO prepO hmO hsrcO hfindO hresO
      hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO,
    vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls =>
      fourStage_zk_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter1237 hvA hvV children calls
        (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
        (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdCatalogVSetFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

end ZkPinnedVkSingleCatalog

section ZkPinnedVkMixedStrictCatalog

variable
  {profile : String} {vkBytesO claims proof : ByteArray}
  {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
  (LO : OuterTiling2MixedLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
  (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
  (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
  (hTO : fixedTraceOkZk sysO TO = true)
  (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])

include prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO

/-- **4-Stage Constructive Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option B (`MixedCompact`,
strict unguarded `outerProfileStrict true`) `LeanTiling2V1` → Production Handwritten Aggregator
(`MultiStark.aggregateProgram`) → Driver-Certified Compiled `IxVM` + Compiled Frontend
(`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` Capstone:**
ZERO `OuterTiling2MixedMirrorBridge` hypothesis! -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
        (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
            (Q WF : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
            ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
              (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
            Class (((Digest × Digest) × A) × (Bool × Bool))
              (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              (NTF + NTO + (NTF + NF) + (NTO + NO)) *
                ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
            let workF : ℝ :=
              (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
            let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                  specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                      ¬ CompiledElabIxonLiteConclusion dF) ∨
                    FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                      entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
                (frontendOuterJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                  verifyMF specO adv outF outerOut R.verifier rootI) []
              p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, vO, hvO, hOuter1237⟩ :=
    outerVerify_zk_tiling2Mixed_pinnedVkStrict_narrow_lenient_bits_123_7 LO prepO hmO hsrcO hfindO hresO
      hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO,
    vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls =>
      fourStage_zk_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter1237 hvA hvV children calls
        (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
        (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdCatalogVSetFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

/-- **4-Stage Constructive Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option B (`MixedCompact`,
strict unguarded `outerProfileStrict true`) `LeanTiling2V1` → Production Fixed-Leaf-VK Handwritten
Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified
Compiled `IxVM` + Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog`
(`.ixc`) + `VSet.{u}` Capstone:** ZERO `OuterTiling2MixedMirrorBridge` hypothesis! -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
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
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      let profF := aiurProfile keyF
      let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
      let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
      ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
        (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared progA)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
            (Q WF : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
            ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
              (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
            Class (((Digest × Digest) × A) × (Bool × Bool))
              (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              (NTF + NTO + (NTF + NF) + (NTO + NO)) *
                ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
            let workF : ℝ :=
              (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
            let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                  specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                      ¬ CompiledElabIxonLiteConclusion dF) ∨
                    FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                      entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
                (frontendOuterJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                  verifyMF specO adv outF outerOut R.verifier rootI) []
              p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, vO, hvO, hOuter1237⟩ :=
    outerVerify_zk_tiling2Mixed_pinnedVkStrict_narrow_lenient_bits_123_7 LO prepO hmO hsrcO hfindO hresO
      hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO,
    vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls =>
      fourStage_zk_combine hvF (fun A adv Q W hQ hW out => (hFront124 A adv Q W hQ hW out).1)
        (OuterTiling2NarrowMirrorLenientHolds LO.base) hvO hOuter1237 hvA hvV children calls
        (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
        (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
          entryIdxF claimsF kA kV idxV)
        (fun _ _ _ _ _ => not_frontendPcdCatalogVSetFails_of_not_front_and_inner hΩ)
        (hpcd preparedA argsOf execChildren children calls)⟩

end ZkPinnedVkMixedStrictCatalog

end CatalogHeadlines

/-! ## Section 5: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.outerVerify_tiling2Single_narrow_lenient_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_narrow_lenient_bits_124

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.outerVerify_tiling2Mixed_strict_narrow_lenient_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_strict_narrow_lenient_bits_124

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.outerVerify_tiling2Single_of_outerVerify_narrow_lenient_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_of_outerVerify_narrow_lenient_bits_124

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.outerVerify_tiling2Mixed_of_outerVerifyStrict_narrow_lenient_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_of_outerVerifyStrict_narrow_lenient_bits_124

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.outerVerify_zk_tiling2Single_pinnedVk_narrow_lenient_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_pinnedVk_narrow_lenient_bits_123_7

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.outerVerify_zk_tiling2Mixed_pinnedVkStrict_narrow_lenient_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_pinnedVkStrict_narrow_lenient_bits_123_7

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.prob_frontendOuterJoint_generic_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_frontendOuterJoint_generic_union_le

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.fourStage_transparent_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourStage_transparent_combine

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.fourStage_zk_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourStage_zk_combine

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

end AxiomFences

end Refine.EndToEnd.FrontendTiling2E2E
