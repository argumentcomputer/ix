import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E.Core
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.ProgramBridge.OuterTiling2Sound

/-!
# EP1 Compiled Verifier (`OuterCompiledSound`) & `LeanTiling2V1` (`OuterTiling2Sound`) 3-Stage E2E
(`Refine.EndToEnd.CompiledIxVMOuterE2E.Ep1AndTiling2`)

Parallel sibling depending only on `Core`:
- **Section 4:** Route D EP1 compiled verifier (`verifyEp1BalancedCompiled` /
  `verifyEp1BalancedCompiledStrict`) and `LeanTiling2V1` Option C (`SingleCircuit`) & Option B
  (`MixedCompact`, strict & guarded) transparent 3-stage E2E headlines + polymorphic mirror bridge
  adapters (`OuterTiling2SingleMirrorBridge`, `OuterTiling2MixedMirrorBridge`);
- **Section 5B (`ZkTiling2PinnedVk`):** Pinned-VK `--stark-zk` hiding `LeanTiling2V1` Option C &
  Option B strict 3-stage E2E headlines.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterE2E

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
open Cryptix.CertiFRI.P3.VerifyBytesPinnedImported (keyWith_eq_self)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement (packDigest8V05 addressV05_blake3Pure_size packDigest8V05_inj)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.CompiledVerifierIngress (CheckedBatch DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (CertifiedIxVMLinkedBelow effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (IxVMCompiledConclusion rootChecksFields16B)
open Refine.Lenient (verifyMultiStarkProofPureF verifyMultiStarkProofPureF_64)
open Refine.Outer
  (RecursionEntryMirrorLenient OuterMirrorLenientHolds outerMirrorLenientHolds_of_source
   knownClaims_of_lenient outerVerify_source_sound_closed outerVerify_zk_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed outerVerify_zk_source_sound_bits_123_closed
   verifyMultiStarkProofWithFloorF_eq_one_iff)
open Refine.EndToEnd.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness CompiledAggrWitnessedRel)
open Refine.EndToEnd.CompiledE2E128
  (aiurProfile_shards_le depth_budget_of_bits_123 compiled_aggr_pcd_depth_concrete_kappa_123)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Internal

universe u

/-! ## Section 4: EP1 Compiled Verifier (`OuterCompiledSound`) & `LeanTiling2V1` (`OuterTiling2Sound`) Bridges -/


private theorem outerTiling2_pinnedVk_wire_fixedTraceOk
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile}
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true) :
    Pf.bounds.shards = 1 ∧ keyO.wireOk = true ∧ fixedTraceOk sysO TO = true := by
  obtain ⟨P', _, k', sys', hP', -, hd', hs', hwO, _⟩ := outerTiling2KeyCheckPinnedVk_spec hkO
  rw [hP] at hP'
  cases hP'
  rw [hdecO] at hd'
  cases hd'
  rw [hsysO] at hs'
  cases hs'
  have hS1 : Pf.bounds.shards = 1 := by
    unfold outerTiling2Profile outerProfile at hP
    split at hP <;> simp at hP
    all_goals subst hP; rfl
  have hFT : fixedTraceOk sysO TO = true := by
    simpa [Cryptix.CertiFRI.P3.KeyChecked.fixedTraceOk_eq] using hTO
  exact ⟨hS1, hwO, hFT⟩

/-- **Polymorphic `LeanTiling2V1` Outer-to-Inner Mirror Adapter (`OuterTiling2SingleMirrorBridge`):**
Adapts `OuterTiling2SingleSourceHolds L` (`MultiStark.StarkShrinkNarrow` Option C `EvalFn` /
`Periodic.compactRom`) to an arbitrary outer-to-inner root predicate
`Holds : BatchPreamble Goldilocks Digest → Prop` (in particular `OuterMirrorLenientHolds` or
`RecursionEntryMirrorLenient`).

**Note:** For the shipped narrow shrinker programs (`MultiStark.StarkShrinkNarrow.recursionProgram`,
`compressWrapProgram`, and `FixedHopKey.program`), the constructive bridge-free refinements in
Section 5C (`OuterTiling2NarrowMirrorLenientHolds`), `Refine.Outer.StarkShrinkNarrow*Refines`,
`ConstructiveMultiHopE2E`, and `CompressWrapMultiHopE2E` discharge the mirror directly without
requiring an `OuterTiling2SingleMirrorBridge` hypothesis. This adapter remains useful for generic
custom `Holds` targets and `EvalFn`-level composition (via `.refl`). -/
structure OuterTiling2SingleMirrorBridge (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (L : OuterTiling2SingleLink sys T) where
  Holds : BatchPreamble Goldilocks Digest → Prop
  toMirror : ∀ pre, OuterTiling2SingleSourceHolds L pre → Holds pre

/-- Canonical identity mirror bridge at `Holds := OuterTiling2SingleSourceHolds L` (non-vacuity
control and direct use when `EvalFn` is the target). -/
def OuterTiling2SingleMirrorBridge.refl {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T) :
    OuterTiling2SingleMirrorBridge sys T L where
  Holds := OuterTiling2SingleSourceHolds L
  toMirror := fun _ h => h

/-- Option B (`MixedCompact`) mirror bridge predicate (`OuterTiling2MixedSourceHolds`). -/
structure OuterTiling2MixedMirrorBridge (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (L : OuterTiling2MixedLink sys T) where
  Holds : BatchPreamble Goldilocks Digest → Prop
  toMirror : ∀ pre, OuterTiling2MixedSourceHolds L pre → Holds pre

/-- Canonical identity Option B mirror bridge. -/
def OuterTiling2MixedMirrorBridge.refl {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T) :
    OuterTiling2MixedMirrorBridge sys T L where
  Holds := OuterTiling2MixedSourceHolds L
  toMirror := fun _ h => h

/-- **Deterministic Composition from `OuterTiling2SingleMirrorBridge` at `OuterMirrorLenientFHolds fuel`
→ `verifyMultiStarkProofPureF` / `NarrowHopVerifierAccepted`:** whenever a `StarkShrinkNarrow`
hop-refinement proof delivers `OuterMirrorLenientFHolds fuel`, Section 2's non-vacuous accepting-run
fuel-64 mirror-to-verifier bridge applies verbatim for both inner binary (`isOuterHop = false`) and
intermediate 1-shard pinned multi-arity (`isOuterHop = true`) hops up to a target-scoped 256-bit
BLAKE3 collision! -/
theorem outerTiling2SingleMirrorBridge_to_pinnedWeak_of_fuel64
    {fuel : Nat} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hHop : ∀ pre, OuterTiling2SingleSourceHolds L pre → OuterMirrorLenientFHolds fuel pre)
    {pre : BatchPreamble Goldilocks Digest} (hSrc : OuterTiling2SingleSourceHolds L pre)
    {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) = b)
    (isOuterHop : Bool := false)
    (hfuel : isOuterHop = false → fuel ≤ 64)
    (hClose : ∀ (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words),
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = a →
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 →
      if isOuterHop then
        PinnedMultiArityOuterAccepted kb cb₀ pb
      else
        VerifierEntries.streamsFit
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes cb₀.data.toList)
          (WireBridge.ofBytes pb.data.toList) = true ∧
        WireBridge.claimsAtMostOneOk
          (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
          (StarkWire.readClaims (WireBridge.ofBytes cb₀.data.toList)).val = 1 ∧
        ∃ k : Key, decodeKey kb = some k ∧ Pinned.keyOk k = true ∧
          Pinned.keyHasUnsegmentedRom k = false ∧
          WireBridge.keyRowWeightsMirrorOk k = true ∧
          FixedTables.programKeyBoundsOk kb = true) :
    (∃ (kb pb : ByteArray),
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = a ∧
      NarrowHopVerifierAccepted isOuterHop kb cb₀ pb) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧
      _root_.AddressV05.blake3Pure cb = _root_.AddressV05.blake3Pure cb₀) :=
  outerMirrorLenient_to_pinnedWeak_of_fuel64 (hHop pre hSrc) hclaims cb₀ hcb₀ hb₀ isOuterHop hfuel hClose


section OuterVSetSec4

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}

include hΩ sem batchClaim

section Ep1BalancedOuter

variable
  {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
  {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
  (hdecA : decodeKey vkA = some kA)
  (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
  (hsA : kA.toPinnedSystem = some sysA)
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
  (s₀ : Digest)

include hdecA hchkA hsA linkA unitA hEntryA rowCap
  hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Route D EP1 Compiled Verifier (`verifyEp1BalancedCompiled`) → 3-Stage Compiled-IxVM-in-Aggr
`VSet.{u}` E2E (`compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap`):**
Directly composes `OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` (accepting a
framed EP1 stdin `bs : ByteArray`) with `CompiledIxVMAggrE2E` on BOTH branches (`OuterSoundImportedBits124`
and `OuterSoundNoFixedBits124`), preserving exact Route D compatibility while adding the full
3-stage shared-oracle 122–123-bit ROM composition with compiled-IxVM consistency and 3-way `no-False`! -/
theorem compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap
    (bs : ByteArray) (hbs : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfile false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
          let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T ∧
              ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
                    OracleComp ByteAns Bool)
                (hvO : ComputesByteVerifier (fixedSingleCheckOf P k sys T)
                  (fixedRootQueries GoldilocksExt3.starkModel sys T +
                    ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) vO)
                (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
                (hvA : ComputesByteVerifier
                  (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                  (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
                (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
                (hvV : ComputesByteVerifier
                  (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
                  (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
                ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
                  (children : Log ByteAns → ByteNode → List ByteNode)
                  (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
                  let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                    Pinned.proofMessagesBytes hvA hvV children calls
                  let specO := outerTransparentImportedSpec P k sys T hvO
                  ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
                  (∀ kk Q, 0 ≤ κ kk Q) →
                  ChildKnowledgeAfter
                    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
                    Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
                    (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
                  ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
                    (∀ p, (adv p).QueryBound Q) →
                    (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
                    ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
                      (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
                    Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
                    ∀ WI : Bool → ℕ,
                    (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
                    ∀ d : ℕ,
                    let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
                      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
                    let NTO := fixedRootQueries GoldilocksExt3.starkModel sys T
                    let NO := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
                    let Q_in := NTO + Q + (NTO + NO)
                    let W_in : Bool → ℕ := fun b =>
                      NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
                      WI b +
                      (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
                    let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
                    let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
                    ∃ (Valid : Log ByteAns → ByteNode → Prop)
                      (ch : Log ByteAns → ByteNode → List ByteNode),
                      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                        CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
                      (∀ l n, Valid l n → IsAggrNode kA kV n →
                        ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                          CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                          ∀ {tbl : List ByteArray}
                            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                            (t : AggregatePure.AggrTreeWitness),
                            t.rootStep = w →
                            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                            AggregateSpec.AggrTreeCovered tbl t →
                            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                            _root_.Aggr.AggrDerivation19 sem batchClaim
                              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                      (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
                      (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
                      (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
                      let p := prob (fun out l =>
                          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                          out.2 = true ∧
                          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                        (threeStageJointExp
                          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                          specO adv outerOut R.verifier rootI) []
                      p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                      p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                      p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in) ∨
           (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys ∧
              ∃ (vO : Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
                    OracleComp ByteAns Bool)
                (hvO : ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof)
                  (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) vO)
                (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
                (hvA : ComputesByteVerifier
                  (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                  (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
                (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
                (hvV : ComputesByteVerifier
                  (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
                  (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
                ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
                  (children : Log ByteAns → ByteNode → List ByteNode)
                  (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
                  let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                    Pinned.proofMessagesBytes hvA hvV children calls
                  let specO := outerTransparentNoFixedSpec P k sys hvO
                  ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
                  (∀ kk Q, 0 ≤ κ kk Q) →
                  ChildKnowledgeAfter
                    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
                    Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
                    (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
                  ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
                    (∀ p, (adv p).QueryBound Q) →
                    (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
                    ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
                      (rootI : (Digest × Digest) × ((Unit × A) × Bool) → ByteNode),
                    Class ((Unit × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
                    ∀ WI : Bool → ℕ,
                    (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
                    ∀ d : ℕ,
                    let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
                      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
                    let NO := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
                    let Q_in := Q + NO
                    let W_in : Bool → ℕ := fun b =>
                      WI b + NO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
                    let workO : ℝ := (((NS + Q) + NO + (NS * 2 + WO) : ℕ) : ℝ)
                    let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
                    ∃ (Valid : Log ByteAns → ByteNode → Prop)
                      (ch : Log ByteAns → ByteNode → List ByteNode),
                      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                        CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
                      (∀ l n, Valid l n → IsAggrNode kA kV n →
                        ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                          CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                          ∀ {tbl : List ByteArray}
                            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                            (t : AggregatePure.AggrTreeWitness),
                            t.rootStep = w →
                            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                            AggregateSpec.AggrTreeCovered tbl t →
                            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                            _root_.Aggr.AggrDerivation19 sem batchClaim
                              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                      (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
                      (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
                      (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
                      let p := prob (fun out l =>
                          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                          out.2 = true ∧
                          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                        (threeStageJointExp
                          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                          specO adv outerOut R.verifier rootI) []
                      p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                      p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                      p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in)) := by
  obtain ⟨-, -, -, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hacc, hrest⟩ :=
    verifyEp1BalancedCompiled_sound_bits_124_ep1 bs hbs
  refine ⟨vkBytes, claimsBytes, compactBytes, hdec, hacc, fun fixed hk => ?_⟩
  obtain ⟨P, hP, hv, hbranch⟩ := hrest fixed hk
  refine ⟨P, hP, hv, ?_⟩
  rcases hbranch with ⟨T, k, sys, hT, hd, hks, hs124⟩ | ⟨k, sys, hd, hks, hs124⟩
  · refine Or.inl ⟨T, k, sys, hT, hd, hks, hs124, ?_⟩
    obtain ⟨_, _, _, _, vO, hvO, hO124⟩ := hs124
    obtain ⟨vO', hvO', vA', hvA', vV', hvV', hjoint⟩ :=
      threeStage_transparent124_of_compiledAggrPcd
        (OuterStmt := OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
          Goldilocks.toZMod P.bounds)
        ⟨vO, hvO, hO124⟩ hvA hvV hpcd
    have hSpecEq :
        (outerTransparentImportedSpec P k sys T hvO').withStmt
          (fun _ cp => OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
            Goldilocks.toZMod P.bounds
            (compactSingleOf (keyWith k default).compactShape cp.1 cp.2).preamble) =
        outerTransparentImportedSpec P k sys T hvO' :=
      threeStageOuterSpec_withStmt_self _
    exact ⟨vO', hvO', vA', hvA', vV', hvV', fun execChildren children calls => by
      simpa only [ThreeStageT124Step, ThreeStageJointTriple, CompiledAggrClauses,
        CompiledAggrTreeClause, hSpecEq] using hjoint execChildren children calls⟩
  · refine Or.inr ⟨k, sys, hd, hks, hs124, ?_⟩
    obtain ⟨_, vO, hvO, hOuterBound⟩ := hs124
    refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
    intro execChildren children calls R specO Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
      hCl WI hWI d NS NO Q_in W_in workO workI
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let setupAV := twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV
    have hInnerLB :
        LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
          ((Unit × A) × Bool) (jointInnerAdv specO adv outerOut) rootI := by
      have hRaw := jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
      have hEq :
          (fun b =>
            specO.queryBoundSetupO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            specO.queryBoundVerifyO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) =
          W_in := by
        funext b
        simp [specO, outerTransparentNoFixedSpec, W_in, NO]
      rwa [hEq] at hRaw
    have hInnerQB : ∀ kv, (jointInnerAdv specO adv outerOut kv).QueryBound Q_in := fun kv => by
      simpa [specO, outerTransparentNoFixedSpec, Q_in, NO] using
        jointInnerAdv_queryBound specO hQ outerOut kv
    obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProb⟩ :=
      hpcd execChildren children calls Class κ hκ0 hK ((Unit × A) × Bool)
        (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
    have hNS_QB := twoKeySetup_queryBound sysA TA sysV TV
    have hOuterProb :
        prob (fun out l =>
            specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
            ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
          (byteExperiment specO.verifyO
            (specO.setupO.bind fun ko => (jointOuterAdv setupAV adv (specO.vkBytesO ko)).bind fun ka =>
              .pure (ko, ka))
            (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
        workO / 2 ^ 124 := by
      dsimp only [specO, outerTransparentNoFixedSpec]
      rw [prob_outerNoFixed_setup_eq vO (jointOuterAdv setupAV adv) (encodeKey k)
        (fun a => compactSingleOf k.compactShape (outerOut a).1 (outerOut a).2)
        (fun p l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyCompactSingleBytesOf G (encodeKey k) (outerOut p.2).1
              (outerOut p.2).2 = true) ∧
          ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
            (VerifyBytesPinnedNoFixed.emptyTrace sys) Goldilocks.toZMod P.bounds
            (compactSingleOf k.compactShape (outerOut p.2).1 (outerOut p.2).2).preamble)]
      exact hOuterBound ((Digest × Digest) × A) (jointOuterAdv setupAV adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut
    exact ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm,
      threeStageJoint_bounds setupAV specO adv outerOut R.verifier rootI
        (CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch · d ·)
        (outer124_add_aggr123_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1
        hOuterProb hInnerProb⟩


/-- **Route D Compiled EP1 `"balanced"` → Option C (`SingleCircuit`, `LeanTiling2V1`)
3-Stage Compiled-IxVM-in-Aggr `VSet.{u}` E2E (122–123 bits, UNGUARDED):**
Lifts `verifyEp1BalancedCompiled bs = true` directly via
`verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1` into 3-stage shared-oracle
122–123-bit ROM soundness over unguarded `OuterTiling2SingleSourceHolds` + compiled-IxVM
`VSet.{u}` consistency & 3-way run-hashed `no-False`! -/
theorem compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap
    (bs : ByteArray) (hbs : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ (fixed : ByteArray) (keyO : Key) (sysO : System Goldilocks Digest)
        (TO : FixedTrace Goldilocks),
        outerKeyCheck false "balanced" vkBytes fixed = true →
        decodeKey vkBytes = some keyO →
        keyO.toSystem = some sysO →
        fixedTraceOfBytes fixed = some TO →
        ∀ LO : OuterTiling2SingleLink sysO TO,
          ∃ Pf, outerProfile false "balanced" = some Pf ∧
            Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
            Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
            let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
            IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
            ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
            (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
            ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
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
              ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
                (children : Log ByteAns → ByteNode → List ByteNode)
                (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
                let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                  Pinned.proofMessagesBytes hvA hvV children calls
                let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
                  (fun _ cp => OuterTiling2SingleSourceHolds LO
                    (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
                ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
                (∀ k Q, 0 ≤ κ k Q) →
                ChildKnowledgeAfter
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
                  Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
                  (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
                ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
                  (∀ p, (adv p).QueryBound Q) →
                  (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
                  ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
                    (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
                  Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
                  ∀ WI : Bool → ℕ,
                  (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
                  ∀ d : ℕ,
                  let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
                    fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
                  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
                  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
                  let Q_in := NTO + Q + (NTO + NO)
                  let W_in : Bool → ℕ := fun b =>
                    NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
                    WI b +
                    (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
                  let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
                  let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
                  ∃ (Valid : Log ByteAns → ByteNode → Prop)
                    (ch : Log ByteAns → ByteNode → List ByteNode),
                    (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                      CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
                    (∀ l n, Valid l n → IsAggrNode kA kV n →
                      ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                        CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                        ∀ {tbl : List ByteArray}
                          (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                          (t : AggregatePure.AggrTreeWitness),
                          t.rootStep = w →
                          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                          AggregateSpec.AggrTreeCovered tbl t →
                          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                          AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                          Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                            (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                          _root_.Aggr.AggrDerivation19 sem batchClaim
                            (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                          _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
                    (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
                    (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
                    let p := prob (fun out l =>
                        specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                        out.2 = true ∧
                        (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                          CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                      (threeStageJointExp
                        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                        specO adv outerOut R.verifier rootI) []
                    p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                    p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                    p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc, hbody⟩ :=
    verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1 bs hbs
  refine ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc,
    fun fixed keyO sysO TO hkO hdecO hsysO hfixedO LO => ?_⟩
  obtain ⟨Pf, hP, hv, vO, hvO, hbound⟩ := hbody fixed keyO sysO TO hkO hdecO hsysO hfixedO LO
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV,
    threeStage_transparent124_of_compiledAggrPcd
      (OuterStmt := OuterTiling2SingleSourceHolds LO) ⟨vO, hvO, hbound⟩ hvA hvV hpcd⟩


/-- **Route D Strict Compiled EP1 `"balanced"` → Option B (`MixedCompact`, `LeanTiling2V1`)
3-Stage Compiled-IxVM-in-Aggr `VSet.{u}` E2E (122–123 bits, UNGUARDED):**
Lifts `verifyEp1BalancedCompiledStrict bs = true` directly via
`verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1` into 3-stage shared-oracle
122–123-bit ROM soundness over UNGUARDED `OuterTiling2MixedSourceHolds` + compiled-IxVM
`VSet.{u}` consistency & 3-way run-hashed `no-False`! -/
theorem compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap
    (bs : ByteArray) (hbs : verifyEp1BalancedCompiledStrict bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ (fixed : ByteArray) (keyO : Key) (sysO : System Goldilocks Digest)
        (TO : FixedTrace Goldilocks),
        outerKeyCheck false "balanced" vkBytes fixed = true →
        decodeKey vkBytes = some keyO →
        keyO.toSystem = some sysO →
        fixedTraceOfBytes fixed = some TO →
        ∀ LO : OuterTiling2MixedLink sysO TO,
          ∃ Pf, outerProfileStrict false "balanced" = some Pf ∧
            Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
            Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
            let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
            IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
            ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
            (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
            ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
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
              ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
                (children : Log ByteAns → ByteNode → List ByteNode)
                (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
                let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                  Pinned.proofMessagesBytes hvA hvV children calls
                let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
                  (fun _ cp => OuterTiling2MixedSourceHolds LO
                    (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
                ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
                (∀ k Q, 0 ≤ κ k Q) →
                ChildKnowledgeAfter
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
                  Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
                  (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
                ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
                  (∀ p, (adv p).QueryBound Q) →
                  (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
                  ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
                    (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
                  Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
                  ∀ WI : Bool → ℕ,
                  (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
                  ∀ d : ℕ,
                  let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
                    fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
                  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
                  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
                  let Q_in := NTO + Q + (NTO + NO)
                  let W_in : Bool → ℕ := fun b =>
                    NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
                    WI b +
                    (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
                  let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
                  let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
                  ∃ (Valid : Log ByteAns → ByteNode → Prop)
                    (ch : Log ByteAns → ByteNode → List ByteNode),
                    (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                      CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
                    (∀ l n, Valid l n → IsAggrNode kA kV n →
                      ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                        CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                        ∀ {tbl : List ByteArray}
                          (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                          (t : AggregatePure.AggrTreeWitness),
                          t.rootStep = w →
                          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                          AggregateSpec.AggrTreeCovered tbl t →
                          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                          AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                          Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                            (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                          _root_.Aggr.AggrDerivation19 sem batchClaim
                            (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                          _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
                    (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
                    (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
                    let p := prob (fun out l =>
                        specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                        out.2 = true ∧
                        (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                          CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                      (threeStageJointExp
                        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                        specO adv outerOut R.verifier rootI) []
                    p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                    p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                    p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc, hbody⟩ :=
    verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1 bs hbs
  refine ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc,
    fun fixed keyO sysO TO hkO hdecO hsysO hfixedO LO => ?_⟩
  obtain ⟨Pf, hP, hv, vO, hvO, hbound⟩ := hbody fixed keyO sysO TO hkO hdecO hsysO hfixedO LO
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV,
    threeStage_transparent124_of_compiledAggrPcd
      (OuterStmt := OuterTiling2MixedSourceHolds LO) ⟨vO, hvO, hbound⟩ hvA hvV hpcd⟩

end Ep1BalancedOuter

/-- **Option C (`SingleCircuit`, UNGUARDED) `LeanTiling2V1` Outer → Compiled-IxVM-in-Aggr
`VSet.{u}` 122–123-Bit E2E:**
Composes `OuterTiling2Sound.outerVerify_tiling2Single_sound` (polymorphic in `balance` and
`rejectInactive`, discharged to 124 bits) + optional `OuterTiling2SingleMirrorBridge` with
`CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle! -/
theorem compiled_ixvm_tiling2_single_outer_vset_e2e_bits_123_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (bridge : OuterTiling2SingleMirrorBridge sysO TO LO)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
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
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => bridge.Holds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hS1, hwO, hFT⟩ := outerTiling2_pinnedVk_wire_fixedTraceOk hP hdecO hsysO hkO hTO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_tiling2Single_sound hP hpre LO hdecO hsysO hkO hTO hRootO
  have hOuter124 := outerTransparent124Bound_of_tight hS1 hsysO hwO hFT hvO htb bridge.toMirror
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV,
    threeStage_transparent124_of_compiledAggrPcd hOuter124 hvA hvV hpcd⟩

/-- **Option C (`SingleCircuit`, live `OuterCompact.outerVerify_sound` fixed-trace bytes!)**
No offline `hRoot` or `hT` hypotheses required: `outerVerify_tiling2Single_sound_of_outerVerify`
discharges them automatically from `outerAccepts` + `outerKeyCheck`! -/
theorem compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof fixed : ByteArray}
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (bridge : OuterTiling2SingleMirrorBridge sysO TO LO)
    (hacc : outerAccepts false profile vkBytesO claims proof = true)
    (hkO : outerKeyCheck false profile vkBytesO fixed = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hfixedO : fixedTraceOfBytes fixed = some TO)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    (s₀ : Digest) :
    ∃ Pf, outerProfile false profile = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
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
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => bridge.Holds
              (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                  ∀ {tbl : List ByteArray}
                    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                    (t : AggregatePure.AggrTreeWitness),
                    t.rootStep = w →
                    AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                    AggregateSpec.AggrTreeCovered tbl t →
                    AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    _root_.Aggr.AggrDerivation19 sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, k', hP, hpre, hdec', hv, hcase⟩ := outerVerify_hypotheses hacc hkO
  rw [hdecO] at hdec'
  cases hdec'
  obtain ⟨Pf', hP', hv', vO, hvO, htb⟩ :=
    outerVerify_tiling2Single_sound_of_outerVerify LO hacc hkO hdecO hsysO hfixedO
  rcases hcase with hnf | ⟨T', hT', himp⟩
  · exfalso
    obtain ⟨sys', hsys', -, -, hnone, -⟩ := Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardNoFixed_spec hnf
    cases hsysO.symm.trans hsys'
    have h0 : (sysO.preprocessedIndices.getD 0 none).isSome = true := LO.packedFixed.hasFixed
    cases hidx : sysO.preprocessedIndices[0]? with
    | none => simp [Array.getD_eq_getD_getElem?, hidx] at h0
    | some opt =>
      have hall := Array.all_eq_true_iff_forall_mem.mp hnone opt (Array.mem_of_getElem? hidx)
      simp only [Array.getD_eq_getD_getElem?, hidx, Option.getD_some] at h0
      cases opt <;> simp at hall h0
  · rw [hfixedO] at hT'
    cases hT'
    obtain ⟨k', sys', hd', hs', hwO, _, hFT, _, _⟩ :=
      Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardImported_spec himp
    rw [hdecO] at hd'
    cases hd'
    rw [hsysO] at hs'
    cases hs'
    have hS1' : Pf'.bounds.shards = 1 := outerProfile_shards_eq_one hP'
    have hOuter124 := outerTransparent124Bound_of_tight hS1' hsysO hwO hFT hvO htb bridge.toMirror
    obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
      compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
        (sem := sem) (batchClaim := batchClaim)
        hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
        hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    exact ⟨Pf', hP', hv', hMod, hpinF, hclV, hchkV,
      threeStage_transparent124_of_compiledAggrPcd hOuter124 hvA hvV hpcd⟩

/-- **Option B (`MixedCompact`, STRICT UNGUARDED `outerProfileStrict false`) `LeanTiling2V1`
Outer → Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit E2E:**
Composes `OuterTiling2Sound.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` (closing
`Admissible.fixedActiveOk` automatically!) with `CompiledIxVMAggrE2E` over ONE shared `ByteAns`
random oracle. -/
theorem compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (bridge : OuterTiling2MixedMirrorBridge sysO TO LO)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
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
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => bridge.Holds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hPT : outerTiling2Profile false true profile = some Pf := by
    rwa [← outerProfileStrict_eq_outerTiling2Profile]
  obtain ⟨hS1, hwO, hFT⟩ := outerTiling2_pinnedVk_wire_fixedTraceOk hPT hdecO hsysO hkO hTO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_tiling2Mixed_sound_of_outerCompactStrict hP hpre LO hdecO hsysO hkO hTO hRootO
  have hOuter124 := outerTransparent124Bound_of_tight hS1 hsysO hwO hFT hvO htb bridge.toMirror
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV,
    threeStage_transparent124_of_compiledAggrPcd hOuter124 hvA hvV hpcd⟩

/-- **Option B (`MixedCompact`, GUARDED `outerProfile false`) `LeanTiling2V1` Outer →
Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit E2E:**
Under `outerProfile false` and `outerKeyCheckPinnedVk`, concludes guarded source soundness
`OuterTiling2MixedSourceHoldsGuarded LO` (`Admissible.fixedActiveOk` guard) alongside full inner
`CompiledIxVMAggrE2E` soundness! -/
theorem compiled_ixvm_tiling2_mixed_guarded_outer_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerKeyCheckPinnedVk profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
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
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2MixedSourceHoldsGuarded LO
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨P', _, k', sys', hP', -, hd', hs', hwO, _⟩ := outerKeyCheckPinnedVk_spec hkO
  rw [hP] at hP'
  cases hP'
  rw [hdecO] at hd'
  cases hd'
  rw [hsysO] at hs'
  cases hs'
  have hS1 : Pf.bounds.shards = 1 := outerProfile_shards_eq_one hP
  have hFT : fixedTraceOk sysO TO = true := by
    simpa [Cryptix.CertiFRI.P3.KeyChecked.fixedTraceOk_eq] using hTO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_tiling2Mixed_sound_of_outerCompact hP hpre LO hdecO hsysO hkO hTO hRootO
  have hOuter124 := outerTransparent124Bound_of_tight hS1 hsysO hwO hFT hvO htb (fun _ h => h)
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV,
    threeStage_transparent124_of_compiledAggrPcd hOuter124 hvA hvV hpcd⟩

end OuterVSetSec4


/-! ## Section 5B (`ZkTiling2PinnedVk`): Hiding Pinned-VK `--stark-zk` `LeanTiling2V1` 3-Stage E2E -/

section ZkTiling2PinnedVkWrap

open Ix.Cert.Aggr
open Ix.DynamicLink
open _root_.Aggr

section ZkTiling2PinnedVk

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
    DynamicLinkStatement LinkedCircuitEntry}
  {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}

include hΩ sem batchClaim

/-- **Pinned-VK Hiding / ZK (`--stark-zk`) Option C (`SingleCircuit`, UNGUARDED)
`LeanTiling2V1` 3-Stage E2E (`122–123` bits):**
Directly composes `OuterTiling2Sound.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7`
(matching `BatchVerifier.checkOuter`'s live pinned-VK `--stark-zk` `IXSTARK6` v3 path with
`fixed.isEmpty`) + `OuterTiling2SingleMirrorBridge` + `CompiledIxVMAggrE2E` over ONE shared
`ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (bridge : OuterTiling2SingleMirrorBridge sysO TO LO)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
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
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => bridge.Holds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                  ∀ {tbl : List ByteArray}
                    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                    (t : AggregatePure.AggrTreeWitness),
                    t.rootStep = w →
                    AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                    AggregateSpec.AggrTreeCovered tbl t →
                    AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    _root_.Aggr.AggrDerivation19 sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  have hOuterBridge := outerZk1237Bound_mono ⟨vO, hvO, hOuterBound⟩ bridge.toMirror
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV,
    threeStage_zk1237_of_compiledAggrPcd hOuterBridge hvA hvV hpcd⟩

/-- **Pinned-VK Hiding / ZK (`--stark-zk`) Option B (`MixedCompact`, STRICT UNGUARDED
`outerProfileStrict true`) `LeanTiling2V1` 3-Stage E2E (`122–123` bits):**
Directly composes `OuterTiling2Sound.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7`
(discharging `Admissible.fixedActiveOk` automatically via `rejectInactivePreprocessed := true`!)
+ `OuterTiling2MixedMirrorBridge` + `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (bridge : OuterTiling2MixedMirrorBridge sysO TO LO)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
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
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => bridge.Holds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                  ∀ {tbl : List ByteArray}
                    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                    (t : AggregatePure.AggrTreeWitness),
                    t.rootStep = w →
                    AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                    AggregateSpec.AggrTreeCovered tbl t →
                    AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    _root_.Aggr.AggrDerivation19 sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  have hOuterBridge := outerZk1237Bound_mono ⟨vO, hvO, hOuterBound⟩ bridge.toMirror
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV,
    threeStage_zk1237_of_compiledAggrPcd hOuterBridge hvA hvV hpcd⟩

end ZkTiling2PinnedVk

end ZkTiling2PinnedVkWrap

/-! ## Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_guarded_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_guarded_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerTiling2SingleMirrorBridge_to_pinnedWeak_of_fuel64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2SingleMirrorBridge_to_pinnedWeak_of_fuel64

end AxiomFences

end Refine.EndToEnd.CompiledIxVMOuterE2E
