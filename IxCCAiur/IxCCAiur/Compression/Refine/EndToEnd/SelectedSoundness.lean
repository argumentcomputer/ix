import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGateSound
import IxCCAiur.Compression.Refine.EndToEnd.DisplayedClaims
import Ix.Cert.IxVMBridge.ClaimsBytes
import IxCK.Kernel.Audit.Axioms

/-! # Soundness of the displayed claims at the checked compiled key

An adversary chooses the proof and the public frame. After the experiment,
any claim whose serialization yields that exact frame must have the leaf
conclusion and a successful raw verifier run, up to the same failure bound.
The two-run statement also identifies the binding claim and the fields read
by the two parsers. Distinct byte openings remain explicit alternatives.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Refine.EndToEnd.ShippedLinkGateSound

variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.Stark CertiFri.Exec CertiFri.Exec.Stark CertiFri.P3 CertiFri.P3.Wire
open CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.P3.VerifyBytesCompactSingle
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Security
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontAutoCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCC.AiurBackend.StreamBindings (checkLinked)
open IxCCAiur.IxVM.Wire (DigestWords)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire
open Refine.Lenient
open Refine.Range (Collision)
open Refine.Aggr.FixedChildBridge Refine.Aggr.FixedTraversal
open Refine.EndToEnd.CompiledIxVM128 (wireOk_of_pinnedKeyOk)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (IxVMVSetFullLeafConclusion IxVMVSetFullTwoRunConclusion)
open Refine.EndToEnd.StreamDriverFixedE2E
  (compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto
   compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked_auto)

universe u

open IxCC.AiurBackend.IxVMCertChain
open IxCCAiur.IxVM.Wire IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.VerifySemantics IxCCAiur.IxVM.AxiomsTreeSemantics
open IxVM.Refinement (packDigest)
open Ix.Cli.FormalAiur (ixvmClaimsBytes)

/-- A successful run on a claim at the exact displayed digest, including
the original conclusion used to open singleton and mutual theorems. -/
def DisplayedLeaf (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) (c : Ix.Claim) : Prop :=
  let digest := _root_.Address.blake3Pure c.ser
  IxVMVSetFullLeafConclusion hΩ (packDigest digest) ∧
  ∃ p, CompiledReceipt p (digestWordsOfAddress digest) ∧
    (ClaimBytesCollision p c.ser ∨ p.claim = byteListOfByteArray c.ser)

/-- A typing claim and a binding claim read at their respective displayed
digests. The conclusion keeps all data needed for the two-run consumers. -/
def DisplayedPair (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) (c : Ix.Claim)
    (table : _root_.Address) : Prop :=
  let b := Ix.Claim.binding (addressOfDigestWords specDigestWords) table
  IxVMVSetFullTwoRunConclusion hΩ (packDigest (_root_.Address.blake3Pure c.ser))
    (packDigest (_root_.Address.blake3Pure b.ser)) ∧
  ∃ p q, CompiledReceipt p (digestWordsOfAddress (_root_.Address.blake3Pure c.ser)) ∧
    CompiledReceipt q (digestWordsOfAddress (_root_.Address.blake3Pure b.ser)) ∧
    (ClaimBytesCollision p c.ser ∨ ClaimBytesCollision q b.ser ∨
      (p.claim = byteListOfByteArray c.ser ∧ q.claim = byteListOfByteArray b.ser ∧
        TypingFrame p.claim c table ∧ BindingFrame q.claim table))

theorem shipped_link_gate_single_run_displayed
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.ShippedLinkGate.front bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.ShippedLinkGate.link ci fr profileRows = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.ShippedLinkGate.ok ci fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
    (Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex pins.packageBytes (encodeKey key)
      (IxCC.AiurBackend.ShippedLinkGate.sourceBytes pc ex) pins.pkgDigest pins.vkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary (encodeKey key) T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
              ∃ c : Ix.Claim, (out r.1.2).1 = ixvmClaimsBytes 0 c ∧
                ¬ DisplayedLeaf hΩ c)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44)) := by
  obtain ⟨sys, hsys, artifact, pinned, lookup, checks, verifyM, computed, bound⟩ :=
    shipped_link_gate_single_run hΩ hFront hLink hBind hRunTrans hb hex hk hOk s₀
  refine ⟨sys, hsys, artifact, pinned, lookup, checks, verifyM, computed, ?_⟩
  intro A adv Q W queries cost out
  specialize bound A adv Q W queries cost out
  refine ⟨le_trans ?_ bound.1, fun h => le_trans ?_ (bound.2.1 h),
    fun h => le_trans ?_ (bound.2.2 h)⟩
  all_goals
    apply prob_mono
    rintro r log ⟨accepted, c, eq, bad⟩
    refine ⟨accepted, packDigest (_root_.Address.blake3Pure c.ser), ?_, ?_⟩
    · rw [eq]; exact claimsFor_ixvmClaimsBytes 0 c
    · intro good
      obtain ⟨p, receipt⟩ := fullClaimReceipt (claim := c.ser) good
      exact bad ⟨good, p, receipt, receipt.displayed⟩

theorem shipped_link_gate_two_run_displayed
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.ShippedLinkGate.front bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.ShippedLinkGate.link ci fr profileRows = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.ShippedLinkGate.ok ci fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
    (Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex pins.packageBytes (encodeKey key)
      (IxCC.AiurBackend.ShippedLinkGate.sourceBytes pc ex) pins.pkgDigest pins.vkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary (encodeKey key) T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outA out.1.2.1) ∧
              ∃ (c : Ix.Claim) (table : _root_.Address),
                let b := Ix.Claim.binding (addressOfDigestWords specDigestWords) table
                (outB out.1.2.1).1 = ixvmClaimsBytes 0 b ∧
                (outA out.1.2.1).1 = ixvmClaimsBytes 0 c ∧
                c.WF ∧ b.WF ∧ Ix.Cli.ClaimPolicy.bindingMatches table c = true ∧
                Ix.Cli.ClaimPolicy.specOf? c = some (addressOfDigestWords specDigestWords) ∧
                ¬ DisplayedPair hΩ c table)
            (twoBatchExperiment verifyM key sys T adv outB outA) []
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43)) := by
  obtain ⟨sys, hsys, artifact, pinned, lookup, checks, verifyM, computed, bound⟩ :=
    shipped_link_gate_two_run hΩ hFront hLink hBind hRunTrans hb hex hk hOk s₀
  refine ⟨sys, hsys, artifact, pinned, lookup, checks, verifyM, computed, ?_⟩
  intro A adv Q W queries cost outB outA
  specialize bound A adv Q W queries cost outB outA
  refine ⟨le_trans ?_ bound.1, fun h => le_trans ?_ (bound.2.1 h),
    fun h => le_trans ?_ (bound.2.2 h)⟩
  all_goals
    apply prob_mono
    rintro r log ⟨acceptedB, acceptedA, c, table, eqB, eqA, wfA, wfB, same, spec, bad⟩
    let b := Ix.Claim.binding (addressOfDigestWords specDigestWords) table
    refine ⟨acceptedB, acceptedA, packDigest (_root_.Address.blake3Pure b.ser),
      packDigest (_root_.Address.blake3Pure c.ser), ?_, ?_, ?_⟩
    · rw [eqB]; exact claimsFor_ixvmClaimsBytes 0 b
    · rw [eqA]; exact claimsFor_ixvmClaimsBytes 0 c
    · intro good
      exact bad ⟨good, fullClaimFrames wfA wfB same spec good⟩

end Refine.EndToEnd.ShippedLinkGateSound

#guard_kernel_axioms Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_single_run_displayed
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_two_run_displayed
  [propext, Classical.choice, Quot.sound]
