import Ix.Cli.ClaimPolicy
import Ix.Cert.IxVMBridge.Displayed
import IxVM_A_Refinement.Endpoint.ObservedRuns

/-! # Displayed claims with one pair of observed traces

The direct verifier's theorem predicate supplies the typing scope and
the equality of the table addresses. The byte-proof reduction keeps the
ROM bounds from the observations it selects, so source-level consequences
apply to these witnesses even in the presence of nondeterministic hints.
-/

set_option autoImplicit false

namespace Ix.Cert.IxVMBridge

open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.Stark (System Profile)
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Aiur.Generic.SourceSemantics (Call ObsFn)
open IxVM.Refinement (CircuitSound digestValue verifyClaim)


open IxVM.Consistency
open IxVM.Refinement (packDigest Hashed View)

open IxVM.Refinement.Endpoint (ObservedFacts circuit_observed_facts)
open Ix.Cli.ClaimPolicy (bindingMatches bindingMatches_context theoremApplies)

/-- The direct CLI gate entails precisely the scope required of the
typing claim and identifies the binding proof's table with its context. -/
theorem direct_pair_context {a : Address} {c : Ix.Claim}
    (applies : theoremApplies c (bindingMatches a c) .direct .lean = true) :
    InScopeTyping c ∧ ∃ ctx, c.context? = some ctx ∧ ctx.binding = a := by
  have valid : InScopeTyping c ∧ bindingMatches a c = true := by
    cases c <;> simp [theoremApplies, InScopeTyping] at applies ⊢ <;>
      simpa only [and_assoc] using applies.2
  obtain ⟨ctx, hc, _, ha⟩ := bindingMatches_context valid.2
  exact ⟨valid.1, ctx, hc, ha⟩

/-- The claim scopes and both original observations. All companion
properties quantify over the very same call lists. -/
def DisplayedEvidence (spec a : Address) (c : Ix.Claim) : Prop :=
  let b := Ix.Claim.binding spec a
  let dA := packDigest (Address.blake3Pure c.ser)
  let dB := packDigest (Address.blake3Pure b.ser)
  b.WF ∧ c.WF ∧ InScopeTyping c ∧
  ∃ ctx, c.context? = some ctx ∧ ctx.binding = a ∧
  ∃ vb hb cb va ha ca,
    ObsFn IxVM_A.source.world verifyClaim [digestValue dB] [] vb hb cb ∧
    ObsFn IxVM_A.source.world verifyClaim [digestValue dA] [] va ha ca ∧
    ObservedFacts ca cb dA dB

theorem DisplayedEvidence.consumer {spec a : Address} {c : Ix.Claim}
    (evidence : DisplayedEvidence spec a c) : DisplayedConsumer spec a c := by
  obtain ⟨hb, hc, hs, ctx, hctx, ha, vb, heapB, cb, va, heapA, ca, runB, runA, facts⟩ := evidence
  exact displayedConsumer_of_consumer2 spec a c hb hc hs hctx ha
    ⟨vb, heapB, cb, runB, va, heapA, ca, runA, facts.composed⟩

/-- The same two-batch bound as for the displayed consumer with the
observed companion facts retained. The comparison and theorem policy
are evaluated on the actual displayed pair. -/
theorem ixvm_two_run_soundness_cli {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink key sys T idx)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let P := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ (spec a : Address) (c : Ix.Claim),
                (Ix.Claim.binding spec a).WF ∧ c.WF ∧
                theoremApplies c (bindingMatches a c) .direct .lean = true ∧
                (outB out.1.2.1).1 = Ix.Cli.FormalAiur.ixvmClaimsBytes idx (.binding spec a) ∧
                (outA out.1.2.1).1 = Ix.Cli.FormalAiur.ixvmClaimsBytes idx c ∧
                ¬ DisplayedEvidence spec a c)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            tightBound P.bounds.shards NT N SQ Q W +
              tightBound P.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (P.bounds.shards + 1)) := by
  obtain ⟨_, _, _, _, verifyM, hcomp, hbound⟩ :=
    soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hfam : familySystem key = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq, hsysT]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw)
      (by simpa [templateKey_eq] using hckT)
  have hfixed : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
        (aiurProfile key).bounds)
      (fun Q W => tightBound (aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards)
        ((aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (aiurProfile key).bounds.toBounds 32) Q W)
      hbound adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, spec, table, claim,
    hb, hc, applies, frameB, frameA, hnot⟩ := hE
  obtain ⟨scope, ctx, context, same⟩ := direct_pair_context applies
  let b := Ix.Claim.binding spec table
  let dB := packDigest (Address.blake3Pure b.ser)
  let dA := packDigest (Address.blake3Pure claim.ser)
  have hcB : ClaimsFor idx dB (outB out.1.2.1).1 := frameB.symm ▸ claimsFor_ixvmClaimsBytes idx b
  have hcA : ClaimsFor idx dA (outA out.1.2.1).1 := frameA.symm ▸ claimsFor_ixvmClaimsBytes idx claim
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := facts_of_accepted hks hroot hdecK hfixed haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := facts_of_accepted hks hroot hdecK hfixed haccA hpolA
  obtain ⟨vb, heapB, cb, runB, forTyping⟩ :=
    consumer_of_fieldPlainBase L sB mB rB hhB htB lB (cB idx dB hcB)
      (fun cb dB => CircuitSound fun ca dA => ObservedFacts ca cb dA dB) circuit_observed_facts
  obtain ⟨va, heapA, ca, runA, facts⟩ :=
    consumer_of_fieldPlainBase L sA mA rA hhA htA lA (cA idx dA hcA)
      (fun ca dA => ObservedFacts ca cb dA dB) forTyping
  exact hnot ⟨hb, hc, scope, ctx, context, same, vb, heapB, cb, va, heapA, ca, runB, runA, facts⟩

end Ix.Cert.IxVMBridge

#guard_kernel_axioms Ix.Cert.IxVMBridge.ixvm_two_run_soundness_cli [propext, Classical.choice, Quot.sound]
