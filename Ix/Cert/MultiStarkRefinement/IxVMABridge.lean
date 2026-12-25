import Ix.Cert.MultiStarkRefinement.EndToEnd
import Ix.Cert.MultiStark.IxVMABridge

/-! # Recursive Multi-STARK → Handwritten `IxVM.Refinement.CircuitSound` Bridge

Isolated bridge composing `Ix.Cert.MultiStarkRefinement.recursion_obs_refines_verifyBatch`
with `Ix.Cert.MultiStark.ixvm_circuit_sound_of_extracted_trace`. Separated from
`Ix.Cert.MultiStarkRefinement.EndToEnd` so that recursion, aggregation, and compiled-leaf
certification modules do not transitively import the handwritten `IxVM` package.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

namespace Ix.Cert.MultiStarkRefinement

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Ix.Cert.MultiStark

/-- **Recursive Multi-STARK Verification + Inner Extracted Trace → `IxVM.Refinement.CircuitSound`:**
Bundles `recursion_obs_refines_verifyBatch` (outer `RecursionExecutionRefines` witness) with
`Ix.Cert.MultiStark.ixvm_circuit_sound_of_extracted_trace` (an independently supplied inner
extracted IxVM trace): when `hOuter` holds AND the supplied inner trace satisfies sharded
`MEMSEG` + `Plan.inspectRow` + LogUp balance, we obtain both the outer `verifyBatchBytes`
certificate (up to BLAKE3 collision) AND the inner observed `IxVM::verify_claim` derivation
satisfying `P callsInner d`. (Cryptographic extraction of the inner trace from the outer
`verifyBatchBytes` acceptance is not yet bridged here.) -/
theorem recursive_step_to_ixvm_circuit_sound
    -- Outer recursive Multi-STARK verifier
    {callsOuter : List (Aiur.Generic.SourceSemantics.Call Fp)}
    {vkBytes claimsBytes : ByteArray}
    (hOuter : RecursionExecutionRefines callsOuter
      (packDigest8V05 (AddressV05.blake3Pure vkBytes))
      (packDigest8V05 (AddressV05.blake3Pure claimsBytes)))
    -- Inner IxVM CircuitSound & extracted inner trace
    {P : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F) → IxVM.Refinement.Digest → Prop}
    (hcirc : IxVM.Refinement.CircuitSound P)
    {id : String → Except String ℕ}
    {specialized : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]}
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {rom : Aiur.WidthROM IxVM_A.F}
    (hrom_len : rom.entries.length ≤ 2 ^ 39)
    (ivlsOf : ℕ → List (ℕ × ℕ))
    (hdisj : ∀ w, DisjointIntervals (ivlsOf w))
    (hrom_lt : ∀ w,
      (∑ x : Fp, (rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length) + 1 <
        Cryptix.CertiFRI.P3.Goldilocks.order)
    (hmemseg : ∀ (w : ℕ) (x : Fp),
      (((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length : Fp) -
        ((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x - 1)).length : Fp)) +
        memsegBoundary (ivlsOf w) x = 0)
    (d : IxVM.Refinement.Digest)
    {wires : List (Aiur.WireValue IxVM_A.F)} {output : Aiur.WireValue IxVM_A.F}
    {result : Aiur.Value IxVM_A.F}
    (signed : Erasure.Signed compiled.system
      { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    {root : Message IxVM_A.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.system
        { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (outside : root.channel ∉ cfg.names)
    (rows : List (Row IxVM_A.F)) (hrows_len : rows.length ≤ 2 ^ 39)
    (inspected : List (Option (RuleClaims (Message IxVM_A.F))))
    (hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM rom) root = .ok ())
    (hinsp : rows.mapM (plan.inspectRow (Erasure.rawROM rom)) = .ok inspected)
    (hdem_lt : (Balance.required
        (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
        root (activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order)
    (provWeight : RuleClaims (Message IxVM_A.F) → Fp)
    (hbal : ∀ claim ∈ Balance.required
          (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
          root (activeRules inspected),
        (((activeRules inspected).filter fun r => decide (r.1 = claim)).map provWeight).sum =
          ((((Balance.required
            (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
            root (activeRules inspected)).countP fun x => decide (x = claim)) : ℕ) : Fp))
    (arguments : Aiur.DecodesValues specialized.program.enums wires
      (Aiur.entryValues [IxVM.Refinement.digestValue d]))
    (decoded : output.decode specialized.program.enums = some result) :
    MultiStarkCollisionV05 [vkBytes, claimsBytes] callsOuter ∨
      ((∃ proofBytes, verifyBatchBytes vkBytes claimsBytes proofBytes = true) ∧
       ∃ value heap callsInner,
         Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim
           [IxVM.Refinement.digestValue d] [] value heap callsInner ∧
         Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) callsInner ∧
         P callsInner d) := by
  rcases recursion_obs_refines_verifyBatch hOuter with hcol | ⟨pb, _, _, _, _, _, _, _, hvbb, _⟩
  · exact Or.inl hcol
  · refine Or.inr ⟨⟨pb, hvbb⟩, ?_⟩
    exact ixvm_circuit_sound_of_extracted_trace hcirc compiled physical certified bits plan
      activated hrom_len ivlsOf hdisj hrom_lt hmemseg d signed rooted outside rows hrows_len
      inspected hctx hinsp hdem_lt provWeight hbal arguments decoded

end Ix.Cert.MultiStarkRefinement
