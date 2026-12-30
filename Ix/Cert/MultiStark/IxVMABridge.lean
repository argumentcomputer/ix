import Ix.Cert.MultiStark.EndToEnd
import Ix.IxVM_A.Refinement.Statement

/-! # Multi-STARK → Handwritten `IxVM.Refinement.CircuitSound` Bridge

Isolated bridge composing an extracted Multi-STARK trace (`MEMSEG = 16` interval balance,
`Plan.inspectRow`, Goldilocks field-level LogUp balance) with the handwritten `IxVM` circuit's
`IxVM.Refinement.CircuitSound` statement. Separated from `Ix.Cert.MultiStark.EndToEnd` so that
circuit-agnostic Multi-STARK, FRI, recursion, and compiled-leaf modules do not transitively
import the handwritten `IxVM` package.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

namespace Ix.Cert.MultiStark

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping

/-- **End-to-End Multi-STARK → `IxVM.Refinement.CircuitSound` Composition:**

Given `IxVM.Refinement.CircuitSound P` (a hypothesis: the endpoint proves it only
for the nested two-run property of `CircuitComposed`, via
`IxVM.Refinement.Endpoint.circuitComposed`, not for `IxVMClaimSpecIn`, whose target
`VerifyClaimSoundIn` is unproved) and an extracted Multi-STARK
trace `(rom, rows)` satisfying:
- sharded `MEMSEG = 16` interval balance against sorted disjoint preamble intervals
  (proving `rom.Valid` via `memseg_balance_implies_unique`),
- per-row AIR polynomial satisfaction (`rows.mapM (plan.inspectRow _) = .ok inspected`), and
- Goldilocks field-level LogUp balance for `root` (proving `plan.checkMemo = .ok ()`
  via `plan_checkMemo_of_field_balance`),

we obtain an observed `IxVM::verify_claim` source derivation whose calls are carried
in `rom` and which satisfies the refinement property `P calls d`! -/
theorem ixvm_circuit_sound_of_extracted_trace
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
    ∃ value heap calls,
      Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim
        [IxVM.Refinement.digestValue d] [] value heap calls ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls ∧
      P calls d := by
  have hvalid : rom.Valid := widthROM_valid_of_count_le_one rom fun w x =>
    (memseg_balance_implies_unique (hdisj w) (hrom_lt w) (hmemseg w) x).2
  obtain ⟨wrows, hlen, hchecked⟩ := plan_checkMemo_of_field_balance plan (Erasure.rawROM rom) root
    rows inspected hctx hinsp hdem_lt provWeight hbal
  exact hcirc compiled physical certified bits plan activated hvalid hrom_len d signed rooted
    outside (hlen ▸ hrows_len) hchecked arguments decoded

end Ix.Cert.MultiStark
