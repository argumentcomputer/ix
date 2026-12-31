import Ix.Cert.IxVMBridge.Final
import IxVM_A_Refinement.Endpoint.ComposedResidual

set_option autoImplicit false

/-! # End-to-end soundness of `ix verify` for two IxVM claim proofs, unconditionally in the circuit

`Ix.Cert.IxVMBridge.ixvm_two_run_soundness` takes the two-run circuit statement
`IxVM.Consistency.CircuitComposed` as an argument; `IxVM.Refinement.Endpoint.circuitComposed`
proves it. This file applies it, so the only remaining hypotheses are the key checks, the
key/program link `IxVMLink` and the random-oracle model of the experiment.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Aiur.Generic.SourceSemantics (Call ObsFn)
open IxVM.Refinement (CircuitSound digestValue verifyClaim)

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark.Pinned

/-- **End-to-end soundness of `ix verify` for two IxVM claim proofs**: `ixvm_two_run_soundness`
with the circuit statement `circuitComposed`. -/
theorem ixvm_two_run_soundness_end_to_end {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink key sys T idx)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
        batchPolicyOk key (proofMessagesBytes proofBytes) proofBytes = true ∧
        (aiurProfile key).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest vkBytes claimsBytes
          (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      (aiurProfile key).verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        (aiurProfile key).verifyBytesPinnedOf G (encodeKey key) claimsBytes messagesBytes
          proofBytes) ∧
    keyWith key (FixedKeygen.fixedRoot sys T) = key ∧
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
              ∃ dB dA : Digest16, ClaimsFor idx dB (outB out.1.2.1).1 ∧
                ClaimsFor idx dA (outA out.1.2.1).1 ∧ ¬ Consumer2 dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            tightBound P.bounds.shards NT N SQ Q W +
              tightBound P.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (P.bounds.shards + 1)) :=
  ixvm_two_run_soundness L IxVM.Refinement.Endpoint.circuitComposed.{0} hdec hkey hbase hplain
    hfix hks hT hroot hbl hqn hqpow s₀

/-- info: 'Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvm_two_run_soundness_end_to_end

end Ix.Cert.IxVMBridge
