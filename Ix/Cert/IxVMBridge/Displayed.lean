import Ix.Cert.IxVMBridge.EndToEnd

set_option autoImplicit false

/-! # Two-run soundness for the serialized claims supplied to the CLI -/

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


open IxVM.Consistency
open IxVM.Refinement (packDigest Hashed View)

/-- Runtime agreement is required only for well-formed serialized claims. -/
def ClaimHashAgreement : Prop :=
  ∀ c : Ix.Claim, c.WF → Address.blake3 c.ser = Address.blake3Pure c.ser

/-- The two observed runs cover the binding and typing claims with the
displayed bytes. The collision alternative includes both serializations. -/
def DisplayedConsumer (spec a : Address) (c : Ix.Claim) : Prop :=
  let b := Ix.Claim.binding spec a
  ∃ valueB heapB callsB,
    ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure b.ser))]
      [] valueB heapB callsB ∧
    ∃ valueA heapA callsA,
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure c.ser))]
        [] valueA heapA callsA ∧
      ∀ (V : View) (seeds : List Address), ClaimSeeds c V seeds →
        V.HashedCollision (c.ser :: b.ser :: committedFootprint) (callsA ++ callsB) ∨
          ∃ (tb : ByteArray) (t : Ix.Kernel.RoleTable) (R : Ixon.Env)
            (envT : Ix.Kernel.Env .anon),
            Hashed callsB tb ∧
            Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, tb⟩ = .ok t ∧
            AllBound t ∧ LoadedBy callsB R ∧ TableShape.{0} t (fun _ => True) R envT ∧
            ConsistentReadOver.{0} callsA t R envT seeds

theorem displayedConsumer_of_consumer2 (spec a : Address) (c : Ix.Claim)
    (hb : (Ix.Claim.binding spec a).WF) (hc : c.WF) (hs : InScopeTyping c)
    {ctx : Ix.ClaimContext} (hctx : c.context? = some ctx) (ha : ctx.binding = a)
    (h : Consumer2 (packDigest (Address.blake3Pure c.ser))
      (packDigest (Address.blake3Pure (Ix.Claim.binding spec a).ser))) :
    DisplayedConsumer spec a c := by
  obtain ⟨vb, hb', cb, ob, va, ha', ca, oa, composed⟩ := h
  exact ⟨vb, hb', cb, ob, va, ha', ca, oa,
    composed _ spec a (Ix.Claim.de_ser _ hb) rfl _ c (Ix.Claim.de_ser _ hc) rfl hs ctx hctx ha⟩

/-- Specialize the two-run bound to the actual verifier claim frames.
The adversary may choose both displayed claims after seeing the key. -/
theorem ixvm_two_run_soundness_displayed {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (hhash : ClaimHashAgreement) (L : IxVMLink key sys T idx)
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
              ∃ (spec a : Address) (c : Ix.Claim) (ctx : Ix.ClaimContext),
                (Ix.Claim.binding spec a).WF ∧ c.WF ∧ InScopeTyping c ∧
                c.context? = some ctx ∧ ctx.binding = a ∧
                (outB out.1.2.1).1 = Ix.Cli.FormalAiur.ixvmClaimsBytes idx (.binding spec a) ∧
                (outA out.1.2.1).1 = Ix.Cli.FormalAiur.ixvmClaimsBytes idx c ∧
                ¬ DisplayedConsumer spec a c)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            tightBound P.bounds.shards NT N SQ Q W +
              tightBound P.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (P.bounds.shards + 1)) := by
  obtain ⟨_, _, _, verifyM, hcomp, bound⟩ :=
    ixvm_two_run_soundness_end_to_end L hdec hkey hbase hplain hfix hks hT hroot hbl hqn hqpow s₀
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hbad => ?_) _ _).trans (bound A adv Q W hQ hW outB outA)
  obtain ⟨accB, accA, spec, a, c, ctx, hb, hc, hs, hctx, ha, frameB, frameA, hnot⟩ := hbad
  have cb := claimsFor_ixvmClaimsBytes idx (.binding spec a)
  have ca := claimsFor_ixvmClaimsBytes idx c
  rw [hhash _ hb, ← frameB] at cb
  rw [hhash _ hc, ← frameA] at ca
  exact ⟨accB, accA, _, _, cb, ca,
    fun h => hnot (displayedConsumer_of_consumer2 spec a c hb hc hs hctx ha h)⟩

/-- info: 'Ix.Cert.IxVMBridge.ixvm_two_run_soundness_displayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvm_two_run_soundness_displayed

end Ix.Cert.IxVMBridge
