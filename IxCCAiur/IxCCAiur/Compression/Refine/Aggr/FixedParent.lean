import IxCCAiur.Compression.Refine.Aggr.FixedLeafExecution

/-! # The two kinds of child checked by a fixed aggregation parent

The IxVM child uses its embedded program tables. The recursive child
uses the aggregation verifier. Both branches bind the returned digest
to the claim consumed by the weak pinned verifier.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedParent

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Lenient
open Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMAggrExecution (ChildResult checkChildKey)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp)
open Ix.Cert.ProgramBridge
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Cryptix.CertiFRI.P3.ByteLinkPinned (pinnedBatchOf)

variable {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
  {ap : AllowedParams} {ad od : Digest32Words}

private theorem pinned {k c p : ByteArray}
    (claim : BoundClaim ap.aggrIdx (k, c, p) ad od)
    (res : ChildResult ap ad (k, c, p)) (key : checkChildKey k 18 = true) :
    verifyBatchBytesPinnedWeak k c p = true := by
  obtain ⟨kind, _, tag, _, weak⟩ := res
  rcases tag with ⟨_, d, ⟨u, hu, eu⟩, _⟩ | ⟨rfl, _⟩
  · obtain ⟨a, b, ⟨v, hv, ev⟩, _, _⟩ := claim
    cases hu.symm.trans hv
    have bad := congrArg List.length (eu.symm.trans ev)
    simp only [claimFp, claimFpOf_digestPair, List.length_cons, List.length_ofFn,
      List.length_append] at bad
    omega
  · exact weak key

/-- A child's returned digest is public. The remaining resource and key
conditions refer to the bytes recovered from this execution. -/
def Child (kb : ByteArray) (ap : AllowedParams) (ad : Digest32Words)
    (recursive : Bool) (od : Digest32Words) : Prop :=
  if recursive then
    ∃ k c p : ByteArray, keyDigest k.data.toList = ap.selfVkDigest ∧ c.size = 160 ∧
      BoundClaim ap.aggrIdx (k, c, p) ad od ∧
      (k.size < 2 ^ 40 → p.size < 2 ^ 40 → checkChildKey k 18 = true →
        verifyBatchBytesPinnedWeak k c p = true)
  else
    ap.ixvmVkDigest = keyDigest kb.data.toList ∧
    ∃ (c : ByteArray) (B : BatchProof), FixedBatch.ReadFacts c B ∧
      (FixedBatch.encoded B).size = ProofDes.szBatch 1 B ∧
      (ProofDes.szBatch 1 B < 2 ^ 40 →
        let p := FixedBatch.encoded B
        verifyBatchBytesPinnedWeak kb c p = true ∧
        ∃ d : Digest8, ClaimsFor ap.verifyIdx d c ∧ od = digest32OfDigest8 d ∧
          batchClaimsFp (pinnedBatchOf p).batch.preamble = [claimFp ap.verifyIdx d])

def tag (recursive : Bool) : SourceValue F := .field (if recursive then 1 else 0)

theorem child {key out : SourceValue F} {h t : Heap F} {cs : List (Call F)}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (dv : WordsCanon ap.ixvmVkDigest) (da : WordsCanon ap.selfVkDigest)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx) (auth : WordsCanon ad)
    (recursive : Bool)
    (ob : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [tag recursive, key, wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest,
       natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] h out t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    ∃ od, out = wordsV od ∧ WordsCanon od ∧ Child kb ap ad recursive od := by
  cases recursive with
  | false =>
    obtain ⟨pin, c, B, _, _, _, _, read, _, _, eq, canon, _, sub, _, _, _, finish⟩ :=
      FixedVerifier.extract checks valid table klen dv vi ob bound
    obtain ⟨size, small⟩ := finish (samples.mono fun _ h => sub h)
    refine ⟨_, eq, canon, pin, c, B, read, size, fun fit => ?_⟩
    obtain ⟨_, weak, d, claim, deq, preamble⟩ := small fit
    have dc : WordsCanon (digest32OfDigest8 d) :=
      ⟨(d 0).val_lt, (d 1).val_lt, (d 2).val_lt, (d 3).val_lt,
       (d 4).val_lt, (d 5).val_lt, (d 6).val_lt, (d 7).val_lt⟩
    exact ⟨weak, d, claim, wordsV_inj canon dc (eq.symm.trans deq), preamble⟩
  | true =>
    simp only [FixedVerifier.programChecks, FixedExecution.programChecks,
      FixedPolicy.programChecks, FixedBatch.sourceChecks, Bool.and_eq_true] at checks
    obtain ⟨⟨⟨⟨_, ⟨⟨⟨⟨⟨⟨⟨code, _⟩, claims⟩, shared⟩, _⟩, _⟩, _⟩, _⟩⟩, _⟩, _⟩, _⟩ := checks
    obtain ⟨od, eq, canon, k, c, p, pin, size, claim, _, result⟩ :=
      FixedDispatch.recursive (ap := ap) code shared claims da ai auth ob bound samples
    exact ⟨od, eq, canon, k, c, p, pin, size, claim,
      fun kfit pfit => pinned claim (result kfit pfit)⟩

/-- info: 'Refine.Aggr.FixedParent.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms child

end Refine.Aggr.FixedParent
