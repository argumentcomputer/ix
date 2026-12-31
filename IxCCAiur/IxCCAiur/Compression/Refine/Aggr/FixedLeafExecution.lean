import IxCCAiur.Compression.Refine.Aggr.FixedShardBridge
import IxCCAiur.Compression.Refine.Aggr.FixedAcceptance
import IxCCAiur.Compression.Refine.Aggr.FixedOodLoop
import IxCCAiur.Compression.Refine.Aggr.FixedLogup
import IxCCAiur.Compression.Refine.Aggr.FixedComp

/-! # Pinned verification from the fixed child dispatch

Connect the observed out-of-domain loop to the decoded key. The fixed
program checks are independent of the proof, the heap and the call trace.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Lenient
open Refine.Aggr.B2M16 (Addr64 RepAddr64 b2m16Addr)
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)

open Refine.StarkVerifier
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Cryptix.CertiFRI.P3.ByteLinkPinned (pinnedBatchOf)

def oodChecks (s : Source F) (tbl : FlatIxvmTables) (C : SysCircuitList) : Bool :=
  FixedOodLoop.check s && FixedMeta.check s tbl C && FixedRoots.checkCircuits s tbl C &&
  FixedComp.check s && FixedLogup.check s

def programChecks (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables) : Bool :=
  let S := FixedChild.sys kb
  FixedExecution.programChecks s kb tbl && FixedShard.check s tbl S && oodChecks s tbl S.circuits

theorem ood {s : Source F} {tbl : FlatIxvmTables} {S : SysKey}
    (checks : oodChecks s tbl S.circuits = true) : FixedShard.Ood s S := by
  simp only [oodChecks, Bool.and_eq_true, and_assoc] at checks
  obtain ⟨loop, metadata, indices, composition, logup⟩ := checks
  have nodes : FixedNode.checkCircuits s tbl S.circuits = true :=
    (Bool.and_eq_true_iff.mp metadata).1
  have steps : FixedComp.Steps s := by
    intro base start fuel lcount k ns ctx alpha inj bv gv h vm vmn vp vpn vs2 vs2n vpub vf vl vt
    exact FixedLogup.result logup
  apply FixedOodLoop.result loop metadata
  intro h t cs i c row member hit wf ctx lch fch accp naccp alpha inorm
    vm vmn vp vpn vs2 vs2n vpub vf vl vt r hc hfch halpha ob
  exact FixedComp.result composition steps (FixedNode.facts nodes member hit)
    (FixedRoots.facts indices member hit) wf hc hfch halpha ob

/-- Extract the parsed batch and the matching public claim from a fixed
leaf. Under the sampler and serialization bounds the same batch passes
the weak pinned verifier. -/
theorem extract {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {d : Addr64} {idx : Nat} {key dv da ai ad out : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (checks : programChecks s kb tbl = true) (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h d dv) (index : Canon idx)
    (ob : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV idx, ai, ad] h out h' cs)
    (bound : FieldArgsBounded cs callBound) :
    d = b2m16Addr kb.data.toList ∧
    ∃ (cb : ByteArray) (B : BatchProof) (c : U64List) (m t : Heap F) (vc : List (Call F)),
      FixedBatch.ReadFacts cb B ∧ checkClaim idx cb = true ∧
      CompressWrapPure.batchClaims B.headers = .cons c .nil ∧
      out = wordsV (aggrClaimDigest c 2) ∧ WordsCanon (aggrClaimDigest c 2) ∧
      FixedBatch.Steps s B m t vc ∧ vc ⊆ cs ∧ FieldArgsBounded vc callBound ∧
      FixedBatch.TableFacts tbl B ∧
      rowBudgetOk (FixedChild.sys kb) B.headers = 1 ∧
      (SampleBound 64 vc →
       (FixedBatch.encoded B).size = ProofDes.szBatch 1 B ∧
       (ProofDes.szBatch 1 B < 2 ^ 40 →
         FixedChild.accepts kb cb (FixedBatch.encoded B) = true ∧
         verifyBatchBytesPinnedWeak kb cb (FixedBatch.encoded B) = true ∧
         ∃ digest : Digest8, ClaimsFor8 idx digest cb ∧ out = wordsV (digest32OfDigest8 digest) ∧
           batchClaimsFp (pinnedBatchOf (FixedBatch.encoded B)).batch.preamble = [claimFp8 idx digest])) := by
  unfold programChecks at checks
  simp only [Bool.and_eq_true] at checks
  obtain ⟨⟨batch, shard⟩, evaluations⟩ := checks
  obtain ⟨pin, cb, B, c, m, t, vc, read, claim, same, eq, words, steps, sub, fields, facts, row, -⟩ :=
    FixedExecution.extract batch valid table klen hdv index ob bound
  refine ⟨pin, cb, B, c, m, t, vc, read, claim, same, eq, words, steps, sub, fields, facts, row, ?_⟩
  intro samples
  have leaf : FixedShardLoop.Leaf s kb B vc :=
    shards batch shard valid table read facts fields samples steps (ood evaluations)
  obtain ⟨size, finish⟩ := acceptance batch valid table klen read facts fields steps row samples leaf
  refine ⟨size, fun small => ?_⟩
  have accepted := finish small
  exact ⟨accepted, FixedChild.pinnedWeak_of_accepts valid accepted, output read claim same eq accepted⟩

/-- info: 'Refine.Aggr.FixedVerifier.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (decodeKey encodeKey)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.Aggr.Recursion (familyGate)
open Ix.Cert.Aggr.MultiStarkAggrPcd (familyGateWeak)
open Refine.EndToEnd.CompiledIxVMFixedGate (LeafClaim gates_of_imported)

/-- A fixed dispatch at an imported key supplies the weak family gate.
The strong gate uses the quotient-domain check on this proof or its
sufficient degree bound. The parent still has to supply the dispatch. -/
theorem gates {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {d : Addr64} {idx : Nat} {key dv da ai ad out : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (checks : programChecks s kb tbl = true) (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h d dv) (index : Canon idx)
    (ob : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV idx, ai, ad] h out h' cs)
    (bound : FieldArgsBounded cs callBound)
    (sample : SampleBound 64 cs)
    {P : Profile} {T : FixedTrace Goldilocks} {balance plain : Bool}
    (checked : P.keyChecksPinnedImported .binary kb T balance plain = true) :
    d = b2m16Addr kb.data.toList ∧
    ∃ (cb : ByteArray) (B : BatchProof),
      FixedBatch.ReadFacts cb B ∧ (FixedBatch.encoded B).size = ProofDes.szBatch 1 B ∧
      (ProofDes.szBatch 1 B < 2 ^ 40 →
        let pb := FixedBatch.encoded B
        (∃ digest : Digest8, ClaimsFor8 idx digest cb ∧ out = wordsV (digest32OfDigest8 digest) ∧
          batchClaimsFp (pinnedBatchOf pb).batch.preamble = [claimFp8 idx digest]) ∧
        ∃ k, decodeKey kb = some k ∧ kb = encodeKey k ∧ LeafClaim idx cb pb ∧
          batchPolicyOk k (proofMessagesBytes pb) pb = true ∧
          familyGateWeak (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true ∧
          (WireBridge.batchQuotientDomainOk k pb = true ∨ batchLogDegLeB 23 pb = true →
            familyGate (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true)) := by
  obtain ⟨pin, cb, B, _, _, _, _, read, claim, _, _, _, _, sub, _, _, _, finish⟩ :=
    extract checks valid table klen hdv index ob bound
  obtain ⟨size, accepted⟩ := finish (sample.mono fun _ h => sub h)
  refine ⟨pin, cb, B, read, size, fun small => ?_⟩
  obtain ⟨acc, _, returned⟩ := accepted small
  exact ⟨returned, gates_of_imported valid acc claim checked⟩

/-- info: 'Refine.Aggr.FixedVerifier.gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gates

end Refine.Aggr.FixedVerifier
