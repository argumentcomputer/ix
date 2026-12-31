import Ix.Cert.ProgramBridge.Claimed
import IxCCAiur.Compression.Refine.Aggr.FixedRangeExecution

/-! # Fixed aggregation calls from a verified byte node

Keep the call trace and ROM bound when crossing the compiler link. For
inlined helpers, a direct count suffices when the trace is short. Only a
helper exceeding the row cap needs a retained function certificate.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedVerifiedNode

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey PinnedBatch)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink CheckedBatch)
open Refine.EndToEnd.CompiledIxVMAggrExecution
open Refine.EndToEnd.CompiledIxVMAggrExtract
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge

private theorem canon (d : Digest8) : WordsCanon (digest32OfDigest8 d) :=
  ⟨ZMod.val_lt (d 0), ZMod.val_lt (d 1), ZMod.val_lt (d 2), ZMod.val_lt (d 3),
   ZMod.val_lt (d 4), ZMod.val_lt (d 5), ZMod.val_lt (d 6), ZMod.val_lt (d 7)⟩

private theorem words (d : Digest8) :
    IxVM.Refinement.digest8Value d = wordsV (digest32OfDigest8 d) := by
  change Value.tuple [Value.field (d 0), .field (d 1), .field (d 2), .field (d 3),
    .field (d 4), .field (d 5), .field (d 6), .field (d 7)] = _
  simp only [wordsV, digest32OfDigest8, natV, ZMod.natCast_zmod_val]

def frequent (cs : List (Call Fp)) : List String :=
  Refine.retainedNames.filter fun name => decide (callBound < (cs.filter (·.name == name)).length)

theorem frequent_nil {cs : List (Call Fp)} (short : cs.length ≤ callBound) :
    frequent cs = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro f _
  rw [decide_eq_true_eq]
  exact Nat.not_lt.mpr ((List.length_filter_le _ cs).trans short)

private theorem count (name : String) (j : Nat) (cs : List (Call Fp)) :
    (Refine.fieldArgsAt name j cs).length ≤ (cs.filter (·.name == name)).length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    unfold Refine.fieldArgsAt at *
    rw [List.filter_cons, List.filterMap_cons]
    by_cases h : c.name = name
    · simp only [h, beq_self_eq_true, ite_true]
      split <;> simp only [List.length_cons] <;> omega
    · simpa only [beq_iff_eq, h, ite_false] using ih

variable {s : Generic.Source Fp} {kb : ByteArray} {tbl : FlatIxvmTables}
    {idx : Nat} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {l : Log ByteAns} {vkA : ByteArray} {n : ByteNode}

/-- Recover the execution and its actual public digests without assuming
a local trace, a shape, or a list of children. The ROM is the compiler's
memo table. Oracle sampling is a separate check on the recovered calls. -/
theorem extract (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink s "MultiStark::ix_aggr" kA sysA TA idx)
    (code : FixedRangeExecution.check s = true)
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true) (table : FixedChild.tableFor kb = some tbl)
    (klen : kb.size < 2 ^ 40)
    (verified : VerifiedNode idx l n hvA hvV) :
    ∃ ad od r t cs, BoundClaim idx n ad od ∧
      ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
      (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (link.cert.compiled.traceROM rom) cs) ∧
      (retainedOkB (frequent cs) link.cert = true →
       FixedParent.Execution s kb tbl ad od [] r t cs ∧
       (FixedSamples.check cs = true → FixedRangeExecution.Observed s kb tbl ad od r t cs)) := by
  obtain ⟨a, b, batch⟩ := checkedBatch_of_verified hdec hchk hs verified
  obtain ⟨G, d, acc⟩ := batch.accepted
  have roundTrip := VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec batch.wire)
    batch.template
  obtain ⟨msg, rows, heights, two, budget, claims⟩ := factsOf_accepted batch.system
    batch.fixedRoot roundTrip (Stark.System.admissible_sound batch.admissible).1 acc batch.policy
  obtain ⟨r, t, cs, run, rom, bound⟩ := consumerOf_fieldPlainBase_claimed_obs link
    batch.statement msg rows heights two budget (claims _ _ batch.claims)
  rw [tupleArgs_digestPair, words, words] at run
  refine ⟨_, _, r, t, cs, ⟨a, b, batch.claims, rfl, rfl⟩, run, rom, ?_⟩
  intro retained
  suffices execution : FixedParent.Execution s kb tbl (digest32OfDigest8 a) (digest32OfDigest8 b)
      [] r t cs from ⟨execution, FixedRangeExecution.of_replay code execution⟩
  refine ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp code).1).1, checks, valid, table,
      klen, canon a, canon b, run, ?_⟩
  intro name hn j
  by_cases short : (cs.filter (·.name == name)).length ≤ callBound
  · exact (List.dedup_sublist _).length_le.trans ((count name j cs).trans short)
  have eq : Refine.fieldArgsAt name j cs = SourceSemantics.fieldArgsAt name j cs := by
    unfold Refine.fieldArgsAt SourceSemantics.fieldArgsAt
    congr 1
    funext c
    split_ifs
    · cases c.args[j]? with
      | none => rfl
      | some v => cases v <;> rfl
    · rfl
  rw [eq]
  exact fieldArgsBounded_of_retainedOkB retained bound name
    (List.mem_filter.mpr ⟨hn, decide_eq_true (Nat.lt_of_not_le short)⟩) j

/-- info: 'Refine.Aggr.FixedVerifiedNode.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract

end Refine.Aggr.FixedVerifiedNode
