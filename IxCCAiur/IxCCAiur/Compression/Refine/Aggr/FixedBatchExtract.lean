import Ix.Cert.Aggr.FixedIxvmKey
import IxCCAiur.Compression.WireBridge.RecursionEntry
import IxCCAiur.Compression.Refine.Aggr.FixedBatch
import IxCCAiur.Compression.Refine.Aggr.FixedBatchBytes
import IxCCAiur.Compression.Refine.Aggr.FixedKeyDigest

/-! # Recovering a fixed leaf batch from one controller observation -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedBatch

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure WireBridge Refine.Lenient Refine.StarkVerifier
open AggregatePure
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)

section
open MultiStark.FixedIxvmKey

/-- Read the eight packed digest words from the populated table. -/
def tableDigest (tbl : FlatIxvmTables) : Digest32Words :=
  let w := fun n => tbl.digestWords.getD n 0
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7⟩

/-- The fast digest used in the source comparison is the exact digest
required by the fixed batch extraction theorem. -/
theorem tableDigest_eq {kb : ByteArray} {tbl : FlatIxvmTables}
    (ht : FixedChild.tableFor kb = some tbl) (bound : kb.size < 2 ^ 64) :
    tableDigest tbl = keyDigest kb.data.toList := by
  have hwords : tbl.digestWords = digestWords (Address.blake3Pure kb).hash := by
    unfold FixedChild.tableFor at ht
    cases h : (parseIxvmKey kb).toOption with
    | none => simp [h] at ht
    | some pk =>
      simp [h] at ht
      subst tbl
      rfl
  have small (i : Fin 8) : Refine.Canon (tbl.digestWords.getD i.val 0) := by
    rw [hwords]
    exact (Ix.Cert.Aggr.digestWords_size_and_bound _).2 i
  have same (i : Fin 8) :
      (tbl.digestWords.getD i.val 0 : Ix.Cert.MultiStark.Fp) =
        digest8OfWords (keyDigest kb.data.toList) i := by
    rw [hwords, Ix.Cert.Aggr.digestWords_eq_packDigest8, packDigest8_blake3Pure_eq kb bound]
    rfl
  refine wordsV_inj ?_ (keyDigest_canon _) ?_
  · exact ⟨small 0, small 1, small 2, small 3, small 4, small 5, small 6, small 7⟩
  · simp only [wordsV, Refine.natV, Value.tuple.injEq, List.cons.injEq,
      Value.field.injEq, and_true]
    exact ⟨same 0, same 1, same 2, same 3, same 4, same 5, same 6, same 7⟩

/-- info: 'Refine.Aggr.FixedBatch.tableDigest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tableDigest_eq

end

/-- Check the controller, batch functions and shared helpers against
the same prepared source, including the populated key digest words. -/
def sourceChecks (s : Source F) (expected : Digest32Words) : Bool :=
  FixedDispatch.check s && FixedDispatch.checkLeaf s && FixedClaims.check s &&
    FixedSource.check s && check s && lengthCheck s && FixedKeyDigest.check s expected

/-- Extract the concrete batch and its traces from a single fixed dispatch.
The parsed batch determines the canonical encoding. The proof still needs
the fixed-table and shard calculations on this batch and the buffer limits
to conclude weak pinned acceptance. -/
theorem extract {s : Source F} {kb : ByteArray} {d : Digest32Words} {idx : Nat}
    {key da ai ad out : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (checks : sourceChecks s (keyDigest kb.data.toList) = true)
    (canon : WordsCanon d) (index : Canon idx)
    (ob : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, wordsV d, da, natV idx, ai, ad] h out h' cs)
    (bound : FieldArgsBounded cs callBound) :
    d = keyDigest kb.data.toList ∧
    ∃ (cb : ByteArray) (B : BatchProof) (c : U64List) (m t : Heap F) (vc : List (Call F)),
      ReadFacts cb B ∧ checkClaim idx cb = true ∧
      CompressWrapPure.batchClaims B.headers = .cons c .nil ∧
      out = wordsV (aggrClaimDigest c 2) ∧ WordsCanon (aggrClaimDigest c 2) ∧
      Steps s B m t vc ∧ vc ⊆ cs ∧ FieldArgsBounded vc callBound ∧
      (FixedChild.checkKey kb = true → (readSystem (ofBytes kb.data.toList)).ok = 1 →
        Calculations kb B →
        (encoded B).size = ProofDes.szBatch 1 B ∧
        (∃ (r : SourceValue F) (i : F) (a : Heap F) (bs : List (Call F)),
          ObsFn s.world "FixedIxvmKey::verify_batch_at_fixed"
            [.field i, .field ((encoded B).size : F), r] a (.field 1) t bs ∧ bs ⊆ cs) ∧
        (∀ tbl, FixedChild.tableFor kb = some tbl → TableFacts tbl B →
          kb.size < 2 ^ 40 → ProofDes.szBatch 1 B < 2 ^ 40 →
          verifyBatchBytesPinnedWeak kb cb (encoded B) = true)) := by
  simp only [sourceChecks, Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨⟨⟨code, readers⟩, claims⟩, shared⟩, checked⟩, lengths⟩, dig⟩ := checks
  obtain ⟨cb, c, r, z, child, size, ok, one, width, digest, can, read, row, _, sub, batch⟩ :=
    FixedDispatch.leaf code readers claims index ob bound
  have pin : d = keyDigest kb.data.toList := by
    obtain ⟨_, _, _, _, _, _, _, _, assertion, _⟩ := batch
    exact FixedKeyDigest.eq_of_obs dig canon assertion
  obtain ⟨B, bv, found, m, t, vc, sc, wf, rep, verify, fields, incl, cmp, _, _, rows, _, loc⟩ :=
    entry checked shared batch
  obtain ⟨_, headers, pos, cap, count, pairs, steps⟩ := body checked shared lengths rep wf verify
  obtain ⟨rfl, same, single, _⟩ := same_claims shared cmp rows headers row one width
  have facts : ReadFacts cb B := ⟨size, ⟨c, one, width⟩, wf, read, pos, cap, count, pairs, same⟩
  refine ⟨pin, cb, B, c, m, _, vc, facts, ok, single, digest, can, steps,
    fun _ hx => sub (incl hx), fields, ?_⟩
  intro keyOk system evaluated
  have enc := (canonical keyOk system facts evaluated).1
  have n := canonical_size enc
  obtain ⟨a, i, bs, atFixed, incl'⟩ := loc
  refine ⟨n, ⟨r, i, a, bs, (canonical_call enc atFixed).1, fun _ hx => sub (incl' hx)⟩, ?_⟩
  intro tbl table charges klen plen
  exact pinned keyOk system facts evaluated table charges klen (by rw [n]; exact plen)

/-- info: 'Refine.Aggr.FixedBatch.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract

end Refine.Aggr.FixedBatch
