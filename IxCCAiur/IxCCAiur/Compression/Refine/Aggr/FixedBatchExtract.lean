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
open Refine.Aggr.B2M16 (Addr64 RepAddr64 b2m16Addr addr64Word addr64Word_eq addr64Word_lt
  addr64Words16 addr64_eq_of_words16 addr64Word_b2m16Addr_eq_digestWords)
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)

section
open MultiStark.FixedIxvmKey

/-- Unpack the sixteen little-endian `u32` words from the populated table into a 64-byte `Addr64`. -/
def tableDigest (tbl : FlatIxvmTables) : Addr64 :=
  Vector.ofFn fun i : Fin 64 =>
    UInt8.ofNat ((tbl.digestWords.getD (i.val / 4) 0 / 2 ^ (8 * (i.val % 4))) % 256)

/-- The fast 16-word `B2M16` digest used in the source comparison is the exact 64-byte address
required by the fixed batch extraction theorem. -/
theorem tableDigest_eq {kb : ByteArray} {tbl : FlatIxvmTables}
    (ht : FixedChild.tableFor kb = some tbl) :
    tableDigest tbl = b2m16Addr kb.data.toList := by
  have hwords : tbl.digestWords = digestWords (_root_.Address.b2m16Pure kb).hash := by
    unfold FixedChild.tableFor at ht
    cases h : (parseIxvmKey kb).toOption with
    | none => simp [h] at ht
    | some pk =>
      simp [h] at ht
      subst tbl
      rfl
  apply addr64_eq_of_words16
  intro k
  rw [addr64Word_b2m16Addr_eq_digestWords kb k, ← hwords]
  have hlt : tbl.digestWords.getD k.val 0 < 2 ^ 32 := by
    rw [hwords]
    have h0 := addr64Word_lt (b2m16Addr kb.data.toList) k.val
    rwa [addr64Word_b2m16Addr_eq_digestWords kb k] at h0
  rw [addr64Word_eq]
  simp only [addr64Words16, tableDigest, Vector.getElem_ofFn,
    show (4 * k.val) / 4 = k.val by omega, show (4 * k.val) % 4 = 0 by omega,
    show (4 * k.val + 1) / 4 = k.val by omega, show (4 * k.val + 1) % 4 = 1 by omega,
    show (4 * k.val + 2) / 4 = k.val by omega, show (4 * k.val + 2) % 4 = 2 by omega,
    show (4 * k.val + 3) / 4 = k.val by omega, show (4 * k.val + 3) % 4 = 3 by omega,
    UInt8.toNat_ofNat', Nat.mod_mod]
  omega

/-- info: 'Refine.Aggr.FixedBatch.tableDigest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tableDigest_eq

end

/-- Check the controller, batch functions and shared helpers against
the same prepared source, including the populated 64-byte `B2M16` key digest words. -/
def sourceChecks (s : Source F) (expected : Addr64) : Bool :=
  FixedDispatch.check s && FixedDispatch.checkLeaf s && FixedClaims.check s &&
    FixedSource.check s && check s && lengthCheck s && FixedKeyDigest.check s expected

/-- Extract the concrete batch and its traces from a single fixed dispatch.
The parsed batch determines the canonical encoding. The proof still needs
the fixed-table and shard calculations on this batch and the buffer limits
to conclude weak pinned acceptance. -/
theorem extract {s : Source F} {kb : ByteArray} {d : Addr64} {idx : Nat}
    {key dv da ai ad out : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (checks : sourceChecks s (b2m16Addr kb.data.toList) = true)
    (hdv : RepAddr64 h d dv) (index : Canon idx)
    (ob : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV idx, ai, ad] h out h' cs)
    (bound : FieldArgsBounded cs callBound) :
    d = b2m16Addr kb.data.toList ∧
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
  have pin : d = b2m16Addr kb.data.toList := by
    obtain ⟨_, _, _, _, _, _, _, _, assertion, _⟩ := batch
    exact FixedKeyDigest.eq_of_obs dig hdv assertion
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
