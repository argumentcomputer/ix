import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry
import IxCCAiur.Compression.Refine.Aggr.FixedBatch
import IxCCAiur.Compression.Refine.Range.Assembly

/-! # Recovering the public claim of an observed fixed range root

The root collects claims from the preamble's shard headers. A successful
single-claim check and the preamble's count bound fix the claim width
exactly. Its channel, entry index and digest then follow from the last
three reads and the digest assertion.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr.FixedRootClaim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Lenient
open Refine.StarkVerifier
open FixedRangeEntry (Within)
open private transfer from IxCCAiur.Compression.Refine.Aggr.FixedClaims
open private digest_proj from IxCCAiur.Compression.Refine.Aggr.FixedLoader

theorem result {s : Source F} {cs : List (Call F)} {H : ShardHeaderList}
    {verifyIdx : Nat} {od : Digest32Words}
    {headers claims claim digest r : SourceValue F} {m12 m13 m14 m15 m16 m17 m18 t : Heap F}
    (ok : FixedRangeEntry.check s = true)
    (wf : ProofDes.ShardHeaderListWf ProofDes.countBound H)
    (rows : RepShardHeaderList m12 H headers) (idx : Canon verifyIdx) (canon : WordsCanon od)
    (batch : Within s cs "StarkVerifier::batch_claims" [headers] m12 claims m13)
    (onlyOne : Within s cs "Aggregation::aggr_only_claim" [claims] m13 claim m14)
    (len : Within s cs «Lists::length<[Field; 8]>» [claim] m14 (.field 10) m15)
    (channel : Within s cs "Aggregation::aggr_claim_field" [claim, .field 0] m15 (.field 1) m16)
    (entry : Within s cs "Aggregation::aggr_claim_field" [claim, .field 1] m16 (natV verifyIdx) m17)
    (digestCall : Within s cs "Aggregation::aggr_claim_digest" [claim, .field 2] m17 digest m18)
    (compare : Within s cs "Aggregation::aggr_assert_digest" [digest, wordsV od] m18 r t) :
    ∃ c, batchClaims H = .cons c .nil ∧ u64ListLen c = 10 ∧
      aggrClaimField c 0 = 1 ∧ aggrClaimField c 1 = verifyIdx ∧ aggrClaimDigest c 2 = od := by
  obtain ⟨checks, shared⟩ := Bool.and_eq_true_iff.mp ok
  have claimChecks := (Bool.and_eq_true_iff.mp checks).2
  obtain ⟨_, _, batch⟩ := batch
  obtain ⟨_, _, onlyOne⟩ := onlyOne
  obtain ⟨_, _, len⟩ := len
  obtain ⟨_, _, channel⟩ := channel
  obtain ⟨_, _, entry⟩ := entry
  obtain ⟨_, _, digestCall⟩ := digestCall
  obtain ⟨_, _, compare⟩ := compare
  obtain ⟨_, rep⟩ := batch_claims_refines concatClaims_leaf H (repHeaders_of_rep rows)
    (FixedSource.transfer shared (by decide +kernel) batch)
  obtain ⟨rfl, c, eq, hc⟩ := FixedClaims.only_claim rep
    (transfer claimChecks (by decide +kernel) onlyOne)
  have observed := transfer claimChecks (by decide +kernel) len
  rw [len_u64] at observed
  obtain ⟨rfl, hw⟩ := length_refines c.toL hc observed
  obtain ⟨hd, mem, claimMem⟩ := Range.mem_batchClaims H c (by rw [eq]; simp [U64ListList.toL])
  have short : Canon c.toL.length :=
    lt_of_lt_of_le ((wf.2 hd mem).2.2.2.1.2 c claimMem).1 (by decide)
  have width : u64ListLen c = 10 := by
    rw [ProofDes.u64ListLen_eq]
    exact natCast_inj short (by unfold Canon; decide) (by simpa using (Value.field.inj hw).symm)
  obtain ⟨rfl, hch, cch⟩ := claim_field (i := 0) (by unfold Canon; decide) hc
    (transfer claimChecks (by decide +kernel) channel)
  obtain ⟨rfl, hent, cent⟩ := claim_field (i := 1) (by unfold Canon; decide) hc
    (transfer claimChecks (by decide +kernel) entry)
  obtain ⟨rfl, rfl, can⟩ := claim_digest (i := 2) (by unfold Canon; decide) hc
    (transfer claimChecks (by decide +kernel) digestCall)
  obtain ⟨comp, _, _⟩ := digest_proj (transfer claimChecks (by decide +kernel) compare)
  exact ⟨c, eq, width,
    natCast_inj cch (by unfold Canon; decide) (by simpa [natV] using (Value.field.inj hch).symm),
    natCast_inj cent idx (Value.field.inj hent.symm), proj8_wordsV can canon comp⟩

/-- info: 'Refine.Aggr.FixedRootClaim.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedRootClaim
