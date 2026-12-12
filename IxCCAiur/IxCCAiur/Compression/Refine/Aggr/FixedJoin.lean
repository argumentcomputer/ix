import IxCCAiur.Compression.Refine.Aggr.FixedParent
import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry
import IxCCAiur.Compression.Refine.Range.Assembly
import IxCCAiur.Compression.Refine.Pcs.FriExt
import IxCCAiur.Compression.Refine.ProofDes.Leaves

/-! # Range joins in a fixed aggregation execution

The two recursive claims bind the digests of the statement preimages
used here. The join checks adjacency, the outer endpoints, the batch
address and the sum of the residuals on those preimages.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedJoin

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStarkSource.Transfer
open MultiStarkSource.Aggregate (W)
open Refine.Range (rangeLo rangeHi stmtDigest JoinOk JoinNode)
open Refine.Aggregation
open FixedRangeEntry (Within Statement)
open CompressWrapSpec (ValidU64Bytes glValBytes_of_ltP)
open private aggrParseRange_valid from IxCCAiur.Compression.AggregateSpec
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource
open private pinned from IxCCAiur.Compression.Refine.Aggr.FixedParent

private def helpers := ["Bytes::address_eq", "UInt64::to_field", "Pcs::eg3_add", "Pcs::eg3_eq"]

def check (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

variable {s : Source F} {h t : Heap F} {cs : List (Call F)} {r : SourceValue F}

private theorem move {name : String} {args : List (SourceValue F)}
    (ok : check s = true) (ev : Within s cs name args h r t) (mem : name ∈ helpers) :
    ∃ ds, ObsFn W name args h r t ds := by
  obtain ⟨ds, _, call⟩ := ev
  exact ⟨ds, obs_of_sharedCalls ok (List.mem_append_left _ mem) call⟩

theorem sameAddress {x y : SourceValue F} {a b : DigestBytes}
    (ok : check s = true) (hx : RepAddr h a x) (hy : RepAddr h b y)
    (eq : Within s cs "Bytes::address_eq" [x, y] h (.field 1) t) : a = b ∧ t = h := by
  obtain ⟨_, ob⟩ := move ok eq (by decide +kernel)
  obtain ⟨one, rfl⟩ := address_eq_refines hx hy ob
  refine ⟨(CompressWrapSpec.digestBytesEq_eq_one_iff _ _).mp ?_, rfl⟩
  apply (AggregateSpec.digestBytesEq_zero_or_one _ _).resolve_left
  intro zero
  rw [zero] at one
  exact one_ne_zero (Value.field.inj one)

private theorem sameIndex {x y : U64Bytes} {m : Heap F}
    (ok : check s = true) (hx : ValidU64Bytes x) (hy : ValidU64Bytes y)
    (cx : glLtPBytes x = 1) (cy : glLtPBytes y = 1)
    (a : Within s cs "UInt64::to_field" [u64V x] h r m)
    (b : Within s cs "UInt64::to_field" [u64V y] m r t) :
    glValBytes x = glValBytes y := by
  obtain ⟨_, ax⟩ := move ok a (by decide +kernel)
  obtain ⟨_, ay⟩ := move ok b (by decide +kernel)
  obtain ⟨ex, lx⟩ := glValBytes_of_ltP hx cx
  obtain ⟨ey, ly⟩ := glValBytes_of_ltP hy cy
  apply Refine.Aggregation.natV_inj (a := glValBytes x) (b := glValBytes y) lx ly
  rw [ex, ey]
  exact (ProofDes.to_field_spec hx ax.erase).2.1.symm.trans
    (ProofDes.to_field_spec hy ay.erase).2.1

private theorem sumEq {x y z : ExtGl} {m : Heap F} (ok : check s = true)
    (a : Within s cs "Pcs::eg3_add" [extV x, extV y] h r m)
    (b : Within s cs "Pcs::eg3_eq" [r, extV z] m (.field 1) t) :
    extEq (extAdd x y) z = 1 := by
  obtain ⟨_, add⟩ := move ok a (by decide +kernel)
  obtain ⟨_, eq⟩ := move ok b (by decide +kernel)
  obtain ⟨_, rfl, _⟩ := Pcs.eg3_add_refines add.erase
  obtain ⟨_, e, c⟩ := Pcs.eg3_eq_refines eq.erase
  exact Refine.Aggregation.natV_inj c (by unfold Canon; decide) e.symm

/-- Keep the digest returned by recursion tied to the range parsed from
its preimage, including the end points and residual used by the join. -/
theorem child {ap : AllowedParams} {ad : Digest32Words} {slot d l u e : SourceValue F}
    (kb : ByteArray) (run : FixedRangeEntry.Child s ap ad slot h t (.tuple [d, l, u, e]) cs) :
    ∃ b : ByteList, FixedParent.Child kb ap ad true (stmtDigest b) ∧
      (aggrParseRange b).ok = 1 ∧ RepAddr t (aggrParseRange b).batchDigest d ∧
      l = u64V (aggrParseRange b).lo ∧ u = u64V (aggrParseRange b).hi ∧
      e = extV (aggrParseRange b).residual := by
  obtain ⟨dig, _, _, _, _, canon, ⟨bs, _, he, ok, _, eq, addr⟩,
    k, c, p, pin, size, claim, _, res⟩ := run
  have same := wordsV_inj canon (keyDigest_canon bs) he
  subst dig
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, el, eu, ee⟩ := eq
  exact ⟨ofBytes bs, ⟨k, c, p, pin, size, claim, fun hk hp => pinned claim (res hk hp)⟩,
    ok, addr, el, eu, ee⟩

/-- A join checks the exact decoded statements whose digests bind the
two recursive claims. Child proof sizes and key checks are local to each
recovered claim. -/
theorem result {ap : AllowedParams} {ad od : Digest32Words}
    (kb : ByteArray) (ok : check s = true) (canon : WordsCanon od)
    (run : FixedRangeEntry.Join s ap ad (wordsV od) h r t cs) :
    ∃ j : JoinNode, od = stmtDigest j.outBytes ∧
      FixedParent.Child kb ap ad true (stmtDigest j.leftBytes) ∧
      FixedParent.Child kb ap ad true (stmtDigest j.rightBytes) ∧
      JoinOk j j.leftBytes j.rightBytes := by
  obtain ⟨_, a, b, c, lc, rc, ld, llo, lhi, lr, rd, rlo, rhi, rr, d, lo, hi, residual,
    ab, bc, _, _, left, right, out, m1, m2, m3, m4, m5, m6, m7, m8, m9, mid, low, high, sum,
    eq1, eq2, mi1, mi2, lo1, lo2, hi1, hi2, add, eq⟩ := run
  obtain ⟨lb, hl, lx, la, rfl, rfl, rfl⟩ := child kb left
  obtain ⟨rb, hr, rx, ra, rfl, rfl, rfl⟩ := child kb right
  obtain ⟨bs, _, hashed, ox, _, fields, oa⟩ := out
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at fields
  obtain ⟨rfl, rfl, rfl, rfl⟩ := fields
  have la' := la.mono (ab.trans bc)
  obtain ⟨same, rfl⟩ := sameAddress ok la' (ra.mono bc) eq1
  obtain ⟨sameOut, _⟩ := sameAddress ok oa la' eq2
  obtain ⟨l1, l2, l3, l4⟩ := aggrParseRange_valid (bs := lb) (by simp [lx])
  obtain ⟨r1, r2, r3, r4⟩ := aggrParseRange_valid (bs := rb) (by simp [rx])
  obtain ⟨o1, o2, o3, o4⟩ := aggrParseRange_valid (bs := ofBytes bs) (by simp [ox])
  exact ⟨⟨lb, rb, ofBytes bs⟩, wordsV_inj canon (keyDigest_canon bs) hashed, hl, hr,
    rfl, rfl, lx, rx, ox, same, sameOut, sameIndex ok l2 r1 l4 r3 mi1 mi2,
    sameIndex ok o1 l1 o3 l3 lo1 lo2, sameIndex ok o2 r2 o4 r4 hi1 hi2, sumEq ok add eq⟩

/-- info: 'Refine.Aggr.FixedJoin.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms child

/-- info: 'Refine.Aggr.FixedJoin.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedJoin
