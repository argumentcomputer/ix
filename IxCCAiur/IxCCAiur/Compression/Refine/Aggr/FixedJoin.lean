import IxCCAiur.Compression.Refine.Aggr.FixedParent
import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry
import IxCCAiur.Compression.Refine.Range.Assembly64
import IxCCAiur.Compression.Refine.Pcs.FriExt
import IxCCAiur.Compression.Refine.ProofDes.Leaves

/-! # Range joins in a fixed 64-byte `B2M16` aggregation execution

The two recursive claims bind the digests of the statement preimages
used here. The join checks adjacency, the outer endpoints, the 64-byte
batch address (`B2M16::address64_eq`), and the sum of the residuals on
those preimages. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedJoin

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStarkSource.Transfer
open MultiStarkSource.Aggregate (W)
open Refine.Range (rangeLo64 rangeHi64 JoinOk64 JoinNode)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 AllowedParams64 b2m16KeyDigest b2m16KeyDigest_canon
  b2m16StmtDigest b2m16KeyDigest_ofBytes parseRange64 parseRange64_valid address64_eq_refines)
open FixedRangeEntry (Within Statement)
open CompressWrapSpec (ValidU64Bytes glValBytes_of_ltP)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers := ["B2M16::address64_eq", "UInt64::to_field", "Pcs::eg3_add", "Pcs::eg3_eq"]

def check (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

variable {s : Source F} {h t : Heap F} {cs : List (Call F)} {r : SourceValue F}

private theorem move {name : String} {args : List (SourceValue F)}
    (ok : check s = true) (ev : Within s cs name args h r t) (mem : name ∈ helpers) :
    ∃ ds, ObsFn W name args h r t ds := by
  obtain ⟨ds, _, call⟩ := ev
  exact ⟨ds, obs_of_sharedCalls ok (List.mem_append_left _ mem) call⟩

theorem sameAddress {x y : SourceValue F} {a b : Addr64}
    (ok : check s = true) (hx : RepAddr64 h a x) (hy : RepAddr64 h b y)
    (eq : Within s cs "B2M16::address64_eq" [x, y] h (.field 1) t) : a = b ∧ t = h := by
  obtain ⟨_, ob⟩ := move ok eq (by decide +kernel)
  obtain ⟨one, rfl⟩ := address64_eq_refines hx hy ob
  refine ⟨?_, rfl⟩
  by_contra hne
  simp [hne] at one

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
  have heq := (ProofDes.to_field_spec hx ax.erase).2.1.symm.trans
    (ProofDes.to_field_spec hy ay.erase).2.1
  rw [← ex, ← ey] at heq
  exact natCast_inj lx ly (Value.field.inj heq)

private theorem sumEq {x y z : ExtGl} {m : Heap F} (ok : check s = true)
    (a : Within s cs "Pcs::eg3_add" [extV x, extV y] h r m)
    (b : Within s cs "Pcs::eg3_eq" [r, extV z] m (.field 1) t) :
    extEq (extAdd x y) z = 1 := by
  obtain ⟨_, add⟩ := move ok a (by decide +kernel)
  obtain ⟨_, eq⟩ := move ok b (by decide +kernel)
  obtain ⟨_, rfl, _⟩ := Pcs.eg3_add_refines add.erase
  obtain ⟨_, e, c⟩ := Pcs.eg3_eq_refines eq.erase
  exact natCast_inj c (by unfold Canon; decide) (Value.field.inj e.symm)

/-- Keep the digest returned by recursion tied to the range parsed from
its preimage, including the end points and residual used by the join. -/
theorem child {ap : AllowedParams64} {ad : Digest32Words} {slot d l u e : SourceValue F}
    (kb : ByteArray) (run : FixedRangeEntry.Child s ap ad slot h t (.tuple [d, l, u, e]) cs) :
    ∃ b : ByteList, FixedParent.Child kb ap ad true (b2m16StmtDigest b) ∧
      (parseRange64 b).ok = 1 ∧ RepAddr64 t (parseRange64 b).batchDigest d ∧
      l = u64V (parseRange64 b).lo ∧ u = u64V (parseRange64 b).hi ∧
      e = extV (parseRange64 b).residual := by
  obtain ⟨dig, _, _, _, _, _, _, canon, ⟨bs, _, he, ok, _, eq, addr⟩,
    k, c, p, pin, size, claim, res⟩ := run
  have same := wordsV_inj canon (b2m16KeyDigest_canon bs) he
  subst dig
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, el, eu, ee⟩ := eq
  exact ⟨ofBytes bs, ⟨k, c, p, pin, size, by rwa [b2m16KeyDigest_ofBytes], res⟩, ok, addr, el, eu, ee⟩

/-- A join checks the exact decoded statements whose digests bind the
two recursive claims. Child proof sizes and key checks are local to each
recovered claim. -/
theorem result {ap : AllowedParams64} {ad od : Digest32Words}
    (kb : ByteArray) (ok : check s = true) (canon : WordsCanon od)
    (run : FixedRangeEntry.Join s ap ad (wordsV od) h r t cs) :
    ∃ j : JoinNode, od = b2m16StmtDigest j.outBytes ∧
      FixedParent.Child kb ap ad true (b2m16StmtDigest j.leftBytes) ∧
      FixedParent.Child kb ap ad true (b2m16StmtDigest j.rightBytes) ∧
      JoinOk64 j j.leftBytes j.rightBytes := by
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
  obtain ⟨l1, l2, l3, l4⟩ := parseRange64_valid lx
  obtain ⟨r1, r2, r3, r4⟩ := parseRange64_valid rx
  obtain ⟨o1, o2, o3, o4⟩ := parseRange64_valid ox
  exact ⟨⟨lb, rb, ofBytes bs⟩, by
    simpa only [b2m16KeyDigest_ofBytes] using wordsV_inj canon (b2m16KeyDigest_canon bs) hashed,
    hl, hr, rfl, rfl, lx, rx, ox, same, sameOut, sameIndex ok l2 r1 l4 r3 mi1 mi2,
    sameIndex ok o1 l1 o3 l3 lo1 lo2, sameIndex ok o2 r2 o4 r4 hi1 hi2, sumEq ok add eq⟩

/-- info: 'Refine.Aggr.FixedJoin.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms child

/-- info: 'Refine.Aggr.FixedJoin.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedJoin
