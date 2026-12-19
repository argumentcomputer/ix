import IxCCAiur.Compression.Refine.Aggr.FixedAssembly
import IxCCAiur.Compression.Refine.Aggr.FixedRangeExecution

/-! # Reconstructing a batch tree from linked range observations

The links identify children only by their public digests. First recover
interval order from the leaves up. Then the root's header bound travels
down both branches, allowing each leaf to discharge its interval check.
The collision event is restricted to the bytes in this tree and root.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedRangeTree

open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Range

/-- The recursive witnesses still have to be supplied. No leaf proof
list or accepted batch is an input. -/
inductive Linked (kb : ByteArray) (tbl : FlatIxvmTables) (ap : AllowedParams)
    (ad : Digest32Words) : ByteList → List ByteList → Prop
  | leaf {out pb pre} (vk : ap.ixvmVkDigest = keyDigest kb.data.toList)
      (obs : FixedRangeLeaf.Evidence kb tbl ap.ixvmVkDigest (stmtDigest out) out pb pre) :
      Linked kb tbl ap ad out [ofBytes kb.data.toList, pb, out]
  | join {j : JoinNode} {l r ls rs}
      (left : FixedParent.Child kb ap ad true (stmtDigest j.leftBytes))
      (right : FixedParent.Child kb ap ad true (stmtDigest j.rightBytes))
      (obs : JoinOk j l r)
      (lt : Linked kb tbl ap ad l ls) (rt : Linked kb tbl ap ad r rs) :
      Linked kb tbl ap ad j.outBytes (j.leftBytes :: j.rightBytes :: j.outBytes :: (ls ++ rs))

variable {kb : ByteArray} {tbl : FlatIxvmTables} {ap : AllowedParams} {ad od : Digest32Words}
    {out : ByteList} {bytes xs : List ByteList}

theorem reconstruct (linked : Linked kb tbl ap ad out bytes)
    (nc : ¬ Collision xs) (sub : bytes ⊆ xs) :
    out ∈ xs ∧ rangeLo (aggrParseRange out) ≤ rangeHi (aggrParseRange out) ∧
    ∀ {pb : ByteList} {pre : Preamble}, pb ∈ xs →
      bytesToAddr pb = (aggrParseRange out).batchDigest →
      readPreambleLax 1 pb = some pre → FixedRangeChallenge.Inputs tbl pre →
      rangeHi (aggrParseRange out) ≤ 65536 →
      ∃ t : RangeTree, t.outBytes = out ∧ t.hashed = bytes ∧ t.Accepted ap.ixvmVkDigest := by
  induction linked with
  | @leaf out pb pre _ obs =>
    obtain ⟨_, _, addr, read, le, check⟩ := obs
    refine ⟨sub (by simp), le, ?_⟩
    intro actual p member digest decoded data cap
    have eq := eq_of_noCollision nc (sub (show pb ∈ _ by simp)) member
      (bytesToAddr_hash (addr.trans digest.symm))
    subst actual
    have same := Option.some.inj (read.symm.trans decoded)
    subst p
    obtain ⟨proofs, ok⟩ := check data cap
    exact ⟨.leaf ⟨ofBytes kb.data.toList, pb, out, pre, proofs⟩, rfl, rfl, ok⟩
  | @join j l r ls rs _ _ obs _ _ ihl ihr =>
    obtain ⟨hl, lel, buildL⟩ := ihl (fun _ hx => sub (by simp [hx]))
    obtain ⟨hr, ler, buildR⟩ := ihr (fun _ hx => sub (by simp [hx]))
    have el := eq_of_noCollision nc (sub (show j.leftBytes ∈ _ by simp)) hl (stmtDigest_hash obs.llink)
    have er := eq_of_noCollision nc (sub (show j.rightBytes ∈ _ by simp)) hr (stmtDigest_hash obs.rlink)
    subst l
    subst r
    have middle := obs.adj.le.trans ler
    refine ⟨sub (by simp), ?_, ?_⟩
    · rw [obs.lo, obs.hi]
      exact lel.trans middle
    intro pb pre member digest read inputs bound
    rw [obs.hi] at bound
    have addr := digest.trans obs.sameOut
    obtain ⟨lt, lo, lh, lok⟩ := buildL member addr read inputs (middle.trans bound)
    obtain ⟨rt, ro, rh, rok⟩ := buildR member (addr.trans obs.same) read inputs bound
    refine ⟨.join j lt rt, rfl, ?_, ?_, lok, rok⟩
    · simp only [RangeTree.hashed, lh, rh]
    · rw [lo, ro]
      exact obs

/-- A leaf observation provides the base case without presupposing an
accepted proof list. -/
theorem leaf (observed : FixedRangeExecution.Result kb tbl ap ad od 10) :
    ∃ out bytes, od = stmtDigest out ∧ Linked kb tbl ap ad out bytes := by
  obtain ⟨key, out, pb, pre, ev⟩ := observed
  have eq := ev.1
  subst od
  exact ⟨_, _, rfl, .leaf key ev⟩

/-- Reconcile a join with two linked child observations by digest alone. -/
theorem join (observed : FixedRangeExecution.Result kb tbl ap ad od 11)
    : ∃ j : JoinNode, od = stmtDigest j.outBytes ∧
      FixedParent.Child kb ap ad true (stmtDigest j.leftBytes) ∧
      FixedParent.Child kb ap ad true (stmtDigest j.rightBytes) ∧
      ∀ {l r ls rs}, stmtDigest j.leftBytes = stmtDigest l → stmtDigest j.rightBytes = stmtDigest r →
        Linked kb tbl ap ad l ls → Linked kb tbl ap ad r rs →
        Linked kb tbl ap ad j.outBytes (j.leftBytes :: j.rightBytes :: j.outBytes :: (ls ++ rs)) := by
  obtain ⟨j, eq, left, right, ok⟩ := observed
  refine ⟨j, eq, left, right, ?_⟩
  intro l r ls rs hl hr lt rt
  have linked : JoinOk j l r := { ok with llink := hl, rlink := hr }
  exact .join left right linked lt rt

/-- Discharge all leaf checks using the root. A collision, if present,
has to occur among the statement, key and preamble bytes recovered here. -/
theorem result (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1) (klen : kb.size < 2 ^ 40)
    (observed : FixedRangeExecution.Result kb tbl ap ad od 12)
    : ∃ (bs : ByteList) (p : List UInt8) (pre : Preamble),
      FixedParent.Child kb ap ad true (stmtDigest bs) ∧
      bytesToAddr (ofBytes p) = (aggrParseRange bs).batchDigest ∧
      readPreambleLax 1 (ofBytes p) = some pre ∧
      FixedRangeRoot.Verified kb tbl ap od (aggrParseRange bs) pre ∧
      ∀ {out bytes}, stmtDigest bs = stmtDigest out → Linked kb tbl ap ad out bytes →
        Collision (bs :: ofBytes kb.data.toList :: ofBytes p :: bytes) ∨
          FixedParent.Child kb ap ad false od := by
  obtain ⟨bs, p, pre, key, _, child, _, addr, read, root⟩ := observed
  refine ⟨bs, p, pre, child, addr, read, root, ?_⟩
  intro out bytes link tree
  let xs := bs :: ofBytes kb.data.toList :: ofBytes p :: bytes
  by_cases bad : Collision xs
  · exact .inl bad
  obtain ⟨mem, _, build⟩ := reconstruct tree bad (fun _ hx => by simp [xs, hx])
  have eq := eq_of_noCollision bad (by simp [xs]) mem (stmtDigest_hash link)
  subst out
  obtain ⟨t, top, hashed, ok⟩ := build (by simp [xs]) addr read root.inputs
    (root.hi.le.trans root.policy.count)
  simpa only [FixedAssembly.hashed, hashed] using FixedAssembly.result (ad := ad)
    valid table hk klen key read addr root (congrArg stmtDigest top.symm) ok

/-- info: 'Refine.Aggr.FixedRangeTree.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf
/-- info: 'Refine.Aggr.FixedRangeTree.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms join
/-- info: 'Refine.Aggr.FixedRangeTree.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result
/-- info: 'Refine.Aggr.FixedRangeTree.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reconstruct

end Refine.Aggr.FixedRangeTree
