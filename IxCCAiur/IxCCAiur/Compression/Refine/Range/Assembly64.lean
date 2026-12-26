import IxCCAiur.Compression.Refine.Range.Assembly
import IxCCAiur.Compression.Refine.Aggr.B2M16Types

/-! # 64-byte `B2M16` range tree assembly (`Refine.Range.Assembly64`)

Additive 64-byte `B2M16` counterpart to `Refine.Range.Assembly` (leaving the legacy 32-byte
`Assembly` and `MirrorAssembly` intact). Uses `Addr64`, `b2m16BytesToAddr`, `b2m16StmtDigest`,
`b2m16Prefix32Bytes`, and `parseRange64` from `Refine.Aggr.B2M16`. -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire CompressWrapPure AggregatePure RecursionEntryPure
open Refine.ProofDes (ShardProofListWf BatchProofWf countBound)
open Refine.Aggr.B2M16 (Addr64 b2m16BytesToAddr b2m16Prefix32Bytes b2m16StmtDigest
  b2m16Prefix32Bytes_of_bytesToAddr_eq ParseRangeOut64 parseRange64)

/-! ## 64-byte `B2M16` prefix collisions and hashes -/

/-- **A `B2M16` 32-byte prefix collision among `xs`**: two different byte strings of `xs`
whose 64-byte `B2M16` digests share the same 32-byte LE prefix (`b2m16Prefix32Bytes`).
Both `b2m16StmtDigest` equality and full 64-byte `b2m16BytesToAddr` equality imply
`b2m16Prefix32Bytes` equality. -/
def Collision64 (xs : List ByteList) : Prop :=
  ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ b2m16Prefix32Bytes a = b2m16Prefix32Bytes b

theorem b2m16StmtDigest_hash {a b : ByteList} (h : b2m16StmtDigest a = b2m16StmtDigest b) :
    b2m16Prefix32Bytes a = b2m16Prefix32Bytes b :=
  packDigest_inj h

theorem b2m16BytesToAddr_hash {a b : ByteList} (h : b2m16BytesToAddr a = b2m16BytesToAddr b) :
    b2m16Prefix32Bytes a = b2m16Prefix32Bytes b :=
  b2m16Prefix32Bytes_of_bytesToAddr_eq h

/-- Without a `Collision64` among `xs`, two of its byte strings with equal `B2M16` prefix are equal. -/
theorem eq_of_noCollision64 {xs : List ByteList} (nc : ¬ Collision64 xs) {a b : ByteList}
    (ha : a ∈ xs) (hb : b ∈ xs) (h : b2m16Prefix32Bytes a = b2m16Prefix32Bytes b) : a = b := by
  by_contra hne
  exact nc ⟨a, ha, b, hb, hne, h⟩

/-- The start of a 64-byte range statement's shard range. -/
def rangeLo64 (st : ParseRangeOut64) : Nat := glValBytes st.lo

/-- The end of a 64-byte range statement's shard range. -/
def rangeHi64 (st : ParseRangeOut64) : Nat := glValBytes st.hi

/-! ## 64-byte `B2M16` range node checks -/

/-- The checks of a 64-byte `B2M16` range leaf (`Aggregation::aggr_range_leaf`). -/
structure LeafOk64 (dV : Addr64) (n : LeafNode) : Prop where
  key : b2m16BytesToAddr n.keyBytes = dV
  sys : (readSystem n.keyBytes).ok = 1
  stmt : (parseRange64 n.outBytes).ok = 1
  addr : b2m16BytesToAddr n.preambleBytes = (parseRange64 n.outBytes).batchDigest
  pre : readPreambleLax (readSystem n.keyBytes).val.params.pinning n.preambleBytes = some n.preamble
  bch : (bchOf (readSystem n.keyBytes).val n.preamble).ok = 1
  le : rangeLo64 (parseRange64 n.outBytes) ≤ rangeHi64 (parseRange64 n.outBytes)
  run : (rangeRun (readSystem n.keyBytes).val n.preamble (rangeLo64 (parseRange64 n.outBytes))
    (rangeHi64 (parseRange64 n.outBytes) - rangeLo64 (parseRange64 n.outBytes)) n.proofs
    extZero).ok = 1
  residual : extEq (rangeRun (readSystem n.keyBytes).val n.preamble
    (rangeLo64 (parseRange64 n.outBytes))
    (rangeHi64 (parseRange64 n.outBytes) - rangeLo64 (parseRange64 n.outBytes)) n.proofs
    extZero).residual (parseRange64 n.outBytes).residual = 1
  wf : ShardProofListWf countBound n.proofs

/-- The checks of a 64-byte `B2M16` range join (`Aggregation::aggr_range_join`). -/
structure JoinOk64 (j : JoinNode) (lb rb : ByteList) : Prop where
  llink : b2m16StmtDigest j.leftBytes = b2m16StmtDigest lb
  rlink : b2m16StmtDigest j.rightBytes = b2m16StmtDigest rb
  lstmt : (parseRange64 j.leftBytes).ok = 1
  rstmt : (parseRange64 j.rightBytes).ok = 1
  ostmt : (parseRange64 j.outBytes).ok = 1
  same : (parseRange64 j.leftBytes).batchDigest = (parseRange64 j.rightBytes).batchDigest
  sameOut : (parseRange64 j.outBytes).batchDigest = (parseRange64 j.leftBytes).batchDigest
  adj : rangeHi64 (parseRange64 j.leftBytes) = rangeLo64 (parseRange64 j.rightBytes)
  lo : rangeLo64 (parseRange64 j.outBytes) = rangeLo64 (parseRange64 j.leftBytes)
  hi : rangeHi64 (parseRange64 j.outBytes) = rangeHi64 (parseRange64 j.rightBytes)
  residual : extEq (extAdd (parseRange64 j.leftBytes).residual
    (parseRange64 j.rightBytes).residual) (parseRange64 j.outBytes).residual = 1

/-- Every node of the range tree is accepted under 64-byte `B2M16` key address `dV`. -/
def RangeTree.Accepted64 (dV : Addr64) : RangeTree → Prop
  | .leaf n => LeafOk64 dV n
  | .join j l r => JoinOk64 j l.outBytes r.outBytes ∧ l.Accepted64 dV ∧ r.Accepted64 dV

/-- A 64-byte `B2M16` subtree verifies its range, up to `Collision64`. -/
theorem tree_covers64 {dV : Addr64} {xs : List ByteList} (nc : ¬ Collision64 xs)
    {kb pb : ByteList} (hkb : kb ∈ xs) (hpb : pb ∈ xs) (hkey : b2m16BytesToAddr kb = dV)
    {pre : Preamble} (hpre : readPreambleLax (readSystem kb).val.params.pinning pb = some pre) :
    ∀ T : RangeTree, T.Accepted64 dV → (∀ x ∈ T.hashed, x ∈ xs) →
      b2m16BytesToAddr pb = (parseRange64 T.outBytes).batchDigest →
      rangeLo64 (parseRange64 T.outBytes) ≤ rangeHi64 (parseRange64 T.outBytes) ∧
      ∀ (Q : ShardProofList) (acc : ExtGl),
        OutCong (shardLoop (readSystem kb).val pre (rangeLo64 (parseRange64 T.outBytes))
            (proofsApp T.proofs Q) acc)
          (shardLoop (readSystem kb).val pre (rangeHi64 (parseRange64 T.outBytes)) Q
            (extAdd acc (parseRange64 T.outBytes).residual))
  | .leaf n, hacc, hsub, hd => by
    have hacc : LeafOk64 dV n := hacc
    simp only [RangeTree.outBytes] at hd ⊢
    simp only [RangeTree.hashed, List.mem_cons, List.mem_nil_iff, or_false] at hsub
    have ekb : n.keyBytes = kb :=
      eq_of_noCollision64 nc (hsub _ (Or.inl rfl)) hkb
        (b2m16BytesToAddr_hash (hacc.key.trans hkey.symm))
    have epb : n.preambleBytes = pb :=
      eq_of_noCollision64 nc (hsub _ (Or.inr (Or.inl rfl))) hpb
        (b2m16BytesToAddr_hash (hacc.addr.trans hd.symm))
    have epre : n.preamble = pre := by
      have h := hacc.pre
      rw [ekb, epb, hpre] at h
      exact (Option.some.inj h).symm
    have hrun := hacc.run
    have hres := hacc.residual
    rw [ekb, epre] at hrun hres
    refine ⟨hacc.le, fun Q acc => ?_⟩
    simp only [RangeTree.proofs]
    set lo := rangeLo64 (parseRange64 n.outBytes)
    set hi := rangeHi64 (parseRange64 n.outBytes)
    set S := (readSystem kb).val
    set b := bchOf S pre
    have c0 := aggrVerifyRange_congr 1 S b.input b.lch b.fch b.z0 (hi - lo)
      (shardHeaderListDrop lo pre.headers) n.proofs (openedRoundDrop lo pre.pinned) lo
      acc (extAdd acc extZero) (extAdd_zero acc).symm
    have s0 := aggrVerifyRange_shift 1 S b.input b.lch b.fch b.z0 acc (hi - lo)
      (shardHeaderListDrop lo pre.headers) n.proofs (openedRoundDrop lo pre.pinned) lo extZero
    have hrun' : (aggrVerifyRangeWithFloor 1 S (shardHeaderListDrop lo pre.headers) n.proofs
        (openedRoundDrop lo pre.pinned) lo (hi - lo) b.input b.lch b.fch b.z0 acc).ok = 1 :=
      c0.1.trans (s0.1.trans hrun)
    have hsum : ExtCong (aggrVerifyRangeWithFloor 1 S (shardHeaderListDrop lo pre.headers)
        n.proofs (openedRoundDrop lo pre.pinned) lo (hi - lo) b.input b.lch b.fch b.z0
        acc).residual (extAdd acc (parseRange64 n.outBytes).residual) :=
      (c0.2 hrun').trans ((s0.2 hrun).trans
        (extAdd_congr (ExtCong.refl _) (extCong_of_extEq hres)))
    unfold shardLoop
    rw [verifyShards_range 1 S b.input b.lch b.fch b.z0 (hi - lo) _ _ _ lo acc Q hrun',
      shardHeaderListDrop_drop, openedRoundDrop_drop,
      show lo + (hi - lo) = hi by have := hacc.le; omega]
    exact verifyShards_congr 1 S b.input b.lch b.fch b.z0 _ _ _ _ _ _ hsum
  | .join j l r, hacc, hsub, hd => by
    obtain ⟨hj, hl, hr⟩ := hacc
    simp only [RangeTree.outBytes] at hd ⊢
    simp only [RangeTree.hashed, List.mem_cons, List.mem_append] at hsub
    have hlsub : ∀ x ∈ l.hashed, x ∈ xs := fun x hx => hsub x (Or.inr (Or.inr (Or.inr (Or.inl hx))))
    have hrsub : ∀ x ∈ r.hashed, x ∈ xs := fun x hx => hsub x (Or.inr (Or.inr (Or.inr (Or.inr hx))))
    have hlout : l.outBytes ∈ xs := by
      cases l <;> simp only [RangeTree.outBytes] <;> apply hlsub <;> simp [RangeTree.hashed]
    have hrout : r.outBytes ∈ xs := by
      cases r <;> simp only [RangeTree.outBytes] <;> apply hrsub <;> simp [RangeTree.hashed]
    have el : j.leftBytes = l.outBytes :=
      eq_of_noCollision64 nc (hsub _ (Or.inl rfl)) hlout (b2m16StmtDigest_hash hj.llink)
    have er : j.rightBytes = r.outBytes :=
      eq_of_noCollision64 nc (hsub _ (Or.inr (Or.inl rfl))) hrout (b2m16StmtDigest_hash hj.rlink)
    have hsame := hj.same
    have hsameOut := hj.sameOut
    have hadj := hj.adj
    have hlo := hj.lo
    have hhi := hj.hi
    have hres := hj.residual
    rw [el] at hsame hsameOut hadj hlo hres
    rw [er] at hsame hadj hhi hres
    obtain ⟨lle, lcov⟩ := tree_covers64 nc hkb hpb hkey hpre l hl hlsub (hd.trans hsameOut)
    obtain ⟨rle, rcov⟩ := tree_covers64 nc hkb hpb hkey hpre r hr hrsub
      ((hd.trans hsameOut).trans hsame)
    refine ⟨by omega, fun Q acc => ?_⟩
    simp only [RangeTree.proofs, proofsApp_assoc]
    rw [hlo, hhi]
    refine (lcov _ acc).trans ?_
    rw [hadj]
    refine (rcov Q _).trans ?_
    exact verifyShards_congr 1 _ _ _ _ _ _ _ _ _ _ _
      ((extAdd_assoc _ _ _).trans (extAdd_congr (ExtCong.refl _) (extCong_of_extEq hres)))

end Refine.Range
