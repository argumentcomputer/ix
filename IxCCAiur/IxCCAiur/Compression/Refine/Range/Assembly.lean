import IxCCAiur.Compression.Refine.Range.Preamble
import IxCCAiur.Compression.Refine.Range.Shards
import IxCCAiur.Compression.Refine.ProofDes.RoundTrip
import IxCCAiur.Compression.RecursionEntryPure

/-! # A range tree verifies one batch (`Refine.Range.Assembly`)

Shapes `10`–`12` of the aggregator verify an IxVM batch piecewise:

* a **range leaf** (`Aggregation::aggr_range_leaf`) loads the IxVM key, reads the batch preamble
  whose BLAKE3 address is the batch digest `d` of its output statement, computes the batch
  challenges, and runs `verify_shard` on the shards `lo, …, hi - 1` with its own shard proofs,
  checking that their residuals sum to the statement's `r`;
* a **range join** (`aggr_range_join`) takes two recursive children whose statements name the same
  `d` and adjacent ranges, and outputs their union with the sum of their residuals;
* the **range root** (`aggr_range_root`) takes one recursive child with the range `[0, k)` of the
  `k` headers of the preamble at `d`, makes the batch-level checks (shard count, bounds, row
  budget, MEMSEG closure, balance of the messages against `r`) and takes the batch's one claim.

Each node is described here by the bytes it hashes and the mirror objects it reads (`LeafNode`,
`JoinNode`, `RootNode`), and its checks by a predicate over them (`LeafOk`, `JoinOk`, `RootOk`).
A node refers to a child by the packed BLAKE3 digest of the child's statement bytes
(`stmtDigest`): the parent's preimage bytes of the child's claim digest and the child's own
output bytes have the same digest.

`range_assembly`: if every node of a range tree is accepted, then either two different byte
strings among those the tree's nodes hash have the same BLAKE3 hash (`Collision`), or the
whole-batch mirror verifier accepts the assembled batch (`RangeAssembled`: the root's preamble
with the leaves' shard proofs in order) with the root's key, and, for a well-formed batch, the
decode/verify core `verifyBatchBytesCore 1` accepts the key bytes, the canonical claims
encoding and the canonical batch encoding. -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire CompressWrapPure AggregatePure RecursionEntryPure
open Refine.ProofDes (ShardProofListWf ShardHeaderListWf BatchProofWf U64ListWf AllLtP countBound
  headersL proofsL)

/-! ## Hashes -/

/-- The packed BLAKE3 digest of a statement or key (`Blake3::pack_digest(Blake3::hash(·))`). -/
def stmtDigest (b : ByteList) : Digest32Words := packDigest (blake3HashBytes b)

/-- **A BLAKE3 collision among `xs`**: two different byte strings of `xs` with the same hash. -/
def Collision (xs : List ByteList) : Prop :=
  ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ blake3HashBytes a = blake3HashBytes b

theorem packDigest_inj {x y : Digest32} (h : packDigest x = packDigest y) : x = y := by
  cases x; cases y
  simp only [packDigest, Digest32Words.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [Digest32.mk.injEq]
  exact ⟨UInt32.toNat_inj.mp h0, UInt32.toNat_inj.mp h1, UInt32.toNat_inj.mp h2,
    UInt32.toNat_inj.mp h3, UInt32.toNat_inj.mp h4, UInt32.toNat_inj.mp h5,
    UInt32.toNat_inj.mp h6, UInt32.toNat_inj.mp h7⟩

theorem u64OfTwoU32_inj {a b c d : UInt32} (h : u64OfTwoU32 a b = u64OfTwoU32 c d) :
    a = c ∧ b = d := by
  simp only [u64OfTwoU32, StarkWire.byteOf_eq, U64Bytes.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  exact ⟨UInt32.toNat_inj.mp (by omega), UInt32.toNat_inj.mp (by omega)⟩

theorem digest32ToDigestBytes_inj {x y : Digest32}
    (h : digest32ToDigestBytes x = digest32ToDigestBytes y) : x = y := by
  cases x; cases y
  simp only [digest32ToDigestBytes, DigestBytes.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨e0, e1⟩ := u64OfTwoU32_inj h0
  obtain ⟨e2, e3⟩ := u64OfTwoU32_inj h1
  obtain ⟨e4, e5⟩ := u64OfTwoU32_inj h2
  obtain ⟨e6, e7⟩ := u64OfTwoU32_inj h3
  subst e0 e1 e2 e3 e4 e5 e6 e7
  rfl

/-- Without a collision among `xs`, two of its byte strings with the same hash are equal. -/
theorem eq_of_noCollision {xs : List ByteList} (nc : ¬ Collision xs) {a b : ByteList}
    (ha : a ∈ xs) (hb : b ∈ xs) (h : blake3HashBytes a = blake3HashBytes b) : a = b := by
  by_contra hne
  exact nc ⟨a, ha, b, hb, hne, h⟩

/-! ## Nodes -/

/-- The start of a range statement's shard range. -/
def rangeLo (st : ParseRangeOut) : Nat := glValBytes st.lo

/-- The end of a range statement's shard range. -/
def rangeHi (st : ParseRangeOut) : Nat := glValBytes st.hi

/-- The batch challenges of a preamble (`StarkVerifier::batch_challenges`). -/
def bchOf (S : SysKey) (pre : Preamble) : BatchChOut :=
  batchChallenges S pre.headers pre.messages pre.pinned

/-- The range loop of a leaf: `n` shards from shard `lo` on, of the headers and claimed values
of the preamble, forked from the batch challenges (`Aggregation::aggr_verify_range`). -/
def rangeRun (S : SysKey) (pre : Preamble) (lo n : Nat) (P : ShardProofList) (acc : ExtGl) :
    VerifyRangeOut :=
  aggrVerifyRangeWithFloor 1 S (shardHeaderListDrop lo pre.headers) P
    (openedRoundDrop lo pre.pinned) lo n (bchOf S pre).input (bchOf S pre).lch (bchOf S pre).fch
    (bchOf S pre).z0 acc

/-- The batch verifier's shard loop from shard `lo` on (`StarkVerifier::verify_shards`). -/
def shardLoop (S : SysKey) (pre : Preamble) (lo : Nat) (P : ShardProofList) (acc : ExtGl) :
    VerifyShardOut :=
  verifyShardsWithFloor 1 S (shardHeaderListDrop lo pre.headers) P
    (openedRoundDrop lo pre.pinned) lo (bchOf S pre).input (bchOf S pre).lch (bchOf S pre).fch
    (bchOf S pre).z0 acc

/-- A range leaf: the IxVM key bytes, the preamble bytes, the output statement bytes, the
preamble it reads and the shard proofs it verifies. -/
structure LeafNode where
  keyBytes : ByteList
  preambleBytes : ByteList
  outBytes : ByteList
  preamble : Preamble
  proofs : ShardProofList

/-- A range join: the preimages of its two children's statement digests and its output bytes. -/
structure JoinNode where
  leftBytes : ByteList
  rightBytes : ByteList
  outBytes : ByteList

/-- The range root: the preimage of its child's statement digest, the IxVM key bytes, the
preamble bytes and the preamble it reads. -/
structure RootNode where
  childBytes : ByteList
  keyBytes : ByteList
  preambleBytes : ByteList
  preamble : Preamble

/-- A tree of range leaves and joins. -/
inductive RangeTree where
  | leaf (n : LeafNode)
  | join (j : JoinNode) (l r : RangeTree)

namespace RangeTree

/-- The statement bytes of the tree's top node. -/
def outBytes : RangeTree → ByteList
  | .leaf n => n.outBytes
  | .join j _ _ => j.outBytes

/-- The leaves' shard proofs, left to right. -/
def proofs : RangeTree → ShardProofList
  | .leaf n => n.proofs
  | .join _ l r => proofsApp l.proofs r.proofs

/-- The byte strings the tree's nodes hash. -/
def hashed : RangeTree → List ByteList
  | .leaf n => [n.keyBytes, n.preambleBytes, n.outBytes]
  | .join j l r => j.leftBytes :: j.rightBytes :: j.outBytes :: (l.hashed ++ r.hashed)

end RangeTree

/-- The byte strings the root hashes. -/
def RootNode.hashed (R : RootNode) : List ByteList := [R.childBytes, R.keyBytes, R.preambleBytes]

/-! ## The nodes' checks -/

/-- **The checks of a range leaf** (`Aggregation::aggr_range_leaf`): the key bytes hash to the IxVM
key digest and decode; the output statement parses; the preamble bytes have the statement's
batch digest as BLAKE3 address and parse; the batch challenges are computed; the range is not
reversed; the range loop accepts the leaf's shard proofs, and their residuals sum to the
statement's. The shard proofs are what `ProofDeserialize::read_proof` reads. -/
structure LeafOk (dV : Digest32Words) (n : LeafNode) : Prop where
  key : stmtDigest n.keyBytes = dV
  sys : (readSystem n.keyBytes).ok = 1
  stmt : (aggrParseRange n.outBytes).ok = 1
  addr : bytesToAddr n.preambleBytes = (aggrParseRange n.outBytes).batchDigest
  pre : readPreambleLax (readSystem n.keyBytes).val.params.pinning n.preambleBytes = some n.preamble
  bch : (bchOf (readSystem n.keyBytes).val n.preamble).ok = 1
  le : rangeLo (aggrParseRange n.outBytes) ≤ rangeHi (aggrParseRange n.outBytes)
  run : (rangeRun (readSystem n.keyBytes).val n.preamble (rangeLo (aggrParseRange n.outBytes))
    (rangeHi (aggrParseRange n.outBytes) - rangeLo (aggrParseRange n.outBytes)) n.proofs
    extZero).ok = 1
  residual : extEq (rangeRun (readSystem n.keyBytes).val n.preamble
    (rangeLo (aggrParseRange n.outBytes))
    (rangeHi (aggrParseRange n.outBytes) - rangeLo (aggrParseRange n.outBytes)) n.proofs
    extZero).residual (aggrParseRange n.outBytes).residual = 1
  wf : ShardProofListWf countBound n.proofs

/-- **The checks of a range join** (`Aggregation::aggr_range_join`), with the children's
statement bytes `lb`, `rb`: its preimages of the children's digests are the children's
statement bytes up to the digest; the three statements parse; the children name the same
batch, the output names it too; the children's ranges are adjacent and the output's is their
union; the output residual is the sum of the children's. -/
structure JoinOk (j : JoinNode) (lb rb : ByteList) : Prop where
  llink : stmtDigest j.leftBytes = stmtDigest lb
  rlink : stmtDigest j.rightBytes = stmtDigest rb
  lstmt : (aggrParseRange j.leftBytes).ok = 1
  rstmt : (aggrParseRange j.rightBytes).ok = 1
  ostmt : (aggrParseRange j.outBytes).ok = 1
  same : (aggrParseRange j.leftBytes).batchDigest = (aggrParseRange j.rightBytes).batchDigest
  sameOut : (aggrParseRange j.outBytes).batchDigest = (aggrParseRange j.leftBytes).batchDigest
  adj : rangeHi (aggrParseRange j.leftBytes) = rangeLo (aggrParseRange j.rightBytes)
  lo : rangeLo (aggrParseRange j.outBytes) = rangeLo (aggrParseRange j.leftBytes)
  hi : rangeHi (aggrParseRange j.outBytes) = rangeHi (aggrParseRange j.rightBytes)
  residual : extEq (extAdd (aggrParseRange j.leftBytes).residual
    (aggrParseRange j.rightBytes).residual) (aggrParseRange j.outBytes).residual = 1

/-- Every node of the tree is accepted. -/
def RangeTree.Accepted (dV : Digest32Words) : RangeTree → Prop
  | .leaf n => LeafOk dV n
  | .join j l r => JoinOk j l.outBytes r.outBytes ∧ l.Accepted dV ∧ r.Accepted dV

/-- **The checks of the range root** (`Aggregation::aggr_range_root`) with child subtree statement
bytes `cb`: its preimage of the child's digest is the child's statement bytes up to the digest
and parses; the key bytes hash to the IxVM key digest and decode; the preamble bytes have the
child's batch digest as BLAKE3 address and parse; the batch-level checks hold over the `k`
headers; the child's range is `[0, k)`; the messages balance against the child's residual; the
batch has exactly one claim, a 10-word `verify_claim` claim of the entry `verifyIdx` whose digest
is the root's output digest. -/
structure RootOk (dV : Digest32Words) (verifyIdx : Nat) (outDigest : Digest32Words)
    (R : RootNode) (cb : ByteList) : Prop where
  link : stmtDigest R.childBytes = stmtDigest cb
  stmt : (aggrParseRange R.childBytes).ok = 1
  key : stmtDigest R.keyBytes = dV
  sys : (readSystem R.keyBytes).ok = 1
  addr : bytesToAddr R.preambleBytes = (aggrParseRange R.childBytes).batchDigest
  pre : readPreambleLax (readSystem R.keyBytes).val.params.pinning R.preambleBytes = some R.preamble
  countPos : shardHeaderListLen R.preamble.headers ≠ 0
  countLe : shardHeaderListLen R.preamble.headers ≤ 65536
  lookups : lookupsCountOk (readSystem R.keyBytes).val.circuits = 1
  callPulls : circuitCallPullsOk (readSystem R.keyBytes).val.circuits = 1
  rows : batchRowsOk (circuitRowWeights (readSystem R.keyBytes).val.circuits) R.preamble.headers 0 = 1
  budget : rowBudgetOk (readSystem R.keyBytes).val R.preamble.headers = 1
  lo : rangeLo (aggrParseRange R.childBytes) = 0
  hi : rangeHi (aggrParseRange R.childBytes) = shardHeaderListLen R.preamble.headers
  pairs : assertClosurePairs R.preamble.messages u64Zero u64Zero 0 = 1
  widths : (assertClosureWidthsLoop R.preamble.messages
    (systemRomWidths (readSystem R.keyBytes).val.circuits) 0).fst = 1
  widthsLe : (assertClosureWidthsLoop R.preamble.messages
    (systemRomWidths (readSystem R.keyBytes).val.circuits) 0).snd ≤
      shardHeaderListLen R.preamble.headers *
        natListLen (systemRomWidths (readSystem R.keyBytes).val.circuits)
  no_forbidden_memseg : assertNoForbiddenMemseg (readSystem R.keyBytes).val.circuits = 1
  unsegRom : assertUnsegmentedRomShardsOk (readSystem R.keyBytes).val.circuits R.preamble.headers = 1
  bch : (bchOf (readSystem R.keyBytes).val R.preamble).ok = 1
  balanceOk : (messagesAcc (aggrParseRange R.childBytes).residual R.preamble.messages
    (bchOf (readSystem R.keyBytes).val R.preamble).lch
    (bchOf (readSystem R.keyBytes).val R.preamble).fch).ok = 1
  balance : extIsZero (messagesAcc (aggrParseRange R.childBytes).residual R.preamble.messages
    (bchOf (readSystem R.keyBytes).val R.preamble).lch
    (bchOf (readSystem R.keyBytes).val R.preamble).fch).lastAcc = 1
  oneClaim : (aggrOnlyClaim (batchClaims R.preamble.headers)).ok = 1
  claimLen : u64ListLen (aggrOnlyClaim (batchClaims R.preamble.headers)).claim = 10
  claimChannel : aggrClaimField (aggrOnlyClaim (batchClaims R.preamble.headers)).claim 0 = 1
  claimEntry : aggrClaimField (aggrOnlyClaim (batchClaims R.preamble.headers)).claim 1 = verifyIdx
  claimDigest : aggrClaimDigest (aggrOnlyClaim (batchClaims R.preamble.headers)).claim 2 = outDigest

/-- **The batch a range tree verifies**: the root's preamble with the leaves' shard proofs, left
to right. -/
def RangeAssembled (R : RootNode) (T : RangeTree) : BatchProof :=
  { headers := R.preamble.headers, messages := R.preamble.messages, proofs := T.proofs,
    pinned := R.preamble.pinned }

theorem RangeAssembled_headers (R : RootNode) (T : RangeTree) :
    (RangeAssembled R T).headers = R.preamble.headers := rfl

/-! ## The tree covers its range -/

theorem stmtDigest_hash {a b : ByteList} (h : stmtDigest a = stmtDigest b) :
    blake3HashBytes a = blake3HashBytes b := packDigest_inj h

theorem bytesToAddr_hash {a b : ByteList} (h : bytesToAddr a = bytesToAddr b) :
    blake3HashBytes a = blake3HashBytes b := digest32ToDigestBytes_inj h

/-- **A subtree verifies its range.** Without a collision among `xs`, which holds the bytes the
subtree hashes and the key and preamble bytes `kb`, `pb` (with key digest `dV`, system `S`,
preamble `pre`), an accepted subtree whose statement names the address of `pb` has a range
`lo ≤ hi`, and the batch's shard loop over its proofs followed by any `Q`, from shard `lo` on,
is the shard loop over `Q` from shard `hi` on, with the subtree's residual added to the sum. -/
theorem tree_covers {dV : Digest32Words} {xs : List ByteList} (nc : ¬ Collision xs)
    {kb pb : ByteList} (hkb : kb ∈ xs) (hpb : pb ∈ xs) (hkey : stmtDigest kb = dV)
    {pre : Preamble} (hpre : readPreambleLax (readSystem kb).val.params.pinning pb = some pre) :
    ∀ T : RangeTree, T.Accepted dV → (∀ x ∈ T.hashed, x ∈ xs) →
      bytesToAddr pb = (aggrParseRange T.outBytes).batchDigest →
      rangeLo (aggrParseRange T.outBytes) ≤ rangeHi (aggrParseRange T.outBytes) ∧
      ∀ (Q : ShardProofList) (acc : ExtGl),
        OutCong (shardLoop (readSystem kb).val pre (rangeLo (aggrParseRange T.outBytes))
            (proofsApp T.proofs Q) acc)
          (shardLoop (readSystem kb).val pre (rangeHi (aggrParseRange T.outBytes)) Q
            (extAdd acc (aggrParseRange T.outBytes).residual))
  | .leaf n, hacc, hsub, hd => by
    have hacc : LeafOk dV n := hacc
    simp only [RangeTree.outBytes] at hd ⊢
    simp only [RangeTree.hashed, List.mem_cons, List.mem_nil_iff, or_false] at hsub
    have ekb : n.keyBytes = kb :=
      eq_of_noCollision nc (hsub _ (Or.inl rfl)) hkb (stmtDigest_hash (hacc.key.trans hkey.symm))
    have epb : n.preambleBytes = pb :=
      eq_of_noCollision nc (hsub _ (Or.inr (Or.inl rfl))) hpb
        (bytesToAddr_hash (hacc.addr.trans hd.symm))
    have epre : n.preamble = pre := by
      have h := hacc.pre
      rw [ekb, epb, hpre] at h
      exact (Option.some.inj h).symm
    have hrun := hacc.run
    have hres := hacc.residual
    rw [ekb, epre] at hrun hres
    refine ⟨hacc.le, fun Q acc => ?_⟩
    simp only [RangeTree.proofs]
    set lo := rangeLo (aggrParseRange n.outBytes)
    set hi := rangeHi (aggrParseRange n.outBytes)
    set S := (readSystem kb).val
    set b := bchOf S pre
    -- the range loop from `acc` accepts and sums to `acc + r`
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
        acc).residual (extAdd acc (aggrParseRange n.outBytes).residual) :=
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
      eq_of_noCollision nc (hsub _ (Or.inl rfl)) hlout (stmtDigest_hash hj.llink)
    have er : j.rightBytes = r.outBytes :=
      eq_of_noCollision nc (hsub _ (Or.inr (Or.inl rfl))) hrout (stmtDigest_hash hj.rlink)
    have hsame := hj.same
    have hsameOut := hj.sameOut
    have hadj := hj.adj
    have hlo := hj.lo
    have hhi := hj.hi
    have hres := hj.residual
    rw [el] at hsame hsameOut hadj hlo hres
    rw [er] at hsame hadj hhi hres
    obtain ⟨lle, lcov⟩ := tree_covers nc hkb hpb hkey hpre l hl hlsub (hd.trans hsameOut)
    obtain ⟨rle, rcov⟩ := tree_covers nc hkb hpb hkey hpre r hr hrsub
      ((hd.trans hsameOut).trans hsame)
    refine ⟨by omega, fun Q acc => ?_⟩
    simp only [RangeTree.proofs, proofsApp_assoc]
    rw [hlo, hhi]
    refine (lcov _ acc).trans ?_
    rw [hadj]
    refine (rcov Q _).trans ?_
    exact verifyShards_congr 1 _ _ _ _ _ _ _ _ _ _ _
      ((extAdd_assoc _ _ _).trans (extAdd_congr (ExtCong.refl _) (extCong_of_extEq hres)))

/-! ## Claims round trip -/

theorem readCanonicalU64VecN_onto : ∀ (xs : U64List) (t : ByteList),
    (∀ x ∈ xs.toL, U64Ok x) → AllLtP xs →
    readCanonicalU64VecN (u64ListOnto xs t) (u64ListLen xs) = { ok := 1, val := xs, rest := t }
  | .nil, t, _, _ => by simp [readCanonicalU64VecN, u64ListOnto, u64ListLen]
  | .cons x r, t, hx, hp => by
    rw [u64ListLen, Nat.add_comm]
    have h1 : U64Ok x := hx x (by simp [U64List.toL])
    have h2 : glLtPBytes x = 1 := hp x (by simp [U64List.toL])
    have ih := readCanonicalU64VecN_onto r t (fun y hy => hx y (by simp [U64List.toL, hy]))
      (fun y hy => hp y (by simp [U64List.toL, hy]))
    simp [readCanonicalU64VecN, u64ListOnto, Wire.readU64LE_onto h1, h2, ih]


theorem readClaimsN_onto {L : Nat} (hL : L ≤ 2 ^ 32) : ∀ (cs : U64ListList) (t : ByteList),
    (∀ c ∈ cs.toL, U64ListWf L c ∧ AllLtP c) →
    readClaimsN (encodeClaimsBodyOnto cs t) (u64ListListLen cs) = { ok := 1, val := cs, rest := t }
  | .nil, t, _ => by simp [readClaimsN, encodeClaimsBodyOnto, u64ListListLen]
  | .cons c r, t, hc => by
    rw [u64ListListLen, Nat.add_comm]
    obtain ⟨⟨hlen, hok⟩, hp⟩ := hc c (by simp [U64ListList.toL])
    have ih := readClaimsN_onto hL r t (fun y hy => hc y (by simp [U64ListList.toL, hy]))
    have hl := Wire.len_u64Body c (encodeClaimsBodyOnto r t)
    rw [← ProofDes.u64ListLen_eq] at hlen
    have e := Wire.readCount_onto (n := u64ListLen c) (t := u64ListOnto c (encodeClaimsBodyOnto r t))
      (by omega) (by omega)
    have ev := readCanonicalU64VecN_onto c (encodeClaimsBodyOnto r t) hok hp
    simp only [readClaimsN, encodeClaimsBodyOnto, encodeU64ListWithLenOnto, e, ev, ih]
    simp

/-- **The claims reader reads back the canonical encoding** of fewer than `2^32` claims, each a
well-formed list of canonical words. -/
theorem readClaims_encode {L : Nat} (hL : L ≤ 2 ^ 32) {cs : U64ListList}
    (hn : u64ListListLen cs < 2 ^ 32) (hc : ∀ c ∈ cs.toL, U64ListWf L c ∧ AllLtP c) :
    readClaims (encodeClaims cs) = { ok := 1, val := cs, rest := .nil } := by
  have hl := Wire.len_u64VecVecBody cs .nil
  have e := Wire.readCount_onto (n := u64ListListLen cs) (t := encodeClaimsBodyOnto cs .nil) hn
    (by omega)
  have ev := readClaimsN_onto hL cs .nil hc
  simp only [readClaims, encodeClaims, e, ev]
  simp

theorem assertSameLimbs_self : ∀ xs : U64List, assertSameLimbs xs xs = 1
  | .nil => rfl
  | .cons x r => by
    have : u64BytesEq x x = 1 := by
      simp [u64BytesEq]
    simp [assertSameLimbs, this, assertSameLimbs_self r]

theorem assertSameClaims_self : ∀ cs : U64ListList, assertSameClaims cs cs = 1
  | .nil => rfl
  | .cons c r => by simp [assertSameClaims, assertSameLimbs_self c, assertSameClaims_self r]

theorem u64ListListAppend_toL : ∀ xs ys : U64ListList,
    (u64ListListAppend xs ys).toL = xs.toL ++ ys.toL
  | .nil, _ => by simp [u64ListListAppend, U64ListList.toL]
  | .cons x r, ys => by simp [u64ListListAppend, U64ListList.toL, u64ListListAppend_toL r ys]

/-- A claim of the batch is a claim of one of its headers. -/
theorem mem_batchClaims : ∀ (H : ShardHeaderList) (c : U64List), c ∈ (batchClaims H).toL →
    ∃ hd ∈ headersL H, c ∈ hd.claims.toL
  | .nil, c, h => by simp [batchClaims, U64ListList.toL] at h
  | .cons hd rest, c, h => by
    rw [batchClaims, u64ListListAppend_toL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨hd, by simp [headersL], h⟩
    · obtain ⟨hd', h1, h2⟩ := mem_batchClaims rest c h
      exact ⟨hd', by simp [headersL, h1], h2⟩

theorem aggrOnlyClaim_len {cs : U64ListList} (h : (aggrOnlyClaim cs).ok = 1) :
    u64ListListLen cs = 1 := by
  rcases cs with _ | ⟨c, _ | ⟨c', r⟩⟩ <;> simp_all [aggrOnlyClaim, u64ListListLen]

/-! ## The whole-batch verifier from the checks -/

/-- **The whole-batch verifier from its checks.** `verifyBatchWithFloor 1` accepts a batch, with its
headers' claims, when each of its checks holds. -/
theorem verifyBatch_accepts {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList}
    {P : ShardProofList} {pin : OpenedRound}
    (h1 : shardHeaderListLen H ≠ 0) (h1' : shardHeaderListLen H ≤ 65536)
    (h2 : shardProofListLen P = shardHeaderListLen H)
    (h3 : lookupsCountOk S.circuits = 1)
    (h3b : circuitCallPullsOk S.circuits = 1)
    (h4 : batchRowsOk (circuitRowWeights S.circuits) H 0 = 1)
    (h5 : rowBudgetOk S H = 1)
    (h6 : assertClosurePairs M u64Zero u64Zero 0 = 1)
    (h6m : assertNoForbiddenMemseg S.circuits = 1)
    (h7 : (assertClosureWidthsLoop M (systemRomWidths S.circuits) 0).fst = 1)
    (h7' : (assertClosureWidthsLoop M (systemRomWidths S.circuits) 0).snd ≤
      shardHeaderListLen H * natListLen (systemRomWidths S.circuits))
    (h7b : assertUnsegmentedRomShardsOk S.circuits H = 1)
    (h8 : (batchChallenges S H M pin).ok = 1)
    (h9 : (messagesAcc extZero M (batchChallenges S H M pin).lch
      (batchChallenges S H M pin).fch).ok = 1)
    (h10 : (verifyShardsWithFloor 1 S H P pin 0 (batchChallenges S H M pin).input
      (batchChallenges S H M pin).lch (batchChallenges S H M pin).fch
      (batchChallenges S H M pin).z0 (messagesAcc extZero M (batchChallenges S H M pin).lch
        (batchChallenges S H M pin).fch).lastAcc).ok = 1)
    (h10' : extIsZero (verifyShardsWithFloor 1 S H P pin 0 (batchChallenges S H M pin).input
      (batchChallenges S H M pin).lch (batchChallenges S H M pin).fch
      (batchChallenges S H M pin).z0 (messagesAcc extZero M (batchChallenges S H M pin).lch
        (batchChallenges S H M pin).fch).lastAcc).lastAcc = 1) :
    verifyBatchWithFloor 1 S { headers := H, messages := M, proofs := P, pinned := pin } =
      { ok := 1, claims := batchClaims H } := by
  unfold verifyBatchWithFloor
  dsimp only
  have h5' : rowBudgetOkWithFloor 1 S H = 1 := h5
  have h1c : ((shardHeaderListLen H == 0) || decide (shardHeaderListLen H > 65536)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have h7c : (((assertClosureWidthsLoop M (systemRomWidths S.circuits) 0).fst == 0) ||
      decide ((assertClosureWidthsLoop M (systemRomWidths S.circuits) 0).snd >
        shardHeaderListLen H * natListLen (systemRomWidths S.circuits))) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [h1c, h2, h3, h3b, h4, h5', h6, h6m, h7c, h7b, h8, h9, h10, h10',
    bne_self_eq_false, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- **The decode/verify core from the whole-batch verifier.** If the key bytes decode, the
whole-batch verifier accepts a batch with exactly one claim, and the batch is well formed for a
length bound `L ≤ 2^32`, the core accepts the key bytes, the canonical encoding of the claims and
the canonical encoding of the batch. -/
theorem verifyBatchBytesCore_of {kb : ByteList} {B : BatchProof} {L : Nat}
    (hsys : (readSystem kb).ok = 1)
    (hvb : verifyBatchWithFloor 1 (readSystem kb).val B = { ok := 1, claims := batchClaims B.headers })
    (hone : (aggrOnlyClaim (batchClaims B.headers)).ok = 1) (hL : L ≤ 2 ^ 32)
    (wf : BatchProofWf L (readSystem kb).val.params.pinning B) :
    verifyBatchBytesCore 1 kb (encodeClaims (batchClaims B.headers))
      (encodeBatchProof (readSystem kb).val.params.pinning B) = 1 := by
  have hrt := ProofDes.readBatchProof_encode hL wf
  have hcw : ∀ c' ∈ (batchClaims B.headers).toL, U64ListWf L c' ∧ AllLtP c' := by
    intro c' hc'
    obtain ⟨hd, hd1, hd2⟩ := mem_batchClaims B.headers c' hc'
    have hw := wf.1.2 hd hd1
    exact ⟨hw.2.2.2.1.2 c' hd2, hw.2.2.2.2 c' hd2⟩
  have hcl := readClaims_encode hL (by rw [aggrOnlyClaim_len hone]; omega) hcw
  simp only [verifyBatchBytesCore, hsys, hcl, hrt, hvb, assertSameClaims_self]
  simp

/-- **The root's balance is the batch verifier's.** If the shard loop over `P` from shard `0`
accepts from every starting sum and adds `r` to it, and the messages balance against `r`, then
the messages' sum from zero is accepted, the shard loop from it has one proof per header and
accepts, and its total is zero. -/
theorem root_balance {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {pin : OpenedRound}
    {M : BatchMessageList} {b : BatchChOut} {r : ExtGl}
    (hcov : ∀ acc : ExtGl, OutCong (verifyShardsWithFloor 1 S H P pin 0 b.input b.lch b.fch b.z0 acc)
      { ok := 1, lastAcc := extAdd acc r })
    (hbalOk : (messagesAcc r M b.lch b.fch).ok = 1)
    (hbal : extIsZero (messagesAcc r M b.lch b.fch).lastAcc = 1) :
    shardProofListLen P = shardHeaderListLen H ∧ (messagesAcc extZero M b.lch b.fch).ok = 1 ∧
      (verifyShardsWithFloor 1 S H P pin 0 b.input b.lch b.fch b.z0
        (messagesAcc extZero M b.lch b.fch).lastAcc).ok = 1 ∧
      extIsZero (verifyShardsWithFloor 1 S H P pin 0 b.input b.lch b.fch b.z0
        (messagesAcc extZero M b.lch b.fch).lastAcc).lastAcc = 1 := by
  have h := hcov (messagesAcc extZero M b.lch b.fch).lastAcc
  have htotOk : (verifyShardsWithFloor 1 S H P pin 0 b.input b.lch b.fch b.z0
      (messagesAcc extZero M b.lch b.fch).lastAcc).ok = 1 := h.1
  have htot : ExtCong (verifyShardsWithFloor 1 S H P pin 0 b.input b.lch b.fch b.z0
      (messagesAcc extZero M b.lch b.fch).lastAcc).lastAcc
      (extAdd (messagesAcc extZero M b.lch b.fch).lastAcc r) := h.2 htotOk
  have cm := messagesAcc_congr b.lch b.fch M r (extAdd r extZero) (extAdd_zero r).symm
  have sm := messagesAcc_shift b.lch b.fch r M extZero
  have hok1 : (messagesAcc (extAdd r extZero) M b.lch b.fch).ok = 1 := cm.1.symm.trans hbalOk
  have hm0 : (messagesAcc extZero M b.lch b.fch).ok = 1 := sm.1.symm.trans hok1
  have hz1 := extIsZero_congr (htot.trans (extAdd_comm _ _))
  have hz2 := extIsZero_congr ((cm.2 hbalOk).trans (sm.2 hok1))
  exact ⟨verifyShards_len 1 S b.input b.lch b.fch b.z0 H P pin 0 _ htotOk, hm0, htotOk,
    hz1.trans (hz2.symm.trans hbal)⟩

/-! ## The assembly theorem -/

/-- **A range tree verifies one batch.** If the range root `R` and every node of its child
subtree `T` are accepted, then either two different byte strings the nodes hash have the same
BLAKE3 hash, or the whole-batch mirror verifier `verifyBatchWithFloor 1` accepts the assembled
batch under the root's key with the batch's claims, and for every well-formed assembled batch
(lists shorter than `L ≤ 2^32`) the decode/verify core `verifyBatchBytesCore 1` accepts the root's
key bytes, the canonical encoding of the batch's claims and the canonical encoding of the
batch. -/
theorem range_assembly {dV : Digest32Words} {verifyIdx : Nat} {outDigest : Digest32Words}
    {R : RootNode} {T : RangeTree} (hT : T.Accepted dV)
    (hR : RootOk dV verifyIdx outDigest R T.outBytes) :
    Collision (R.hashed ++ T.hashed) ∨
      (verifyBatchWithFloor 1 (readSystem R.keyBytes).val (RangeAssembled R T) =
          { ok := 1, claims := batchClaims R.preamble.headers } ∧
        ∀ L : Nat, L ≤ 2 ^ 32 →
          BatchProofWf L (readSystem R.keyBytes).val.params.pinning (RangeAssembled R T) →
          verifyBatchBytesCore 1 R.keyBytes (encodeClaims (batchClaims R.preamble.headers))
            (encodeBatchProof (readSystem R.keyBytes).val.params.pinning
              (RangeAssembled R T)) = 1) := by
  by_cases nc : Collision (R.hashed ++ T.hashed)
  · exact Or.inl nc
  right
  have hsub : ∀ x ∈ T.hashed, x ∈ R.hashed ++ T.hashed := fun x hx => List.mem_append_right _ hx
  have hcb : R.childBytes ∈ R.hashed ++ T.hashed :=
    List.mem_append_left _ (by simp [RootNode.hashed])
  have hkb : R.keyBytes ∈ R.hashed ++ T.hashed :=
    List.mem_append_left _ (by simp [RootNode.hashed])
  have hpb : R.preambleBytes ∈ R.hashed ++ T.hashed :=
    List.mem_append_left _ (by simp [RootNode.hashed])
  have hTout : T.outBytes ∈ R.hashed ++ T.hashed := by
    cases T <;> simp only [RangeTree.outBytes] <;> apply hsub <;> simp [RangeTree.hashed]
  have ec : R.childBytes = T.outBytes :=
    eq_of_noCollision nc hcb hTout (stmtDigest_hash hR.link)
  have hlo := hR.lo
  have hhi := hR.hi
  have haddr := hR.addr
  have hbal := hR.balance
  have hbalOk := hR.balanceOk
  rw [ec] at hlo hhi haddr hbal hbalOk
  obtain ⟨-, cov⟩ := tree_covers nc hkb hpb hR.key hR.pre T hT hsub haddr
  have eL : ∀ (P : ShardProofList) (acc : ExtGl),
      shardLoop (readSystem R.keyBytes).val R.preamble 0 P acc =
        verifyShardsWithFloor 1 (readSystem R.keyBytes).val R.preamble.headers P
          R.preamble.pinned 0 (bchOf (readSystem R.keyBytes).val R.preamble).input
          (bchOf (readSystem R.keyBytes).val R.preamble).lch
          (bchOf (readSystem R.keyBytes).val R.preamble).fch
          (bchOf (readSystem R.keyBytes).val R.preamble).z0 acc := by
    intro P acc
    simp only [shardLoop, shardHeaderListDrop, openedRoundDrop]
  have hend : ∀ a : ExtGl, shardLoop (readSystem R.keyBytes).val R.preamble
      (shardHeaderListLen R.preamble.headers) .nil a = { ok := 1, lastAcc := a } := by
    intro a
    simp only [shardLoop, shardHeaderListDrop_len, verifyShardsWithFloor]
  have hcov : ∀ acc : ExtGl, OutCong (verifyShardsWithFloor 1 (readSystem R.keyBytes).val
      R.preamble.headers T.proofs R.preamble.pinned 0
      (bchOf (readSystem R.keyBytes).val R.preamble).input
      (bchOf (readSystem R.keyBytes).val R.preamble).lch
      (bchOf (readSystem R.keyBytes).val R.preamble).fch
      (bchOf (readSystem R.keyBytes).val R.preamble).z0 acc)
      { ok := 1, lastAcc := extAdd acc (aggrParseRange T.outBytes).residual } := by
    intro acc
    have c := cov .nil acc
    rw [hlo, hhi, proofsApp_nil, hend, eL] at c
    exact c
  obtain ⟨hlen, hm0, htotOk, hzero⟩ := root_balance (S := (readSystem R.keyBytes).val)
    (H := R.preamble.headers) (P := T.proofs) (pin := R.preamble.pinned) (M := R.preamble.messages)
    (b := bchOf (readSystem R.keyBytes).val R.preamble)
    (r := (aggrParseRange T.outBytes).residual) hcov hbalOk hbal
  have hb := hR.bch
  unfold bchOf at hb hm0 htotOk hzero
  have hvb' := verifyBatch_accepts (S := (readSystem R.keyBytes).val) (H := R.preamble.headers)
    (M := R.preamble.messages) (P := T.proofs) (pin := R.preamble.pinned)
    hR.countPos hR.countLe hlen hR.lookups hR.callPulls hR.rows hR.budget
    hR.pairs hR.no_forbidden_memseg hR.widths hR.widthsLe hR.unsegRom hb hm0 htotOk hzero
  have hvb : verifyBatchWithFloor 1 (readSystem R.keyBytes).val (RangeAssembled R T) =
      { ok := 1, claims := batchClaims R.preamble.headers } := by
    unfold RangeAssembled
    exact hvb'
  refine ⟨hvb, fun L hL wf => ?_⟩
  have hvb2 : verifyBatchWithFloor 1 (readSystem R.keyBytes).val (RangeAssembled R T) =
      { ok := 1, claims := batchClaims (RangeAssembled R T).headers } := by
    rw [RangeAssembled_headers]; exact hvb
  have hone : (aggrOnlyClaim (batchClaims (RangeAssembled R T).headers)).ok = 1 := by
    rw [RangeAssembled_headers]; exact hR.oneClaim
  have hcore := verifyBatchBytesCore_of (B := RangeAssembled R T) hR.sys hvb2 hone hL wf
  rw [RangeAssembled_headers] at hcore
  exact hcore

end Refine.Range
