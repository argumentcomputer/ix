import IxCCAiur.Compression.Refine.Range.Assembly
import IxCCAiur.Compression.Refine.Range.StrictWf
import IxCCAiur.Compression.Refine.H3.AggrChildren

/-! # A range-accepted batch is accepted whole (`Refine.Range.MirrorAssembly`)

`WireBridge.AggrChildren.RangeAccepted dV dA vk pre leaves` says that the pure mirror's range-root
step (shape `12`) accepts on the key bytes `vk` and preamble bytes `pre`, that the mirror's
range-leaf step (shape `10`) accepts every leaf on the same key and preamble bytes, and that the
leaves' statements tile `[0, k)` of the root's child statement with residuals summing to its
residual. Root and leaves read the same bytes, so no hash has to be inverted:

* every leaf's statement names the root's batch digest (the tiling checks it), so every leaf
  reads the root's preamble (`aggrCheckPreamble` is a function of the digest, the pinning flag
  and the bytes);
* a leaf's range loop over its shard proofs, followed by any proofs, is the batch verifier's
  shard loop from the leaf's first shard on, continued at the leaf's last shard with its residual
  added (`tile_covers`, as `tree_covers` for trees of joins);
* the root's checks are the batch verifier's checks, and the messages balance against the sum of
  the leaves' residuals (`root_balance'`).

So the whole-batch mirror verifier accepts the assembled batch (the preamble with the leaves'
shard proofs in order). The decode/verify core then accepts its canonical encoding once the
assembled batch is well formed at the length bound `2^32`; that is where the strict mirror
readers' well-formedness enters (`StrictWfLeaves`: the preamble reader and the shard-proof reader
yield well-formed values, and a decoded key's pinning flag is `0` or `1`).

`rangeAssembly_of`: under `StrictWfLeaves`, `RangeAssembly` holds. -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire CompressWrapPure AggregatePure RecursionEntryPure
open WireBridge.AggrChildren
open Refine.ProofDes (ShardProofWf ShardProofListWf ShardHeaderListWf BatchMessageListWf PinnedWf
  BatchProofWf proofsL)

/-! ## Small facts -/

theorem ite_zero_one {c : Prop} [Decidable c] {x : Nat} (h : (if c then 0 else x) = 1) :
    ¬c ∧ x = 1 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩

theorem u64BytesLe_bit (x y : U64Bytes) : u64BytesLe x y = 0 ∨ u64BytesLe x y = 1 := by
  unfold u64BytesLe
  split_ifs <;> simp

theorem digestBytesEq_ne {a b : DigestBytes} (h : digestBytesEq a b ≠ 0) : a = b := by
  have h1 : digestBytesEq a b = 1 := by
    revert h
    unfold digestBytesEq
    split <;> simp
  exact (CompressWrapSpec.digestBytesEq_eq_one_iff a b).1 h1

theorem digest32WordsEq_ne {a b : Digest32Words} (h : digest32WordsEq a b ≠ 0) : a = b := by
  revert h
  unfold digest32WordsEq
  split
  · rename_i c
    intro _
    rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    simp only [Digest32Words.mk.injEq]
    omega
  · simp

theorem digestWordsEqNat_self (a : Digest32Words) : digestWordsEqNat a a = 1 := by
  simp [digestWordsEqNat]

/-- A byte string of bytes reads back from its `UInt8` list. -/
theorem ofUInt8List_toBytes : ∀ x : ByteList, CompressWrapSpec.ValidBytes x →
    CompressWrapSpec.ofUInt8List (toBytes x) = x
  | .nil, _ => rfl
  | .cons b rest, ⟨hb, hr⟩ => by
    simp only [toBytes, CompressWrapSpec.ofUInt8List, ofUInt8List_toBytes rest hr]
    congr 1
    simp [Nat.mod_eq_of_lt hb]

theorem ofArr_mk (l : List UInt8) : ofArr ⟨l.toArray⟩ = CompressWrapSpec.ofUInt8List l := by
  simp [ofArr]

theorem shardProofsAppend_eq : ∀ P Q : ShardProofList, shardProofsAppend P Q = proofsApp P Q
  | .nil, _ => rfl
  | .cons p P, Q => by simp [shardProofsAppend, proofsApp, shardProofsAppend_eq P Q]

theorem aggrVerifyRange_ok_bit (S : SysKey) :
    ∀ (n : Nat) (H : ShardHeaderList) (P : ShardProofList) (pin : OpenedRound) (s : Nat)
      (inp : ByteList) (l f z a : ExtGl),
      (aggrVerifyRangeWithFloor 1 S H P pin s n inp l f z a).ok = 0 ∨
      (aggrVerifyRangeWithFloor 1 S H P pin s n inp l f z a).ok = 1
  | 0, _, P, _, _, _, _, _, _, _ => by
    cases P with
    | nil => exact Or.inr rfl
    | cons _ _ => exact Or.inl rfl
  | n + 1, H, P, pin, s, inp, l, f, z, a => by
    cases H with
    | nil => exact Or.inl rfl
    | cons h hrest =>
      cases P with
      | nil => exact Or.inl rfl
      | cons p prest =>
        unfold aggrVerifyRangeWithFloor; dsimp only
        split
        · exact Or.inl rfl
        · exact aggrVerifyRange_ok_bit S n hrest prest _ (s + 1) inp l f z _

theorem rangeRun_ok_bit (S : SysKey) (pre : Preamble) (lo n : Nat) (P : ShardProofList)
    (acc : ExtGl) : (rangeRun S pre lo n P acc).ok = 0 ∨ (rangeRun S pre lo n P acc).ok = 1 := by
  unfold rangeRun
  exact aggrVerifyRange_ok_bit S _ _ _ _ _ _ _ _ _ _

/-- The preamble the mirror reads from `pre` at the batch digest `d`. -/
def mpre (vk pre : ByteList) (d : DigestBytes) : Preamble :=
  { headers := (aggrCheckPreamble d (readSystem vk).val.params.pinning pre).headers
    messages := (aggrCheckPreamble d (readSystem vk).val.params.pinning pre).messages
    pinned := (aggrCheckPreamble d (readSystem vk).val.params.pinning pre).pinned }

/-- An accepted preamble check names the BLAKE3 address of the bytes. -/
theorem aggrCheckPreamble_addr {d : DigestBytes} {pin : Nat} {s : ByteList}
    (h : (aggrCheckPreamble d pin s).ok ≠ 0) : bytesToAddr s = d := by
  revert h
  unfold aggrCheckPreamble
  dsimp only
  split
  · simp
  · rename_i c
    intro _
    exact digestBytesEq_ne (by simpa using c)

/-- The words of an accepted range statement's range are canonical. -/
theorem aggrParseRange_words {b : ByteList} (h : (aggrParseRange b).ok ≠ 0) :
    U64Ok (aggrParseRange b).lo ∧ glLtPBytes (aggrParseRange b).lo = 1 ∧
      U64Ok (aggrParseRange b).hi ∧ glLtPBytes (aggrParseRange b).hi = 1 := by
  revert h
  unfold aggrParseRange
  dsimp only
  split
  · simp
  split
  · simp
  split
  · simp
  rename_i h2
  split
  · simp
  rename_i h3
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  · intro _
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h2 h3
    exact ⟨readU64LE_u64Ok h2.1, glLtPBytes_one h2.2, readU64LE_u64Ok h3.1, glLtPBytes_one h3.2⟩

/-- An accepted range statement with `lo ≤ hi` as words has `lo ≤ hi` as field elements. -/
theorem rangeLo_le_rangeHi {b : ByteList} (h : (aggrParseRange b).ok ≠ 0)
    (hle : u64BytesLe (aggrParseRange b).lo (aggrParseRange b).hi ≠ 0) :
    rangeLo (aggrParseRange b) ≤ rangeHi (aggrParseRange b) := by
  obtain ⟨vl, ll, vh, lh⟩ := aggrParseRange_words h
  have h1 : u64BytesLe (aggrParseRange b).lo (aggrParseRange b).hi = 1 :=
    (u64BytesLe_bit _ _).resolve_left hle
  have := (CompressWrapSpec.u64BytesLe_eq_one_iff vl vh).1 h1
  unfold rangeLo rangeHi
  rw [(CompressWrapSpec.glValBytes_of_ltP vl ll).1, (CompressWrapSpec.glValBytes_of_ltP vh lh).1]
  exact this

/-! ## The mirror's range leaf -/

/-- **What the mirror's range-leaf step checks**, on key bytes `vk` and preamble bytes `pre`. -/
structure MLeafFacts (vk pre : ByteList) (p : RangeLeafPiece) : Prop where
  sys : (readSystem vk).ok ≠ 0
  stmt : (aggrParseRange p.outputBytes).ok ≠ 0
  preOk : (aggrCheckPreamble (aggrParseRange p.outputBytes).batchDigest
    (readSystem vk).val.params.pinning pre).ok ≠ 0
  le : u64BytesLe (aggrParseRange p.outputBytes).lo (aggrParseRange p.outputBytes).hi ≠ 0
  prfs : (readShardProofVecN (readCount p.shardProofsBytes).rest
    (readCount p.shardProofsBytes).val).ok ≠ 0
  run : (rangeRun (readSystem vk).val (mpre vk pre (aggrParseRange p.outputBytes).batchDigest)
    (rangeLo (aggrParseRange p.outputBytes))
    (rangeHi (aggrParseRange p.outputBytes) - rangeLo (aggrParseRange p.outputBytes))
    (leafShardProofs p) extZero).ok ≠ 0
  residual : extEq (rangeRun (readSystem vk).val
    (mpre vk pre (aggrParseRange p.outputBytes).batchDigest)
    (rangeLo (aggrParseRange p.outputBytes))
    (rangeHi (aggrParseRange p.outputBytes) - rangeLo (aggrParseRange p.outputBytes))
    (leafShardProofs p) extZero).residual (aggrParseRange p.outputBytes).residual = 1

set_option maxRecDepth 100000 in
theorem mleaf_facts {ap : AllowedParams} {od : Digest32Words} {vk pre : ByteList}
    {p : RangeLeafPiece} (h : verifyShapeRangeLeaf 1 ap od (rangeLeafStep vk pre p) = 1) :
    MLeafFacts vk pre p := by
  unfold verifyShapeRangeLeaf at h
  dsimp only [rangeLeafStep] at h
  obtain ⟨-, h⟩ := ite_zero_one h
  obtain ⟨c2, h⟩ := ite_zero_one h
  obtain ⟨-, h⟩ := ite_zero_one h
  obtain ⟨c4, h⟩ := ite_zero_one h
  obtain ⟨c5, h⟩ := ite_zero_one h
  obtain ⟨-, h⟩ := ite_zero_one h
  obtain ⟨c7, h⟩ := ite_zero_one h
  obtain ⟨c8, h⟩ := ite_zero_one h
  obtain ⟨c9, h⟩ := ite_zero_one h
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at c8
  split at h
  · exact absurd h (by decide)
  obtain ⟨c10, h⟩ := ite_zero_one h
  have hp : leafShardProofs p = (readShardProofVecN (readCount p.shardProofsBytes).rest
      (glValBytes (aggrParseRange p.outputBytes).hi -
        glValBytes (aggrParseRange p.outputBytes).lo)).val := by
    simp only [leafShardProofs, c8.2]
  refine ⟨by simpa using c2, by simpa using c4, by simpa using c5, by simpa using c7,
    by rw [c8.2]; simpa using c9, ?_, ?_⟩
  · rw [hp]
    simpa [rangeRun, bchOf, mpre, rangeLo, rangeHi] using c10
  · rw [hp]
    simpa [rangeRun, bchOf, mpre, rangeLo, rangeHi] using h

/-! ## The mirror's range root -/

/-- **What the mirror's range-root step checks**, on key bytes `vk`, preamble bytes `pre` and the
root's child statement `cb`. -/
structure MRootFacts (dV : Digest32Words) (vk pre cb : ByteList) : Prop where
  stmt : (aggrParseRange cb).ok ≠ 0
  key : packDigest (blake3HashBytes vk) = dV
  sys : (readSystem vk).ok ≠ 0
  preOk : (aggrCheckPreamble (aggrParseRange cb).batchDigest
    (readSystem vk).val.params.pinning pre).ok ≠ 0
  countPos : shardHeaderListLen (mpre vk pre (aggrParseRange cb).batchDigest).headers ≠ 0
  countLe : shardHeaderListLen (mpre vk pre (aggrParseRange cb).batchDigest).headers ≤ 65536
  lookups : lookupsCountOk (readSystem vk).val.circuits ≠ 0
  rows : batchRowsOk (circuitRowWeights (readSystem vk).val.circuits)
    (mpre vk pre (aggrParseRange cb).batchDigest).headers 0 ≠ 0
  budget : rowBudgetOk (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest).headers ≠ 0
  lo : rangeLo (aggrParseRange cb) = 0
  hi : rangeHi (aggrParseRange cb) =
    shardHeaderListLen (mpre vk pre (aggrParseRange cb).batchDigest).headers
  pairs : assertClosurePairs (mpre vk pre (aggrParseRange cb).batchDigest).messages
    u64Zero u64Zero 0 ≠ 0
  widths : (assertClosureWidthsLoop (mpre vk pre (aggrParseRange cb).batchDigest).messages
    (systemRomWidths (readSystem vk).val.circuits) 0).fst ≠ 0
  widthsLe : (assertClosureWidthsLoop (mpre vk pre (aggrParseRange cb).batchDigest).messages
    (systemRomWidths (readSystem vk).val.circuits) 0).snd ≤
      shardHeaderListLen (mpre vk pre (aggrParseRange cb).batchDigest).headers *
        natListLen (systemRomWidths (readSystem vk).val.circuits)
  bch : (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).ok ≠ 0
  balanceOk : (messagesAcc (aggrParseRange cb).residual
    (mpre vk pre (aggrParseRange cb).batchDigest).messages
    (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).lch
    (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).fch).ok ≠ 0
  balance : extIsZero (messagesAcc (aggrParseRange cb).residual
    (mpre vk pre (aggrParseRange cb).batchDigest).messages
    (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).lch
    (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).fch).lastAcc ≠ 0
  oneClaim : (aggrOnlyClaim
    (batchClaims (mpre vk pre (aggrParseRange cb).batchDigest).headers)).ok ≠ 0

theorem mroot_facts {ap : AllowedParams} {ad od : Digest32Words} {w : AggrStepWitness}
    (h : verifyShapeRangeRoot 1 ap ad od w = 1) :
    MRootFacts ap.ixvmVkDigest w.rangeVkBytes w.rangePreambleBytes w.child0Preimage := by
  unfold verifyShapeRangeRoot at h
  dsimp only at h
  obtain ⟨-, h⟩ := ite_zero_one h
  obtain ⟨-, h⟩ := ite_zero_one h
  obtain ⟨c3, h⟩ := ite_zero_one h
  obtain ⟨c4, h⟩ := ite_zero_one h
  obtain ⟨c5, h⟩ := ite_zero_one h
  obtain ⟨c6, h⟩ := ite_zero_one h
  obtain ⟨c7, h⟩ := ite_zero_one h
  obtain ⟨c8, h⟩ := ite_zero_one h
  obtain ⟨c9, h⟩ := ite_zero_one h
  obtain ⟨c10, h⟩ := ite_zero_one h
  obtain ⟨c11, h⟩ := ite_zero_one h
  obtain ⟨c12, h⟩ := ite_zero_one h
  obtain ⟨c13, h⟩ := ite_zero_one h
  obtain ⟨c14, h⟩ := ite_zero_one h
  obtain ⟨c15, h⟩ := ite_zero_one h
  obtain ⟨c16, -⟩ := ite_zero_one h
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not,
    decide_eq_true_eq, not_lt] at c7 c11 c13 c15
  exact
    { stmt := by simpa using c3
      key := digest32WordsEq_ne (by simpa using c4)
      sys := by simpa using c5
      preOk := by simpa using c6
      countPos := c7.1
      countLe := c7.2
      lookups := by simpa using c8
      rows := by simpa [mpre] using c9
      budget := by simpa [mpre] using c10
      lo := c11.1
      hi := c11.2
      pairs := by simpa [mpre] using c12
      widths := c13.1
      widthsLe := c13.2
      bch := by simpa [bchOf, mpre] using c14
      balanceOk := by simpa [bchOf, mpre] using c15.1
      balance := by simpa [bchOf, mpre] using c15.2
      oneClaim := by simpa [mpre] using c16 }

/-! ## The leaves tile the batch's shard loop -/

/-- The leaves' shard proofs, in order. -/
def leavesProofs (ls : List RangeLeafPiece) : ShardProofList :=
  ls.foldr (fun p acc => proofsApp (leafShardProofs p) acc) .nil

theorem leavesProofs_eq (ls : List RangeLeafPiece) :
    ls.foldr (fun p acc => shardProofsAppend (leafShardProofs p) acc) .nil = leavesProofs ls := by
  induction ls with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr, leavesProofs] at ih ⊢; rw [ih, shardProofsAppend_eq]

/-- **The leaves tile the shard loop.** If every leaf's mirror step accepts on the key and preamble
bytes and the leaves' statements tile from `lo` (sum `accT`) to `hi` (sum `accT'`) at the batch
digest `d`, then `lo ≤ hi` and the batch's shard loop from `lo` over the leaves' proofs followed
by any `Q` is the loop from `hi` over `Q`, with the residuals the tiling adds. -/
theorem tile_covers {vk pre : ByteList} {d : DigestBytes} :
    ∀ (ls : List RangeLeafPiece) (lo : Nat) (accT : ExtGl) (hi : Nat) (accT' : ExtGl),
      (∀ p ∈ ls, MLeafFacts vk pre p) → rangeTile d lo accT ls = some (hi, accT') →
      lo ≤ hi ∧ ∀ (Q : ShardProofList) (acc : ExtGl),
        OutCong (shardLoop (readSystem vk).val (mpre vk pre d) lo
            (proofsApp (leavesProofs ls) Q) (extAdd acc accT))
          (shardLoop (readSystem vk).val (mpre vk pre d) hi Q (extAdd acc accT'))
  | [], lo, accT, hi, accT', _, ht => by
    simp only [rangeTile, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨le_refl _, fun Q acc => OutCong.refl _⟩
  | p :: ps, lo, accT, hi, accT', hf, ht => by
    simp only [rangeTile] at ht
    split at ht
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨⟨-, hd⟩, hlo⟩ := c
      have hdig : (aggrParseRange p.outputBytes).batchDigest = d :=
        digestBytesEq_ne (by rw [hd]; decide)
      have F := hf p (by simp)
      obtain ⟨hle, cov⟩ := tile_covers ps _ _ hi accT' (fun q hq => hf q (by simp [hq])) ht
      have hlh := rangeLo_le_rangeHi F.stmt F.le
      have hrun := F.run
      have hres := F.residual
      rw [hdig] at hrun hres
      have hlo' : rangeLo (aggrParseRange p.outputBytes) = lo := hlo
      rw [hlo'] at hrun hres hlh
      refine ⟨le_trans hlh hle, fun Q acc => ?_⟩
      set S := (readSystem vk).val
      set pr := mpre vk pre d
      set b := bchOf S pr
      set r := (aggrParseRange p.outputBytes).residual
      set h' := rangeHi (aggrParseRange p.outputBytes)
      set A := extAdd acc accT
      have c0 := aggrVerifyRange_congr 1 S b.input b.lch b.fch b.z0 (h' - lo)
        (shardHeaderListDrop lo pr.headers) (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo
        A (extAdd A extZero) (extAdd_zero A).symm
      have s0 := aggrVerifyRange_shift 1 S b.input b.lch b.fch b.z0 A (h' - lo)
        (shardHeaderListDrop lo pr.headers) (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo
        extZero
      have hrun1 : (rangeRun S pr lo (h' - lo) (leafShardProofs p) extZero).ok = 1 :=
        (rangeRun_ok_bit _ _ _ _ _ _).resolve_left hrun
      have hrun' : (aggrVerifyRangeWithFloor 1 S (shardHeaderListDrop lo pr.headers)
          (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo (h' - lo) b.input b.lch b.fch
          b.z0 A).ok = 1 :=
        c0.1.trans (s0.1.trans hrun1)
      have hsum : ExtCong (aggrVerifyRangeWithFloor 1 S (shardHeaderListDrop lo pr.headers)
          (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo (h' - lo) b.input b.lch b.fch
          b.z0 A).residual (extAdd A r) :=
        (c0.2 hrun').trans ((s0.2 hrun1).trans
          (extAdd_congr (ExtCong.refl _) (extCong_of_extEq hres)))
      have step : shardLoop S pr lo (proofsApp (leavesProofs (p :: ps)) Q) A =
          shardLoop S pr h' (proofsApp (leavesProofs ps) Q) (aggrVerifyRangeWithFloor 1 S (shardHeaderListDrop lo pr.headers)
            (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo (h' - lo) b.input b.lch b.fch
            b.z0 A).residual := by
        have e : proofsApp (leavesProofs (p :: ps)) Q =
            proofsApp (leafShardProofs p) (proofsApp (leavesProofs ps) Q) := by
          show proofsApp (proofsApp (leafShardProofs p) (leavesProofs ps)) Q = _
          exact proofsApp_assoc _ _ _
        rw [e]
        unfold shardLoop
        rw [verifyShards_range 1 S b.input b.lch b.fch b.z0 (h' - lo) _ _ _ lo A _ hrun',
          shardHeaderListDrop_drop, openedRoundDrop_drop, show lo + (h' - lo) = h' by omega]
      rw [step]
      refine OutCong.trans ?_ (cov Q acc)
      unfold shardLoop
      exact verifyShards_congr 1 S b.input b.lch b.fch b.z0 _ _ _ _ _ _
        (hsum.trans (extAdd_assoc _ _ _))
    · exact absurd ht (by simp)


/-! ## The batch verifier from the root's checks -/

theorem glIsZero_bit (x : Nat) : glIsZero x = 0 ∨ glIsZero x = 1 := by
  unfold glIsZero; split <;> simp

theorem extIsZero_bit (e : ExtGl) : extIsZero e = 0 ∨ extIsZero e = 1 := by
  unfold extIsZero
  rcases glIsZero_bit e.c0 with h0 | h0 <;> rcases glIsZero_bit e.c1 with h1 | h1 <;>
    simp [h0, h1]
  exact glIsZero_bit e.c2

theorem messagesAcc_ok_bit (lch fch : ExtGl) : ∀ (ms : BatchMessageList) (a : ExtGl),
    (messagesAcc a ms lch fch).ok = 0 ∨ (messagesAcc a ms lch fch).ok = 1
  | .nil, a => by simp [messagesAcc]
  | .cons m rest, a => by
    unfold messagesAcc
    dsimp only
    split
    · exact Or.inl rfl
    · exact messagesAcc_ok_bit lch fch rest _

theorem aggrOnlyClaim_ok_bit (cs : U64ListList) :
    (aggrOnlyClaim cs).ok = 0 ∨ (aggrOnlyClaim cs).ok = 1 := by
  unfold aggrOnlyClaim
  split <;> simp

/-- **The whole-batch verifier from the root's checks**, with every check as a nonzero value. -/
theorem verifyBatch_accepts' {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList}
    {P : ShardProofList} {pin : OpenedRound}
    (h1 : shardHeaderListLen H ≠ 0) (h1' : shardHeaderListLen H ≤ 65536)
    (h2 : shardProofListLen P = shardHeaderListLen H)
    (h3 : lookupsCountOk S.circuits ≠ 0)
    (h4 : batchRowsOk (circuitRowWeights S.circuits) H 0 ≠ 0)
    (h5 : rowBudgetOk S H ≠ 0)
    (h6 : assertClosurePairs M u64Zero u64Zero 0 ≠ 0)
    (h7 : (assertClosureWidthsLoop M (systemRomWidths S.circuits) 0).fst ≠ 0)
    (h7' : (assertClosureWidthsLoop M (systemRomWidths S.circuits) 0).snd ≤
      shardHeaderListLen H * natListLen (systemRomWidths S.circuits))
    (h8 : (batchChallenges S H M pin).ok ≠ 0)
    (h9 : (messagesAcc extZero M (batchChallenges S H M pin).lch
      (batchChallenges S H M pin).fch).ok ≠ 0)
    (h10 : (verifyShardsWithFloor 1 S H P pin 0 (batchChallenges S H M pin).input
      (batchChallenges S H M pin).lch (batchChallenges S H M pin).fch
      (batchChallenges S H M pin).z0 (messagesAcc extZero M (batchChallenges S H M pin).lch
        (batchChallenges S H M pin).fch).lastAcc).ok = 1)
    (h10' : extIsZero (verifyShardsWithFloor 1 S H P pin 0 (batchChallenges S H M pin).input
      (batchChallenges S H M pin).lch (batchChallenges S H M pin).fch
      (batchChallenges S H M pin).z0 (messagesAcc extZero M (batchChallenges S H M pin).lch
        (batchChallenges S H M pin).fch).lastAcc).lastAcc ≠ 0) :
    verifyBatchWithFloor 1 S { headers := H, messages := M, proofs := P, pinned := pin } =
      { ok := 1, claims := batchClaims H } := by
  unfold verifyBatchWithFloor
  dsimp only
  split
  · rename_i c; exfalso; simp at c; omega
  split
  · rename_i c; exfalso; simp at c; exact c h2
  split
  · rename_i c; exfalso; simp [h3] at c
  split
  · rename_i c; exfalso; simp [h4] at c
  split
  · rename_i c; exfalso; simp [h5] at c
  split
  · rename_i c; exfalso; simp [h6] at c
  split
  · rename_i c; exfalso; simp [h7] at c; omega
  split
  · rename_i c; exfalso; simp [h8] at c
  split
  · rename_i c; exfalso; simp [h9] at c
  split
  · rename_i c; exfalso; simp [h10, h10'] at c
  rfl

/-! ## Well-formedness of what the strict mirror readers return -/

/-- **The strict mirror readers return well-formed values** at the length bound `2^32`: a decoded
key's pinning flag is `0` or `1`, an accepted preamble's headers, messages and claimed values are
well formed, and the shard proofs of an accepted counted reader are well formed. -/
structure StrictWfLeaves : Prop where
  pinning : ∀ s : ByteList, (readSystem s).ok ≠ 0 → (readSystem s).val.params.pinning < 2
  preamble : ∀ (d : DigestBytes) (pin : Nat) (s : ByteList), (aggrCheckPreamble d pin s).ok ≠ 0 →
    pin < 2 →
    ShardHeaderListWf (2 ^ 32) (aggrCheckPreamble d pin s).headers ∧
      BatchMessageListWf (2 ^ 32) (aggrCheckPreamble d pin s).messages ∧
      PinnedWf (2 ^ 32) pin (aggrCheckPreamble d pin s).pinned
  proofs : ∀ (s : ByteList) (n : Nat), (readShardProofVecN s n).ok ≠ 0 →
    ∀ q ∈ proofsL (readShardProofVecN s n).val, ShardProofWf (2 ^ 32) q

theorem proofsL_app : ∀ P Q : ShardProofList, proofsL (proofsApp P Q) = proofsL P ++ proofsL Q
  | .nil, _ => rfl
  | .cons p P, Q => by simp [proofsApp, proofsL, proofsL_app P Q]

theorem mem_leavesProofs {q : ShardProof} :
    ∀ {ls : List RangeLeafPiece}, q ∈ proofsL (leavesProofs ls) →
      ∃ p ∈ ls, q ∈ proofsL (leafShardProofs p)
  | [], h => by simp [leavesProofs, proofsL] at h
  | p :: ps, h => by
    simp only [leavesProofs, List.foldr, proofsL_app, List.mem_append] at h
    rcases h with h | h
    · exact ⟨p, by simp, h⟩
    · obtain ⟨p', hp', hq⟩ := mem_leavesProofs (ls := ps) h
      exact ⟨p', by simp [hp'], hq⟩

/-! ## The assembly -/

/-- **A range-accepted batch is accepted whole**, given the strict readers' well-formedness: the
assembled node of the root's key bytes, the claims of the preamble's headers and the canonical
encoding of the preamble with the leaves' shard proofs passes `aggr_load_sys(0)` and
`aggr_verify_child`. -/
theorem rangeAssembly_of (L : StrictWfLeaves) : RangeAssembly := by
  refine ⟨fun {dV dA vk pre leaves} hacc => ?_⟩
  obtain ⟨ap, ad, od, wR, hdV, -, hvk, hpre, hroot, hleaves, -, hi, acc, htile, hhi, hres⟩ := hacc
  have R := mroot_facts hroot
  rw [hvk, hpre, hdV] at R
  set vkL := CompressWrapSpec.ofUInt8List vk with hvkL
  set preL := CompressWrapSpec.ofUInt8List pre with hpreL
  set cb := wR.child0Preimage with hcb
  set d := (aggrParseRange cb).batchDigest with hd
  set S := (readSystem vkL).val with hS
  set pr := mpre vkL preL d with hpr
  set b := bchOf S pr with hb
  have LF : ∀ p ∈ leaves, MLeafFacts vkL preL p := fun p hp => mleaf_facts (hleaves p hp)
  obtain ⟨-, cov⟩ := tile_covers (d := d) leaves 0 extZero hi acc LF htile
  have hk : hi = shardHeaderListLen pr.headers := hhi.trans R.hi
  have hend : ∀ a : ExtGl, shardLoop S pr (shardHeaderListLen pr.headers) .nil a =
      { ok := 1, lastAcc := a } := by
    intro a
    simp only [shardLoop, shardHeaderListDrop_len, verifyShardsWithFloor]
  have eL : ∀ (P : ShardProofList) (a : ExtGl), shardLoop S pr 0 P a =
      verifyShardsWithFloor 1 S pr.headers P pr.pinned 0 b.input b.lch b.fch b.z0 a := by
    intro P a
    simp only [shardLoop, shardHeaderListDrop, openedRoundDrop, hb]
  have hcov : ∀ a : ExtGl, OutCong (verifyShardsWithFloor 1 S pr.headers (leavesProofs leaves)
      pr.pinned 0 b.input b.lch b.fch b.z0 a)
      { ok := 1, lastAcc := extAdd a (aggrParseRange cb).residual } := by
    intro a
    have c := cov .nil a
    rw [proofsApp_nil, hk, hend, eL] at c
    refine (verifyShards_congr 1 S b.input b.lch b.fch b.z0 _ _ _ _ _ _
      (extAdd_zero a).symm).trans (c.trans ⟨rfl, fun _ => ?_⟩)
    exact extAdd_congr (ExtCong.refl _) (extCong_of_extEq hres)
  have hbalOk : (messagesAcc (aggrParseRange cb).residual pr.messages b.lch b.fch).ok = 1 :=
    (messagesAcc_ok_bit _ _ _ _).resolve_left R.balanceOk
  have hbal : extIsZero (messagesAcc (aggrParseRange cb).residual pr.messages b.lch
      b.fch).lastAcc = 1 :=
    (extIsZero_bit _).resolve_left R.balance
  obtain ⟨hlen, hm0, htotOk, hzero⟩ := root_balance hcov hbalOk hbal
  have hvb : verifyBatchWithFloor 1 S
      { headers := pr.headers, messages := pr.messages, proofs := leavesProofs leaves,
        pinned := pr.pinned } = { ok := 1, claims := batchClaims pr.headers } :=
    verifyBatch_accepts' R.countPos R.countLe hlen R.lookups R.rows R.budget R.pairs R.widths
      R.widthsLe R.bch (by rw [hb] at hm0; unfold bchOf at hm0; rw [hm0]; decide) htotOk
      (by rw [hb] at hzero; unfold bchOf at hzero; rw [hzero]; decide)
  -- the assembled batch
  have haddr : bytesToAddr preL = d := aggrCheckPreamble_addr R.preOk
  have hB : rangeAssembledBatch vkL preL leaves =
      { headers := pr.headers, messages := pr.messages, proofs := leavesProofs leaves,
        pinned := pr.pinned } := by
    simp only [rangeAssembledBatch, haddr, leavesProofs_eq, hpr, mpre]
  -- well-formedness at `2^32`
  have hpin : S.params.pinning < 2 := L.pinning vkL R.sys
  obtain ⟨wH, wM, wP⟩ := L.preamble d S.params.pinning preL R.preOk hpin
  have wProofs : ShardProofListWf (2 ^ 32) (leavesProofs leaves) := by
    refine ⟨?_, fun q hq => ?_⟩
    · have h1 : shardHeaderListLen pr.headers ≤ 65536 := R.countLe
      have h2 : (proofsL (leavesProofs leaves)).length = shardHeaderListLen pr.headers :=
        (ProofDes.shardProofListLen_eq _).symm.trans hlen
      omega
    · obtain ⟨p, hp, hq⟩ := mem_leavesProofs hq
      exact L.proofs _ _ (LF p hp).prfs q hq
  have wf : BatchProofWf (2 ^ 32) S.params.pinning
      { headers := pr.headers, messages := pr.messages, proofs := leavesProofs leaves,
        pinned := pr.pinned } := ⟨wH, wM, wProofs, wP⟩
  have hsys : (readSystem vkL).ok = 1 :=
    (CompressWrapSpec.readSystem_ok_zero_or_one vkL).resolve_left R.sys
  have hone : (aggrOnlyClaim (batchClaims pr.headers)).ok = 1 :=
    (aggrOnlyClaim_ok_bit _).resolve_left R.oneClaim
  have hcore := verifyBatchBytesCore_of hsys hvb hone (le_refl _) wf
  -- the bytes are bytes
  have hrt := ProofDes.readBatchProof_encode (le_refl _) wf
  have vP : CompressWrapSpec.ValidBytes (encodeBatchProof S.params.pinning
      { headers := pr.headers, messages := pr.messages, proofs := leavesProofs leaves,
        pinned := pr.pinned }) :=
    (CompressWrapSpec.readBatchProof_sound _ _ (by rw [hrt])).2.1
  have hcw : ∀ c' ∈ (batchClaims pr.headers).toL, ProofDes.U64ListWf (2 ^ 32) c' ∧
      ProofDes.AllLtP c' := by
    intro c' hc'
    obtain ⟨hd', hd1, hd2⟩ := mem_batchClaims pr.headers c' hc'
    have hw := wH.2 hd' hd1
    exact ⟨hw.2.2.2.1.2 c' hd2, hw.2.2.2.2 c' hd2⟩
  have hcl := readClaims_encode (L := 2 ^ 32) (le_refl _)
    (by rw [aggrOnlyClaim_len hone]; omega) hcw
  have vC : CompressWrapSpec.ValidBytes (encodeClaims (batchClaims pr.headers)) :=
    (CompressWrapSpec.readClaims_sound _ (by rw [hcl])).2.1
  -- the node
  unfold WholeVmAccepted rangeAssembledNode nodeOf
  simp only [ofArr_mk, ← hvkL, ← hpreL, hB, ← hS]
  rw [ofUInt8List_toBytes _ vC, ofUInt8List_toBytes _ vP]
  unfold aggrVerifyChildBytes
  simp only [beq_self_eq_true, if_true, R.key, digestWordsEqNat_self]
  exact hcore

/-- The strict readers' well-formedness (`Refine.Range.StrictWf`). -/
theorem strictWfLeaves : StrictWfLeaves where
  pinning := fun _ h => readSystem_pinning_lt h
  preamble := fun _ _ _ h hp => aggrCheckPreamble_wf h hp
  proofs := fun s n h => readShardProofVecN_wf s n h

/-- **The range assembly**: every batch the circuit accepts piecewise by a range tree, in the
mirror's statement `RangeAccepted`, is accepted whole. -/
theorem rangeAssembly : RangeAssembly := rangeAssembly_of strictWfLeaves

end Refine.Range
