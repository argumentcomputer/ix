import IxCCAiur.Compression.Oracle.CompressWrapPureG
import IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG
import IxCCAiur.Compression.WireBridge.MmcsCanonical
import IxCCAiur.Compression.WireBridge.MmcsPath
import IxCCAiur.Compression.WireBridge.MmcsOpening
import IxCCAiur.Compression.WireBridge.PrunedWalk
import IxCCAiur.Compression.WireBridge.PrunedMmcs
import Cryptix.CertiFRI.P3.VerifyBytes

/-! # Oracle-parametric MMCS wire bridge (`Oracle.Wb.MmcsG`)

Lifts the hash- and MMCS-touching definitions and theorems of the five `WireBridge` MMCS modules
(`MmcsCanonical`, `MmcsPath`, `MmcsOpening`, `PrunedWalk`, `PrunedMmcs`) together with the
auxiliary `CompressWrapCoreSpec` soundness predicates (`MmcsStep`, `MmcsPathValid`,
`mmcsVerifyMulti_sound`) from concrete Protocol `v6` keyed BLAKE3 to an arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn` (`Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest`).

All hash-free definitions and lemmas (`CanonWhere`, `flattenRowChecked_*`, `Frontier` merge/split/
sort lemmas, `RowsShape`, `AllShape`, `RowsRel`, `HeightsRel`, `PNode`, `PNodeRel`, `PrunedLeaves`,
`depthOk`, etc.) are reused directly from `WireBridge` and `CompressWrapSpec` without duplication.

## Contents

1. **Oracle-parametric Protocol `v6` instantiations:** `v6HasherOf`, `v6Ext3HasherOf`,
   `v6InputMmcsOf`, `v6FriMmcsOf`, and `challenger3V6BatchOf`, with `*_keyedDigest` recovery
   lemmas at `Cryptix.CertiFRI.P3.Encoding.keyedDigest`.
2. **Core MMCS path soundness (`CompressWrapCoreSpec` + `MmcsPath` frontier lemmas):**
   `MmcsStepG`, `MmcsPathValidG`, `frontierLevelFuelG_sound`, `frontierLeavesG_sound`,
   `frontierLeavesG_ok_zero_or_one`, `frontierFoldG_ok_zero_or_one`,
   `frontierLevelFuelG_ok_zero_or_one`, `frontierLevelFuelG_rows`, `frontierLeavesG_rows`,
   `frontierFoldG_sound`, `mmcsVerifyMultiG_sound`, `mmcsVerifyMultiG_zero_or_one`, and
   `mmcsVerifyMultiG_len`.
3. **Canonical opened words (`MmcsCanonical`):** `injectMaybeG_canon`, `leafHashAtG_canon`,
   `mmcsPathValidG_canon`, and `mmcsVerifyMultiG_words3Ok`.
4. **Per-query authentication paths (`MmcsPath`):** `injectMaybeG_congr`, `MPathG` (with
   `MPathG_zero`, `MPathG_succ`, `MPathG.length`, `MPathG.congr`), `frontierFoldG_paths`, and
   `mmcsVerifyMultiG_paths`.
5. **CertiFRI Merkle opening and binding (`MmcsOpening`):** `leafHashAtG_eq`, `compressOrderedG_eq`
   (in `Merkle.parent` form, lifting `WireBridge.compressOrdered_eq`; see
   `CompressWrapCoreSpecG.compressOrderedG_eq` for the raw conditional form), `injectMaybeG_eq`,
   `MPathG_climb`, `mmcsVerifyMultiG_verifyOpenings`, `mmcsVerifyMultiG_verifyOpenings_ext3`,
   `mmcsVerifyMultiG_binding`, `leafHashAtG_split`, `MPathG_split`, and `leafHashAtG_of_lt`.
6. **Pruned-walk simulation (`PrunedWalk`):** `ascendG_single`, `ascendG_pair`, `ascendG_unpaired`,
   `BelowOkG`, `belowOkG_parent`, `pNodeRelG_parent`, `ascendG_sim`, and `walkG_sim`.
7. **Pruned MMCS acceptance (`PrunedMmcs`):** `frontierLeavesG_mem`, `mmcsVerifyMultiG_unfold`,
   and `mmcsVerifyMultiG_prunedMmcs`.
8. **Concrete `keyedDigest` specialization checks** and inline `#print axioms` guards on the five
   headline theorems.

## Relation to `v6InputMmcsOf G` and `v6Ext3HasherOf G`

* For base-field (`Goldilocks`) batches, `v6InputMmcsOf G` is defined as
  `prunedMmcs (v6HasherOf G)` where `v6HasherOf G = ByteOracle.baseHasherOf .v6Batch G`, so
  `mmcsVerifyMultiG_prunedMmcs` directly gives `(v6InputMmcsOf G).verifyMultiBatch ... = true`.
* For cubic-extension (`GoldilocksExt3`) FRI commit-phase batches, `v6Ext3HasherOf G` is
  `ByteOracle.ext3HasherOf .v6Batch G` (which hashes each row via `Encoding.flatten3` and shares
  the same 2-to-1 node compression as `v6HasherOf G`). Combining `mmcsVerifyMultiG_verifyOpenings`
  with `CompressWrapCoreSpecG.verifyOpenings_ext3Of .v6Batch G` yields
  `mmcsVerifyMultiG_verifyOpenings_ext3`.
-/

set_option autoImplicit false

namespace WireBridgeG

open StarkWire CompressWrapPure CompressWrapSpec
open CompressWrapPureG hiding injectMaybeG_congr
open WireBridge WireBridge.Frontier
open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-! ## Section 1: Oracle-parametric `v6` hashers, MMCS schemes, and challenger -/

/-- The base-row MMCS hasher of the pinned verifier with keyed BLAKE3 answered by `G`. -/
abbrev v6HasherOf (G : ByteOracleFn) : MerkleHasher Goldilocks Digest :=
  ByteOracle.baseHasherOf .v6Batch G

/-- The cubic-extension MMCS hasher of the pinned verifier with keyed BLAKE3 answered by `G`. -/
abbrev v6Ext3HasherOf (G : ByteOracleFn) : MerkleHasher GoldilocksExt3 Digest :=
  ByteOracle.ext3HasherOf .v6Batch G

/-- The trace commitment scheme (`v6InputMmcs`) with keyed BLAKE3 answered by `G`. -/
abbrev v6InputMmcsOf (G : ByteOracleFn) : Mmcs Goldilocks Digest :=
  prunedMmcs (v6HasherOf G)

/-- The FRI commit-phase commitment scheme (`v6FriMmcs`) with keyed BLAKE3 answered by `G`. -/
abbrev v6FriMmcsOf (G : ByteOracleFn) : Mmcs GoldilocksExt3 Digest :=
  prunedMmcs (v6Ext3HasherOf G)

/-- The `v6` batch-proof challenger (`challenger3V6Batch`) with keyed BLAKE3 answered by `G`. -/
abbrev challenger3V6BatchOf (G : ByteOracleFn) :
    Challenger Cryptix.CertiFRI.P3.ChallengerState Goldilocks GoldilocksExt3 Digest :=
  ByteOracle.challengerOf .v6Batch G

theorem v6HasherOf_keyedDigest :
    v6HasherOf Encoding.keyedDigest = v6Hasher :=
  ByteOracle.baseHasherOf_keyedDigest .v6Batch

theorem v6Ext3HasherOf_keyedDigest :
    v6Ext3HasherOf Encoding.keyedDigest = ext3HasherSep .v6Batch :=
  ByteOracle.ext3HasherOf_keyedDigest .v6Batch

theorem v6InputMmcsOf_keyedDigest :
    v6InputMmcsOf Encoding.keyedDigest = v6InputMmcs :=
  congrArg prunedMmcs v6HasherOf_keyedDigest

theorem v6FriMmcsOf_keyedDigest :
    v6FriMmcsOf Encoding.keyedDigest = v6FriMmcs :=
  congrArg prunedMmcs v6Ext3HasherOf_keyedDigest

theorem v6InputMmcsOf_verifyMultiBatch_keyedDigest (root : Digest) (dims : Array Dimensions)
    (idxs : Array Nat) (opened : Array (Array (Array Goldilocks))) (pp : PrunedPaths Digest) :
    (v6InputMmcsOf Encoding.keyedDigest).verifyMultiBatch root dims idxs opened pp =
      v6InputMmcs.verifyMultiBatch root dims idxs opened pp :=
  congrArg (fun H : MerkleHasher Goldilocks Digest =>
    (prunedMmcs H).verifyMultiBatch root dims idxs opened pp) v6HasherOf_keyedDigest

theorem v6FriMmcsOf_verifyMultiBatch_keyedDigest (root : Digest) (dims : Array Dimensions)
    (idxs : Array Nat) (opened : Array (Array (Array GoldilocksExt3))) (pp : PrunedPaths Digest) :
    (v6FriMmcsOf Encoding.keyedDigest).verifyMultiBatch root dims idxs opened pp =
      v6FriMmcs.verifyMultiBatch root dims idxs opened pp :=
  congrArg (fun H : MerkleHasher GoldilocksExt3 Digest =>
    (prunedMmcs H).verifyMultiBatch root dims idxs opened pp) v6Ext3HasherOf_keyedDigest

theorem challenger3V6BatchOf_keyedDigest :
    challenger3V6BatchOf Encoding.keyedDigest = challenger3V6Batch := rfl

/-! ## Section 2: Oracle-parametric frontier and core MMCS soundness -/

/-- One authenticated upward MMCS Merkle step from `node` to `parent` at tree level `k`, using
oracle `G` (`compressOrderedG G` + `injectMaybeG G`). -/
def MmcsStepG (G : ByteOracleFn) (lhs : NatList) (k : Nat) (node parent : FrontierNode) : Prop :=
  ∃ b restBits sib,
    node.bits = .cons b restBits ∧
    (b = 0 ∨ b = 1) ∧
    parent.idx = bitsToNum restBits ∧
    parent.bits = restBits ∧
    selectRowsLe parent.rows lhs k = selectRowsLe node.rows lhs k ∧
    let inj := injectMaybeG G parent.rows lhs k (compressOrderedG G b node.digest sib)
    inj.ok = 1 ∧ parent.digest = inj.digest

/-- Valid `levels`-step MMCS authentication path from `node` to the unique Merkle cap root `root`
under oracle `G`. -/
def MmcsPathValidG (G : ByteOracleFn) : Nat → NatList → FrontierNode → DigestBytes → Prop
  | 0, _, node, root => node.idx = 0 ∧ node.digest = root
  | levels + 1, lhs, node, root =>
    ∃ parent : FrontierNode,
      MmcsStepG G lhs levels node parent ∧
      MmcsPathValidG G levels lhs parent root

theorem MmcsStepG_keyedDigest (lhs : NatList) (k : Nat) (node parent : FrontierNode) :
    MmcsStepG Encoding.keyedDigest lhs k node parent ↔ MmcsStep lhs k node parent := by
  simp only [MmcsStepG, MmcsStep, CompressWrapPureG.compressOrderedG_keyedDigest,
    CompressWrapPureG.injectMaybeG_keyedDigest]

theorem MmcsPathValidG_keyedDigest :
    ∀ (levels : Nat) (lhs : NatList) (node : FrontierNode) (root : DigestBytes),
      MmcsPathValidG Encoding.keyedDigest levels lhs node root ↔
        MmcsPathValid levels lhs node root
  | 0, _, _, _ => Iff.rfl
  | levels + 1, lhs, node, root => by
    simp only [MmcsPathValidG, MmcsPathValid, MmcsStepG_keyedDigest,
      MmcsPathValidG_keyedDigest levels]

theorem frontierLevelFuelG_sound (G : ByteOracleFn) (lhs : NatList) (levels : Nat) :
    ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList),
      FrontierAllWF (levels + 1) nodes →
      FrontierStrictlySorted nodes →
      (frontierLevelFuelG G fuel nodes proof lhs levels).ok = 1 →
      let out := (frontierLevelFuelG G fuel nodes proof lhs levels).nodes
      FrontierAllWF levels out ∧
      FrontierStrictlySorted out ∧
      (∀ p, FrontierMem p out → ∃ n, FrontierMem n nodes ∧ n.idx / 2 = p.idx) ∧
      (∀ n, FrontierMem n nodes → ∃ p, FrontierMem p out ∧ MmcsStepG G lhs levels n p)
  | 0, _, _, _, _, hok => by simp [frontierLevelFuelG] at hok
  | fuel + 1, .nil, proof, _, _, _ =>
    ⟨trivial, trivial, (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | fuel + 1, .cons a rest, proof, ⟨hwa, hwr⟩, hsort, hok => by
    rcases haBits : a.bits with _ | ⟨abit, aParentBits⟩
    · have := hwa.2.1; rw [haBits] at this; simp [bitListLen] at this
    have hab01 : abit = 0 ∨ abit = 1 := by
      have := hwa.1; rw [haBits] at this; exact this.1
    have haParentWF : ValidBits aParentBits ∧ bitListLen aParentBits = levels := by
      have h1 := hwa.1; have h2 := hwa.2.1
      rw [haBits] at h1 h2; simp only [ValidBits, bitListLen] at h1 h2
      exact ⟨h1.2, by omega⟩
    have haIdxDiv : a.idx / 2 = bitsToNum aParentBits := by
      have := hwa.2.2; rw [haBits] at this; simp only [bitsToNum] at this
      rcases hab01 with rfl | rfl <;> omega
    cases rest with
    | nil =>
      cases proof with
      | nil =>
        unfold frontierLevelFuelG at hok; dsimp only at hok; rw [haBits] at hok; simp at hok
      | cons sib prest =>
        unfold frontierLevelFuelG at hok ⊢
        dsimp only at hok ⊢
        rw [haBits] at hok ⊢
        dsimp only at hok ⊢
        refine ⟨⟨⟨haParentWF.1, haParentWF.2, rfl⟩, trivial⟩, trivial, ?_, ?_⟩
        · intro p hp
          rcases hp with rfl | hm
          · exact ⟨a, Or.inl rfl, haIdxDiv⟩
          · cases hm
        · intro n hn
          rcases hn with rfl | hm
          · exact ⟨_, Or.inl rfl, ⟨abit, aParentBits, sib, haBits, hab01, rfl, rfl, rfl, hok, rfl⟩⟩
          · cases hm
    | cons b brest =>
      rcases hwr with ⟨hwb, hwbr⟩
      rcases hbBits : b.bits with _ | ⟨bbit, bParentBits⟩
      · have := hwb.2.1; rw [hbBits] at this; simp [bitListLen] at this
      have hbb01 : bbit = 0 ∨ bbit = 1 := by
        have := hwb.1; rw [hbBits] at this; exact this.1
      have hbParentWF : ValidBits bParentBits ∧ bitListLen bParentBits = levels := by
        have h1 := hwb.1; have h2 := hwb.2.1
        rw [hbBits] at h1 h2; simp only [ValidBits, bitListLen] at h1 h2
        exact ⟨h1.2, by omega⟩
      have hbIdxDiv : b.idx / 2 = bitsToNum bParentBits := by
        have := hwb.2.2; rw [hbBits] at this; simp only [bitsToNum] at this
        rcases hbb01 with rfl | rfl <;> omega
      unfold frontierLevelFuelG at hok ⊢
      dsimp only at hok ⊢
      rw [haBits, hbBits] at hok ⊢
      dsimp only at hok ⊢
      by_cases hpar : bitsToNum aParentBits = bitsToNum bParentBits
      · rw [ite_eq_left (beq_iff_eq.mpr hpar)] at hok ⊢
        dsimp only at hok ⊢
        set sameOk := assertSameClaims (selectRowsLe a.rows lhs levels) (selectRowsLe b.rows lhs levels)
        set merged := injectMaybeG G a.rows lhs levels (v6MerkleCompressG G a.digest b.digest)
        generalize htailEq : frontierLevelFuelG G fuel brest proof lhs levels = tail at hok ⊢
        have hfl : sameOk = 1 ∧ merged.ok = 1 ∧ tail.ok = 1 := by
          by_cases h1 : sameOk = 1
          · by_cases h2 : merged.ok = 1
            · by_cases h3 : tail.ok = 1
              · exact ⟨h1, h2, h3⟩
              · have h3f : (tail.ok == 1) = false := beq_false_of_ne h3; simp [h1, h2, h3f] at hok
            · have h2f : (merged.ok == 1) = false := beq_false_of_ne h2; simp [h1, h2f] at hok
          · have h1f : (sameOk == 1) = false := beq_false_of_ne h1; simp [h1f] at hok
        have hsameRows : selectRowsLe a.rows lhs levels = selectRowsLe b.rows lhs levels :=
          (assertSameClaims_eq_one_iff _ _).mp hfl.1
        have hab0 : abit = 0 ∧ bbit = 1 := by
          have habLt : a.idx < b.idx := hsort.1
          have hae := hwa.2.2; have hbe := hwb.2.2
          rw [haBits] at hae; rw [hbBits] at hbe
          simp only [bitsToNum] at hae hbe
          rcases hab01 with rfl | rfl <;> rcases hbb01 with rfl | rfl <;> omega
        have hparBits : aParentBits = bParentBits :=
          bitsToNum_inj haParentWF.1 hbParentWF.1 (haParentWF.2.trans hbParentWF.2.symm) hpar
        have ih := frontierLevelFuelG_sound G lhs levels fuel brest proof hwbr
          (frontierStrictlySorted_tail (frontierStrictlySorted_tail hsort)) (htailEq.symm ▸ hfl.2.2)
        rw [htailEq] at ih
        refine ⟨⟨⟨haParentWF.1, haParentWF.2, rfl⟩, ih.1⟩, ?_, ?_, ?_⟩
        · refine frontierStrictlySorted_cons_of_lt ?_ ih.2.1
          intro p hp
          obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hp
          have hbn : b.idx < n.idx := frontierStrictlySorted_lt_of_mem hsort.2 hnm
          have hbe := hwb.2.2; rw [hbBits, hab0.2] at hbe; simp only [bitsToNum] at hbe
          dsimp only
          omega
        · intro p hp
          rcases hp with rfl | hpt
          · exact ⟨a, Or.inl rfl, haIdxDiv⟩
          · obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hpt
            exact ⟨n, Or.inr (Or.inr hnm), hndiv⟩
        · intro n hn
          rcases hn with rfl | rfl | hnbr
          · refine ⟨_, Or.inl rfl, ⟨abit, aParentBits, b.digest, haBits, hab01, rfl, rfl, rfl, ?_, ?_⟩⟩
            · simp only [compressOrderedG, hab0.1, beq_self_eq_true, ↓reduceIte]; exact hfl.2.1
            · simp only [compressOrderedG, hab0.1, beq_self_eq_true, ↓reduceIte]; rfl
          · refine ⟨_, Or.inl rfl, ⟨bbit, bParentBits, a.digest, hbBits, hbb01, hpar, hparBits, hsameRows, ?_, ?_⟩⟩
            · simp only [compressOrderedG, hab0.2, show ((1 : Nat) == 0) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]; exact hfl.2.1
            · simp only [compressOrderedG, hab0.2, show ((1 : Nat) == 0) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]; rfl
          · obtain ⟨p, hpm, hstep⟩ := ih.2.2.2 n hnbr
            exact ⟨p, Or.inr hpm, hstep⟩
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact hpar)] at hok ⊢
        cases proof with
        | nil => simp at hok
        | cons sib prest =>
          dsimp only at hok ⊢
          set merged := injectMaybeG G a.rows lhs levels (compressOrderedG G abit a.digest sib)
          generalize htailEq : frontierLevelFuelG G fuel (.cons b brest) prest lhs levels = tail at hok ⊢
          have hfl : merged.ok = 1 ∧ tail.ok = 1 := by
            by_cases h1 : merged.ok = 1
            · by_cases h2 : tail.ok = 1
              · exact ⟨h1, h2⟩
              · have h2f : (tail.ok == 1) = false := beq_false_of_ne h2; simp [h1, h2f] at hok
            · have h1f : (merged.ok == 1) = false := beq_false_of_ne h1; simp [h1f] at hok
          have ih := frontierLevelFuelG_sound G lhs levels fuel (.cons b brest) prest ⟨hwb, hwbr⟩
            hsort.2 (htailEq.symm ▸ hfl.2)
          rw [htailEq] at ih
          refine ⟨⟨⟨haParentWF.1, haParentWF.2, rfl⟩, ih.1⟩, ?_, ?_, ?_⟩
          · refine frontierStrictlySorted_cons_of_lt ?_ ih.2.1
            intro p hp
            obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hp
            have hlt_ab : bitsToNum aParentBits < bitsToNum bParentBits := by
              have : a.idx < b.idx := hsort.1; omega
            dsimp only
            rcases hnm with rfl | hnbr
            · omega
            · have hbn : b.idx < n.idx := frontierStrictlySorted_lt_of_mem hsort.2 hnbr
              omega
          · intro p hp
            rcases hp with rfl | hpt
            · exact ⟨a, Or.inl rfl, haIdxDiv⟩
            · obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hpt
              exact ⟨n, Or.inr hnm, hndiv⟩
          · intro n hn
            rcases hn with rfl | hrest
            · exact ⟨_, Or.inl rfl, ⟨abit, aParentBits, sib, haBits, hab01, rfl, rfl, rfl, hfl.1, rfl⟩⟩
            · obtain ⟨p, hpm, hstep⟩ := ih.2.2.2 n hrest
              exact ⟨p, Or.inr hpm, hstep⟩

theorem frontierLeavesG_sound (G : ByteOracleFn) (lhs : NatList) (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3),
      ValidQueryIndices logMax indices →
      (frontierLeavesG G indices rows lhs logMax).ok = 1 →
      let out := (frontierLeavesG G indices rows lhs logMax).nodes
      FrontierAllWF logMax out ∧
      (∀ idxBits qRows, QueryPairMem idxBits qRows indices rows →
        (leafHashAtG G qRows lhs logMax).ok = 1 ∧
        FrontierMem { idx := bitsToNum idxBits, bits := idxBits, rows := qRows,
                      digest := (leafHashAtG G qRows lhs logMax).digest } out)
  | .nil, .nil, _, _ => ⟨trivial, fun _ _ hm => by cases hm⟩
  | .nil, .cons _ _, _, hok => by simp [frontierLeavesG] at hok
  | .cons _ _, .nil, _, hok => by simp [frontierLeavesG] at hok
  | .cons bits irest, .cons r rrest, ⟨hvb, hlb, hvrest⟩, hok => by
    unfold frontierLeavesG at hok ⊢
    dsimp only at hok ⊢
    set d := leafHashAtG G r lhs logMax
    generalize htEq : frontierLeavesG G irest rrest lhs logMax = tail at hok ⊢
    have hfl : d.ok = 1 ∧ tail.ok = 1 := by
      by_cases h1 : d.ok = 1
      · by_cases h2 : tail.ok = 1
        · exact ⟨h1, h2⟩
        · have h2f : (tail.ok == 1) = false := beq_false_of_ne h2; simp [h1, h2f] at hok
      · have h1f : (d.ok == 1) = false := beq_false_of_ne h1; simp [h1f] at hok
    have ih := frontierLeavesG_sound G lhs logMax irest rrest hvrest (htEq.symm ▸ hfl.2)
    rw [htEq] at ih
    refine ⟨⟨⟨hvb, hlb, rfl⟩, ih.1⟩, ?_⟩
    intro idxBits qRows hm
    rcases hm with ⟨rfl, rfl⟩ | hmr
    · exact ⟨hfl.1, Or.inl rfl⟩
    · obtain ⟨hd, hmem⟩ := ih.2 idxBits qRows hmr
      exact ⟨hd, Or.inr hmem⟩

theorem frontierLeavesG_ok_zero_or_one (G : ByteOracleFn) (lhs : NatList) (logMax : Nat) :
    ∀ indices rows, (frontierLeavesG G indices rows lhs logMax).ok = 0 ∨
      (frontierLeavesG G indices rows lhs logMax).ok = 1
  | .nil, .nil => Or.inr rfl
  | .nil, .cons _ _ => Or.inl rfl
  | .cons _ _, .nil => Or.inl rfl
  | .cons _ _, .cons _ _ => by
    unfold frontierLeavesG; dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem frontierFoldG_ok_zero_or_one (G : ByteOracleFn) (lhs : NatList) :
    ∀ levels nodes proof, (frontierFoldG G nodes proof lhs levels).ok = 0 ∨
      (frontierFoldG G nodes proof lhs levels).ok = 1
  | 0, _, _ => Or.inr rfl
  | levels + 1, nodes, proof => by
    unfold frontierFoldG; dsimp only; split
    · exact Or.inl rfl
    · exact frontierFoldG_ok_zero_or_one G lhs levels _ _

theorem frontierLevelFuelG_ok_zero_or_one (G : ByteOracleFn) (lhs : NatList) (levels : Nat) :
    ∀ f ns pr,
      (frontierLevelFuelG G f ns pr lhs levels).ok = 0 ∨
      (frontierLevelFuelG G f ns pr lhs levels).ok = 1 := by
  intro f; induction f with
  | zero => intro _ _; exact Or.inl rfl
  | succ f _ =>
    intro ns pr; unfold frontierLevelFuelG
    cases ns with
    | nil => exact Or.inr rfl
    | cons a rest =>
      dsimp only
      cases ha : a.bits with
      | nil => exact Or.inl rfl
      | cons abit aPB =>
        dsimp only
        cases rest with
        | nil =>
          cases pr with
          | nil => exact Or.inl rfl
          | cons sib prest =>
            dsimp only
            unfold injectMaybeG; split
            · exact Or.inr rfl
            · unfold leafHashAtG
              rw [CompressWrapCoreSpecG.v6MerkleLeafHashCheckedG_ok]
              cases selectRows a.rows lhs levels with
              | nil => exact Or.inr rfl
              | cons r rr =>
                unfold flattenRowsChecked; dsimp only
                by_cases hfc : ((flattenRowChecked r (flattenRowsChecked rr).bytes).ok == 1 &&
                    (flattenRowsChecked rr).ok == 1) = true
                · rw [ite_eq_left hfc]; exact Or.inr rfl
                · rw [ite_eq_right hfc]; exact Or.inl rfl
        | cons b brest =>
          dsimp only
          cases hb : b.bits with
          | nil => exact Or.inl rfl
          | cons _ bPB =>
            dsimp only
            by_cases hp : bitsToNum aPB = bitsToNum bPB
            · rw [ite_eq_left (beq_iff_eq.mpr hp)]; dsimp only
              by_cases hc : (assertSameClaims (selectRowsLe a.rows lhs levels)
                  (selectRowsLe b.rows lhs levels) == 1 &&
                  (injectMaybeG G a.rows lhs levels (v6MerkleCompressG G a.digest b.digest)).ok == 1 &&
                  (frontierLevelFuelG G f brest pr lhs levels).ok == 1) = true
              · rw [ite_eq_left hc]; exact Or.inr rfl
              · rw [ite_eq_right hc]; exact Or.inl rfl
            · rw [ite_eq_right (by rw [beq_iff_eq]; exact hp)]
              cases pr with
              | nil => exact Or.inl rfl
              | cons sib prest =>
                dsimp only
                by_cases hc : ((injectMaybeG G a.rows lhs levels
                    (compressOrderedG G abit a.digest sib)).ok == 1 &&
                    (frontierLevelFuelG G f (.cons b brest) prest lhs levels).ok == 1) = true
                · rw [ite_eq_left hc]; exact Or.inr rfl
                · rw [ite_eq_right hc]; exact Or.inl rfl

/-- Every parent the walk computes at one level carries the rows of a node below it. -/
theorem frontierLevelFuelG_rows (G : ByteOracleFn) (lhs : NatList) (levels : Nat) :
    ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList) (p : FrontierNode),
      FrontierMem p (frontierLevelFuelG G fuel nodes proof lhs levels).nodes →
      ∃ n, FrontierMem n nodes ∧ p.rows = n.rows
  | 0, nodes, _, p, hp => ⟨p, by simpa [frontierLevelFuelG] using hp, rfl⟩
  | fuel + 1, nodes, proof, p, hp => by
    unfold frontierLevelFuelG at hp
    cases nodes with
    | nil => exact hp.elim
    | cons a rest =>
      dsimp only at hp
      cases ha : a.bits with
      | nil => rw [ha] at hp; exact hp.elim
      | cons abit aPB =>
        rw [ha] at hp
        dsimp only at hp
        cases rest with
        | nil =>
          cases proof with
          | nil => exact hp.elim
          | cons sib prest =>
            rcases hp with rfl | hp
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact hp.elim
        | cons b brest =>
          dsimp only at hp
          cases hb : b.bits with
          | nil => rw [hb] at hp; exact hp.elim
          | cons bbit bPB =>
            rw [hb] at hp
            dsimp only at hp
            split at hp
            · rcases hp with rfl | hp
              · exact ⟨a, Or.inl rfl, rfl⟩
              · obtain ⟨n, hn, hr⟩ := frontierLevelFuelG_rows G lhs levels fuel brest proof p hp
                exact ⟨n, Or.inr (Or.inr hn), hr⟩
            · cases proof with
              | nil => exact hp.elim
              | cons sib prest =>
                rcases hp with rfl | hp
                · exact ⟨a, Or.inl rfl, rfl⟩
                · obtain ⟨n, hn, hr⟩ :=
                    frontierLevelFuelG_rows G lhs levels fuel (.cons b brest) prest p hp
                  exact ⟨n, Or.inr hn, hr⟩

/-- Every leaf of the frontier carries the rows of a query. -/
theorem frontierLeavesG_rows (G : ByteOracleFn) (lhs : NatList) (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3) (n : FrontierNode),
      FrontierMem n (frontierLeavesG G indices rows lhs logMax).nodes →
      n.rows ∈ WireBridge.u64List3ToList rows
  | .nil, .nil, _, hn => hn.elim
  | .nil, .cons _ _, _, hn => hn.elim
  | .cons _ _, .nil, _, hn => hn.elim
  | .cons _ irest, .cons r rrest, n, hn => by
    unfold frontierLeavesG at hn
    dsimp only at hn
    rcases hn with rfl | hn
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (frontierLeavesG_rows G lhs logMax irest rrest n hn)

theorem frontierFoldG_sound (G : ByteOracleFn) (lhs : NatList) :
    ∀ (levels : Nat) (nodes : FrontierList) (proof : DigestBytesList) (root : FrontierNode),
      FrontierAllWF levels nodes →
      FrontierStrictlySorted nodes →
      (frontierFoldG G nodes proof lhs levels).ok = 1 →
      (frontierFoldG G nodes proof lhs levels).nodes = .cons root .nil →
      root.idx = 0 →
      ∀ n, FrontierMem n nodes → MmcsPathValidG G levels lhs n root.digest
  | 0, nodes, _, root, _, _, _, hnodes, hidx0, n, hm => by
    unfold frontierFoldG at hnodes
    dsimp only at hnodes
    rw [hnodes] at hm
    rcases hm with rfl | hm2
    · exact ⟨hidx0, rfl⟩
    · cases hm2
  | levels + 1, nodes, proof, root, hwf, hsort, hok, hnodes, hidx0, n, hm => by
    unfold frontierFoldG at hok hnodes
    dsimp only at hok hnodes
    have hst01 := frontierLevelFuelG_ok_zero_or_one G lhs levels (frontierLen nodes + 1) nodes proof
    generalize hstEq : frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs levels = st
      at hok hnodes hst01
    rcases hst01 with hst0 | hst1
    · simp [hst0] at hok
    · have hstf : (st.ok == 0) = false := by rw [hst1]; rfl
      simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hok hnodes
      have hlev := frontierLevelFuelG_sound G lhs levels (frontierLen nodes + 1) nodes proof hwf
        hsort (hstEq.symm ▸ hst1)
      rw [hstEq] at hlev
      obtain ⟨p, hpm, hstep⟩ := hlev.2.2.2 n hm
      exact ⟨p, hstep, frontierFoldG_sound G lhs levels st.nodes st.proof root hlev.1 hlev.2.1 hok
        hnodes hidx0 p hpm⟩

private theorem mmcsVerifyMultiG_unfold_idx (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat} (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    let leaves := frontierLeavesG G indices rows lhs logMax
    let sorted := frontierSortFuel (frontierLen leaves.nodes + 2) leaves.nodes
    let fold := frontierFoldG G sorted.nodes proof lhs logMax
    u64List3Len rows = bitListListLen indices ∧ leaves.ok = 1 ∧ sorted.ok = 1 ∧ fold.ok = 1 ∧
      fold.proof = .nil ∧
      ∃ root, fold.nodes = .cons root .nil ∧ root.idx = 0 ∧ cap = .cons root.digest .nil := by
  unfold mmcsVerifyMultiG at hok
  by_cases hlen : u64List3Len rows ≠ bitListListLen indices
  · rw [ite_eq_left (bne_iff_ne.mpr hlen)] at hok; cases hok
  rw [ite_eq_right (by rw [bne_iff_ne]; exact hlen)] at hok
  dsimp only at hok ⊢
  refine ⟨by omega, ?_⟩
  have hl01 := frontierLeavesG_ok_zero_or_one G lhs logMax indices rows
  generalize frontierLeavesG G indices rows lhs logMax = leavesRes at hok hl01 ⊢
  rcases hl01 with hl0 | hl1
  · simp [hl0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq, hl1]; omega)] at hok
  have hs01 := frontierSortFuel_ok_zero_or_one (frontierLen leavesRes.nodes + 2) leavesRes.nodes
  generalize frontierSortFuel (frontierLen leavesRes.nodes + 2) leavesRes.nodes = sortedRes
    at hok hs01 ⊢
  rcases hs01 with hs0 | hs1
  · simp [hs0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq, hs1]; omega)] at hok
  have hf01 := frontierFoldG_ok_zero_or_one G lhs logMax sortedRes.nodes proof
  generalize frontierFoldG G sortedRes.nodes proof lhs logMax = foldRes at hok hf01 ⊢
  rcases hf01 with hf0 | hf1
  · simp [hf0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq, hf1]; omega)] at hok
  refine ⟨hl1, hs1, hf1, ?_⟩
  cases hpr : foldRes.proof with
  | cons _ _ => rw [hpr] at hok; cases hok
  | nil =>
    rw [hpr] at hok
    refine ⟨rfl, ?_⟩
    cases hfn : foldRes.nodes with
    | nil => rw [hfn] at hok; cases hok
    | cons root noMore =>
      rw [hfn] at hok
      cases noMore with
      | cons _ _ => cases hok
      | nil =>
        dsimp only at hok
        by_cases hidx : root.idx ≠ 0
        · rw [ite_eq_left (bne_iff_ne.mpr hidx)] at hok; cases hok
        have hidx0 : root.idx = 0 := Classical.not_not.mp hidx
        rw [ite_eq_right (by rw [bne_iff_ne]; exact hidx)] at hok
        cases cap with
        | nil => cases hok
        | cons expected capRest =>
          cases capRest with
          | cons _ _ => cases hok
          | nil =>
            have hexp : expected = root.digest :=
              (digestBytesEq_eq_one_iff expected root.digest).mp hok
            exact ⟨root, rfl, hidx0, by rw [hexp]⟩

/-- **Batched pruned MMCS verification soundness (arbitrary `G`)**: lifts
`CompressWrapSpec.mmcsVerifyMulti_sound` to `mmcsVerifyMultiG G`. -/
theorem mmcsVerifyMultiG_sound (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (hvIdx : ValidQueryIndices logMax indices)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    u64List3Len rows = bitListListLen indices ∧
    ∃ expected : DigestBytes,
      cap = .cons expected .nil ∧
      (∀ idxBits qRows, QueryPairMem idxBits qRows indices rows →
        (leafHashAtG G qRows lhs logMax).ok = 1 ∧
        MmcsPathValidG G logMax lhs
          { idx := bitsToNum idxBits, bits := idxBits, rows := qRows,
            digest := (leafHashAtG G qRows lhs logMax).digest }
          expected) ∧
      (∀ idx1 r1 idx2 r2,
        QueryPairMem idx1 r1 indices rows →
        QueryPairMem idx2 r2 indices rows →
        bitsToNum idx1 = bitsToNum idx2 →
        r1 = r2 ∧ (leafHashAtG G r1 lhs logMax).digest = (leafHashAtG G r2 lhs logMax).digest) := by
  obtain ⟨hlenEq, hl1, hs1, hf1, -, root, hfn, hidx0, hcapEq⟩ := mmcsVerifyMultiG_unfold_idx G hok
  have hleaves := frontierLeavesG_sound G lhs logMax indices rows hvIdx hl1
  have hsorted := frontierSortFuel_sound logMax _ _ hleaves.1 (by omega) hs1
  have hfold := frontierFoldG_sound G lhs logMax _ proof root hsorted.1 hsorted.2.1 hf1 hfn hidx0
  refine ⟨hlenEq, root.digest, hcapEq, ?_, ?_⟩
  · intro idxBits qRows hm
    obtain ⟨hlok, hmem⟩ := hleaves.2 idxBits qRows hm
    exact ⟨hlok, hfold _ ((hsorted.2.2 _).mpr hmem)⟩
  · intro idx1 r1 idx2 r2 hm1 hm2 hidxEq
    obtain ⟨_, hmem1⟩ := hleaves.2 idx1 r1 hm1
    obtain ⟨_, hmem2⟩ := hleaves.2 idx2 r2 hm2
    have heqNode := frontierStrictlySorted_unique hsorted.2.1 _ _
      ((hsorted.2.2 _).mpr hmem1) ((hsorted.2.2 _).mpr hmem2) hidxEq
    exact ⟨congrArg FrontierNode.rows heqNode, congrArg FrontierNode.digest heqNode⟩

/-- `mmcsVerifyMultiG` returns a boolean flag in `{0, 1}`. -/
theorem mmcsVerifyMultiG_zero_or_one (G : ByteOracleFn) (c : DigestBytesList) (r : U64List3)
    (l : NatList) (i : BitListList) (p : DigestBytesList) (m : Nat) :
    mmcsVerifyMultiG G c r l i p m = 0 ∨ mmcsVerifyMultiG G c r l i p m = 1 := by
  unfold mmcsVerifyMultiG
  split
  · exact Or.inl rfl
  · dsimp only; split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · split
                · exact Or.inl rfl
                · split
                  · exact Or.inl rfl
                  · split
                    · exact Or.inl rfl
                    · unfold digestBytesEq
                      split <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Acceptance of `mmcsVerifyMultiG` enforces equal query row and index counts. -/
theorem mmcsVerifyMultiG_len (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (h : mmcsVerifyMultiG G cap rows lhs indices proof logMax ≠ 0) :
    u64List3Len rows = bitListListLen indices :=
  (mmcsVerifyMultiG_unfold_idx G
    ((mmcsVerifyMultiG_zero_or_one G cap rows lhs indices proof logMax).resolve_left h)).1

/-! ## Section 3: Canonical opened rows (`WireBridge.MmcsCanonical`) -/

/-- An accepted injection at level `k` has canonical rows of height `k`. -/
theorem injectMaybeG_canon (G : ByteOracleFn) {rows : U64ListList} {lhs : NatList} {k : Nat}
    {d : DigestBytes} (h : (injectMaybeG G rows lhs k d).ok = 1) :
    CanonWhere (· = k) rows lhs := by
  unfold injectMaybeG at h
  split at h
  · rename_i hh
    rw [beq_iff_eq, hasHeight_eq_natInList] at hh
    refine CanonWhere.of_forall rows lhs fun h' hm heq => ?_
    subst heq
    rw [hh] at hm
    cases hm
  · exact canonWhere_of_selectRows k rows lhs
      (flattenRowsChecked_words2Ok _
        (by simpa [leafHashAtG, CompressWrapCoreSpecG.v6MerkleLeafHashCheckedG_ok] using h))

theorem leafHashAtG_canon (G : ByteOracleFn) {rows : U64ListList} {lhs : NatList} {k : Nat}
    (h : (leafHashAtG G rows lhs k).ok = 1) : CanonWhere (· = k) rows lhs :=
  canonWhere_of_selectRows k rows lhs
    (flattenRowsChecked_words2Ok _
      (by simpa [leafHashAtG, CompressWrapCoreSpecG.v6MerkleLeafHashCheckedG_ok] using h))

/-- **Rows along an authentication path are canonical**: a valid path of `L` levels from `node`
under oracle `G` has hashed every row of `node` of height below `L`. -/
theorem mmcsPathValidG_canon (G : ByteOracleFn) (lhs : NatList) :
    ∀ (L : Nat) (node : FrontierNode) (root : DigestBytes), MmcsPathValidG G L lhs node root →
      CanonWhere (· < L) node.rows lhs
  | 0, node, _, _ => CanonWhere.of_forall node.rows lhs fun _ _ h => Nat.not_lt_zero _ h
  | L + 1, node, root, ⟨parent, hstep, hpath⟩ => by
    obtain ⟨b, restBits, sib, -, -, -, -, hsel, hinj, -⟩ := hstep
    have hpar : CanonWhere (· ≤ L) parent.rows lhs :=
      CanonWhere.mono (fun h hle => by omega)
        (CanonWhere.or (mmcsPathValidG_canon G lhs L parent root hpath) (injectMaybeG_canon G hinj))
    have hw := selectRowsLe_words2Ok L parent.rows lhs hpar
    rw [hsel] at hw
    exact CanonWhere.mono (fun h hlt => by omega) (canonWhere_of_selectRowsLe L node.rows lhs hw)

/-- **Opened rows of an accepted MMCS opening are canonical (arbitrary `G`)**: lifts
`WireBridge.mmcsVerifyMulti_words3Ok` to `mmcsVerifyMultiG G`. -/
theorem mmcsVerifyMultiG_words3Ok (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (hvIdx : ValidQueryIndices logMax indices)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1)
    (hle : ∀ h, natInList lhs h = 1 → h ≤ logMax)
    (hlen : ∀ q ∈ u64List3ToList rows, u64ListListLen q = natListLen lhs) :
    Words3Ok rows := by
  obtain ⟨hl, expected, -, hpaths, -⟩ := mmcsVerifyMultiG_sound G hvIdx hok
  intro q hq
  obtain ⟨idx, hm⟩ := queryPairMem_of_mem indices rows hl q hq
  obtain ⟨hleaf, hpath⟩ := hpaths idx q hm
  have hc : CanonWhere (fun h => h < logMax ∨ h = logMax) q lhs :=
    CanonWhere.or (mmcsPathValidG_canon G lhs logMax _ expected hpath) (leafHashAtG_canon G hleaf)
  exact hc.words2Ok (fun h hm => by have := hle h hm; omega) (hlen q hq)

/-! ## Section 4: One authentication path per query (`WireBridge.MmcsPath`) -/

/-- The injection at height `k` reads the rows of height `k` only. -/
theorem injectMaybeG_congr (G : ByteOracleFn) {R R' : U64ListList} {lhs : NatList} {k : Nat}
    (d : DigestBytes) (h : selectRows R lhs k = selectRows R' lhs k) :
    injectMaybeG G R lhs k d = injectMaybeG G R' lhs k d := by
  unfold injectMaybeG leafHashAtG
  rw [h]

/-- `MPathG G lhs rows L bits d path root`: lifts `WireBridge.MPath` to oracle `G`. From the node
of digest `d` at the index whose `L` bits (least significant first) are `bits`, the sibling digests
`path` (lowest level first) lead to `root`, injecting `rows` at each level via `injectMaybeG G` and
`compressOrderedG G`. -/
def MPathG (G : ByteOracleFn) (lhs : NatList) (rows : U64ListList) :
    Nat → BitList → DigestBytes → List DigestBytes → DigestBytes → Prop
  | 0, .nil, d, [], root => d = root
  | L + 1, .cons b bits, d, sib :: path, root =>
    (b = 0 ∨ b = 1) ∧ (injectMaybeG G rows lhs L (compressOrderedG G b d sib)).ok = 1 ∧
      MPathG G lhs rows L bits (injectMaybeG G rows lhs L (compressOrderedG G b d sib)).digest
        path root
  | _, _, _, _, _ => False

theorem MPathG_zero {G : ByteOracleFn} {lhs : NatList} {rows : U64ListList}
    {d root : DigestBytes} :
    MPathG G lhs rows 0 .nil d [] root ↔ d = root := by
  simp [MPathG]

theorem MPathG_succ {G : ByteOracleFn} {lhs : NatList} {rows : U64ListList} {L b : Nat}
    {bits : BitList} {d sib root : DigestBytes} {path : List DigestBytes} :
    MPathG G lhs rows (L + 1) (.cons b bits) d (sib :: path) root ↔
      (b = 0 ∨ b = 1) ∧ (injectMaybeG G rows lhs L (compressOrderedG G b d sib)).ok = 1 ∧
        MPathG G lhs rows L bits (injectMaybeG G rows lhs L (compressOrderedG G b d sib)).digest
          path root := by
  simp [MPathG]

theorem MPathG_keyedDigest {lhs : NatList} {rows : U64ListList} :
    ∀ (L : Nat) (bits : BitList) (d : DigestBytes) (path : List DigestBytes) (root : DigestBytes),
      MPathG Encoding.keyedDigest lhs rows L bits d path root ↔
        MPath lhs rows L bits d path root
  | 0, .nil, _, [], _ => Iff.rfl
  | 0, .nil, _, _ :: _, _ => Iff.rfl
  | 0, .cons _ _, _, path, _ => by cases path <;> exact Iff.rfl
  | L + 1, .nil, _, path, _ => by cases path <;> exact Iff.rfl
  | L + 1, .cons _ _, _, [], _ => Iff.rfl
  | L + 1, .cons b bits, d, sib :: path, root => by
    simp only [MPathG_succ, MPath_succ, CompressWrapPureG.compressOrderedG_keyedDigest,
      CompressWrapPureG.injectMaybeG_keyedDigest, MPathG_keyedDigest L]

/-- A path has one sibling and one bit per level. -/
theorem MPathG.length {G : ByteOracleFn} {lhs : NatList} {rows : U64ListList} :
    ∀ (L : Nat) (bits : BitList) (d : DigestBytes) (path : List DigestBytes) (root : DigestBytes),
      MPathG G lhs rows L bits d path root → path.length = L ∧ bitListLen bits = L ∧ ValidBits bits
  | 0, .nil, _, [], _, _ => ⟨rfl, rfl, trivial⟩
  | 0, .nil, _, _ :: _, _, h => by simp [MPathG] at h
  | 0, .cons _ _, _, _, _, h => by cases ‹List DigestBytes› <;> simp [MPathG] at h
  | L + 1, .nil, _, _, _, h => by cases ‹List DigestBytes› <;> simp [MPathG] at h
  | L + 1, .cons _ _, _, [], _, h => by simp [MPathG] at h
  | L + 1, .cons b bits, d, sib :: path, root, h => by
    obtain ⟨hb, -, hp⟩ := MPathG_succ.mp h
    obtain ⟨h1, h2, h3⟩ := MPathG.length L bits _ path root hp
    exact ⟨by simp [h1], by simp [bitListLen, h2]; omega, ⟨hb, h3⟩⟩

/-- A path depends on the rows of the heights below its length only. -/
theorem MPathG.congr {G : ByteOracleFn} {lhs : NatList} {R R' : U64ListList} :
    ∀ (L : Nat) (bits : BitList) (d : DigestBytes) (path : List DigestBytes) (root : DigestBytes),
      (∀ h, h < L → selectRows R lhs h = selectRows R' lhs h) →
      MPathG G lhs R L bits d path root → MPathG G lhs R' L bits d path root
  | 0, .nil, _, [], _, _, hp => hp
  | 0, .nil, _, _ :: _, _, _, hp => by simp [MPathG] at hp
  | 0, .cons _ _, _, _, _, _, hp => by cases ‹List DigestBytes› <;> simp [MPathG] at hp
  | L + 1, .nil, _, _, _, _, hp => by cases ‹List DigestBytes› <;> simp [MPathG] at hp
  | L + 1, .cons _ _, _, [], _, _, hp => by simp [MPathG] at hp
  | L + 1, .cons b bits, d, sib :: path, root, hag, hp => by
    obtain ⟨hb, hok, hp⟩ := MPathG_succ.mp hp
    have he := injectMaybeG_congr G (compressOrderedG G b d sib) (hag L (Nat.lt_succ_self L))
    refine MPathG_succ.mpr ⟨hb, he ▸ hok, ?_⟩
    rw [← he]
    exact MPathG.congr L bits _ path root (fun h hh => hag h (by omega)) hp

/-- **The walk gives one path per node (arbitrary `G`)**: lifts `WireBridge.frontierFold_paths` to
`frontierFoldG G`. -/
theorem frontierFoldG_paths (G : ByteOracleFn) (lhs : NatList) (ws : List Nat) :
    ∀ (levels : Nat) (nodes : FrontierList) (proof : DigestBytesList),
      FrontierAllWF levels nodes → FrontierStrictlySorted nodes → AllShape ws nodes →
      (frontierFoldG G nodes proof lhs levels).ok = 1 →
      ∀ n, FrontierMem n nodes → ∃ f path,
        FrontierMem f (frontierFoldG G nodes proof lhs levels).nodes ∧
        MPathG G lhs n.rows levels n.bits n.digest path f.digest
  | 0, nodes, _, hwf, _, _, _, n, hm => by
    refine ⟨n, [], by simpa [frontierFoldG] using hm, ?_⟩
    have hw := frontierAllWF_mem hwf n hm
    have hb : n.bits = .nil := by
      have h2 := hw.2.1
      cases hnb : n.bits with
      | nil => rfl
      | cons _ _ => rw [hnb] at h2; simp [bitListLen] at h2
    rw [hb]
    exact MPathG_zero.mpr rfl
  | levels + 1, nodes, proof, hwf, hsort, hsh, hok, n, hm => by
    unfold frontierFoldG at hok ⊢
    dsimp only at hok ⊢
    have hst01 := frontierLevelFuelG_ok_zero_or_one G lhs levels (frontierLen nodes + 1) nodes proof
    have hlevRows := frontierLevelFuelG_rows G lhs levels (frontierLen nodes + 1) nodes proof
    generalize hstEq : frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs levels = st
      at hok hst01 hlevRows ⊢
    rcases hst01 with hst0 | hst1
    · simp [hst0] at hok
    · have hstf : (st.ok == 0) = false := by rw [hst1]; rfl
      simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hlev := frontierLevelFuelG_sound G lhs levels (frontierLen nodes + 1) nodes proof hwf
        hsort (hstEq.symm ▸ hst1)
      rw [hstEq] at hlev
      have hshSt : AllShape ws st.nodes := by
        intro p hp
        obtain ⟨n', hn', hr⟩ := hlevRows p hp
        rw [hr]
        exact hsh n' hn'
      obtain ⟨p, hpm, b, restBits, sib, hnb, hb01, -, hpb, hsel, hinj, hpd⟩ := hlev.2.2.2 n hm
      obtain ⟨f, path, hf, hpath⟩ :=
        frontierFoldG_paths G lhs ws levels st.nodes st.proof hlev.1 hlev.2.1 hshSt hok p hpm
      have hagree := selectRows_eq_of_selectRowsLe ws p.rows n.rows lhs (hshSt p hpm) (hsh n hm) hsel
      refine ⟨f, sib :: path, hf, ?_⟩
      rw [hnb]
      have he := injectMaybeG_congr G (compressOrderedG G b n.digest sib)
        (hagree levels (Nat.le_refl _))
      refine MPathG_succ.mpr ⟨hb01, he ▸ hinj, ?_⟩
      rw [← he, ← hpd, ← hpb]
      exact MPathG.congr levels _ _ path _ (fun h hh => hagree h (by omega)) hpath

/-- **One path per query of an accepted MMCS opening (arbitrary `G`)**: lifts
`WireBridge.mmcsVerifyMulti_paths` to `mmcsVerifyMultiG G`. -/
theorem mmcsVerifyMultiG_paths (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (ws : List Nat)
    (hvIdx : ValidQueryIndices logMax indices)
    (hshape : ∀ q ∈ u64List3ToList rows, RowsShape ws q)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    ∃ root : DigestBytes, cap = .cons root .nil ∧
      ∀ idxBits qRows, QueryPairMem idxBits qRows indices rows →
        (leafHashAtG G qRows lhs logMax).ok = 1 ∧
        ∃ path, MPathG G lhs qRows logMax idxBits (leafHashAtG G qRows lhs logMax).digest
          path root := by
  obtain ⟨-, hl1, hs1, hf1, -, root, hfn, -, hcapEq⟩ := mmcsVerifyMultiG_unfold_idx G hok
  have hleaves := frontierLeavesG_sound G lhs logMax indices rows hvIdx hl1
  have hlRows := frontierLeavesG_rows G lhs logMax indices rows
  have hsorted := frontierSortFuel_sound logMax _ _ hleaves.1 (by omega) hs1
  have hshS : AllShape ws _ := fun n hn => hshape _ (hlRows n ((hsorted.2.2 n).mp hn))
  have hpaths := frontierFoldG_paths G lhs ws logMax _ proof hsorted.1 hsorted.2.1 hshS hf1
  refine ⟨root.digest, hcapEq, ?_⟩
  intro idxBits qRows hm
  obtain ⟨hlok, hmem⟩ := hleaves.2 idxBits qRows hm
  obtain ⟨f, path, hf, hp⟩ := hpaths _ ((hsorted.2.2 _).mpr hmem)
  rw [hfn] at hf
  rcases hf with rfl | hf
  · exact ⟨hlok, path, hp⟩
  · exact hf.elim

/-! ## Section 5: CertiFRI Merkle opening and binding (`WireBridge.MmcsOpening`) -/

/-- The mirror's leaf hash of the rows of height `h` is CertiFRI's `groupDigest` under
`v6HasherOf G`. -/
theorem leafHashAtG_eq (G : ByteOracleFn) {q : U64ListList} {lhs : NatList}
    {rows : Array (Array Goldilocks)} {dims : List Dimensions}
    (hq : RowsRel q rows) (hl : HeightsRel lhs dims)
    (hbound : 8 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) (h : Nat) :
    (leafHashAtG G q lhs h).ok = 1 ∧
      (leafHashAtG G q lhs h).digest =
        digestBytesOf (Merkle.groupDigest (v6HasherOf G) dims rows.toList h) := by
  have hrel := selectRows_groupRows (h := h) q rows.toList lhs dims hq hl
  have hlen := groupRows_length_le (h := h) dims rows.toList
  exact CompressWrapCoreSpecG.v6MerkleLeafHashCheckedG_eq G hrel (by omega)

/-- Ordered 2-to-1 compression agrees with `Merkle.parent (v6HasherOf G)`. (For the raw
conditional form, see `CompressWrapCoreSpecG.compressOrderedG_eq`.) -/
theorem compressOrderedG_eq (G : ByteOracleFn) {b : Nat} {bits : BitList} (hb : b = 0 ∨ b = 1)
    (D : Digest) (sib : DigestBytes) :
    compressOrderedG G b (digestBytesOf D) sib =
      digestBytesOf
        (Merkle.parent (v6HasherOf G) (bitsToNum (.cons b bits)) D (digestBytesToP3 sib)) := by
  unfold Merkle.parent
  rw [CompressWrapCoreSpecG.compressOrderedG_eq G b (digestBytesOf D) sib,
    digestBytesToP3_digestBytesOf]
  simp only [bitsToNum]
  rcases hb with rfl | rfl
  · have h2 : (0 + bitsToNum bits + bitsToNum bits) % 2 = 0 := by omega
    simp only [beq_self_eq_true, ↓reduceIte, h2]
  · have h2 : ¬ (1 + bitsToNum bits + bitsToNum bits) % 2 = 0 := by omega
    simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, h2]

theorem injectMaybeG_eq (G : ByteOracleFn) {q : U64ListList} {lhs : NatList}
    {rows : Array (Array Goldilocks)} {dims : List Dimensions}
    (hq : RowsRel q rows) (hl : HeightsRel lhs dims)
    (hbound : 8 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) (k : Nat) (X : Digest) :
    (injectMaybeG G q lhs k (digestBytesOf X)).ok = 1 ∧
      (injectMaybeG G q lhs k (digestBytesOf X)).digest =
        digestBytesOf (Merkle.inject (v6HasherOf G) dims rows.toList k X) := by
  have hiff := hasHeight_eq_one_iff k lhs dims hl
  obtain ⟨hok, hdig⟩ := leafHashAtG_eq G hq hl hbound k
  unfold injectMaybeG Merkle.inject
  rcases hasHeight_zero_or_one lhs k with h0 | h1
  · have hf : Merkle.hasHeight dims k = false := by
      cases hc : Merkle.hasHeight dims k
      · rfl
      · have := hiff.mpr hc; omega
    simp [h0, hf]
  · simp only [h1, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hiff.mp h1]
    refine ⟨hok, ?_⟩
    rw [hdig, CompressWrapCoreSpecG.v6MerkleCompressG_digestBytesOf]

/-- **A path of the mirror is a climb of CertiFRI (arbitrary `G`)**: lifts `WireBridge.MPath_climb`
to `v6HasherOf G`. -/
theorem MPathG_climb (G : ByteOracleFn) {q : U64ListList} {lhs : NatList}
    {rows : Array (Array Goldilocks)} {dims : List Dimensions}
    (hq : RowsRel q rows) (hl : HeightsRel lhs dims)
    (hbound : 8 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) :
    ∀ (L : Nat) (bits : BitList) (D : Digest) (path : List DigestBytes) (root : DigestBytes),
      MPathG G lhs q L bits (digestBytesOf D) path root →
      digestBytesOf (Merkle.climb (v6HasherOf G) dims rows.toList L (bitsToNum bits) D
        (path.map digestBytesToP3)) = root
  | 0, .nil, D, [], root, hp => MPathG_zero.mp hp
  | 0, .nil, _, _ :: _, _, hp => by simp [MPathG] at hp
  | 0, .cons _ _, _, path, _, hp => by cases path <;> simp [MPathG] at hp
  | L + 1, .nil, _, path, _, hp => by cases path <;> simp [MPathG] at hp
  | L + 1, .cons _ _, _, [], _, hp => by simp [MPathG] at hp
  | L + 1, .cons b bits, D, sib :: path, root, hp => by
    obtain ⟨hb, -, hp⟩ := MPathG_succ.mp hp
    rw [compressOrderedG_eq G (bits := bits) hb D sib, (injectMaybeG_eq G hq hl hbound L _).2] at hp
    have ih := MPathG_climb G hq hl hbound L bits _ path root hp
    have hdiv : bitsToNum (.cons b bits) / 2 = bitsToNum bits := by
      simp only [bitsToNum]; rcases hb with rfl | rfl <;> omega
    simp only [List.map_cons, Merkle.climb, Nat.add_sub_cancel, hdiv]
    exact ih

/-- **An opening the mirror accepts passes CertiFRI's check (arbitrary `G`)**: lifts
`WireBridge.mmcsVerifyMulti_verifyOpenings` to `mmcsVerifyMultiG G` and `v6HasherOf G`. -/
theorem mmcsVerifyMultiG_verifyOpenings (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat} {root : Digest} {dims : Array Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array Goldilocks))}
    (hcap : CapRel cap root) (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = logMax)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices) idxs.toList)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices logMax indices)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    ∃ paths, Merkle.verifyOpenings (v6HasherOf G) root dims idxs opened paths = true := by
  have hshape : ∀ q ∈ u64List3ToList rows, RowsShape (dims.toList.map (·.width)) q := by
    intro q hq
    obtain ⟨r, hr, hqr⟩ := LRel.exists_right hrows q hq
    exact rowsShape_of hqr (hwidths r hr)
  obtain ⟨mroot, hcapEq, hq⟩ := mmcsVerifyMultiG_paths G _ hvIdx hshape hok
  rw [hcap] at hcapEq
  cases hcapEq
  have hlenI := hidx.length_eq
  have hlenR := hrows.length_eq
  simp only [Array.length_toList] at hlenI hlenR
  have hlenQ := (mmcsVerifyMultiG_sound G hvIdx hok).1
  rw [← length_u64List3ToList, ← length_bitListListToList] at hlenQ
  have hsz : opened.size = idxs.size := by omega
  have hex : ∀ (t : Nat) (ht : t < idxs.size), ∃ path : List Digest,
      Merkle.verifyOpening (v6HasherOf G) root dims idxs[t] opened[t]! path = true := by
    intro t ht
    have h1 : t < (bitListListToList indices).length := by omega
    have h2 : t < (u64List3ToList rows).length := by omega
    have hpair := queryPairMem_getElem indices rows t h1 h2
    obtain ⟨-, mpath, hmp⟩ := hq _ _ hpair
    have hit : bitsToNum (bitListListToList indices)[t] = idxs[t] := by
      have := LRel.getElem hidx t h1 (by simpa using ht)
      simpa using this
    have hrt : RowsRel (u64List3ToList rows)[t] opened[t]! := by
      have := LRel.getElem hrows t h2 (by simp; omega)
      rw [getElem!_pos opened t (by omega)]
      simpa using this
    have hmemR : opened[t]! ∈ opened.toList := by
      rw [getElem!_pos opened t (by omega)]
      simp
    have hb := hbound _ hmemR
    obtain ⟨-, hleafD⟩ := leafHashAtG_eq G hrt hl hb logMax
    rw [hleafD] at hmp
    obtain ⟨hplen, hbitsLen, hvb⟩ := MPathG.length _ _ _ _ _ hmp
    have hc := MPathG_climb G hrt hl hb logMax _ _ mpath _ hmp
    refine ⟨mpath.map digestBytesToP3, ?_⟩
    unfold Merkle.verifyOpening
    have hlt := bitsToNum_lt hvb
    rw [hbitsLen, hit] at hlt
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, htop,
      List.length_map, hplen, Array.size_eq_zero_iff]
    refine ⟨⟨⟨⟨?_, hwidths _ hmemR⟩, trivial⟩, hlt⟩, ?_⟩
    · intro h0; exact hne (by simp [h0])
    · rw [← hit]
      exact digestBytesOf_injective hc
  have hpaths : ∃ paths : Array (List Digest), paths.size = idxs.size ∧
      ∀ (t : Nat) (ht : t < idxs.size) (hp : t < paths.size),
        Merkle.verifyOpening (v6HasherOf G) root dims idxs[t] opened[t]! paths[t] = true :=
    ⟨Array.ofFn fun t => Classical.choose (hex t.1 t.2), by simp, fun t ht _ => by
      simpa using Classical.choose_spec (hex t ht)⟩
  obtain ⟨paths, hps, hpv⟩ := hpaths
  refine ⟨paths, ?_⟩
  unfold Merkle.verifyOpenings
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨by omega, hps⟩, fun t ht => ?_⟩
  rw [Array.getElem?_eq_getElem ht, Array.getElem?_eq_getElem (by omega : t < opened.size),
    Array.getElem?_eq_getElem (by omega : t < paths.size)]
  have := hpv t ht (by omega)
  rwa [getElem!_pos opened t (by omega)] at this

/-- Cubic-extension (`GoldilocksExt3`) counterpart of `mmcsVerifyMultiG_verifyOpenings`, obtained
by flattening extension rows into base coordinates and applying
`CompressWrapCoreSpecG.verifyOpenings_ext3Of`. -/
theorem mmcsVerifyMultiG_verifyOpenings_ext3 (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat} {root : Digest} {dims : Array Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array GoldilocksExt3))}
    (hcap : CapRel cap root) (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = logMax)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices) idxs.toList)
    (hrows : LRel RowsRel (u64List3ToList rows)
      (opened.map fun r => (flatRows r.toList).toArray).toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 24 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices logMax indices)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    ∃ paths, Merkle.verifyOpenings (v6Ext3HasherOf G) root dims idxs opened paths = true := by
  have hlF : HeightsRel lhs (flatDims dims.toList).toArray.toList := by
    simp only [HeightsRel, flatDims, List.map_map]
    exact hl
  have hneF : (flatDims dims.toList).toArray.size ≠ 0 := by
    simpa [flatDims] using hne
  have htopF : Merkle.maxLogHeight (flatDims dims.toList).toArray.toList = logMax := by
    rw [List.toList_toArray, maxLogHeight_flat, htop]
  have hwidthsF : ∀ r ∈ (opened.map fun r => (flatRows r.toList).toArray).toList,
      Merkle.widthsMatch (flatDims dims.toList).toArray.toList r.toList = true := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    simpa [widthsMatch_flat] using hwidths r0 hr0
  have hboundF : ∀ r ∈ (opened.map fun r => (flatRows r.toList).toArray).toList,
      8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64 := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    have hsum : ((flatRows r0.toList).map Array.size).sum = 3 * (r0.toList.map Array.size).sum := by
      simp only [flatRows, List.map_map, Function.comp_def, Encoding.flatten3_size,
        List.sum_map_mul_left]
    simp only [hsum]
    have := hbound r0 hr0
    omega
  obtain ⟨paths, hv⟩ := mmcsVerifyMultiG_verifyOpenings G hcap hlF hneF htopF hidx hrows hwidthsF
    hboundF hvIdx hok
  exact ⟨paths, by rw [CompressWrapCoreSpecG.verifyOpenings_ext3Of .v6Batch G]; exact hv⟩

/-- **Binding of the mirror's openings (arbitrary `G`)**: lifts
`WireBridge.mmcsVerifyMulti_binding` to `mmcsVerifyMultiG G` and `v6HasherOf G`. -/
theorem mmcsVerifyMultiG_binding (G : ByteOracleFn) {cap cap' : DigestBytesList}
    {rows rows' : U64List3} {lhs : NatList} {indices indices' : BitListList}
    {proof proof' : DigestBytesList} {logMax : Nat} {root : Digest} {dims : Array Dimensions}
    {idxs idxs' : Array Nat} {opened opened' : Array (Array (Array Goldilocks))}
    (hcap : CapRel cap root) (hcap' : CapRel cap' root)
    (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = logMax)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices) idxs.toList)
    (hidx' : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices') idxs'.toList)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hrows' : LRel RowsRel (u64List3ToList rows') opened'.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hwidths' : ∀ r ∈ opened'.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hbound' : ∀ r ∈ opened'.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices logMax indices) (hvIdx' : ValidQueryIndices logMax indices')
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1)
    (hok' : mmcsVerifyMultiG G cap' rows' lhs indices' proof' logMax = 1)
    {query query' index index' : Nat} {r r' : Array (Array Goldilocks)}
    (hindex : idxs[query]? = some index) (hr : opened[query]? = some r)
    (hindex' : idxs'[query']? = some index') (hr' : opened'[query']? = some r')
    {m : Nat} {d : Dimensions} (hd : dims[m]? = some d)
    (hrow : index >>> (logMax - d.logHeight) = index' >>> (logMax - d.logHeight)) :
    r[m]? = r'[m]? ∨ (v6HasherOf G).Collides := by
  obtain ⟨_, hv⟩ := mmcsVerifyMultiG_verifyOpenings G hcap hl hne htop hidx hrows hwidths hbound
    hvIdx hok
  obtain ⟨_, hv'⟩ := mmcsVerifyMultiG_verifyOpenings G hcap' hl hne htop hidx' hrows' hwidths'
    hbound' hvIdx' hok'
  exact Merkle.verifyOpenings_binding hv hv' hindex hr hindex' hr' hd (by rw [htop]; exact hrow)

/-- The mirror hashes the two split openings alike at every height for any oracle `G`. -/
theorem leafHashAtG_split (G : ByteOracleFn) (x y : U64Bytes) (h : Nat) :
    leafHashAtG G (rowsSplitA x y) lhsTwo h = leafHashAtG G (rowsSplitB x y) lhsTwo h := by
  unfold leafHashAtG
  by_cases h0 : h = 0
  · subst h0
    have hflat : flattenRowsChecked (selectRows (rowsSplitA x y) lhsTwo 0) =
        flattenRowsChecked (selectRows (rowsSplitB x y) lhsTwo 0) := by
      simp [rowsSplitA, rowsSplitB, lhsTwo, selectRows, flattenRowsChecked, flattenRowChecked]
    unfold v6MerkleLeafHashCheckedG
    dsimp only
    rw [hflat]
  · have hne : ((0 : Nat) == h) = false := by simp; omega
    simp [rowsSplitA, rowsSplitB, lhsTwo, selectRows, hne]

/-- Every path of the mirror for one of the two split openings is a path for the other under `G`. -/
theorem MPathG_split (G : ByteOracleFn) (x y : U64Bytes) :
    ∀ (L : Nat) (bits : BitList) (d : DigestBytes) (path : List DigestBytes) (root : DigestBytes),
      MPathG G lhsTwo (rowsSplitA x y) L bits d path root →
      MPathG G lhsTwo (rowsSplitB x y) L bits d path root
  | 0, .nil, _, [], _, hp => hp
  | 0, .nil, _, _ :: _, _, hp => by simp [MPathG] at hp
  | 0, .cons _ _, _, path, _, hp => by cases path <;> simp [MPathG] at hp
  | L + 1, .nil, _, path, _, hp => by cases path <;> simp [MPathG] at hp
  | L + 1, .cons _ _, _, [], _, hp => by simp [MPathG] at hp
  | L + 1, .cons b bits, d, sib :: path, root, hp => by
    obtain ⟨hb, hok, hp⟩ := MPathG_succ.mp hp
    have he : injectMaybeG G (rowsSplitA x y) lhsTwo L (compressOrderedG G b d sib) =
        injectMaybeG G (rowsSplitB x y) lhsTwo L (compressOrderedG G b d sib) := by
      unfold injectMaybeG
      rw [leafHashAtG_split]
    rw [he] at hok hp
    exact MPathG_succ.mpr ⟨hb, hok, MPathG_split G x y L bits _ path root hp⟩

/-- With no matrix of height `logMax`, the mirror's leaf at `logMax` hashes no rows. -/
theorem leafHashAtG_of_lt (G : ByteOracleFn) {logMax : Nat} :
    ∀ (q : U64ListList) (lhs : NatList), (∀ h ∈ natListToList lhs, h < logMax) →
      leafHashAtG G q lhs logMax = v6MerkleLeafHashCheckedG G .nil := by
  intro q lhs hlt
  unfold leafHashAtG
  congr 1
  induction q generalizing lhs with
  | nil => rfl
  | cons r rr ih =>
    cases lhs with
    | nil => rfl
    | cons lh lr =>
      have h1 : lh < logMax := hlt lh (by simp [natListToList])
      have hne : (lh == logMax) = false := by simp; omega
      simp only [selectRows, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih lr fun h hh => hlt h (by simp [natListToList, hh])

/-! ## Section 6: Pruned-walk simulation (`WireBridge.PrunedWalk`) -/

theorem ascendG_single (G : ByteOracleFn) (ds : List Dimensions) (h : Nat) (n : PNode)
    (s : Digest) (sup : List Digest) :
    Pruned.ascend (v6HasherOf G) ds h [n] (s :: sup) =
      some ([n.parent (v6HasherOf G) ds h s []], sup) := by
  simp [Pruned.ascend]

theorem ascendG_pair (G : ByteOracleFn) (ds : List Dimensions) (h : Nat) (n n2 : PNode)
    (ns : List PNode) (sup : List Digest) (hp : n.index / 2 = n2.index / 2)
    {N : List PNode} {S : List Digest}
    (hasc : Pruned.ascend (v6HasherOf G) ds h ns sup = some (N, S)) :
    Pruned.ascend (v6HasherOf G) ds h (n :: n2 :: ns) sup =
      some (n.parent (v6HasherOf G) ds h n2.digest (Pruned.addSibling n.digest n2.below) :: N,
        S) := by
  cases sup with
  | nil =>
    rw [Pruned.ascend.eq_3 _ _ _ _ _ _ _ (by simp), ite_eq_left_of_eq_true _ _ (eq_true hp)]
    simp only [hasc]
    rfl
  | cons s sup =>
    rw [Pruned.ascend.eq_2, ite_eq_left_of_eq_true _ _ (eq_true hp)]
    simp only [hasc]
    rfl

theorem ascendG_unpaired (G : ByteOracleFn) (ds : List Dimensions) (h : Nat) (n n2 : PNode)
    (ns : List PNode) (s : Digest) (sup : List Digest) (hp : ¬ n.index / 2 = n2.index / 2)
    {N : List PNode} {S : List Digest}
    (hasc : Pruned.ascend (v6HasherOf G) ds h (n2 :: ns) sup = some (N, S)) :
    Pruned.ascend (v6HasherOf G) ds h (n :: n2 :: ns) (s :: sup) =
      some (n.parent (v6HasherOf G) ds h s [] :: N, S) := by
  rw [Pruned.ascend.eq_2, ite_eq_right_of_eq_false _ _ (eq_false hp)]
  simp only [hasc]
  rfl

/-- Lifts `WireBridge.BelowOk` to `v6HasherOf G`. -/
def BelowOkG (G : ByteOracleFn) (ds : List Dimensions) (idxs : Array Nat)
    (opened : Array (Array (Array Goldilocks))) (top g : Nat) (n : PNode)
    (e : Nat × List Digest) : Prop :=
  e.2.length = top - g ∧ e.1 >>> (top - g) = n.index ∧
    ∃ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size), idxs[t] = e.1 ∧
      Merkle.climb (v6HasherOf G) ds opened[t].toList top e.1
        (Merkle.groupDigest (v6HasherOf G) ds opened[t].toList top) e.2.reverse = n.digest ∧
      ∀ h', h' < g → Merkle.groupRows ds opened[t].toList h' = Merkle.groupRows ds n.rows h'

theorem BelowOkG_keyedDigest (ds : List Dimensions) (idxs : Array Nat)
    (opened : Array (Array (Array Goldilocks))) (top g : Nat) (n : PNode)
    (e : Nat × List Digest) :
    BelowOkG Encoding.keyedDigest ds idxs opened top g n e ↔
      BelowOk ds idxs opened top g n e := by
  simp only [BelowOkG, BelowOk, v6HasherOf_keyedDigest]

/-- One level up: lifts `WireBridge.belowOk_parent` to `v6HasherOf G`. -/
theorem belowOkG_parent (G : ByteOracleFn) {ds : List Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array Goldilocks))} {top h : Nat} {n P : PNode}
    {e : Nat × List Digest} {s : Digest} (htop : h + 1 ≤ top)
    (he : BelowOkG G ds idxs opened top (h + 1) n e) (hidx : P.index = n.index / 2)
    (hdig : P.digest =
      Merkle.inject (v6HasherOf G) ds P.rows h (Merkle.parent (v6HasherOf G) n.index n.digest s))
    (hrows : ∀ h', h' ≤ h → Merkle.groupRows ds n.rows h' = Merkle.groupRows ds P.rows h') :
    BelowOkG G ds idxs opened top h P (e.1, s :: e.2) := by
  obtain ⟨hlen, hi, t, ht, ho, hit, hcl, hgr⟩ := he
  refine ⟨?_, ?_, t, ht, ho, hit, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · show e.1 >>> (top - h) = P.index
    rw [show top - h = (top - (h + 1)) + 1 by omega, Nat.shiftRight_add, hi,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, hidx]
  · show Merkle.climb (v6HasherOf G) ds opened[t].toList top e.1
      (Merkle.groupDigest (v6HasherOf G) ds opened[t].toList top) (s :: e.2).reverse = P.digest
    rw [List.reverse_cons, climb_append, List.length_reverse, hcl, hlen,
      show top - (top - (h + 1)) = h + 1 by omega, hi]
    simp only [Merkle.climb, Nat.add_sub_cancel]
    rw [hdig, inject_congr _ ((hgr h (Nat.lt_succ_self h)).trans (hrows h (Nat.le_refl h)))]
  · intro h' hh'
    exact (hgr h' (by omega)).trans (hrows h' (by omega))

theorem pNodeRelG_parent (G : ByteOracleFn) {lhs : NatList} {ds : List Dimensions}
    (hl : HeightsRel lhs ds) {opened : Array (Array (Array Goldilocks))}
    (hB : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    {a : FrontierNode} {n : PNode} (hna : PNodeRel opened a n) (h : Nat) (X : Digest)
    (pidx : Nat) (pbits : BitList) (hpidx : pidx = n.index / 2) (C : DigestBytes)
    (hC : C = digestBytesOf X) :
    (injectMaybeG G a.rows lhs h C).ok = 1 ∧
    PNodeRel opened (FrontierNode.mk pidx pbits a.rows (injectMaybeG G a.rows lhs h C).digest)
      (Pruned.Node.mk (n.index / 2) (Merkle.inject (v6HasherOf G) ds n.rows h X) n.rows []) := by
  obtain ⟨-, -, r, hr, hnr, hrr⟩ := hna
  obtain ⟨hok, hdig⟩ := injectMaybeG_eq G hrr hl (hB r hr) h X
  subst hC
  refine ⟨hok, hpidx, ?_, r, hr, hnr, hrr⟩
  rw [hdig, hnr]

/-- Lifts `WireBridge.ascend_sim` to `frontierLevelFuelG G` and `v6HasherOf G`. -/
theorem ascendG_sim (G : ByteOracleFn) (lhs : NatList) (ds : List Dimensions)
    (opened : Array (Array (Array Goldilocks))) (idxs : Array Nat) (top h : Nat)
    (hl : HeightsRel lhs ds)
    (hW : ∀ r ∈ opened.toList, Merkle.widthsMatch ds r.toList = true)
    (hB : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (htop : h + 1 ≤ top) :
    ∀ (fuel : Nat) (M : FrontierList) (N : List PNode) (proof : DigestBytesList)
      (sup : List Digest),
      FrontierAllWF (h + 1) M → FrontierStrictlySorted M →
      LRel (PNodeRel opened) (frontierToList M) N →
      (∀ n ∈ N, ∀ e ∈ n.below, BelowOkG G ds idxs opened top (h + 1) n e) →
      LRel DigestRel (digestBytesListToList proof) sup →
      (frontierLevelFuelG G fuel M proof lhs h).ok = 1 →
      ∃ N' sup', Pruned.ascend (v6HasherOf G) ds h N sup = some (N', sup') ∧
        LRel (PNodeRel opened) (frontierToList (frontierLevelFuelG G fuel M proof lhs h).nodes) N' ∧
        LRel DigestRel (digestBytesListToList (frontierLevelFuelG G fuel M proof lhs h).proof) sup' ∧
        (∀ n ∈ N', ∀ e ∈ n.below, BelowOkG G ds idxs opened top h n e) ∧
        (∀ n ∈ N, ∀ e ∈ n.below, ∃ n' ∈ N', ∃ e' ∈ n'.below, e'.1 = e.1)
  | 0, _, _, _, _, _, _, _, _, _, hok => by simp [frontierLevelFuelG] at hok
  | fuel + 1, .nil, N, proof, sup, _, _, hR, _, hP, _ => by
    cases N with
    | cons _ _ => exact hR.elim
    | nil =>
      refine ⟨[], sup, by simp [Pruned.ascend], ?_, ?_, by simp, by simp⟩
      · simp [frontierLevelFuelG, frontierToList, LRel]
      · simpa [frontierLevelFuelG] using hP
  | fuel + 1, .cons a rest, N, proof, sup, ⟨hwa, hwr⟩, hsort, hR, hbel, hP, hok => by
    cases N with
    | nil => exact hR.elim
    | cons n ns =>
    obtain ⟨hna, hRs⟩ := hR
    rcases haBits : a.bits with _ | ⟨abit, aPB⟩
    · have := hwa.2.1; rw [haBits] at this; simp [bitListLen] at this
    have hab01 : abit = 0 ∨ abit = 1 := by
      have := hwa.1; rw [haBits] at this; exact this.1
    have haIdx : a.idx = bitsToNum (.cons abit aPB) := by rw [← haBits]; exact hwa.2.2
    have haDiv : bitsToNum aPB = n.index / 2 := by
      rw [← hna.1, haIdx]; simp only [bitsToNum]; rcases hab01 with rfl | rfl <;> omega
    have hnIdx : bitsToNum (.cons abit aPB) = n.index := by rw [← haIdx, hna.1]
    cases rest with
    | nil =>
      cases ns with
      | cons _ _ => exact hRs.elim
      | nil =>
      cases proof with
      | nil =>
        unfold frontierLevelFuelG at hok; dsimp only at hok; rw [haBits] at hok; simp at hok
      | cons sib prest =>
        cases sup with
        | nil => exact hP.elim
        | cons s sup' =>
        obtain ⟨hsib, hPs⟩ := hP
        unfold frontierLevelFuelG
        dsimp only
        rw [haBits]
        dsimp only
        have hC : compressOrderedG G abit a.digest sib =
            digestBytesOf (Merkle.parent (v6HasherOf G) n.index n.digest s) := by
          rw [hna.2.1, hsib, compressOrderedG_eq G hab01, digestBytesToP3_digestBytesOf, hnIdx]
        obtain ⟨-, hpr⟩ := pNodeRelG_parent G hl hB hna h _ (bitsToNum aPB) aPB haDiv _ hC
        refine ⟨[n.parent (v6HasherOf G) ds h s []], sup', ascendG_single G ds h n s sup', ?_, hPs,
          ?_, ?_⟩
        · exact ⟨hpr, trivial⟩
        · intro p hp e he
          simp only [List.mem_singleton] at hp
          subst hp
          simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map] at he
          obtain ⟨e0, he0, rfl⟩ := he
          exact belowOkG_parent G htop (hbel n List.mem_cons_self e0 he0) rfl rfl (fun _ _ => rfl)
        · intro m hm e he
          simp only [List.mem_singleton] at hm
          subst hm
          refine ⟨_, List.mem_singleton_self _, (e.1, s :: e.2), ?_, rfl⟩
          simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map]
          exact ⟨e, he, rfl⟩
    | cons b brest =>
      cases ns with
      | nil => exact hRs.elim
      | cons n2 ns' =>
      obtain ⟨hnb, hRs'⟩ := hRs
      rcases hwr with ⟨hwb, hwbr⟩
      rcases hbBits : b.bits with _ | ⟨bbit, bPB⟩
      · have := hwb.2.1; rw [hbBits] at this; simp [bitListLen] at this
      have hbb01 : bbit = 0 ∨ bbit = 1 := by
        have := hwb.1; rw [hbBits] at this; exact this.1
      have hbIdx : b.idx = bitsToNum (.cons bbit bPB) := by rw [← hbBits]; exact hwb.2.2
      have hbDiv : bitsToNum bPB = n2.index / 2 := by
        rw [← hnb.1, hbIdx]; simp only [bitsToNum]; rcases hbb01 with rfl | rfl <;> omega
      have hablt : n.index < n2.index := by rw [← hna.1, ← hnb.1]; exact hsort.1
      unfold frontierLevelFuelG at hok ⊢
      dsimp only at hok ⊢
      rw [haBits, hbBits] at hok ⊢
      dsimp only at hok ⊢
      by_cases hpar : bitsToNum aPB = bitsToNum bPB
      · rw [ite_eq_left (beq_iff_eq.mpr hpar)] at hok ⊢
        dsimp only at hok ⊢
        have hpar' : n.index / 2 = n2.index / 2 := by rw [← haDiv, ← hbDiv, hpar]
        have hev : n.index % 2 = 0 := by omega
        have hod : n2.index % 2 = 1 := by omega
        generalize htailEq : frontierLevelFuelG G fuel brest proof lhs h = tail at hok ⊢
        have hfl : assertSameClaims (selectRowsLe a.rows lhs h) (selectRowsLe b.rows lhs h) = 1 ∧
            tail.ok = 1 := by
          by_cases h1 : assertSameClaims (selectRowsLe a.rows lhs h)
              (selectRowsLe b.rows lhs h) = 1
          · by_cases h3 : tail.ok = 1
            · exact ⟨h1, h3⟩
            · have h3f : (tail.ok == 1) = false := beq_false_of_ne h3; simp [h3f] at hok
          · have h1f : (assertSameClaims (selectRowsLe a.rows lhs h)
                (selectRowsLe b.rows lhs h) == 1) = false := beq_false_of_ne h1
            simp [h1f] at hok
        have hsel := (assertSameClaims_eq_one_iff _ _).mp hfl.1
        obtain ⟨ihN, ihS, ihAsc, ihR, ihP, ihB, ihC⟩ := ascendG_sim G lhs ds opened idxs top h hl hW
          hB htop fuel brest ns' proof sup hwbr
          (frontierStrictlySorted_tail (frontierStrictlySorted_tail hsort)) hRs'
          (fun m hm e he => hbel m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) e he) hP
          (htailEq ▸ hfl.2)
        rw [htailEq] at ihR ihP
        have hC : v6MerkleCompressG G a.digest b.digest =
            digestBytesOf (Merkle.parent (v6HasherOf G) n.index n.digest n2.digest) := by
          rw [hna.2.1, hnb.2.1, CompressWrapCoreSpecG.v6MerkleCompressG_digestBytesOf,
            parent_even hev]
        obtain ⟨-, hpr⟩ := pNodeRelG_parent G hl hB hna h _ (bitsToNum aPB) aPB haDiv _ hC
        obtain ⟨-, -, ra, hra, hnra, hrra⟩ := hna
        obtain ⟨-, -, rb, hrb, hnrb, hrrb⟩ := hnb
        have hgr : ∀ h', h' ≤ h → Merkle.groupRows ds n2.rows h' = Merkle.groupRows ds n.rows h' := by
          intro h' hh'
          have hsr := selectRows_eq_of_selectRowsLe (ds.map (·.width)) a.rows b.rows lhs
            (rowsShape_of hrra (hW ra hra)) (rowsShape_of hrrb (hW rb hrb)) hsel h' hh'
          rw [hnra, hnrb]
          exact (groupRows_eq_of_selectRows hl hrra hrrb hsr).symm
        have hasc := ascendG_pair G ds h n n2 ns' sup hpar' ihAsc
        refine ⟨_, ihS, hasc, ⟨hpr, ihR⟩, ihP, ?_, ?_⟩
        · intro p hp e he
          rcases List.mem_cons.mp hp with rfl | hp
          · simp only [Pruned.Node.parent, Pruned.addSibling, List.mem_append, List.mem_map] at he
            rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
            · exact belowOkG_parent G htop (hbel n List.mem_cons_self e0 he0) rfl rfl
                (fun _ _ => rfl)
            · refine belowOkG_parent G htop
                (hbel n2 (List.mem_cons_of_mem _ List.mem_cons_self) e0 he0) hpar' ?_ hgr
              show Merkle.inject (v6HasherOf G) ds n.rows h
                  (Merkle.parent (v6HasherOf G) n.index n.digest n2.digest) =
                Merkle.inject (v6HasherOf G) ds n.rows h
                  (Merkle.parent (v6HasherOf G) n2.index n2.digest n.digest)
              rw [parent_even hev, parent_odd hod]
          · exact ihB p hp e he
        · intro m hm e he
          rcases List.mem_cons.mp hm with rfl | hm
          · refine ⟨_, List.mem_cons_self, (e.1, n2.digest :: e.2), ?_, rfl⟩
            simp only [Pruned.Node.parent, Pruned.addSibling, List.mem_append, List.mem_map]
            exact Or.inl ⟨e, he, rfl⟩
          · rcases List.mem_cons.mp hm with rfl | hm
            · refine ⟨_, List.mem_cons_self, (e.1, n.digest :: e.2), ?_, rfl⟩
              simp only [Pruned.Node.parent, Pruned.addSibling, List.mem_append, List.mem_map]
              exact Or.inr ⟨e, he, rfl⟩
            · obtain ⟨n', hn', e', he', hee⟩ := ihC m hm e he
              exact ⟨n', List.mem_cons_of_mem _ hn', e', he', hee⟩
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact hpar)] at hok ⊢
        have hpar' : ¬ n.index / 2 = n2.index / 2 := by rw [← haDiv, ← hbDiv]; exact hpar
        cases proof with
        | nil => simp at hok
        | cons sib prest =>
          cases sup with
          | nil => exact hP.elim
          | cons s sup' =>
          obtain ⟨hsib, hPs⟩ := hP
          dsimp only at hok ⊢
          generalize htailEq : frontierLevelFuelG G fuel (.cons b brest) prest lhs h = tail at hok ⊢
          have hfl : tail.ok = 1 := by
            by_cases h2 : tail.ok = 1
            · exact h2
            · have h2f : (tail.ok == 1) = false := beq_false_of_ne h2; simp [h2f] at hok
          obtain ⟨ihN, ihS, ihAsc, ihR, ihP, ihB, ihC⟩ := ascendG_sim G lhs ds opened idxs top h hl
            hW hB htop fuel (.cons b brest) (n2 :: ns') prest sup' ⟨hwb, hwbr⟩ hsort.2
            ⟨hnb, hRs'⟩ (fun m hm e he => hbel m (List.mem_cons_of_mem _ hm) e he) hPs
            (htailEq ▸ hfl)
          rw [htailEq] at ihR ihP
          have hC : compressOrderedG G abit a.digest sib =
              digestBytesOf (Merkle.parent (v6HasherOf G) n.index n.digest s) := by
            rw [hna.2.1, hsib, compressOrderedG_eq G hab01, digestBytesToP3_digestBytesOf, hnIdx]
          obtain ⟨-, hpr⟩ := pNodeRelG_parent G hl hB hna h _ (bitsToNum aPB) aPB haDiv _ hC
          have hasc := ascendG_unpaired G ds h n n2 ns' s sup' hpar' ihAsc
          refine ⟨_, ihS, hasc, ⟨hpr, ihR⟩, ihP, ?_, ?_⟩
          · intro p hp e he
            rcases List.mem_cons.mp hp with rfl | hp
            · simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil,
                List.mem_map] at he
              obtain ⟨e0, he0, rfl⟩ := he
              exact belowOkG_parent G htop (hbel n List.mem_cons_self e0 he0) rfl rfl
                (fun _ _ => rfl)
            · exact ihB p hp e he
          · intro m hm e he
            rcases List.mem_cons.mp hm with rfl | hm
            · refine ⟨_, List.mem_cons_self, (e.1, s :: e.2), ?_, rfl⟩
              simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map]
              exact ⟨e, he, rfl⟩
            · obtain ⟨n', hn', e', he', hee⟩ := ihC m hm e he
              exact ⟨n', List.mem_cons_of_mem _ hn', e', he', hee⟩

/-- Lifts `WireBridge.walk_sim` to `frontierFoldG G` and `v6HasherOf G`. -/
theorem walkG_sim (G : ByteOracleFn) (lhs : NatList) (ds : List Dimensions)
    (opened : Array (Array (Array Goldilocks))) (idxs : Array Nat) (top : Nat)
    (hl : HeightsRel lhs ds)
    (hW : ∀ r ∈ opened.toList, Merkle.widthsMatch ds r.toList = true)
    (hB : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) :
    ∀ (g : Nat) (M : FrontierList) (N : List PNode) (proof : DigestBytesList)
      (sup : List Digest), g ≤ top →
      FrontierAllWF g M → FrontierStrictlySorted M →
      LRel (PNodeRel opened) (frontierToList M) N →
      (∀ n ∈ N, ∀ e ∈ n.below, BelowOkG G ds idxs opened top g n e) →
      LRel DigestRel (digestBytesListToList proof) sup →
      (frontierFoldG G M proof lhs g).ok = 1 →
      ∃ N' sup', Pruned.walk (v6HasherOf G) ds g N sup = some (N', sup') ∧
        LRel (PNodeRel opened) (frontierToList (frontierFoldG G M proof lhs g).nodes) N' ∧
        LRel DigestRel (digestBytesListToList (frontierFoldG G M proof lhs g).proof) sup' ∧
        (∀ n ∈ N', ∀ e ∈ n.below, BelowOkG G ds idxs opened top 0 n e) ∧
        (∀ n ∈ N, ∀ e ∈ n.below, ∃ n' ∈ N', ∃ e' ∈ n'.below, e'.1 = e.1)
  | 0, M, N, proof, sup, _, _, _, hR, hbel, hP, _ =>
    ⟨N, sup, rfl, by simpa [frontierFoldG] using hR, by simpa [frontierFoldG] using hP, hbel,
      fun n hn e he => ⟨n, hn, e, he, rfl⟩⟩
  | g + 1, M, N, proof, sup, htop, hwf, hsort, hR, hbel, hP, hok => by
    unfold frontierFoldG at hok ⊢
    dsimp only at hok ⊢
    have hst01 := frontierLevelFuelG_ok_zero_or_one G lhs g (frontierLen M + 1) M proof
    have hlev := frontierLevelFuelG_sound G lhs g (frontierLen M + 1) M proof hwf hsort
    have hasc0 := ascendG_sim G lhs ds opened idxs top g hl hW hB htop (frontierLen M + 1) M N proof
      sup hwf hsort hR hbel hP
    generalize frontierLevelFuelG G (frontierLen M + 1) M proof lhs g = st
      at hok hst01 hlev hasc0 ⊢
    rcases hst01 with hst0 | hst1
    · simp [hst0] at hok
    · have hstf : (st.ok == 0) = false := by rw [hst1]; rfl
      simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨N1, S1, hasc, hR1, hP1, hB1, hC1⟩ := hasc0 hst1
      obtain ⟨hwf1, hs1, -, -⟩ := hlev hst1
      obtain ⟨N2, S2, hwalk, hR2, hP2, hB2, hC2⟩ :=
        walkG_sim G lhs ds opened idxs top hl hW hB g st.nodes N1 st.proof S1 (by omega) hwf1 hs1
          hR1 hB1 hP1 hok
      refine ⟨N2, S2, ?_, hR2, hP2, hB2, ?_⟩
      · simp [Pruned.walk, hasc, hwalk]
      · intro n hn e he
        obtain ⟨n1, hn1, e1, he1, h1⟩ := hC1 n hn e he
        obtain ⟨n2, hn2, e2, he2, h2⟩ := hC2 n1 hn1 e1 he1
        exact ⟨n2, hn2, e2, he2, h2.trans h1⟩

/-! ## Section 7: Pruned MMCS acceptance (`WireBridge.PrunedMmcs`) -/

theorem frontierLeavesG_mem (G : ByteOracleFn) (lhs : NatList) (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3) (n : FrontierNode),
      FrontierMem n (frontierLeavesG G indices rows lhs logMax).nodes →
      ∃ bits r, QueryPairMem bits r indices rows ∧
        n = { idx := bitsToNum bits, bits := bits, rows := r,
              digest := (leafHashAtG G r lhs logMax).digest }
  | .nil, .nil, _, hn => hn.elim
  | .nil, .cons _ _, _, hn => hn.elim
  | .cons _ _, .nil, _, hn => hn.elim
  | .cons bits irest, .cons r rrest, n, hn => by
    unfold frontierLeavesG at hn
    dsimp only at hn
    rcases hn with rfl | hn
    · exact ⟨bits, r, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨b', r', hm, he⟩ := frontierLeavesG_mem G lhs logMax irest rrest n hn
      exact ⟨b', r', Or.inr hm, he⟩

/-- What `mmcsVerifyMultiG` checks, unfolded: lifts `WireBridge.mmcsVerifyMulti_unfold` to `G`. -/
theorem mmcsVerifyMultiG_unfold (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    let leaves := frontierLeavesG G indices rows lhs logMax
    let sorted := frontierSortFuel (frontierLen leaves.nodes + 2) leaves.nodes
    let fold := frontierFoldG G sorted.nodes proof lhs logMax
    u64List3Len rows = bitListListLen indices ∧ leaves.ok = 1 ∧ sorted.ok = 1 ∧ fold.ok = 1 ∧
      fold.proof = .nil ∧ ∃ root, fold.nodes = .cons root .nil ∧ cap = .cons root.digest .nil := by
  obtain ⟨h1, h2, h3, h4, h5, root, h6, -, h7⟩ := mmcsVerifyMultiG_unfold_idx G hok
  exact ⟨h1, h2, h3, h4, h5, root, h6, h7⟩

/-- **`prunedMmcs` accepts what the mirror accepts (arbitrary `G`)**: lifts
`WireBridge.mmcsVerifyMulti_prunedMmcs` to `mmcsVerifyMultiG G` and `v6HasherOf G` (so
`prunedMmcs (v6HasherOf G)` is definitionally `v6InputMmcsOf G`). -/
theorem mmcsVerifyMultiG_prunedMmcs (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    {root : Digest} {dims : Array Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array Goldilocks))} {pp : PrunedPaths Digest}
    (hcap : CapRel cap root) (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = logMax)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices) idxs.toList)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices logMax indices) (hpp : PathsRel proof pp)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    (prunedMmcs (v6HasherOf G)).verifyMultiBatch root dims idxs opened pp = true := by
  obtain ⟨hlen, hl1, hs1, hf1, hfp, mroot, hfn, hcapEq⟩ := mmcsVerifyMultiG_unfold G hok
  set ds := dims.toList with hds
  set I := bitListListToList indices with hI
  set Q := u64List3ToList rows with hQ
  have hlenI : I.length = idxs.size := by simpa using hidx.length_eq
  have hlenQ : Q.length = opened.size := by simpa using hrows.length_eq
  have hIQ : I.length = Q.length := by
    rw [hI, hQ, length_bitListListToList, length_u64List3ToList]; omega
  have hsz : opened.size = idxs.size := by omega
  have hleaves := frontierLeavesG_sound G lhs logMax indices rows hvIdx hl1
  have hsorted := frontierSortFuel_sound logMax _ _ hleaves.1 (by omega) hs1
  set S := (frontierSortFuel (frontierLen (frontierLeavesG G indices rows lhs logMax).nodes + 2)
    (frontierLeavesG G indices rows lhs logMax).nodes).nodes with hS
  have hqnode : ∀ (t : Nat) (h1 : t < I.length) (h2 : t < Q.length),
      FrontierMem
        (FrontierNode.mk (bitsToNum I[t]) I[t] Q[t] (leafHashAtG G Q[t] lhs logMax).digest) S :=
    fun t h1 h2 => (hsorted.2.2 _).mpr (hleaves.2 _ _ (queryPairMem_getElem indices rows t h1 h2)).2
  have hIt : ∀ (t : Nat) (h1 : t < I.length) (h3 : t < idxs.size), bitsToNum I[t] = idxs[t] :=
    fun t h1 h3 => by
      rw [← Array.getElem_toList]; exact LRel.getElem hidx t h1 (by simpa using h3)
  have hQt : ∀ (t : Nat) (h2 : t < Q.length) (h4 : t < opened.size), RowsRel Q[t] opened[t] :=
    fun t h2 h4 => by
      rw [← Array.getElem_toList]; exact LRel.getElem hrows t h2 (by simpa using h4)
  have hdup : ∀ (t t' : Nat) (ht : t < idxs.size) (ht' : t' < idxs.size),
      idxs[t] = idxs[t'] → opened[t]'(by omega) = opened[t']'(by omega) ∧
        Q[t]'(by omega) = Q[t']'(by omega) := by
    intro t t' ht ht' he
    have heq := frontierStrictlySorted_unique hsorted.2.1 _ _ (hqnode t (by omega) (by omega))
      (hqnode t' (by omega) (by omega))
      (by simp only; rw [hIt t (by omega) ht, hIt t' (by omega) ht', he])
    have hQe : Q[t]'(by omega) = Q[t']'(by omega) := by
      simp only [FrontierNode.mk.injEq] at heq; exact heq.2.2.1
    refine ⟨RowsRel.unique (hQt t (by omega) (by omega)) ?_, hQe⟩
    rw [hQe]; exact hQt t' (by omega) (by omega)
  set queries := idxs.toList.zip (opened.toList.map (·.toList)) with hqueries
  have hmemq : ∀ x, x ∈ queries ↔ ∃ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size),
      x = (idxs[t], opened[t].toList) := by
    intro x
    rw [hqueries, List.mem_iff_getElem]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [List.length_zip, List.length_map, Array.length_toList] at ht
      exact ⟨t, by omega, by omega, by simp⟩
    · rintro ⟨t, ht, ho, rfl⟩
      exact ⟨t, by simp; omega, by simp⟩
  set sortedQ := queries.mergeSort (fun a b => decide (a.1 ≤ b.1)) with hsortedQ
  have hpw : sortedQ.Pairwise (fun a b => a.1 ≤ b.1) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat × List (Array Goldilocks) =>
      decide (a.1 ≤ b.1)) (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
      (fun a b => by simp; omega) queries
    exact this.imp (fun h => by simpa using h)
  obtain ⟨hE1, hE2, hE3⟩ := PrunedLeaves.eraseRepsBy_fst sortedQ hpw
  set E := sortedQ.eraseRepsBy (fun a b => a.1 == b.1) with hE
  have hEq : ∀ y ∈ E, ∃ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size),
      y = (idxs[t], opened[t].toList) := fun y hy =>
    (hmemq y).mp (List.mem_mergeSort.mp (hE2 y hy))
  have hEex : ∀ (t : Nat) (ht : t < idxs.size), ∃ y ∈ E, y.1 = idxs[t] := by
    intro t ht
    obtain ⟨y, hy, hyx⟩ := hE3 (idxs[t], opened[t].toList)
      (List.mem_mergeSort.mpr ((hmemq _).mpr ⟨t, ht, by omega, rfl⟩))
    exact ⟨y, hy, hyx⟩
  let mk : Nat × List (Array Goldilocks) → PNode := fun q =>
    { index := q.1, rows := q.2, digest := Merkle.groupDigest (v6HasherOf G) ds q.2 logMax,
      below := [(q.1, [])] }
  have hleaf : Pruned.leaves (v6HasherOf G) ds logMax queries = E.map mk := rfl
  have hRq : ∀ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size) (m : FrontierNode),
      m.idx = idxs[t] → m.rows = Q[t]'(by omega) →
      m.digest = (leafHashAtG G (Q[t]'(by omega)) lhs logMax).digest →
      PNodeRel opened m (mk (idxs[t], opened[t].toList)) := by
    intro t ht ho m hmi hmr hmd
    have hrt := hQt t (by omega) ho
    obtain ⟨-, hdig⟩ := leafHashAtG_eq G hrt hl (hbound _ (Array.getElem_mem_toList ho)) logMax
    refine ⟨hmi, ?_, opened[t], Array.getElem_mem_toList ho, rfl, hmr ▸ hrt⟩
    rw [hmd, hdig]
  have hR0 : LRel (PNodeRel opened) (frontierToList S) (E.map mk) := by
    refine LRel.map_right mk (fun _ _ h => h) ?_
    refine lrel_of_sorted (fun m q => PNodeRel opened m (mk q)) (·.idx) Prod.fst
      (fun _ _ h => h.1) _ _ (frontierToList_sorted hsorted.2.1) hE1 ?_ ?_
    · intro a ha
      have haS := mem_frontierToList.mp ha
      obtain ⟨bits, r, hm, rfl⟩ := frontierLeavesG_mem G lhs logMax indices rows a
        ((hsorted.2.2 a).mp haS)
      obtain ⟨t, h1, h2, e1, e2⟩ := queryPairMem_index hm
      obtain ⟨y, hy, hy1⟩ := hEex t (by rw [← hlenI]; exact h1)
      obtain ⟨t', ht', ho', rfl⟩ := hEq y hy
      obtain ⟨_, hQe⟩ := hdup t' t ht' (by rw [← hlenI]; exact h1) hy1
      refine ⟨_, hy, hRq t' ht' ho' _ ?_ ?_ ?_⟩
      · show bitsToNum bits = idxs[t']
        rw [← e1, hIt t h1 (by rw [← hlenI]; exact h1)]; exact hy1.symm
      · show r = Q[t']
        rw [← e2, hQe]
      · show (leafHashAtG G r lhs logMax).digest = (leafHashAtG G Q[t'] lhs logMax).digest
        rw [← e2, hQe]
    · intro y hy
      obtain ⟨t, ht, ho, rfl⟩ := hEq y hy
      exact ⟨_, mem_frontierToList.mpr (hqnode t (by omega) (by omega)),
        hRq t ht ho _ (hIt t (by omega) ht) rfl rfl⟩
  have hB0 : ∀ n ∈ E.map mk, ∀ e ∈ n.below, BelowOkG G ds idxs opened logMax logMax n e := by
    intro n hn e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
    obtain ⟨t, ht, ho, rfl⟩ := hEq y hy
    simp only [mk, List.mem_singleton] at he
    subst he
    exact ⟨by simp, by simp only [Nat.sub_self, Nat.shiftRight_zero]; rfl, t, ht, ho, rfl,
      by simp only [List.reverse_nil, Merkle.climb]; rfl, fun _ _ => rfl⟩
  have hC0 : ∀ (t : Nat) (ht : t < idxs.size), ∃ n ∈ E.map mk, ∃ e ∈ n.below, e.1 = idxs[t] := by
    intro t ht
    obtain ⟨y, hy, hy1⟩ := hEex t ht
    exact ⟨mk y, List.mem_map_of_mem hy, (y.1, []), List.mem_singleton_self _, hy1⟩
  obtain ⟨N', sup', hwalk, hRN, hPN, hBN, hCN⟩ := walkG_sim G lhs ds opened idxs logMax hl hwidths
    hbound logMax S (E.map mk) proof pp.siblingHashes.toList (Nat.le_refl _) hsorted.1
    hsorted.2.1 hR0 hB0 hpp hf1
  rw [hfp] at hPN
  rw [hfn] at hRN
  have hsup : sup' = [] := by
    cases sup' with
    | nil => rfl
    | cons _ _ => exact hPN.elim
  obtain ⟨nr, rfl⟩ : ∃ nr, N' = [nr] := by
    rcases N' with _ | ⟨nr, _ | ⟨_, _⟩⟩
    · exact hRN.elim
    · exact ⟨nr, rfl⟩
    · exact hRN.2.elim
  subst hsup
  have hroot : nr.digest = root := by
    have hc := hcap.symm.trans hcapEq
    simp only [DigestBytesList.cons.injEq, and_true] at hc
    exact (digestBytesOf_injective (hc.trans hRN.1.2.1)).symm
  have hcov : ∀ (t : Nat) (ht : t < idxs.size), ∃ e ∈ nr.below, e.1 = idxs[t] := by
    intro t ht
    obtain ⟨n, hn, e, he, he1⟩ := hC0 t ht
    obtain ⟨n', hn', e', he', he'1⟩ := hCN n hn e he
    simp only [List.mem_singleton] at hn'
    subst hn'
    exact ⟨e', he', he'1.trans he1⟩
  obtain ⟨ps, hps, hpsRel⟩ := mapM_lookup nr.below idxs.toList (fun i hi => by
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
    simp only [Array.length_toList] at ht
    simpa using hcov t ht)
  have hwalk' : Pruned.walk (v6HasherOf G) dims.toList (Merkle.maxLogHeight dims.toList)
      (Pruned.leaves (v6HasherOf G) dims.toList (Merkle.maxLogHeight dims.toList)
        (idxs.toList.zip (opened.toList.map (·.toList)))) pp.siblingHashes.toList =
      some ([nr], []) := by
    rw [htop]; exact hwalk
  have hrp : restorePaths (v6HasherOf G) dims idxs opened pp = some ps.toArray := by
    have hd : (dims.isEmpty || opened.size != idxs.size) = false := by
      simp [Array.isEmpty, hne, hsz]
    unfold restorePaths
    simp only [hd, Bool.false_eq_true, ↓reduceIte, hwalk', List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [Array.mapM_eq_mapM_toList, hps]
    rfl
  unfold prunedMmcs
  dsimp only
  rw [hrp]
  have hpslen : ps.length = idxs.size := by simpa using hpsRel.length_eq.symm
  unfold Merkle.verifyOpenings
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.size_toArray]
  refine ⟨⟨hsz, hpslen⟩, fun t ht => ?_⟩
  rw [Array.getElem?_eq_getElem ht, Array.getElem?_eq_getElem (by omega : t < opened.size),
    List.getElem?_toArray, List.getElem?_eq_getElem (by omega : t < ps.length)]
  dsimp only
  obtain ⟨p, hpm, hpe⟩ := LRel.getElem hpsRel t (by simpa using ht) (by omega)
  simp only [Array.getElem_toList] at hpm hpe
  rw [hpe]
  obtain ⟨hplen, -, t', ht', ho', hit', hcl, -⟩ := hBN nr List.mem_cons_self _ hpm
  obtain ⟨hop, -⟩ := hdup t' t ht' ht hit'
  simp only at hplen hcl
  rw [hop] at hcl
  have hmemR : opened[t] ∈ opened.toList := Array.getElem_mem_toList _
  have hvb := validQuery_getElem hvIdx t (by rw [hI] at hlenI; omega)
  have hlt := bitsToNum_lt hvb.1
  rw [hvb.2, hIt t (by omega) ht] at hlt
  unfold Merkle.verifyOpening
  rw [← hds]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, htop,
    List.length_reverse, hplen, Nat.sub_zero]
  refine ⟨⟨⟨⟨?_, hwidths _ hmemR⟩, trivial⟩, hlt⟩, ?_⟩
  · intro h0; exact hne (by simp [h0])
  · rw [hcl, hroot]

/-! ## Section 8: `keyedDigest` specialization checks and axiom guards -/

/-- Exact alignment of `mmcsVerifyMultiG_verifyOpenings` at `Encoding.keyedDigest` with the
concrete `WireBridge.mmcsVerifyMulti_verifyOpenings` statement. -/
theorem mmcsVerifyMultiG_verifyOpenings_keyedDigest {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    {root : Digest} {dims : Array Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array Goldilocks))}
    (hcap : CapRel cap root) (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = logMax)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices) idxs.toList)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices logMax indices)
    (hok : mmcsVerifyMulti cap rows lhs indices proof logMax = 1) :
    ∃ paths, Merkle.verifyOpenings v6Hasher root dims idxs opened paths = true := by
  rw [← v6HasherOf_keyedDigest]
  exact mmcsVerifyMultiG_verifyOpenings Encoding.keyedDigest hcap hl hne htop hidx hrows hwidths
    hbound hvIdx (by rwa [mmcsVerifyMultiG_keyedDigest])

/-- Exact alignment of `mmcsVerifyMultiG_prunedMmcs` at `Encoding.keyedDigest` with the concrete
`WireBridge.mmcsVerifyMulti_prunedMmcs` statement and `v6InputMmcs`. -/
theorem mmcsVerifyMultiG_prunedMmcs_keyedDigest {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    {root : Digest} {dims : Array Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array Goldilocks))} {pp : PrunedPaths Digest}
    (hcap : CapRel cap root) (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = logMax)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices) idxs.toList)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices logMax indices) (hpp : PathsRel proof pp)
    (hok : mmcsVerifyMulti cap rows lhs indices proof logMax = 1) :
    v6InputMmcs.verifyMultiBatch root dims idxs opened pp = true := by
  rw [← v6InputMmcsOf_verifyMultiBatch_keyedDigest]
  exact mmcsVerifyMultiG_prunedMmcs Encoding.keyedDigest hcap hl hne htop hidx hrows hwidths
    hbound hvIdx hpp (by rwa [mmcsVerifyMultiG_keyedDigest])

/-- info: 'WireBridgeG.mmcsVerifyMultiG_words3Ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMultiG_words3Ok

/-- info: 'WireBridgeG.mmcsVerifyMultiG_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMultiG_paths

/-- info: 'WireBridgeG.mmcsVerifyMultiG_verifyOpenings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMultiG_verifyOpenings

/-- info: 'WireBridgeG.mmcsVerifyMultiG_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMultiG_binding

/-- info: 'WireBridgeG.mmcsVerifyMultiG_prunedMmcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMultiG_prunedMmcs

end WireBridgeG
