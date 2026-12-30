import IxCCAiur.Compression.WireBridge.PcsInput
import IxCCAiur.Compression.WireBridge.MmcsExt3

/-! # One commit-phase opening from the mirror (`WireBridge.PcsCommit`)

CertiFRI checks the openings of a commit-phase codeword with `v6FriMmcs`, the pruned MMCS over
rows of cubic-extension elements (`prunedMmcs (ext3HasherSep .v6Batch)`); the mirror flattens each
row to the base coordinates of its elements and checks it with `mmcsVerifyMulti`.

* `prunedMmcs_ext3`: CertiFRI's pruned check of extension rows is its pruned check of the flattened
  rows under the base hasher, against matrices three times as wide (`restorePaths_flatMap`, then
  `verifyOpenings_ext3`).
* `commitRound_prunedMmcs`: an opening of one matrix of height `lh` that the mirror accepts, on
  rows that flatten CertiFRI's rows of width `2`, is one `v6FriMmcs` accepts.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3

theorem ext3HasherSep_eq_flatMap (sep : DomainSep) :
    ext3HasherSep sep =
      ⟨fun xs => (baseHasherSep sep).hashRows (xs.flatMap fun e => #[e.c0, e.c1, e.c2]),
        (baseHasherSep sep).compress⟩ := by
  have hrows : (ext3HasherSep sep).hashRows =
      fun xs => (baseHasherSep sep).hashRows (xs.flatMap fun e => #[e.c0, e.c1, e.c2]) := by
    funext xs
    have h := hashRows_flat sep xs.toList
    rw [Array.toArray_toList] at h
    rw [h]
    congr 1
    apply Array.toList_inj.mp
    simp [coords3, Array.toList_flatMap]
  cases hE : ext3HasherSep sep with
  | mk hr cp =>
    rw [hE] at hrows
    simp only at hrows
    subst hrows
    have hc : cp = (baseHasherSep sep).compress := by
      have : (ext3HasherSep sep).compress = (baseHasherSep sep).compress := rfl
      rw [hE] at this
      exact this
    rw [hc]

/-- **CertiFRI's pruned check of extension rows is its pruned check of the flattened rows.** -/
theorem prunedMmcs_ext3 (sep : DomainSep) (root : Digest) (dims : Array Dimensions)
    (idxs : Array Nat) (opened : Array (Array (Array GoldilocksExt3))) (pp : PrunedPaths Digest) :
    (prunedMmcs (ext3HasherSep sep)).verifyMultiBatch root dims idxs opened pp =
      (prunedMmcs (baseHasherSep sep)).verifyMultiBatch root (flatDims dims.toList).toArray idxs
        (opened.map fun r => (flatRows r.toList).toArray) pp := by
  have hdims : dims.map (Exec.scaleWidth 3) = (flatDims dims.toList).toArray := by
    apply Array.toList_inj.mp
    simp [flatDims, Exec.scaleWidth, Nat.mul_comm]
  have hrowsEq : (opened.map fun r => r.map fun row => row.flatMap fun e => #[e.c0, e.c1, e.c2]) =
      opened.map fun r => (flatRows r.toList).toArray := by
    apply Array.toList_inj.mp
    simp only [Array.toList_map, flatRows]
    apply List.map_congr_left
    intro a _
    apply Array.toList_inj.mp
    simp [Encoding.flatten3]
  have hr : restorePaths (ext3HasherSep sep) dims idxs opened pp =
      restorePaths (baseHasherSep sep) (flatDims dims.toList).toArray idxs
        (opened.map fun r => (flatRows r.toList).toArray) pp := by
    rw [ext3HasherSep_eq_flatMap, Exec.Stark.restorePaths_flatMap (w := 3), hdims, hrowsEq]
  unfold prunedMmcs
  dsimp only
  rw [hr]
  cases restorePaths (baseHasherSep sep) (flatDims dims.toList).toArray idxs
    (opened.map fun r => (flatRows r.toList).toArray) pp with
  | none => rfl
  | some paths =>
    dsimp only
    rw [verifyOpenings_ext3]

/-- **One commit-phase opening.** If the mirror accepts the opening of one matrix of height `lh`
against `cap` at the indices `Ind`, on rows that are the flattenings of CertiFRI's rows (of one
matrix of width `2`), and the indices `Ind` are CertiFRI's query indices shifted right by `k`, then
`v6FriMmcs` accepts CertiFRI's opening. -/
theorem commitRound_prunedMmcs {cap : DigestBytesList} {rr : U64List3} {lh : Nat}
    {Ind : BitListList} {mproof : DigestBytesList} {root : Digest} {chIdx : Array Nat}
    {nq k : Nat} {rows : Array (Array (Array GoldilocksExt3))} {pp : PrunedPaths Digest}
    (hcap : CapRel cap root)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rr) (rows.map fun r => (flatRows r.toList).toArray).toList)
    (hwid : ∀ r ∈ rows.toList, Merkle.widthsMatch [⟨2, lh⟩] r.toList = true)
    (hvIdx : ValidQueryIndices lh Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMulti cap rr (.cons lh .nil) Ind mproof lh = 1) :
    v6FriMmcs.verifyMultiBatch root #[⟨2, lh⟩]
      (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) rows pp = true := by
  show (prunedMmcs (ext3HasherSep .v6Batch)).verifyMultiBatch root #[⟨2, lh⟩] _ rows pp = true
  rw [prunedMmcs_ext3]
  have hfd : (flatDims (#[⟨2, lh⟩] : Array Dimensions).toList).toArray = #[⟨6, lh⟩] := by
    simp [flatDims]
  rw [hfd]
  have hwid' : ∀ r ∈ (rows.map fun r => (flatRows r.toList).toArray).toList,
      Merkle.widthsMatch (#[⟨6, lh⟩] : Array Dimensions).toList r.toList = true ∧
        8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64 := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    have hw := hwid r0 hr0
    have hwf := (widthsMatch_flat [⟨2, lh⟩] r0.toList).trans hw
    simp only [flatDims, List.map_cons, List.map_nil] at hwf
    refine ⟨by simpa using hwf, ?_⟩
    rcases hrl : flatRows r0.toList with _ | ⟨row, _ | ⟨_, _⟩⟩ <;> rw [hrl] at hwf
    · simp [Merkle.widthsMatch] at hwf
    · simp [Merkle.widthsMatch] at hwf ⊢; omega
    · simp [Merkle.widthsMatch] at hwf
  exact batch_prunedMmcs hcap (by simp [HeightsRel, natListToList]) (by simp)
    (by simp [Merkle.maxLogHeight]) hI hnq hrows (fun r hr => (hwid' r hr).1)
    (fun r hr => (hwid' r hr).2) hvIdx hpp hok

end WireBridge
