import IxCCAiur.Compression.WireBridge.MmcsPath
import IxCCAiur.Compression.WireBridge.MmcsHash

/-! # An accepted MMCS opening of the mirror is one CertiFRI accepts (`WireBridge.MmcsOpening`)

The pinned verifier checks the openings of the input commitments with `prunedMmcs`, which
restores one path per query from the pruned proof and accepts when CertiFRI's certified check
`Merkle.verifyOpenings` accepts the restored paths (`prunedMmcs_accepts`); the binding theorem
`Merkle.verifyOpenings_binding` is about that check. This module shows that whatever the mirror's
`mmcsVerifyMulti` accepts, `Merkle.verifyOpenings` accepts with some paths, under the hasher of the
pinned verifier (`mmcsVerifyMulti_verifyOpenings`), and so the mirror's openings are bound to the
commitment (`mmcsVerifyMulti_binding`).

The proof goes bottom-up:

* the compression and the leaf hash (`WireBridge.MmcsHash`);
* one level of a path: `injectMaybe` after `compressOrdered` is `Merkle.inject` after
  `Merkle.parent` (`injectMaybe_eq`, `compressOrdered_eq`);
* a path: a path of the mirror (`MPath`) climbs, under `digestBytesOf`, to where `Merkle.climb`
  climbs (`MPath_climb`);
* the batch opening: the paths `mmcsVerifyMulti_paths` (`WireBridge.MmcsPath`) gives, one per
  query, pass `Merkle.verifyOpening`.

## Where the two checks differ

* **Widths.** `Merkle.verifyOpening` checks that every opened row has the width of its matrix
  (`Merkle.widthsMatch`); `mmcsVerifyMulti` does not. It hashes the concatenation of the rows of
  each height, so it cannot tell apart two openings that split the same words differently among
  matrices of one height: `leafHashAt_split` shows that the opening `[[x, y], []]` and the opening
  `[[x], [y]]` of two matrices of one height hash alike at every height, so every path of one is a
  path of the other (`MPath_split`), while `Merkle.widthsMatch` rejects the first
  (`widthsMatch_split`). `mmcsVerifyMulti_verifyOpenings` takes `widthsMatch` as a hypothesis; in
  the pinned verifier it is CertiFRI's `widthsOk` check on every query.
* **Depth.** CertiFRI's tree has the depth of its tallest matrix (`Merkle.maxLogHeight`); the
  mirror's has the depth `logMax` its caller passes. If no matrix has height `logMax`, the
  mirror's leaves hash no rows at all, the same for every query (`leafHashAt_of_lt`).
  `mmcsVerifyMulti_verifyOpenings` takes `maxLogHeight = logMax` as a hypothesis; the runnable
  check is `depthOk`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-! ## Relations -/

def bitListListToList : BitListList → List BitList
  | .nil => []
  | .cons x xs => x :: bitListListToList xs

/-- Rows of the mirror and rows of Goldilocks elements, row by row and word by word. -/
def RowsRel (q : U64ListList) (rows : Array (Array Goldilocks)) : Prop :=
  LRel (fun r a => LRel WRel (u64ListToList r) a.toList) (u64ListListToList q) rows.toList

/-- The mirror's list of heights is the list of the matrices' log-heights. -/
def HeightsRel (lhs : NatList) (dims : List Dimensions) : Prop :=
  natListToList lhs = dims.map (·.logHeight)

theorem LRel.getElem {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs →
      ∀ (t : Nat) (h1 : t < as.length) (h2 : t < bs.length), R as[t] bs[t]
  | [], [], _, _, h1, _ => by simp at h1
  | _ :: _, _ :: _, ⟨h, _⟩, 0, _, _ => h
  | _ :: _, _ :: _, ⟨_, hr⟩, t + 1, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    exact LRel.getElem hr t (by omega) (by omega)

theorem LRel.exists_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b
  | [], [], _, _, ha => by cases ha
  | _ :: _, b :: _, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, h1⟩
    · obtain ⟨b', hb', hr⟩ := LRel.exists_right h2 a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', hr⟩

theorem length_u64ListToList : ∀ r : U64List, (u64ListToList r).length = u64ListLen r
  | .nil => rfl
  | .cons _ rest => by
    simp only [u64ListToList, List.length_cons, length_u64ListToList rest, u64ListLen]
    omega

theorem length_u64List3ToList : ∀ r : U64List3, (u64List3ToList r).length = u64List3Len r
  | .nil => rfl
  | .cons _ rest => by
    simp only [u64List3ToList, List.length_cons, length_u64List3ToList rest, u64List3Len]
    omega

theorem length_bitListListToList : ∀ r : BitListList, (bitListListToList r).length = bitListListLen r
  | .nil => rfl
  | .cons _ rest => by
    simp only [bitListListToList, List.length_cons, length_bitListListToList rest, bitListListLen]
    omega

theorem queryPairMem_getElem :
    ∀ (indices : BitListList) (rows : U64List3) (t : Nat)
      (h1 : t < (bitListListToList indices).length) (h2 : t < (u64List3ToList rows).length),
      QueryPairMem (bitListListToList indices)[t] (u64List3ToList rows)[t] indices rows
  | .nil, _, _, h1, _ => by simp [bitListListToList] at h1
  | .cons _ _, .nil, _, _, h2 => by simp [u64List3ToList] at h2
  | .cons _ _, .cons _ _, 0, _, _ => Or.inl ⟨rfl, rfl⟩
  | .cons _ ir, .cons _ rr, t + 1, h1, h2 => by
    simp only [bitListListToList, u64List3ToList, List.length_cons] at h1 h2
    exact Or.inr (queryPairMem_getElem ir rr t (by omega) (by omega))

theorem bitsToNum_lt : ∀ {bits : BitList}, ValidBits bits → bitsToNum bits < 2 ^ bitListLen bits
  | .nil, _ => by simp [bitsToNum, bitListLen]
  | .cons b rest, ⟨hb, hr⟩ => by
    have := bitsToNum_lt hr
    simp only [bitsToNum, bitListLen]
    rw [show 1 + bitListLen rest = bitListLen rest + 1 by omega, Nat.pow_succ]
    rcases hb with rfl | rfl <;> omega

/-! ## Rows of one height -/

theorem selectRows_groupRows {h : Nat} :
    ∀ (q : U64ListList) (rows : List (Array Goldilocks)) (lhs : NatList) (dims : List Dimensions),
      LRel (fun r a => LRel WRel (u64ListToList r) a.toList) (u64ListListToList q) rows →
      natListToList lhs = dims.map (·.logHeight) →
      LRel WRel (flatWords (selectRows q lhs h)) (Merkle.groupRows dims rows h)
  | .nil, [], _, dims, _, _ => by cases dims <;> exact trivial
  | .nil, _ :: _, _, _, hq, _ => hq.elim
  | .cons _ _, [], _, _, hq, _ => hq.elim
  | .cons r rr, a :: as, .nil, dims, _, hl => by
    simp only [natListToList, List.nil_eq, List.map_eq_nil_iff] at hl
    subst hl
    exact trivial
  | .cons r rr, a :: as, .cons lh lr, dims, ⟨hra, hq⟩, hl => by
    cases dims with
    | nil => simp [natListToList] at hl
    | cons d ds =>
      simp only [natListToList, List.map_cons, List.cons.injEq] at hl
      have ih := selectRows_groupRows (h := h) rr as lr ds hq hl.2
      simp only [selectRows, Merkle.groupRows, ← hl.1]
      by_cases he : lh = h
      · simp only [he, beq_self_eq_true, ↓reduceIte]
        cases r with
        | nil =>
          have ha : a.toList = [] := by
            cases hat : a.toList with
            | nil => rfl
            | cons _ _ => rw [hat] at hra; exact hra.elim
          simp only [ha, List.nil_append]
          exact ih
        | cons x xs =>
          simp only [flatWords, u64ListListToList, List.flatMap_cons]
          exact LRel.append hra ih
      · have hne : (lh == h) = false := by simpa using he
        simp only [hne, Bool.false_eq_true, ↓reduceIte, he]
        exact ih

theorem groupRows_length_le {h : Nat} :
    ∀ (dims : List Dimensions) (rows : List (Array Goldilocks)),
      (Merkle.groupRows dims rows h).length ≤ (rows.map Array.size).sum
  | [], _ => by simp [Merkle.groupRows]
  | _ :: _, [] => by simp [Merkle.groupRows]
  | d :: ds, row :: rows => by
    have ih := groupRows_length_le (h := h) ds rows
    simp only [Merkle.groupRows, List.map_cons, List.sum_cons]
    split
    · simp only [List.length_append, Array.length_toList]; omega
    · omega

theorem hasHeight_eq_one_iff (h : Nat) :
    ∀ (lhs : NatList) (dims : List Dimensions), natListToList lhs = dims.map (·.logHeight) →
      (hasHeight lhs h = 1 ↔ Merkle.hasHeight dims h = true)
  | .nil, [], _ => by simp [hasHeight, Merkle.hasHeight]
  | .nil, _ :: _, hl => by simp [natListToList] at hl
  | .cons _ _, [], hl => by simp [natListToList] at hl
  | .cons lh lr, d :: ds, hl => by
    simp only [natListToList, List.map_cons, List.cons.injEq] at hl
    have ih := hasHeight_eq_one_iff h lr ds hl.2
    simp only [hasHeight, Merkle.hasHeight, List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
    rw [← hl.1]
    by_cases he : lh = h
    · simp [he]
    · have hne : (lh == h) = false := by simpa using he
      simp only [hne, Bool.false_eq_true, ↓reduceIte, he, false_or]
      exact ih

theorem hasHeight_zero_or_one : ∀ (lhs : NatList) (h : Nat), hasHeight lhs h = 0 ∨ hasHeight lhs h = 1
  | .nil, _ => Or.inl rfl
  | .cons lh lr, h => by
    simp only [hasHeight]
    split
    · exact Or.inr rfl
    · exact hasHeight_zero_or_one lr h

/-- The mirror's leaf hash of the rows of height `h` is CertiFRI's `groupDigest`. -/
theorem leafHashAt_eq {q : U64ListList} {lhs : NatList} {rows : Array (Array Goldilocks)}
    {dims : List Dimensions} (hq : RowsRel q rows) (hl : HeightsRel lhs dims)
    (hbound : 8 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) (h : Nat) :
    (leafHashAt q lhs h).ok = 1 ∧
      (leafHashAt q lhs h).digest = digestBytesOf (Merkle.groupDigest v6Hasher dims rows.toList h) := by
  have hrel := selectRows_groupRows (h := h) q rows.toList lhs dims hq hl
  have hlen := groupRows_length_le (h := h) dims rows.toList
  exact v6MerkleLeafHashChecked_eq hrel (by omega)

/-! ## One level -/

theorem compressOrdered_eq {b : Nat} {bits : BitList} (hb : b = 0 ∨ b = 1) (D : Digest)
    (sib : DigestBytes) :
    compressOrdered b (digestBytesOf D) sib =
      digestBytesOf (Merkle.parent v6Hasher (bitsToNum (.cons b bits)) D (digestBytesToP3 sib)) := by
  unfold compressOrdered Merkle.parent
  simp only [bitsToNum]
  rcases hb with rfl | rfl
  · have h2 : (0 + bitsToNum bits + bitsToNum bits) % 2 = 0 := by omega
    simp only [beq_self_eq_true, ↓reduceIte, h2, v6MerkleCompress_eq,
      digestBytesToP3_digestBytesOf]
  · have h2 : ¬ (1 + bitsToNum bits + bitsToNum bits) % 2 = 0 := by omega
    simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, h2,
      v6MerkleCompress_eq, digestBytesToP3_digestBytesOf]

theorem injectMaybe_eq {q : U64ListList} {lhs : NatList} {rows : Array (Array Goldilocks)}
    {dims : List Dimensions} (hq : RowsRel q rows) (hl : HeightsRel lhs dims)
    (hbound : 8 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) (k : Nat) (X : Digest) :
    (injectMaybe q lhs k (digestBytesOf X)).ok = 1 ∧
      (injectMaybe q lhs k (digestBytesOf X)).digest =
        digestBytesOf (Merkle.inject v6Hasher dims rows.toList k X) := by
  have hiff := hasHeight_eq_one_iff k lhs dims hl
  obtain ⟨hok, hdig⟩ := leafHashAt_eq hq hl hbound k
  unfold injectMaybe Merkle.inject
  rcases hasHeight_zero_or_one lhs k with h0 | h1
  · have hf : Merkle.hasHeight dims k = false := by
      cases hc : Merkle.hasHeight dims k
      · rfl
      · have := hiff.mpr hc; omega
    simp [h0, hf]
  · simp only [h1, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hiff.mp h1]
    refine ⟨hok, ?_⟩
    rw [hdig, v6MerkleCompress_digestBytesOf]

/-! ## Paths -/

/-- **A path of the mirror is a climb of CertiFRI**: the mirror's path from the digest of `D`
ends at the digest of the node `Merkle.climb` reaches along the same siblings. -/
theorem MPath_climb {q : U64ListList} {lhs : NatList} {rows : Array (Array Goldilocks)}
    {dims : List Dimensions} (hq : RowsRel q rows) (hl : HeightsRel lhs dims)
    (hbound : 8 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) :
    ∀ (L : Nat) (bits : BitList) (D : Digest) (path : List DigestBytes) (root : DigestBytes),
      MPath lhs q L bits (digestBytesOf D) path root →
      digestBytesOf (Merkle.climb v6Hasher dims rows.toList L (bitsToNum bits) D
        (path.map digestBytesToP3)) = root
  | 0, .nil, D, [], root, hp => MPath_zero.mp hp
  | 0, .nil, _, _ :: _, _, hp => by simp [MPath] at hp
  | 0, .cons _ _, _, path, _, hp => by cases path <;> simp [MPath] at hp
  | L + 1, .nil, _, path, _, hp => by cases path <;> simp [MPath] at hp
  | L + 1, .cons _ _, _, [], _, hp => by simp [MPath] at hp
  | L + 1, .cons b bits, D, sib :: path, root, hp => by
    obtain ⟨hb, -, hp⟩ := MPath_succ.mp hp
    rw [compressOrdered_eq (bits := bits) hb D sib, (injectMaybe_eq hq hl hbound L _).2] at hp
    have ih := MPath_climb hq hl hbound L bits _ path root hp
    have hdiv : bitsToNum (.cons b bits) / 2 = bitsToNum bits := by
      simp only [bitsToNum]; rcases hb with rfl | rfl <;> omega
    simp only [List.map_cons, Merkle.climb, Nat.add_sub_cancel, hdiv]
    exact ih

/-! ## Batch openings -/

theorem rowsShape_of {q : U64ListList} {rows : Array (Array Goldilocks)} {dims : List Dimensions}
    (hq : RowsRel q rows) (hw : Merkle.widthsMatch dims rows.toList = true) :
    RowsShape (dims.map (·.width)) q := by
  unfold RowsRel at hq
  generalize rows.toList = rs at hq hw
  induction dims generalizing q rs with
  | nil =>
    cases q with
    | nil => trivial
    | cons _ _ =>
      cases rs with
      | nil => exact hq.elim
      | cons _ _ => simp [Merkle.widthsMatch] at hw
  | cons d ds ih =>
    cases q with
    | nil =>
      cases rs with
      | nil => simp [Merkle.widthsMatch] at hw
      | cons _ _ => exact hq.elim
    | cons r rr =>
      cases rs with
      | nil => exact hq.elim
      | cons a as =>
        simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq] at hw
        refine ⟨?_, ih as hq.2 hw.2⟩
        rw [← length_u64ListToList, hq.1.length_eq, Array.length_toList, hw.1]

/-- **An opening the mirror accepts passes CertiFRI's check**: if `mmcsVerifyMulti` accepts the
opening of the rows `rows` at the `logMax`-bit indices `indices` against the cap `cap`, and these
are CertiFRI's root `root`, rows `opened` and indices `idxs` of matrices `dims` whose tallest
height is `logMax`, the rows have the widths of the matrices, and the hashed bytes stay within
BLAKE3's counter range, then `Merkle.verifyOpenings` accepts the opening with some paths under
the pinned verifier's hasher. -/
theorem mmcsVerifyMulti_verifyOpenings {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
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
  have hshape : ∀ q ∈ u64List3ToList rows, RowsShape (dims.toList.map (·.width)) q := by
    intro q hq
    obtain ⟨r, hr, hqr⟩ := LRel.exists_right hrows q hq
    exact rowsShape_of hqr (hwidths r hr)
  obtain ⟨mroot, hcapEq, hq⟩ := mmcsVerifyMulti_paths _ hvIdx hshape hok
  rw [hcap] at hcapEq
  cases hcapEq
  have hlenI := hidx.length_eq
  have hlenR := hrows.length_eq
  simp only [Array.length_toList] at hlenI hlenR
  have hlenQ := (mmcsVerifyMulti_sound hvIdx hok).1
  rw [← length_u64List3ToList, ← length_bitListListToList] at hlenQ
  have hsz : opened.size = idxs.size := by omega
  have hex : ∀ (t : Nat) (ht : t < idxs.size), ∃ path : List Digest,
      Merkle.verifyOpening v6Hasher root dims idxs[t] opened[t]! path = true := by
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
    obtain ⟨-, hleafD⟩ := leafHashAt_eq hrt hl hb logMax
    rw [hleafD] at hmp
    obtain ⟨hplen, hbitsLen, hvb⟩ := MPath.length _ _ _ _ _ hmp
    have hc := MPath_climb hrt hl hb logMax _ _ mpath _ hmp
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
        Merkle.verifyOpening v6Hasher root dims idxs[t] opened[t]! paths[t] = true :=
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

/-- **Binding of the mirror's openings**: two openings the mirror accepts against the same
commitment, at indices that address the same row of matrix `m`, open the same row of it, or the
pinned verifier's hasher has a collision. -/
theorem mmcsVerifyMulti_binding {cap cap' : DigestBytesList} {rows rows' : U64List3}
    {lhs : NatList} {indices indices' : BitListList} {proof proof' : DigestBytesList}
    {logMax : Nat} {root : Digest} {dims : Array Dimensions} {idxs idxs' : Array Nat}
    {opened opened' : Array (Array (Array Goldilocks))}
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
    (hok : mmcsVerifyMulti cap rows lhs indices proof logMax = 1)
    (hok' : mmcsVerifyMulti cap' rows' lhs indices' proof' logMax = 1)
    {query query' index index' : Nat} {r r' : Array (Array Goldilocks)}
    (hindex : idxs[query]? = some index) (hr : opened[query]? = some r)
    (hindex' : idxs'[query']? = some index') (hr' : opened'[query']? = some r')
    {m : Nat} {d : Dimensions} (hd : dims[m]? = some d)
    (hrow : index >>> (logMax - d.logHeight) = index' >>> (logMax - d.logHeight)) :
    r[m]? = r'[m]? ∨ v6Hasher.Collides := by
  obtain ⟨paths, hv⟩ := mmcsVerifyMulti_verifyOpenings hcap hl hne htop hidx hrows hwidths hbound
    hvIdx hok
  obtain ⟨paths', hv'⟩ := mmcsVerifyMulti_verifyOpenings hcap' hl hne htop hidx' hrows' hwidths'
    hbound' hvIdx' hok'
  exact Merkle.verifyOpenings_binding hv hv' hindex hr hindex' hr' hd (by rw [htop]; exact hrow)

/-! ## Differences -/

/-- Two matrices of log-height `0`. -/
def lhsTwo : NatList := .cons 0 (.cons 0 .nil)

/-- Two words in the first matrix, none in the second. -/
def rowsSplitA (x y : U64Bytes) : U64ListList :=
  .cons (.cons x (.cons y .nil)) (.cons .nil .nil)

/-- One word in each matrix. -/
def rowsSplitB (x y : U64Bytes) : U64ListList :=
  .cons (.cons x .nil) (.cons (.cons y .nil) .nil)

/-- The mirror hashes the two openings alike at every height. -/
theorem leafHashAt_split (x y : U64Bytes) (h : Nat) :
    leafHashAt (rowsSplitA x y) lhsTwo h = leafHashAt (rowsSplitB x y) lhsTwo h := by
  unfold leafHashAt v6MerkleLeafHashChecked
  by_cases h0 : h = 0
  · subst h0
    simp [rowsSplitA, rowsSplitB, lhsTwo, selectRows, flattenRowsChecked, flattenRowChecked]
  · have hne : ((0 : Nat) == h) = false := by simp; omega
    simp [rowsSplitA, rowsSplitB, lhsTwo, selectRows, hne]

/-- Every path of the mirror for one of the two openings is a path for the other. -/
theorem MPath_split (x y : U64Bytes) :
    ∀ (L : Nat) (bits : BitList) (d : DigestBytes) (path : List DigestBytes) (root : DigestBytes),
      MPath lhsTwo (rowsSplitA x y) L bits d path root →
      MPath lhsTwo (rowsSplitB x y) L bits d path root
  | 0, .nil, _, [], _, hp => hp
  | 0, .nil, _, _ :: _, _, hp => by simp [MPath] at hp
  | 0, .cons _ _, _, path, _, hp => by cases path <;> simp [MPath] at hp
  | L + 1, .nil, _, path, _, hp => by cases path <;> simp [MPath] at hp
  | L + 1, .cons _ _, _, [], _, hp => by simp [MPath] at hp
  | L + 1, .cons b bits, d, sib :: path, root, hp => by
    obtain ⟨hb, hok, hp⟩ := MPath_succ.mp hp
    have he : injectMaybe (rowsSplitA x y) lhsTwo L (compressOrdered b d sib) =
        injectMaybe (rowsSplitB x y) lhsTwo L (compressOrdered b d sib) := by
      unfold injectMaybe
      rw [leafHashAt_split]
    rw [he] at hok hp
    exact MPath_succ.mpr ⟨hb, hok, MPath_split x y L bits _ path root hp⟩

/-- CertiFRI rejects the first opening for two matrices of width one: its first row has two
entries. -/
theorem widthsMatch_split (a b : Goldilocks) :
    Merkle.widthsMatch [⟨1, 0⟩, ⟨1, 0⟩] [#[a, b], #[]] = false := by
  simp [Merkle.widthsMatch]

/-- With no matrix of height `logMax`, the mirror's leaf at `logMax` hashes no rows. -/
theorem leafHashAt_of_lt {logMax : Nat} :
    ∀ (q : U64ListList) (lhs : NatList), (∀ h ∈ natListToList lhs, h < logMax) →
      leafHashAt q lhs logMax = v6MerkleLeafHashChecked .nil := by
  intro q lhs hlt
  unfold leafHashAt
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

/-- The runnable depth check under which the two trees have one depth: the tallest height of
the mirror's matrices is the depth `logMax`. -/
def depthOk (lhs : NatList) (logMax : Nat) : Bool :=
  (natListToList lhs).foldr max 0 == logMax

theorem depthOk_iff {lhs : NatList} {dims : List Dimensions} (hl : HeightsRel lhs dims)
    (logMax : Nat) : depthOk lhs logMax = true ↔ Merkle.maxLogHeight dims = logMax := by
  unfold depthOk
  rw [hl, beq_iff_eq]
  suffices h : ∀ ds : List Dimensions, (ds.map (·.logHeight)).foldr max 0 = Merkle.maxLogHeight ds by
    rw [h]
  intro ds
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons, List.foldr_cons, ih, Merkle.maxLogHeight]

example : depthOk (.cons 0 .nil) 1 = false := by decide

end WireBridge
