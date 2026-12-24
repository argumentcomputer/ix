import IxCCAiur.Compression.CompressWrapCoreSpec
import IxCCAiur.Compression.WireBridge.Batch

/-! # Opened rows of an accepted MMCS opening are canonical (`WireBridge.MmcsCanonical`)

`StarkWire.v6MerkleLeafHashChecked` hashes the rows of one height only if every word in them is a
canonical Goldilocks element (`glLtPBytes`), and `mmcsVerifyMulti` hashes, along the
authentication path of every query, the rows of every height of the tree: the rows of the largest
height `logMax` at the leaf, the rows of height `k < logMax` when the path reaches level `k`
(`injectMaybe`). So when `mmcsVerifyMulti` accepts and every matrix height is at most `logMax`,
every opened row of every query is canonical (`mmcsVerifyMulti_words3Ok`), provided each query
opens one row per matrix (rows past the list of heights are never hashed).

The proof reads the authentication paths of `CompressWrapSpec.mmcsVerifyMulti_sound`: a path step
at level `k` hashes the parent's rows of height `k` and keeps the rows of heights `≤ k` of the child
(`MmcsStep`), so by induction on the path the rows of every height below the path's length are
canonical (`mmcsPathValid_canon`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec

/-! ## Canonical rows by height -/

/-- The rows of `rows` whose height in `lhs` (position by position) satisfies `P` are canonical.
Rows past the end of either list are unconstrained. -/
def CanonWhere (P : Nat → Prop) : U64ListList → NatList → Prop
  | .cons r rr, .cons h hr => (P h → WordsOk r) ∧ CanonWhere P rr hr
  | _, _ => True

theorem CanonWhere.of_forall {P : Nat → Prop} :
    ∀ (rows : U64ListList) (lhs : NatList), (∀ h, natInList lhs h = 1 → ¬ P h) →
      CanonWhere P rows lhs
  | .nil, _, _ => by cases ‹NatList› <;> trivial
  | .cons _ _, .nil, _ => trivial
  | .cons _ rr, .cons h hr, hn => by
    refine ⟨fun hp => absurd hp (hn h (by simp [natInList])), ?_⟩
    refine CanonWhere.of_forall rr hr fun h' hm => hn h' ?_
    unfold natInList
    split
    · rfl
    · exact hm

theorem CanonWhere.or {P Q : Nat → Prop} :
    ∀ {rows : U64ListList} {lhs : NatList}, CanonWhere P rows lhs → CanonWhere Q rows lhs →
      CanonWhere (fun h => P h ∨ Q h) rows lhs
  | .nil, _, _, _ => by cases ‹NatList› <;> trivial
  | .cons _ _, .nil, _, _ => trivial
  | .cons _ _, .cons _ _, ⟨hp, hpr⟩, ⟨hq, hqr⟩ =>
    ⟨fun h => h.elim hp hq, CanonWhere.or hpr hqr⟩

theorem CanonWhere.mono {P Q : Nat → Prop} (hpq : ∀ h, Q h → P h) :
    ∀ {rows : U64ListList} {lhs : NatList}, CanonWhere P rows lhs → CanonWhere Q rows lhs
  | .nil, _, _ => by cases ‹NatList› <;> trivial
  | .cons _ _, .nil, _ => trivial
  | .cons _ _, .cons _ _, ⟨hp, hpr⟩ => ⟨fun h => hp (hpq _ h), CanonWhere.mono hpq hpr⟩

/-- Every row is canonical once every row has a height and every height satisfies `P`. -/
theorem CanonWhere.words2Ok {P : Nat → Prop} :
    ∀ {rows : U64ListList} {lhs : NatList}, CanonWhere P rows lhs →
      (∀ h, natInList lhs h = 1 → P h) → u64ListListLen rows = natListLen lhs → Words2Ok rows
  | .nil, _, _, _, _ => by intro e he; cases he
  | .cons _ _, .nil, _, _, hl => by simp [u64ListListLen, natListLen] at hl
  | .cons r rr, .cons h hr, ⟨hp, hpr⟩, hall, hl => by
    intro e he
    simp only [u64ListListToList, List.mem_cons] at he
    rcases he with rfl | he
    · exact hp (hall h (by simp [natInList]))
    · refine CanonWhere.words2Ok hpr (fun h' hm => hall h' ?_)
        (by simp only [u64ListListLen, natListLen] at hl; omega) e he
      unfold natInList
      split
      · rfl
      · exact hm

/-! ## The leaf hash checks canonicality -/

theorem wordsOk_cons {x : U64Bytes} {r : U64List} :
    WordsOk (.cons x r) ↔ glLtPBytes x = 1 ∧ WordsOk r := by
  simp [WordsOk, u64ListToList]

theorem words2Ok_cons {r : U64List} {rr : U64ListList} :
    Words2Ok (.cons r rr) ↔ WordsOk r ∧ Words2Ok rr := by
  simp [Words2Ok, u64ListListToList]

theorem flattenRowChecked_ok_zero_or_one :
    ∀ (row : U64List) (tail : ByteList),
      (flattenRowChecked row tail).ok = 0 ∨ (flattenRowChecked row tail).ok = 1
  | .nil, _ => Or.inr rfl
  | .cons _ _, _ => by
    simp only [flattenRowChecked]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem flattenRowChecked_wordsOk :
    ∀ (row : U64List) (tail : ByteList), (flattenRowChecked row tail).ok = 1 → WordsOk row
  | .nil, _, _ => by intro e he; cases he
  | .cons x rest, tail, h => by
    simp only [flattenRowChecked] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact wordsOk_cons.mpr ⟨hc.1, flattenRowChecked_wordsOk rest tail hc.2⟩
    · cases h

theorem flattenRowsChecked_words2Ok :
    ∀ rows : U64ListList, (flattenRowsChecked rows).ok = 1 → Words2Ok rows
  | .nil, _ => by intro e he; cases he
  | .cons r rest, h => by
    simp only [flattenRowsChecked] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact words2Ok_cons.mpr
        ⟨flattenRowChecked_wordsOk r _ hc.1, flattenRowsChecked_words2Ok rest hc.2⟩
    · cases h

/-- The rows of height `k` that `selectRows` picks are canonical: then so is every row of height
`k` (an empty row is canonical). -/
theorem canonWhere_of_selectRows (k : Nat) :
    ∀ (rows : U64ListList) (lhs : NatList), Words2Ok (selectRows rows lhs k) →
      CanonWhere (· = k) rows lhs
  | .nil, _, _ => by cases ‹NatList› <;> trivial
  | .cons _ _, .nil, _ => trivial
  | .cons r rr, .cons h hr, hs => by
    simp only [selectRows] at hs
    by_cases hk : h = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte] at hs
      cases r with
      | nil =>
        exact ⟨fun _ => (by intro e he; cases he), canonWhere_of_selectRows k rr hr hs⟩
      | cons x xs =>
        rw [words2Ok_cons] at hs
        exact ⟨fun _ => hs.1, canonWhere_of_selectRows k rr hr hs.2⟩
    · have hk' : (h == k) = false := by simpa using hk
      simp only [hk', Bool.false_eq_true, ↓reduceIte] at hs
      exact ⟨fun h' => absurd h' hk, canonWhere_of_selectRows k rr hr hs⟩

theorem canonWhere_of_selectRowsLe (L : Nat) :
    ∀ (rows : U64ListList) (lhs : NatList), Words2Ok (selectRowsLe rows lhs L) →
      CanonWhere (· ≤ L) rows lhs
  | .nil, _, _ => by cases ‹NatList› <;> trivial
  | .cons _ _, .nil, _ => trivial
  | .cons r rr, .cons h hr, hs => by
    simp only [selectRowsLe] at hs
    by_cases hL : L < h
    · simp only [hL, ↓reduceIte] at hs
      exact ⟨fun h' => absurd h' (by omega), canonWhere_of_selectRowsLe L rr hr hs⟩
    · simp only [hL, ↓reduceIte] at hs
      cases r with
      | nil =>
        exact ⟨fun _ => (by intro e he; cases he), canonWhere_of_selectRowsLe L rr hr hs⟩
      | cons x xs =>
        rw [words2Ok_cons] at hs
        exact ⟨fun _ => hs.1, canonWhere_of_selectRowsLe L rr hr hs.2⟩

theorem selectRowsLe_words2Ok (L : Nat) :
    ∀ (rows : U64ListList) (lhs : NatList), CanonWhere (· ≤ L) rows lhs →
      Words2Ok (selectRowsLe rows lhs L)
  | .nil, _, _ => by intro e he; simp [selectRowsLe, u64ListListToList] at he
  | .cons _ _, .nil, _ => by intro e he; simp [selectRowsLe, u64ListListToList] at he
  | .cons r rr, .cons h hr, ⟨hp, hpr⟩ => by
    simp only [selectRowsLe]
    by_cases hL : L < h
    · simp only [hL, ↓reduceIte]
      exact selectRowsLe_words2Ok L rr hr hpr
    · simp only [hL, ↓reduceIte]
      cases r with
      | nil => exact selectRowsLe_words2Ok L rr hr hpr
      | cons x xs =>
        exact words2Ok_cons.mpr ⟨hp (by omega), selectRowsLe_words2Ok L rr hr hpr⟩

theorem hasHeight_eq_natInList :
    ∀ (lhs : NatList) (k : Nat), hasHeight lhs k = natInList lhs k
  | .nil, _ => rfl
  | .cons h rest, k => by
    simp only [hasHeight, natInList]
    split
    · rfl
    · exact hasHeight_eq_natInList rest k

theorem natInList_zero_or_one : ∀ (lhs : NatList) (k : Nat), natInList lhs k = 0 ∨ natInList lhs k = 1
  | .nil, _ => Or.inl rfl
  | .cons h rest, k => by
    simp only [natInList]
    split
    · exact Or.inr rfl
    · exact natInList_zero_or_one rest k

/-- An accepted injection at level `k` has canonical rows of height `k`. -/
theorem injectMaybe_canon {rows : U64ListList} {lhs : NatList} {k : Nat} {d : DigestBytes}
    (h : (injectMaybe rows lhs k d).ok = 1) : CanonWhere (· = k) rows lhs := by
  unfold injectMaybe at h
  split at h
  · rename_i hh
    rw [beq_iff_eq, hasHeight_eq_natInList] at hh
    refine CanonWhere.of_forall rows lhs fun h' hm heq => ?_
    subst heq
    rw [hh] at hm
    cases hm
  · exact canonWhere_of_selectRows k rows lhs
      (flattenRowsChecked_words2Ok _ (by simpa [leafHashAt, v6MerkleLeafHashChecked] using h))

theorem leafHashAt_canon {rows : U64ListList} {lhs : NatList} {k : Nat}
    (h : (leafHashAt rows lhs k).ok = 1) : CanonWhere (· = k) rows lhs :=
  canonWhere_of_selectRows k rows lhs
    (flattenRowsChecked_words2Ok _ (by simpa [leafHashAt, v6MerkleLeafHashChecked] using h))

/-! ## Authentication paths -/

/-- **Rows along an authentication path are canonical**: a valid path of `L` levels from `node`
has hashed every row of `node` of height below `L`. -/
theorem mmcsPathValid_canon (lhs : NatList) :
    ∀ (L : Nat) (node : FrontierNode) (root : DigestBytes), MmcsPathValid L lhs node root →
      CanonWhere (· < L) node.rows lhs
  | 0, node, _, _ => CanonWhere.of_forall node.rows lhs fun _ _ h => Nat.not_lt_zero _ h
  | L + 1, node, root, ⟨parent, hstep, hpath⟩ => by
    obtain ⟨b, restBits, sib, -, -, -, -, hsel, hinj, -⟩ := hstep
    have hpar : CanonWhere (· ≤ L) parent.rows lhs :=
      CanonWhere.mono (fun h hle => by omega)
        (CanonWhere.or (mmcsPathValid_canon lhs L parent root hpath) (injectMaybe_canon hinj))
    have hw := selectRowsLe_words2Ok L parent.rows lhs hpar
    rw [hsel] at hw
    exact CanonWhere.mono (fun h hlt => by omega) (canonWhere_of_selectRowsLe L node.rows lhs hw)

/-! ## Accepted multi-openings -/

theorem queryPairMem_of_mem :
    ∀ (indices : BitListList) (rows : U64List3), u64List3Len rows = bitListListLen indices →
      ∀ q ∈ u64List3ToList rows, ∃ idx, QueryPairMem idx q indices rows
  | .nil, .nil, _, q, hq => by cases hq
  | .nil, .cons _ _, hl, _, _ => by simp [u64List3Len, bitListListLen] at hl
  | .cons _ _, .nil, _, q, hq => by cases hq
  | .cons b br, .cons r rr, hl, q, hq => by
    simp only [u64List3ToList, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨b, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨idx, hm⟩ := queryPairMem_of_mem br rr
        (by simp only [u64List3Len, bitListListLen] at hl; omega) q hq
      exact ⟨idx, Or.inr hm⟩

/-- **Opened rows of an accepted MMCS opening are canonical**: if `mmcsVerifyMulti` accepts on
valid query indices, every height is at most `logMax`, and every query opens one row per height,
then every opened word is a canonical Goldilocks element. -/
theorem mmcsVerifyMulti_words3Ok {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (hvIdx : ValidQueryIndices logMax indices)
    (hok : mmcsVerifyMulti cap rows lhs indices proof logMax = 1)
    (hle : ∀ h, natInList lhs h = 1 → h ≤ logMax)
    (hlen : ∀ q ∈ u64List3ToList rows, u64ListListLen q = natListLen lhs) :
    Words3Ok rows := by
  obtain ⟨hl, expected, -, hpaths, -⟩ := mmcsVerifyMulti_sound hvIdx hok
  intro q hq
  obtain ⟨idx, hm⟩ := queryPairMem_of_mem indices rows hl q hq
  obtain ⟨hleaf, hpath⟩ := hpaths idx q hm
  have hc : CanonWhere (fun h => h < logMax ∨ h = logMax) q lhs :=
    CanonWhere.or (mmcsPathValid_canon lhs logMax _ expected hpath) (leafHashAt_canon hleaf)
  exact hc.words2Ok (fun h hm => by have := hle h hm; omega) (hlen q hq)

end WireBridge
