import IxCCAiur.Compression.WireBridge.MmcsOpening

/-! # Openings of rows of cubic-extension elements (`WireBridge.MmcsExt3`)

The commit-phase commitments of FRI hold rows of `GoldilocksExt3` elements; the pinned verifier
checks their openings with `prunedMmcs (ext3HasherSep .v6Batch)`. The mirror flattens every such
row to the base coordinates `c0, c1, c2` of its elements (`flattenExtOnto`) and checks it with the
same `mmcsVerifyMulti` as the input commitments.

The two agree: the leaf hash of `ext3HasherSep` is the leaf hash of `baseHasherSep` on the
flattened row (`baseHasherSep_flatten3`), and the two hashers compress alike. So CertiFRI's check of
an opening of extension rows is its check of the flattened opening, against matrices three times
as wide (`verifyOpenings_ext3`), and `mmcsVerifyMulti_verifyOpenings` applies to it.
-/

set_option autoImplicit false

namespace WireBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-- The coordinates of a list of cubic-extension elements. -/
def coords3 (xs : List GoldilocksExt3) : List Goldilocks :=
  xs.flatMap fun e => [e.c0, e.c1, e.c2]

/-- The matrices of the flattened rows: three base columns per extension column. -/
def flatDims (dims : List Dimensions) : List Dimensions :=
  dims.map fun d => ⟨3 * d.width, d.logHeight⟩

/-- The flattened rows of one query. -/
def flatRows (rows : List (Array GoldilocksExt3)) : List (Array Goldilocks) :=
  rows.map Encoding.flatten3

theorem groupRows_flat (h : Nat) :
    ∀ (dims : List Dimensions) (rows : List (Array GoldilocksExt3)),
      Merkle.groupRows (flatDims dims) (flatRows rows) h = coords3 (Merkle.groupRows dims rows h)
  | [], _ => by simp [flatDims, Merkle.groupRows, coords3]
  | _ :: _, [] => by simp [flatDims, flatRows, Merkle.groupRows, coords3]
  | d :: ds, row :: rows => by
    have ih := groupRows_flat h ds rows
    simp only [flatDims, flatRows, List.map_cons, Merkle.groupRows] at ih ⊢
    split
    · rw [ih, Encoding.flatten3_toList, coords3, coords3, List.flatMap_append]
    · exact ih

theorem hashRows_flat (sep : DomainSep) (xs : List GoldilocksExt3) :
    (ext3HasherSep sep).hashRows xs.toArray = (baseHasherSep sep).hashRows (coords3 xs).toArray := by
  rw [← Encoding.baseHasherSep_flatten3]
  congr 1
  apply Array.toList_inj.mp
  rw [Encoding.flatten3_toList]
  rfl

theorem groupDigest_flat (sep : DomainSep) (dims : List Dimensions)
    (rows : List (Array GoldilocksExt3)) (h : Nat) :
    Merkle.groupDigest (ext3HasherSep sep) dims rows h =
      Merkle.groupDigest (baseHasherSep sep) (flatDims dims) (flatRows rows) h := by
  unfold Merkle.groupDigest
  rw [groupRows_flat, hashRows_flat]

theorem hasHeight_flat (dims : List Dimensions) (h : Nat) :
    Merkle.hasHeight (flatDims dims) h = Merkle.hasHeight dims h := by
  simp [Merkle.hasHeight, flatDims, Function.comp_def]

theorem maxLogHeight_flat : ∀ dims : List Dimensions,
    Merkle.maxLogHeight (flatDims dims) = Merkle.maxLogHeight dims
  | [] => rfl
  | d :: ds => by
    show max d.logHeight (Merkle.maxLogHeight (flatDims ds)) = max d.logHeight (Merkle.maxLogHeight ds)
    rw [maxLogHeight_flat ds]

theorem widthsMatch_flat : ∀ (dims : List Dimensions) (rows : List (Array GoldilocksExt3)),
    Merkle.widthsMatch (flatDims dims) (flatRows rows) = Merkle.widthsMatch dims rows
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | d :: ds, row :: rows => by
    have ih := widthsMatch_flat ds rows
    simp only [flatDims, flatRows, List.map_cons, Merkle.widthsMatch] at ih ⊢
    rw [ih, Encoding.flatten3_size]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

theorem climb_flat (sep : DomainSep) (dims : List Dimensions) (rows : List (Array GoldilocksExt3)) :
    ∀ (h index : Nat) (digest : Digest) (path : List Digest),
      Merkle.climb (ext3HasherSep sep) dims rows h index digest path =
        Merkle.climb (baseHasherSep sep) (flatDims dims) (flatRows rows) h index digest path
  | _, _, _, [] => rfl
  | h, index, digest, sibling :: path => by
    simp only [Merkle.climb]
    rw [climb_flat sep dims rows]
    congr 1
    simp only [Merkle.inject, Merkle.parent, hasHeight_flat, groupDigest_flat]
    rfl

theorem verifyOpening_flat (sep : DomainSep) (root : Digest) (dims : Array Dimensions)
    (index : Nat) (rows : Array (Array GoldilocksExt3)) (path : List Digest) :
    Merkle.verifyOpening (ext3HasherSep sep) root dims index rows path =
      Merkle.verifyOpening (baseHasherSep sep) root (flatDims dims.toList).toArray index
        (flatRows rows.toList).toArray path := by
  unfold Merkle.verifyOpening
  have hs : (flatDims dims.toList).toArray.size = dims.size := by simp [flatDims]
  simp only [hs, maxLogHeight_flat, widthsMatch_flat, climb_flat, groupDigest_flat]

/-- **CertiFRI's check of extension rows is its check of the flattened rows** against matrices
three times as wide. -/
theorem verifyOpenings_ext3 (sep : DomainSep) (root : Digest) (dims : Array Dimensions)
    (indices : Array Nat) (opened : Array (Array (Array GoldilocksExt3))) (paths : Array (List Digest)) :
    Merkle.verifyOpenings (ext3HasherSep sep) root dims indices opened paths =
      Merkle.verifyOpenings (baseHasherSep sep) root (flatDims dims.toList).toArray indices
        (opened.map fun r => (flatRows r.toList).toArray) paths := by
  unfold Merkle.verifyOpenings
  simp only [Array.size_map]
  congr 1
  apply List.all_congr rfl
  intro t
  rw [Array.getElem?_map]
  cases indices[t]? <;> cases opened[t]? <;> cases paths[t]? <;> simp [verifyOpening_flat]

end WireBridge
