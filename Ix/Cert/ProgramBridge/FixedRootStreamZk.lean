import Ix.Cert.ProgramBridge.OuterTiling2FixedRoot
import Cryptix.CertiFRI.P3.KeygenZk

set_option autoImplicit false

/-! # Coset-factored streaming `v6-zk` fixed-trace root & equivalence (`FixedRootStreamZk`)

`Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T` commits to the fixed traces of a `v6-zk` hiding key by
extending every preprocessed matrix to blowup `2 ^ (sys.fri.logBlowup + 1)` (twice the height of a
transparent key) and appending one public salt column `KeygenZk.preprocessedSalt h j` to each
active height group `h` before hashing under `DomainSep.v6ZkBatch`.

`fixedRootZkStreamed` reuses `FixedRootStream`'s coset-factored shift-scaled DIF NTT pipeline at
`lb' = sys.fri.logBlowup + 1` (`32` cosets at `lb = 4`, `64` cosets at `lb = 5`, `128` cosets at
`lb = 6`), computing each coset subtree independently without materializing the full
`2 ^ (k + lb + 1)` extended matrices, and proving exact equality:

* `fixedRootZkStreamed_eq`: `fixedRootZkStreamed p sys logRows col = KeygenZk.fixedRootZk sys T`
  for every `p : StreamPar` and every `sys.fri.logBlowup` (including `lb ∈ {4, 5, 6}`).
* `fixedRootZkStreamedLb56_ok_iff`: exact `lb ∈ {5, 6}` gate characterization.
* `fixedRootZkStreamed_congr`: depends only on `logBlowup`, `circuits.size`, and per-circuit
  preprocessed flag and width.
-/

namespace Ix.Cert.ProgramBridge.FixedRootStreamZk

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.P3.FixedKeygen
open Cryptix.CertiFRI.P3.KeygenZk Cryptix.CertiFRI.P3.DomainSep
open Ix.Cert.ProgramBridge.FixedRootStream

/-- Push one little-endian 64-bit word (exact match to `Goldilocks.pushBytes`). -/
private def pushWordLE (bytes : ByteArray) (w : UInt64) : ByteArray :=
  ((((((((bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
    (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
    (w >>> 48).toUInt8).push (w >>> 56).toUInt8)

/-- System copy with `logBlowup` bumped by `1` to match `KeygenZk.fixedMatrixZk`'s `2x` domain. -/
def zkSys {D : Type} (sys : System Goldilocks D) : System Goldilocks D :=
  { sys with fri := { sys.fri with logBlowup := sys.fri.logBlowup + 1 } }

/-- Append `KeygenZk.preprocessedSalt h rowIdx` to a packed row byte buffer and hash under
`DomainSep.v6ZkBatch.leafKey` (`keyedBlake3`). -/
def hashSaltedRow (h rowIdx : Nat) (rowBytes : ByteArray) : Digest :=
  keyedBlake3 (DomainSep.v6ZkBatch.leafInput (rowBytes ++ (preprocessedSalt h rowIdx).toBytes))

/-- Read canonical Goldilocks word `r` from each evaluated column `ByteArray` into little-endian
`rowBytes` (8 bytes per column, matching `Hashers.rowBytes`). -/
def packRowBytes (cols : Array ByteArray) (r : Nat) : ByteArray :=
  Fin.foldl cols.size (fun acc i =>
    pushWordLE acc (getWord (cols.getD i.val ByteArray.empty) r))
    ByteArray.empty

/-- Compute all `2 ^ k` salted `v6-zk` leaf digests for height group `h = k + lb'` on coset
`(q, u = reverseBitsLen q lb')`, reusing `FixedRootStream.cosetEvalCol`. -/
def cosetGroupDigestsZk (p : StreamPar) (twFwd : Array ByteArray) (k lb' q u : Nat)
    (coeffs : Array ByteArray) : Array Digest :=
  let step := (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb')) u).val
  let cols := (FixedRootStream.parMap p.cols (fun i =>
    cosetEvalCol twFwd k step (coeffs.getD i ByteArray.empty)) (List.range coeffs.size)).toArray
  let h := k + lb'
  Array.ofFn (n := 2 ^ k) fun r =>
    hashSaltedRow h (q * 2 ^ k + r.val) (packRowBytes cols r.val)

/-- Pure recursive fold of coset subtree `q < 2 ^ lb'` for `v6-zk` salted height groups
(`subLvls.getD d` holds `2 ^ d` digests for height `d + lb'`). -/
def foldZkSubtree (subLvls : Array (Option (Array Digest))) : (dist d j : Nat) → Digest
  | 0, d, j =>
    match subLvls.getD d none with
    | some ds => ds.getD j default
    | none => default
  | dist + 1, d, j =>
    let l := foldZkSubtree subLvls dist (d + 1) (2 * j)
    let r := foldZkSubtree subLvls dist (d + 1) (2 * j + 1)
    let node := compressPairFast DomainSep.v6ZkBatch.compressKey l r
    match subLvls.getD d none with
    | some ds => compressPairFast DomainSep.v6ZkBatch.compressKey node (ds.getD j default)
    | none => node

/-- Compute the `v6-zk` Merkle root of coset subtree `q < 2 ^ lb'`. -/
def cosetSubtreeRootZk (p : StreamPar) (lb' maxK : Nat) (twFwd : Array ByteArray)
    (coeffGroups : Array (Option (Array ByteArray))) (q : Nat) : Digest :=
  let u := reverseBitsLen q lb'
  let subLvls : Array (Option (Array Digest)) :=
    Array.ofFn (n := maxK + 1) fun k =>
      match coeffGroups.getD k.val none with
      | none => none
      | some coeffs => some (cosetGroupDigestsZk p twFwd k.val lb' q u coeffs)
  foldZkSubtree subLvls maxK 0 0

/-- **Coset-factored streaming `v6-zk` fixed-trace root** matching `KeygenZk.fixedRootZk` for any
`logBlowup` (including `lb ∈ {5, 6}`) and any `StreamPar`. -/
def fixedRootZkStreamed {D : Type} (p : StreamPar) (sys : System Goldilocks D)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks) : Digest :=
  let sys' := zkSys sys
  if !(List.range sys'.circuits.size).any (fun ci => !(sys'.preprocessedIndices.getD ci none).isNone) then
    (zkBaseHasherOf DomainSep.v6ZkBatch keyedBlake3).hashRows #[]
  else
    let lb' := sys'.fri.logBlowup
    let maxH := maxLogHeight (heightDims sys' logRows)
    let maxK := maxH - lb'
    let coeffGroups := fixedCoeffGroups p sys' logRows col lb' maxK
    let twFwd := twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK
    let subRoots : Array Digest :=
      (FixedRootStream.parMap p.cosets (fun q => cosetSubtreeRootZk p lb' maxK twFwd coeffGroups q)
        (List.range (2 ^ lb'))).toArray
    foldTopTree (compressPairFast DomainSep.v6ZkBatch.compressKey) subRoots lb' 0

/-- `fixedRootZkStreamed` restricted to `logBlowup ∈ {5, 6}` (`64` or `128` ZK cosets). -/
def fixedRootZkStreamedLb56 {D : Type} (p : StreamPar) (sys : System Goldilocks D)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks) : Except String Digest :=
  if sys.fri.logBlowup != 5 && sys.fri.logBlowup != 6 then
    .error s!"fixedRootZkStreamedLb56: expected logBlowup ∈ [5, 6], got {sys.fri.logBlowup}"
  else
    .ok (fixedRootZkStreamed p sys logRows col)

theorem fixedRootZkStreamedLb56_ok_iff {D : Type} (p : StreamPar) (sys : System Goldilocks D)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks) (d : Digest) :
    fixedRootZkStreamedLb56 p sys logRows col = .ok d ↔
      (sys.fri.logBlowup = 5 ∨ sys.fri.logBlowup = 6) ∧
        d = fixedRootZkStreamed p sys logRows col := by
  unfold fixedRootZkStreamedLb56
  constructor
  · intro h
    by_cases hlb : (sys.fri.logBlowup != 5 && sys.fri.logBlowup != 6) = true
    · simp [hlb] at h
    · simp only [hlb, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hlb
      refine ⟨?_, h.symm⟩
      by_cases h5 : sys.fri.logBlowup = 5
      · exact Or.inl h5
      · exact Or.inr (hlb h5)
  · rintro ⟨hlb, hd⟩
    rcases hlb with h5 | h6
    · simp [h5, hd]
    · simp [h6, hd]

/-! ## Small List Helpers -/

private theorem any_congr_mem {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons, h a List.mem_cons_self,
      any_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem flatMap_filterMap_eq {α β γ : Type} (l : List α)
    (f : α → Option β) (g : β → List γ) :
    (l.filterMap f).flatMap g = l.flatMap (fun a => match f a with | some b => g b | none => []) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases hf : f a <;> simp [List.filterMap_cons, hf, ih]

/-! ## Equivalence to `Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk` -/

private theorem packRowBytes_eq_rowBytes (cols : Array ByteArray) (r : Nat)
    (row : Array Goldilocks) (hsz : cols.size = row.size)
    (hget : ∀ i (hi : i < row.size), getWord (cols.getD i ByteArray.empty) r = (row[i]'hi).val) :
    packRowBytes cols r = Hashers.rowBytes row := by
  have hgo : ∀ (n : Nat) (hn : n ≤ row.size),
      Fin.foldl n (fun acc i => pushWordLE acc (getWord (cols.getD i.val ByteArray.empty) r))
        ByteArray.empty =
      (row.extract 0 n).foldl Goldilocks.pushBytes ByteArray.empty := by
    intro n
    induction n with
    | zero =>
      intro _; simp [Fin.foldl_zero]
    | succ n ih =>
      intro hn
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hext : row.extract 0 (n + 1) = (row.extract 0 n).push (row[n]'(by omega)) := by
        apply Array.ext
        · simp [Array.size_extract]
        · intro i h1 h2
          simp only [Array.getElem_push, Array.size_extract, Array.getElem_extract]
          split_ifs with hlt
          · simp [Nat.zero_add]
          · have : i = n := by
              rw [Array.size_extract] at h1; omega
            subst this; simp [Nat.zero_add]
      rw [hext, Array.foldl_push, hget n (by omega)]
      rfl
  unfold packRowBytes Hashers.rowBytes
  rw [hsz, hgo row.size le_rfl]
  have hext : row.extract 0 row.size = row := by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp
  rw [hext]
  rfl

private theorem foldl_pushBytes_append (l : List Goldilocks) (acc : ByteArray) :
    l.foldl Goldilocks.pushBytes acc = acc ++ l.foldl Goldilocks.pushBytes ByteArray.empty := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Goldilocks.pushBytes acc a), ih (Goldilocks.pushBytes ByteArray.empty a)]
    have h1 : Goldilocks.pushBytes acc a = acc ++ Goldilocks.pushBytes ByteArray.empty a := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      simp [Goldilocks.pushBytes, ByteArray.push, Array.toList_push,
        Array.toList_append, List.append_assoc]
    rw [h1, ByteArray.append_assoc]

private theorem saltedEntriesBytes_inl_append_salt (row : Array Goldilocks) (s : DomainSep.Salt) :
    saltedEntriesBytes (row.map Sum.inl ++ #[Sum.inr s]) =
      Hashers.rowBytes row ++ s.toBytes := by
  unfold saltedEntriesBytes Hashers.rowBytes
  rw [Array.foldl_append, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  simp only [List.foldl_cons, List.foldl_nil]
  have hemp : ByteArray.emptyWithCapacity (8 * row.size) = ByteArray.empty := rfl
  rw [hemp, ← Array.foldl_toList]
  congr 1
  generalize ByteArray.empty = acc
  induction row.toList generalizing acc with
  | nil => rfl
  | cons a rest ih => exact ih (Goldilocks.pushBytes acc a)

private theorem fixedMatsZk_dims {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks) :
    FixedKeygen.dims (fixedMatsZk sys T) = FixedKeygen.dims (fixedMats (zkSys sys) T) := by
  unfold FixedKeygen.dims fixedMatsZk fixedMats
  rw [List.map_filterMap, List.map_filterMap]
  refine filterMap_congr_mem fun ci _ => ?_
  dsimp only [zkSys]
  split_ifs with h1
  · simp only [h1, ↓reduceIte]
    rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
      fixedMatrixZk, fixedMatrix_logHeight, fixedMatrix_width]
    congr 1; omega

private theorem fixedMatsZk_any_height {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (h : Nat) :
    ((fixedMatsZk sys T).any fun M => decide (M.logHeight = h)) =
      ((fixedMats (zkSys sys) T).any fun M => decide (M.logHeight = h)) := by
  unfold fixedMatsZk fixedMats
  rw [List.any_filterMap, List.any_filterMap]
  refine any_congr_mem fun ci _ => ?_
  dsimp only [zkSys]
  split_ifs with h1
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, fixedMatrixZk, fixedMatrix_logHeight]
    simp only [show fixedLog T ci + 1 + sys.fri.logBlowup = fixedLog T ci + (sys.fri.logBlowup + 1) by omega]

private theorem groupAt_fixedMatsZk {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (h j : Nat) :
    FixedKeygen.Tree.groupAt (fixedMatsZk sys T) h j =
      (FixedKeygen.Tree.groupAt (fixedMats (zkSys sys) T) h j).map Sum.inl := by
  unfold FixedKeygen.Tree.groupAt fixedMatsZk fixedMats
  rw [List.filter_filterMap, List.filter_filterMap, flatMap_filterMap_eq, flatMap_filterMap_eq,
    List.map_flatMap]
  refine flatMap_congr_mem fun ci _ => ?_
  dsimp only [zkSys]
  split_ifs with h1
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Option.filter_some,
      fixedMatrixZk, fixedMatrix_logHeight]
    simp only [show fixedLog T ci + 1 + sys.fri.logBlowup = fixedLog T ci + (sys.fri.logBlowup + 1) by omega]
    by_cases hh : fixedLog T ci + (sys.fri.logBlowup + 1) = h
    · simp [hh, Array.toList_map]
    · simp [hh]

private theorem maxLogHeight_spec_of_nonempty :
    ∀ {ds : List Dimensions}, ds ≠ [] →
      (∀ d ∈ ds, d.logHeight ≤ maxLogHeight ds) ∧
      ∃ d ∈ ds, d.logHeight = maxLogHeight ds
  | [], h => absurd rfl h
  | [d], _ => ⟨fun x hx => by simp at hx; subst hx; simp [maxLogHeight],
      ⟨d, List.mem_cons_self .., by simp [maxLogHeight]⟩⟩
  | d1 :: d2 :: ds, _ => by
    have ih := maxLogHeight_spec_of_nonempty (ds := d2 :: ds) (by simp)
    have hfold : maxLogHeight (d1 :: d2 :: ds) = max d1.logHeight (maxLogHeight (d2 :: ds)) := rfl
    rw [hfold]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih.1 x hmem) (Nat.le_max_right ..)
    · by_cases hle : d1.logHeight ≤ maxLogHeight (d2 :: ds)
      · obtain ⟨d, hd, heq⟩ := ih.2
        exact ⟨d, List.mem_cons_of_mem _ hd, by omega⟩
      · exact ⟨d1, List.mem_cons_self .., by omega⟩

private theorem groupAt_saltMatsZk (dims : List Dimensions) (h j : Nat) :
    FixedKeygen.Tree.groupAt (saltMatsZk dims) h j =
      if Merkle.hasHeight dims h then [Sum.inr (preprocessedSalt h j)] else [] := by
  unfold saltMatsZk saltGroups FixedKeygen.Tree.groupAt
  have hnodup : ((List.range (Merkle.maxLogHeight dims + 1)).reverse.filter (Merkle.hasHeight dims)).Nodup :=
    (List.nodup_reverse.mpr List.nodup_range).filter _
  have hgo : ∀ (l : List Nat), l.Nodup →
      ((l.map fun k => ({ logHeight := k, width := 1, row := fun r => #[.inr (preprocessedSalt k r)] } :
        RowsMatrix (Goldilocks ⊕ DomainSep.Salt))).filter (fun M => decide (M.logHeight = h))).flatMap
        (fun M => (M.row j).toList) =
      if h ∈ l then [Sum.inr (preprocessedSalt h j)] else [] := by
    intro l hl
    induction l with
    | nil => simp
    | cons a rest ih =>
      obtain ⟨hna, hrest⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, List.filter_cons, List.mem_cons]
      by_cases ha : a = h
      · subst ha
        have hnil : ((rest.map fun k => ({ logHeight := k, width := 1, row := fun r => #[.inr (preprocessedSalt k r)] } :
          RowsMatrix (Goldilocks ⊕ DomainSep.Salt))).filter (fun M => decide (M.logHeight = a))).flatMap
          (fun M => (M.row j).toList) = [] := by
          rw [ih hrest]; simp [hna]
        simp [hnil]
      · simp [ha, ih hrest, Ne.symm ha]
  rw [hgo _ hnodup]
  by_cases hh : Merkle.hasHeight dims h = true
  · have hle : h ≤ Merkle.maxLogHeight dims := by
      unfold Merkle.hasHeight at hh
      obtain ⟨d, hd, hdh⟩ := List.any_eq_true.mp hh
      have hdh' : d.logHeight = h := by simpa using hdh
      have hne : dims ≠ [] := by intro hemp; simp [hemp] at hd
      rw [← hdh']
      exact (maxLogHeight_spec_of_nonempty hne).1 d hd
    have hmem : h ∈ (List.range (Merkle.maxLogHeight dims + 1)).reverse.filter (Merkle.hasHeight dims) := by
      rw [List.mem_filter, List.mem_reverse, List.mem_range]
      exact ⟨by omega, hh⟩
    simp [hh, hmem, hle]
  · have hnot : h ∉ (List.range (Merkle.maxLogHeight dims + 1)).reverse.filter (Merkle.hasHeight dims) :=
      fun hmem => hh (List.mem_filter.mp hmem).2
    simp [hh, hnot]

private theorem fixedTreeZk_groupAt {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (h j : Nat)
    (hhas : ((fixedMats (zkSys sys) T).any fun M => decide (M.logHeight = h)) = true) :
    (FixedKeygen.Tree.groupAt (fixedTreeZk sys T) h j).toArray =
      (FixedKeygen.Tree.groupAt (fixedMats (zkSys sys) T) h j).toArray.map Sum.inl ++
        #[Sum.inr (preprocessedSalt h j)] := by
  have hhh : Merkle.hasHeight (FixedKeygen.dims (fixedMatsZk sys T)) h = true := by
    rw [fixedMatsZk_dims]
    unfold Merkle.hasHeight FixedKeygen.dims
    rw [List.any_map]
    simpa [Function.comp_def] using hhas
  unfold fixedTreeZk FixedKeygen.Tree.groupAt
  rw [List.filter_append, List.flatMap_append]
  change (FixedKeygen.Tree.groupAt (fixedMatsZk sys T) h j ++
    FixedKeygen.Tree.groupAt (saltMatsZk (FixedKeygen.dims (fixedMatsZk sys T))) h j).toArray = _
  rw [groupAt_fixedMatsZk, groupAt_saltMatsZk, hhh]
  simp only [↓reduceIte]
  apply Array.toList_inj.mp
  simp [Array.toList_append, Array.toList_map, FixedKeygen.Tree.groupAt]

private theorem fixedTreeZk_any_height {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (h : Nat) :
    ((fixedTreeZk sys T).any fun M => decide (M.logHeight = h)) =
      ((fixedMats (zkSys sys) T).any fun M => decide (M.logHeight = h)) := by
  unfold fixedTreeZk
  rw [List.any_append, fixedMatsZk_any_height]
  cases ha : ((fixedMats (zkSys sys) T).any fun M => decide (M.logHeight = h))
  · simp only [Bool.false_or]
    unfold saltMatsZk saltGroups
    rw [List.any_eq_false]
    intro M hM
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hM
    have hkh := (List.mem_filter.mp hk).2
    rw [fixedMatsZk_dims] at hkh
    have hne : k ≠ h := by
      intro heq; subst heq
      unfold Merkle.hasHeight FixedKeygen.dims at hkh
      rw [List.any_map] at hkh
      have h' : ((fixedMats (zkSys sys) T).any fun M => decide (M.logHeight = k)) = true := by
        simpa [Function.comp_def] using hkh
      rw [ha] at h'; cases h'
    simp [hne]
  · simp

private theorem maxLogHeight_append (l1 l2 : List Dimensions) :
    maxLogHeight (l1 ++ l2) = max (maxLogHeight l1) (maxLogHeight l2) := by
  induction l1 with
  | nil => simp [maxLogHeight]
  | cons x xs ih =>
    show max x.logHeight (maxLogHeight (xs ++ l2)) = max (max x.logHeight (maxLogHeight xs)) (maxLogHeight l2)
    rw [ih, Nat.max_assoc]

private theorem maxLogHeight_le_of_forall {l : List Dimensions} {m : Nat}
    (hle : ∀ d ∈ l, d.logHeight ≤ m) : maxLogHeight l ≤ m := by
  induction l with
  | nil => simp [maxLogHeight]
  | cons x xs ih =>
    show max x.logHeight (maxLogHeight xs) ≤ m
    exact Nat.max_le.mpr ⟨hle x List.mem_cons_self, ih fun d hd => hle d (List.mem_cons_of_mem _ hd)⟩

private theorem maxLogHeight_fixedTreeZk {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks) :
    maxLogHeight (FixedKeygen.dims (fixedTreeZk sys T)) =
      maxLogHeight (FixedKeygen.dims (fixedMats (zkSys sys) T)) := by
  unfold fixedTreeZk
  rw [FixedKeygen.dims, List.map_append, ← FixedKeygen.dims, fixedMatsZk_dims]
  change maxLogHeight (FixedKeygen.dims (fixedMats (zkSys sys) T) ++
      FixedKeygen.dims (saltMatsZk (FixedKeygen.dims (fixedMats (zkSys sys) T)))) = _
  rw [maxLogHeight_append]
  have hle : maxLogHeight (FixedKeygen.dims (saltMatsZk (FixedKeygen.dims (fixedMats (zkSys sys) T)))) ≤
      maxLogHeight (FixedKeygen.dims (fixedMats (zkSys sys) T)) := by
    apply maxLogHeight_le_of_forall
    intro d hd
    unfold FixedKeygen.dims saltMatsZk saltGroups at hd
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hd
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hM
    have hlt := List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp hk).1)
    change k < maxLogHeight (FixedKeygen.dims (fixedMats (zkSys sys) T)) + 1 at hlt
    dsimp only; omega
  exact Nat.max_eq_left hle

private theorem pushWord32_eq_append (bs : ByteArray) (w : UInt32) :
    LittleEndian.pushWord32 bs w = bs ++ LittleEndian.pushWord32 ByteArray.empty w := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [LittleEndian.pushWord32, ByteArray.push, Array.toList_push,
    Array.toList_append, List.append_assoc]

private theorem pushWord32_size (bs : ByteArray) (w : UInt32) :
    (LittleEndian.pushWord32 bs w).size = bs.size + 4 := by
  unfold LittleEndian.pushWord32
  simp only [ByteArray.size_push]

private theorem foldl_pushWord32_append (l : List UInt32) (acc : ByteArray) :
    l.foldl LittleEndian.pushWord32 acc = acc ++ l.foldl LittleEndian.pushWord32 ByteArray.empty := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (LittleEndian.pushWord32 acc a), ih (LittleEndian.pushWord32 ByteArray.empty a),
      pushWord32_eq_append acc a, ByteArray.append_assoc]

private theorem word32_from_bytes (w : UInt32) :
    w.toUInt8.toUInt32 ||| ((w >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((w >>> 16).toUInt8.toUInt32 <<< 16) ||| ((w >>> 24).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 32 := hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

private theorem word32_pushWord32_empty (w : UInt32) :
    LittleEndian.word32 (LittleEndian.pushWord32 ByteArray.empty w) 0 = w := by
  have heq : LittleEndian.pushWord32 ByteArray.empty w =
      ByteArray.mk #[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [LittleEndian.pushWord32, ByteArray.push, Array.toList_push]
  rw [heq]
  unfold LittleEndian.word32 LittleEndian.byteOrZero
  have hsz : (ByteArray.mk #[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8,
      (w >>> 24).toUInt8]).size = 4 := rfl
  simp only [hsz, show 0 < 4 by omega, show 1 < 4 by omega, show 2 < 4 by omega,
    show 3 < 4 by omega, ↓reduceDIte]
  exact word32_from_bytes w

private theorem word32_foldl_pushWord32 (l : List UInt32) (k : Nat) :
    LittleEndian.word32 (l.foldl LittleEndian.pushWord32 ByteArray.empty) (4 * k) =
      if h : k < l.length then l[k]'h else 0 := by
  induction l generalizing k with
  | nil =>
    unfold LittleEndian.word32 LittleEndian.byteOrZero
    simp
  | cons a rest ih =>
    have hfold : (a :: rest).foldl LittleEndian.pushWord32 ByteArray.empty =
        LittleEndian.pushWord32 ByteArray.empty a ++
          rest.foldl LittleEndian.pushWord32 ByteArray.empty := by
      simp only [List.foldl_cons]
      exact foldl_pushWord32_append rest (LittleEndian.pushWord32 ByteArray.empty a)
    rw [hfold]
    have ha : (LittleEndian.pushWord32 ByteArray.empty a).size = 4 := by
      simpa using pushWord32_size ByteArray.empty a
    cases k with
    | zero =>
      simp only [Nat.mul_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      have hleft : ∀ j < 4,
          LittleEndian.byteOrZero (LittleEndian.pushWord32 ByteArray.empty a ++
            rest.foldl LittleEndian.pushWord32 ByteArray.empty) j =
          LittleEndian.byteOrZero (LittleEndian.pushWord32 ByteArray.empty a) j := by
        intro j hj
        unfold LittleEndian.byteOrZero
        have h1 : j < (LittleEndian.pushWord32 ByteArray.empty a).size := by omega
        have h2 : j < (LittleEndian.pushWord32 ByteArray.empty a ++
            rest.foldl LittleEndian.pushWord32 ByteArray.empty).size := by
          rw [ByteArray.size_append]; omega
        rw [dite_eq_left h2, dite_eq_left h1]
        exact ByteArray.getElem_append_left h1
      have hw : LittleEndian.word32 (LittleEndian.pushWord32 ByteArray.empty a ++
            rest.foldl LittleEndian.pushWord32 ByteArray.empty) 0 =
          LittleEndian.word32 (LittleEndian.pushWord32 ByteArray.empty a) 0 := by
        unfold LittleEndian.word32
        rw [hleft 0 (by omega), hleft 1 (by omega), hleft 2 (by omega), hleft 3 (by omega)]
      rw [hw, word32_pushWord32_empty]
    | succ k' =>
      have hshift : ∀ j,
          LittleEndian.byteOrZero (LittleEndian.pushWord32 ByteArray.empty a ++
            rest.foldl LittleEndian.pushWord32 ByteArray.empty) (4 * (k' + 1) + j) =
          LittleEndian.byteOrZero (rest.foldl LittleEndian.pushWord32 ByteArray.empty) (4 * k' + j) := by
        intro j
        unfold LittleEndian.byteOrZero
        by_cases h : 4 * k' + j < (rest.foldl LittleEndian.pushWord32 ByteArray.empty).size
        · have h' : 4 * (k' + 1) + j < (LittleEndian.pushWord32 ByteArray.empty a ++
              rest.foldl LittleEndian.pushWord32 ByteArray.empty).size := by
            rw [ByteArray.size_append, ha]; omega
          rw [dite_eq_left h', dite_eq_left h, ByteArray.getElem_append_right (by omega)]
          congr 1; omega
        · have h' : ¬ 4 * (k' + 1) + j < (LittleEndian.pushWord32 ByteArray.empty a ++
              rest.foldl LittleEndian.pushWord32 ByteArray.empty).size := by
            rw [ByteArray.size_append, ha]; omega
          rw [dite_eq_right h', dite_eq_right h]
      have hw : LittleEndian.word32 (LittleEndian.pushWord32 ByteArray.empty a ++
            rest.foldl LittleEndian.pushWord32 ByteArray.empty) (4 * (k' + 1)) =
          LittleEndian.word32 (rest.foldl LittleEndian.pushWord32 ByteArray.empty) (4 * k') := by
        unfold LittleEndian.word32
        have h0 := hshift 0; simp only [Nat.add_zero] at h0
        rw [h0, hshift 1, hshift 2, hshift 3]
      rw [hw, ih k']
      simp only [List.length_cons, List.getElem_cons_succ]
      by_cases hk : k' < rest.length
      · have hk' : k' + 1 < rest.length + 1 := by omega
        simp [hk, hk']
      · have hk' : ¬ k' + 1 < rest.length + 1 := by omega
        simp [hk, hk']

private theorem pair_toBytes_eq_foldl (a b : Digest) :
    a.toBytes ++ b.toBytes =
      [a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7,
       b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7].foldl
        LittleEndian.pushWord32 ByteArray.empty := by
  unfold Digest.toBytes
  have hemp : ByteArray.emptyWithCapacity 32 = ByteArray.empty := rfl
  rw [hemp,
    ← foldl_pushWord32_append [b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7]
        (List.foldl LittleEndian.pushWord32 ByteArray.empty
          [a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7]),
    ← List.foldl_append]
  rfl

private theorem keyedBlake3_nodeInput_eq (sep : DomainSep) (a b : Digest) :
    keyedBlake3 (sep.nodeInput a b) = Blake3.deriveKeyPair sep.compressKey a b := by
  have hsz : (a.toBytes ++ b.toBytes).size = 64 := by
    rw [pair_toBytes_eq_foldl]
    have hgo : ∀ (l : List UInt32) (acc : ByteArray),
        (l.foldl LittleEndian.pushWord32 acc).size = acc.size + 4 * l.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons, ih, pushWord32_size]; omega
    rw [hgo]
    rfl
  have hw := fun k => word32_foldl_pushWord32
    [a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7,
     b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7] k
  have hblk : Blake3.bytesBlock (a.toBytes ++ b.toBytes) 0 = Blake3.pairBlock a b := by
    rw [pair_toBytes_eq_foldl]
    set buf := [a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7,
      b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7].foldl
        LittleEndian.pushWord32 ByteArray.empty
    change Blake3.Block.mk
      (LittleEndian.word32 buf (4 * 0)) (LittleEndian.word32 buf (4 * 1))
      (LittleEndian.word32 buf (4 * 2)) (LittleEndian.word32 buf (4 * 3))
      (LittleEndian.word32 buf (4 * 4)) (LittleEndian.word32 buf (4 * 5))
      (LittleEndian.word32 buf (4 * 6)) (LittleEndian.word32 buf (4 * 7))
      (LittleEndian.word32 buf (4 * 8)) (LittleEndian.word32 buf (4 * 9))
      (LittleEndian.word32 buf (4 * 10)) (LittleEndian.word32 buf (4 * 11))
      (LittleEndian.word32 buf (4 * 12)) (LittleEndian.word32 buf (4 * 13))
      (LittleEndian.word32 buf (4 * 14)) (LittleEndian.word32 buf (4 * 15)) =
      Blake3.pairBlock a b
    simp only [buf, hw]
    rfl
  unfold keyedBlake3 DomainSep.nodeInput
  dsimp only
  rw [hsz]
  unfold Blake3.hashBlocksWith Blake3.rootNodeWith Blake3.pushChunksWith Blake3.chunkNodeWith
    Blake3.finishNodeWith Blake3.chainBlocksWith Blake3.deriveKeyPair
  dsimp only [Blake3.Node.rootDigest]
  have hfl : (Blake3.flagDeriveKeyMaterial ||| Blake3.flagChunkStart ||| Blake3.flagChunkEnd ||| Blake3.flagRoot) =
      (Blake3.flagChunkStart ||| Blake3.flagChunkEnd ||| Blake3.flagRoot ||| Blake3.flagDeriveKeyMaterial) := by
    decide
  simp only [show (64 + 1023) / 1024 = 1 by decide, Nat.sub_self, Nat.max_self,
    show min 1024 (64 - 1024 * 0) = 64 by decide, show (64 + 63) / 64 = 1 by decide,
    Nat.mul_zero, Nat.add_zero, hblk, hfl]
  rfl

private theorem foldTopTreeZk_eq_nodeFrom (H : MerkleHasher (Goldilocks ⊕ DomainSep.Salt) Digest)
    (ms : List (RowsMatrix (Goldilocks ⊕ DomainSep.Salt)))
    (roots : Array Digest) (lb maxK : Nat)
    (hno : ∀ h < lb, (ms.any fun M => decide (M.logHeight = h)) = false)
    (hroots : ∀ q < 2 ^ lb, roots.getD q default =
      FixedKeygen.Tree.nodeFrom H ms maxK lb q) :
    ∀ (dist h j : Nat), dist + h = lb → j < 2 ^ h →
      foldTopTree H.compress roots dist j =
        FixedKeygen.Tree.nodeFrom H ms (maxK + dist) h j
  | 0, h, j, hd, hj => by
    rw [Nat.zero_add] at hd; subst hd
    simpa [foldTopTree] using hroots j hj
  | dist + 1, h, j, hd, hj => by
    have hL := foldTopTreeZk_eq_nodeFrom H ms roots lb maxK hno hroots
      dist (h + 1) (2 * j) (by omega) (by rw [Nat.pow_succ]; omega)
    have hR := foldTopTreeZk_eq_nodeFrom H ms roots lb maxK hno hroots
      dist (h + 1) (2 * j + 1) (by omega) (by rw [Nat.pow_succ]; omega)
    unfold foldTopTree
    rw [show maxK + (dist + 1) = (maxK + dist) + 1 by omega]
    unfold FixedKeygen.Tree.nodeFrom FixedKeygen.Tree.injectAt
    rw [hL, hR, hno h (by omega)]
    rfl

private theorem foldZkSubtree_eq_nodeFrom (H : MerkleHasher (Goldilocks ⊕ DomainSep.Salt) Digest)
    (ms : List (RowsMatrix (Goldilocks ⊕ DomainSep.Salt)))
    (subLvls : Array (Option (Array Digest))) (lb' maxK q : Nat)
    (hcomp : H.compress = compressPairFast DomainSep.v6ZkBatch.compressKey)
    (hhas : ∀ d ≤ maxK, lvlHas subLvls d = ms.any fun M => decide (M.logHeight = d + lb'))
    (hget : ∀ d ≤ maxK, ∀ r < 2 ^ d, lvlHas subLvls d = true →
      lvlGet subLvls d r = H.hashRows (FixedKeygen.Tree.groupAt ms (d + lb') (q * 2 ^ d + r)).toArray)
    (hmax : lvlHas subLvls maxK = true) :
    ∀ (dist d r : Nat), d + dist = maxK → r < 2 ^ d →
      foldZkSubtree subLvls dist d r =
        FixedKeygen.Tree.nodeFrom H ms dist (d + lb') (q * 2 ^ d + r)
  | 0, d, r, hd, hr => by
    rw [Nat.add_zero] at hd; subst hd
    unfold foldZkSubtree FixedKeygen.Tree.nodeFrom
    cases hs : subLvls.getD d none with
    | none => simp [lvlHas, hs] at hmax
    | some ds =>
      have hg := hget d le_rfl r hr hmax
      simpa [lvlGet, hs] using hg
  | dist + 1, d, r, hd, hr => by
    have hdle : d ≤ maxK := by omega
    have eL : 2 * (q * 2 ^ d + r) = q * 2 ^ (d + 1) + 2 * r := by rw [Nat.pow_succ]; ring
    have eR : 2 * (q * 2 ^ d + r) + 1 = q * 2 ^ (d + 1) + (2 * r + 1) := by rw [Nat.pow_succ]; ring
    have hL := foldZkSubtree_eq_nodeFrom H ms subLvls lb' maxK q hcomp hhas hget hmax
      dist (d + 1) (2 * r) (by omega) (by rw [Nat.pow_succ]; omega)
    have hR := foldZkSubtree_eq_nodeFrom H ms subLvls lb' maxK q hcomp hhas hget hmax
      dist (d + 1) (2 * r + 1) (by omega) (by rw [Nat.pow_succ]; omega)
    unfold foldZkSubtree FixedKeygen.Tree.nodeFrom FixedKeygen.Tree.injectAt
    rw [show d + lb' + 1 = (d + 1) + lb' by omega, eR, eL, hL, hR, hcomp, ← hhas d hdle]
    cases hs : subLvls.getD d none with
    | none => simp [lvlHas, hs]
    | some ds =>
      have hh : lvlHas subLvls d = true := by simp [lvlHas, hs]
      have hg := hget d hdle r hr hh
      simp only [lvlGet, hs, Option.getD_some] at hg
      simp [hh, hg]

/-- **Main Theorem:** `fixedRootZkStreamed` equals `Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk` for every
`StreamPar` and every `logBlowup` (including `lb ∈ {4, 5, 6}`). -/
theorem fixedRootZkStreamed_eq {D : Type} (p : StreamPar) {sys : System Goldilocks D}
    {T : FixedTrace Goldilocks} {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
    (hc : ColumnsOf (zkSys sys) T logRows col) :
    fixedRootZkStreamed p sys logRows col = KeygenZk.fixedRootZk sys T := by
  let sys' := zkSys sys
  have hdims : FixedKeygen.dims (fixedMats sys' T) = heightDims sys' logRows :=
    dims_fixedMats_aux hc _ (fun _ hci => List.mem_range.mp hci)
  have hany : ∀ h, ((fixedMats sys' T).any fun M => decide (M.logHeight = h)) =
      (List.range sys'.circuits.size).any (inGroup sys' logRows h) :=
    fun h => any_fixedMats_aux hc h _ (fun _ hci => List.mem_range.mp hci)
  unfold fixedRootZkStreamed KeygenZk.fixedRootZk KeygenZk.fixedRootZkWith FixedKeygen.root
  dsimp only
  rw [maxLogHeight_fixedTreeZk, hdims]
  cases ha : (List.range sys'.circuits.size).any (fun ci => !(sys'.preprocessedIndices.getD ci none).isNone)
  · simp only [Bool.not_false, ↓reduceIte]
    have hnone : ∀ ci < sys'.circuits.size, (sys'.preprocessedIndices.getD ci none).isNone = true := by
      intro ci hci
      have h := List.any_eq_false.mp ha ci (List.mem_range.mpr hci)
      cases hpre : (sys'.preprocessedIndices.getD ci none).isNone
      · rw [hpre] at h; exact absurd h (by decide)
      · rfl
    have hdm : heightDims sys' logRows = [] := by
      unfold heightDims; rw [List.filterMap_eq_nil_iff]
      intro ci hci
      rw [hnone ci (List.mem_range.mp hci)]; rfl
    have hfm : fixedMatsZk sys T = [] := by
      unfold fixedMatsZk; rw [List.filterMap_eq_nil_iff]
      intro ci hci
      rw [show (sys.preprocessedIndices.getD ci none).isNone = true from hnone ci (List.mem_range.mp hci)]
      rfl
    rw [hdm]
    unfold fixedTreeZk
    rw [hfm]
    simp [saltMatsZk, saltGroups, Merkle.hasHeight, maxLogHeight, FixedKeygen.dims,
      FixedKeygen.Tree.nodeFrom, FixedKeygen.Tree.groupAt]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set lb' := sys'.fri.logBlowup
    set maxH := maxLogHeight (heightDims sys' logRows)
    set maxK := maxH - lb'
    have hneDims : heightDims sys' logRows ≠ [] := by
      obtain ⟨ci, hci, hpre⟩ := List.any_eq_true.mp ha
      intro hemp
      have hfm := (List.filterMap_eq_nil_iff.mp hemp) ci hci
      cases hpr : (sys'.preprocessedIndices.getD ci none).isNone
      · rw [hpr] at hfm; simp at hfm
      · rw [hpr] at hpre; simp at hpre
    obtain ⟨_, ⟨dMax, hdMaxMem, hdMaxEq⟩⟩ := maxLogHeight_spec_of_nonempty hneDims
    have hdMaxInfo : ∃ ci < sys'.circuits.size,
        (sys'.preprocessedIndices.getD ci none).isNone = false ∧ logRows ci + lb' = maxH := by
      unfold heightDims at hdMaxMem
      obtain ⟨ci, hci, hsome⟩ := List.mem_filterMap.mp hdMaxMem
      cases hpr : (sys'.preprocessedIndices.getD ci none).isNone
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
        exact ⟨ci, List.mem_range.mp hci, hpr, by dsimp only [maxH, lb']; rw [← hdMaxEq, ← hsome]⟩
      · rw [hpr] at hsome; simp at hsome
    obtain ⟨ciMax, hciMax, hpreMax, hlogMax⟩ := hdMaxInfo
    have hlbLeMaxH : lb' ≤ maxH := by omega
    have hmaxKAdd : maxK + lb' = maxH := by omega
    have hmaxH32 : maxH ≤ 32 := by
      have hta := hc.twoAdic ciMax hciMax hpreMax
      rw [← hc.log ciMax hciMax] at hta
      have h2a : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
      dsimp only [sys', lb'] at *
      omega
    have hanyMax : (List.range sys'.circuits.size).any (inGroup sys' logRows (maxK + lb')) = true := by
      rw [List.any_eq_true]
      exact ⟨ciMax, List.mem_range.mpr hciMax, by
        rw [inGroup_of_not_isNone hpreMax, hmaxKAdd, hlogMax]; exact decide_eq_true rfl⟩
    have hnoLow : ∀ h < lb', ((fixedTreeZk sys T).any fun M => decide (M.logHeight = h)) = false := by
      intro h hh
      rw [fixedTreeZk_any_height, hany h, List.any_eq_false]
      intro ci _
      unfold inGroup
      have hne : ¬ (logRows ci + sys'.fri.logBlowup = h) := by dsimp only [lb'] at hh; omega
      simp [hne]
    set coeffGroups := fixedCoeffGroups p sys' logRows col lb' maxK
    set twFwd := twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK
    set twInv := twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK
    have hcgSpec : ∀ k ≤ maxK,
        coeffGroups.getD k none =
          if (List.range sys'.circuits.size).any (inGroup sys' logRows (k + lb')) then
            some ((groupCols sys' logRows (k + lb')).map fun qc =>
              colToCoeffs twInv k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val
                (TwoAdicOps.cosetShift (F := Goldilocks)).val (col qc.1 qc.2)).toArray
          else none := by
      intro k hk
      unfold coeffGroups fixedCoeffGroups; dsimp only
      rw [getD_ofFn _ _ _ (by omega)]
      simp only [parMap_eq]; rfl
    have hcompEq : (zkBaseHasherOf DomainSep.v6ZkBatch keyedBlake3).compress =
        compressPairFast DomainSep.v6ZkBatch.compressKey := by
      funext a b
      show keyedBlake3 (DomainSep.v6ZkBatch.nodeInput a b) =
        compressPairFast DomainSep.v6ZkBatch.compressKey a b
      rw [keyedBlake3_nodeInput_eq, compressPairFast_eq]
    have hsub : ∀ q < 2 ^ lb',
        ((FixedRootStream.parMap p.cosets (fun q => cosetSubtreeRootZk p lb' maxK twFwd coeffGroups q)
          (List.range (2 ^ lb'))).toArray).getD q default =
          FixedKeygen.Tree.nodeFrom (zkBaseHasherOf DomainSep.v6ZkBatch keyedBlake3)
            (fixedTreeZk sys T) maxK lb' q := by
      intro q hq
      rw [parMap_eq]
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_range hq, Option.map_some, Option.getD_some]
      unfold cosetSubtreeRootZk; dsimp only
      set u := reverseBitsLen q lb'
      set subLvls : Array (Option (Array Digest)) := Array.ofFn (n := maxK + 1) fun k =>
        match coeffGroups.getD k.val none with
        | none => none
        | some coeffs => some (cosetGroupDigestsZk p twFwd k.val lb' q u coeffs)
      have hhasSub : ∀ d ≤ maxK, lvlHas subLvls d =
          (fixedTreeZk sys T).any fun M => decide (M.logHeight = d + lb') := by
        intro d hd
        rw [fixedTreeZk_any_height, hany (d + lb')]
        unfold lvlHas subLvls
        rw [getD_ofFn _ _ _ (by omega), hcgSpec d hd]
        cases (List.range sys'.circuits.size).any (inGroup sys' logRows (d + lb')) <;> rfl
      have hmaxHas : lvlHas subLvls maxK = true := by
        rw [hhasSub maxK le_rfl, fixedTreeZk_any_height, hany (maxK + lb')]
        exact hanyMax
      have hgetSub : ∀ d ≤ maxK, ∀ r < 2 ^ d, lvlHas subLvls d = true →
          lvlGet subLvls d r = (zkBaseHasherOf DomainSep.v6ZkBatch keyedBlake3).hashRows
            (FixedKeygen.Tree.groupAt (fixedTreeZk sys T) (d + lb') (q * 2 ^ d + r)).toArray := by
        intro d hd r hr hh
        have hg : (List.range sys'.circuits.size).any (inGroup sys' logRows (d + lb')) = true := by
          rw [hhasSub d hd, fixedTreeZk_any_height, hany (d + lb')] at hh; exact hh
        unfold lvlGet subLvls
        rw [getD_ofFn _ _ _ (by omega), hcgSpec d hd]
        simp only [hg, ↓reduceIte, Option.getD_some]
        unfold cosetGroupDigestsZk; dsimp only
        rw [getD_ofFn _ _ _ hr]
        set g := groupCols sys' logRows (d + lb')
        set cs := (g.map fun qc =>
          colToCoeffs twInv d ((fieldOfNat (2 ^ d) : Goldilocks)⁻¹).val
            (TwoAdicOps.cosetShift (F := Goldilocks)).val (col qc.1 qc.2)).toArray
        have hcsSz : cs.size = g.length := by simp [cs]
        set evalCols := (FixedRootStream.parMap p.cols (fun i =>
          cosetEvalCol twFwd d (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (d + lb')) u).val
            (cs.getD i ByteArray.empty)) (List.range cs.size)).toArray
        set row := (FixedKeygen.Tree.groupAt (fixedMats sys' T) (d + lb') (q * 2 ^ d + r)).toArray
        have hrowEq : row = groupRow (fun qc => extend 0 d lb' (ldeTables d lb') (col qc.1 qc.2))
            g (reverseBitsLen (q * 2 ^ d + r) (d + lb')) := by
          change (FixedKeygen.Tree.groupAt (fixedMats sys' T) (d + lb') (q * 2 ^ d + r)).toArray = _
          have := congrArg List.toArray (groupAt_fixedMats 0 hc (d + lb') (q * 2 ^ d + r))
          rw [Nat.add_sub_cancel] at this
          exact this
        have hevalSz : evalCols.size = row.size := by
          rw [hrowEq, groupRow_size]; simp [evalCols, parMap_eq, hcsSz]
        have hevalGet : ∀ i (hi : i < row.size),
            getWord (evalCols.getD i ByteArray.empty) r = (row[i]'hi).val := by
          intro i hi
          have hig : i < g.length := by rw [← hevalSz] at hi; simpa [evalCols, parMap_eq, hcsSz] using hi
          have hics : i < cs.size := by omega
          have hcolI : cs.getD i ByteArray.empty =
              colToCoeffs twInv d ((fieldOfNat (2 ^ d) : Goldilocks)⁻¹).val
                (TwoAdicOps.cosetShift (F := Goldilocks)).val (col (g[i]'hig).1 (g[i]'hig).2) := by
            simp [cs, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
              List.getElem?_eq_getElem hig]
          simp only [evalCols, parMap_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
            List.getElem?_map, List.getElem?_range hics, Option.map_some, Option.getD_some]
          simp only [Array.getD_eq_getD_getElem?] at hcolI
          rw [hcolI]
          have heval := (cosetEvalCol_colToCoeffs_spec maxK d lb' hd (by omega) (by omega)
            (col (g[i]'hig).1 (g[i]'hig).2) q hq).2 r hr
          rw [heval]
          have hrget : (row[i]'hi) =
              entryAt (extend 0 d lb' (ldeTables d lb') (col (g[i]'hig).1 (g[i]'hig).2))
                (reverseBitsLen (q * 2 ^ d + r) (d + lb')) := by
            simp only [hrowEq, groupRow, Array.getElem_ofFn, List.getElem_map,
              List.getElem_toArray, entryAt]
          rw [hrget]
        unfold hashSaltedRow
        rw [packRowBytes_eq_rowBytes evalCols r row hevalSz hevalGet]
        rw [fixedTreeZk_groupAt sys T (d + lb') (q * 2 ^ d + r) (by rw [hany (d + lb')]; exact hg)]
        change keyedBlake3 (DomainSep.v6ZkBatch.leafInput
            (Hashers.rowBytes row ++ (preprocessedSalt (d + lb') (q * 2 ^ d + r)).toBytes)) =
          keyedBlake3 (DomainSep.v6ZkBatch.leafInput (saltedEntriesBytes _))
        rw [saltedEntriesBytes_inl_append_salt]
      have hres := foldZkSubtree_eq_nodeFrom (zkBaseHasherOf DomainSep.v6ZkBatch keyedBlake3)
        (fixedTreeZk sys T) subLvls lb' maxK q hcompEq hhasSub hgetSub hmaxHas maxK 0 0
        (Nat.zero_add _) (by decide)
      rw [Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hres
      exact hres
    have hcompFold : compressPairFast DomainSep.v6ZkBatch.compressKey =
        (zkBaseHasherOf DomainSep.v6ZkBatch keyedBlake3).compress := hcompEq.symm
    rw [hcompFold]
    have htop := foldTopTreeZk_eq_nodeFrom (zkBaseHasherOf DomainSep.v6ZkBatch keyedBlake3)
      (fixedTreeZk sys T) _ lb' maxK hnoLow hsub lb' 0 0 (Nat.add_zero _) (by decide)
    rw [hmaxKAdd] at htop
    exact htop

/-- `fixedRootZkStreamed` depends only on `logBlowup`, `circuits.size`, and per-circuit
preprocessed flag and width. -/
private theorem anyPreproc_congr_zk {D : Type} {s1 s2 : System Goldilocks D}
    (hn : s1.circuits.size = s2.circuits.size)
    (hc : ∀ ci < s1.circuits.size,
      (s1.preprocessedIndices.getD ci none).isNone = (s2.preprocessedIndices.getD ci none).isNone) :
    (List.range s1.circuits.size).any (fun ci => !(s1.preprocessedIndices.getD ci none).isNone) =
      (List.range s2.circuits.size).any (fun ci => !(s2.preprocessedIndices.getD ci none).isNone) := by
  rw [← hn]
  exact any_congr_mem fun ci hci => by rw [hc ci (List.mem_range.mp hci)]

private theorem heightDims_congr_zk {D : Type} {s1 s2 : System Goldilocks D}
    (logRows : Nat → Nat) (hlb : s1.fri.logBlowup = s2.fri.logBlowup)
    (hn : s1.circuits.size = s2.circuits.size)
    (hc : ∀ ci < s1.circuits.size,
      (s1.preprocessedIndices.getD ci none).isNone = (s2.preprocessedIndices.getD ci none).isNone ∧
      (s1.circuits.getD ci default).preprocessedWidth = (s2.circuits.getD ci default).preprocessedWidth) :
    heightDims s1 logRows = heightDims s2 logRows := by
  unfold heightDims; rw [← hn]
  exact filterMap_congr_mem fun ci hci => by
    have ⟨h1, h2⟩ := hc ci (List.mem_range.mp hci)
    rw [h1, h2, hlb]

private theorem fixedCoeffGroups_congr_zk {D : Type} (p : StreamPar)
    {s1 s2 : System Goldilocks D} (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks)
    (hlb : s1.fri.logBlowup = s2.fri.logBlowup) (hn : s1.circuits.size = s2.circuits.size)
    (hc : ∀ ci < s1.circuits.size,
      (s1.preprocessedIndices.getD ci none).isNone = (s2.preprocessedIndices.getD ci none).isNone ∧
      (s1.circuits.getD ci default).preprocessedWidth = (s2.circuits.getD ci default).preprocessedWidth)
    (lb maxK : Nat) :
    fixedCoeffGroups p s1 logRows col lb maxK = fixedCoeffGroups p s2 logRows col lb maxK := by
  unfold fixedCoeffGroups; dsimp only; congr 1; funext k
  have hg : (List.range s1.circuits.size).any (inGroup s1 logRows (k.val + lb)) =
      (List.range s2.circuits.size).any (inGroup s2 logRows (k.val + lb)) := by
    rw [← hn]
    exact any_congr_mem fun ci hci => by
      unfold inGroup; rw [(hc ci (List.mem_range.mp hci)).1, hlb]
  have hcols : groupCols s1 logRows (k.val + lb) = groupCols s2 logRows (k.val + lb) := by
    unfold groupCols; rw [← hn]
    rw [List.filter_congr (l := List.range s1.circuits.size)
      fun ci hci => by unfold inGroup; rw [(hc ci (List.mem_range.mp hci)).1, hlb]]
    exact flatMap_congr_mem fun ci hci => by
      rw [(hc ci (List.mem_range.mp (List.mem_filter.mp hci).1)).2]
  rw [hg, hcols]

theorem fixedRootZkStreamed_congr {D : Type} (p : StreamPar) {sys sys' : System Goldilocks D}
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks)
    (hlb : sys.fri.logBlowup = sys'.fri.logBlowup) (hn : sys.circuits.size = sys'.circuits.size)
    (hc : ∀ ci < sys.circuits.size,
      (sys.preprocessedIndices.getD ci none).isNone = (sys'.preprocessedIndices.getD ci none).isNone ∧
      (sys.circuits.getD ci default).preprocessedWidth = (sys'.circuits.getD ci default).preprocessedWidth) :
    fixedRootZkStreamed p sys logRows col = fixedRootZkStreamed p sys' logRows col := by
  unfold fixedRootZkStreamed
  have hlb' : (zkSys sys).fri.logBlowup = (zkSys sys').fri.logBlowup := by simp [zkSys, hlb]
  have hany := anyPreproc_congr_zk (s1 := zkSys sys) (s2 := zkSys sys') hn (fun ci hci => (hc ci hci).1)
  have hdims := heightDims_congr_zk (s1 := zkSys sys) (s2 := zkSys sys') logRows hlb' hn hc
  have hcg := fixedCoeffGroups_congr_zk p (s1 := zkSys sys) (s2 := zkSys sys') logRows col hlb' hn hc
  dsimp only
  rw [hany, hdims, hlb']
  cases (List.range (zkSys sys').circuits.size).any
      (fun ci => !((zkSys sys').preprocessedIndices.getD ci none).isNone)
  · simp only [Bool.not_false, ↓reduceIte]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hcg]

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.ProgramBridge.FixedRootStreamZk.fixedRootZkStreamedLb56_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootZkStreamedLb56_ok_iff

/-- info: 'Ix.Cert.ProgramBridge.FixedRootStreamZk.fixedRootZkStreamed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootZkStreamed_eq

/-- info: 'Ix.Cert.ProgramBridge.FixedRootStreamZk.fixedRootZkStreamed_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootZkStreamed_congr

end Ix.Cert.ProgramBridge.FixedRootStreamZk
