module

public import Ix.Aggr.Coverage
public import IxCK.Kernel.Ingress.Records
import all Init.Core
import all Init.Data.Ord.Basic
import all IxCK.Address.Core
import all IxCK.Ixon.Types
import all IxCK.Ixon.Types.Kinds
import all IxCK.Kernel.Roles
import all Ix.Common
import all Ix.Ixon
import all Ix.Claim
import all Ix.IxVM.ClaimSeeds

set_option autoImplicit false

/-! # Proofs of pure `CheckEnv` coverage (`Ix.Cert.Aggr.CoverageProof`)

Soundness and exactness proofs for `Aggr.coverage`, `Aggr.coverageWithInert`,
and `Aggr.coverageMatchesRoot` in `Ix.Aggr.Coverage`:

- `coverage_root` / `coverage_root_canonical`: `rep.root` is the exact Merkle
  root (`Aggr.treeRoot`) of `rep.tree = Aggr.subjectTreeFor env manifest? structuralAbove rep.covered`,
  whose leaves (`Aggr.treeLeaves rep.tree`) are a duplicate-free permutation of
  `rep.covered` (and equal to `rep.covered` when `manifest? = none`, where
  `Aggr.canonicalRoot rep.covered = some rep.root`).
- `coverage_partition`: every constant in `env.consts` appears either in
  `rep.covered` or paired with a valid `Aggr.ExclReason` in `rep.excluded`
  (never both), both arrays are strictly ascending in byte-lexical address order
  (hence deduplicated), and `rep.covered` matches
  `IxVM.ClaimHarness.claimableConsts env` exactly.
- `coverage_summary`: `rep.summary` counts match `env.consts.size`,
  `rep.covered.size`, `rep.excluded.size`, `rep.userAxioms.size`, and the sum of
  per-reason counts equals `rep.excluded.size`.
- `coverage_matches_root_iff` / `coverage_matches_root_canonical_iff`: connects
  `Aggr.coverageMatchesRoot rep r = true` to `r` being the subject-tree root of
  `rep.covered`.
- `coverage_nonvacuous`, `coverage_nonvacuous_manifest`, and
  `coverageWithInert_nonvacuous_inert`: concrete non-vacuity witnesses without
  `native_decide` or extra axioms.
-/

public section

namespace Ix.Cert.Aggr.Coverage

open _root_.Aggr

private instance : LawfulHashable Address where
  hash_eq _ _ h := congrArg hash (eq_of_beq h)

/-! ## Section 1: Byte-lexical ordering and deduplication -/

private theorem uint8_eq_of_not_lt {a b : UInt8} (h1 : ¬ a < b) (h2 : ¬ b < a) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
    have ha : ¬ a.toBitVec.toNat < b.toBitVec.toNat := h1
    have hb : ¬ b.toBitVec.toNat < a.toBitVec.toNat := h2
    omega))

private theorem cmpUInt8_eq (a b : UInt8) :
    (if a < b then Ordering.lt else if b < a then Ordering.gt else Ordering.eq) =
      compare a b := by
  change _ = compareOfLessAndEq a b
  unfold compareOfLessAndEq
  by_cases h1 : a < b
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : b < a
    · have hne : a ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ h2
      simp [h2, hne]
    · have heq : a = b := uint8_eq_of_not_lt h1 h2
      simp [heq]

private def cmpBytesList : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt
    else if y < x then .gt
    else cmpBytesList xs ys

private theorem cmpBytesList_eq_compareLex :
    ∀ l₁ l₂ : List UInt8, cmpBytesList l₁ l₂ = List.instOrd.compare l₁ l₂
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    unfold cmpBytesList List.instOrd
    dsimp only
    unfold List.compareLex
    rw [← cmpUInt8_eq x y]
    by_cases h1 : x < y
    · simp [h1]
    · by_cases h2 : y < x
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        exact cmpBytesList_eq_compareLex xs ys

private theorem cmpBytesAt_eq_list (x y : ByteArray) (i : Nat) :
    cmpBytesAt x y i = cmpBytesList (x.data.toList.drop i) (y.data.toList.drop i) := by
  unfold cmpBytesAt
  by_cases hx : i < x.size
  · have hx' : i < x.data.toList.length := by rw [Array.length_toList]; exact hx
    simp only [hx, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hx']
    by_cases hy : i < y.size
    · have hy' : i < y.data.toList.length := by rw [Array.length_toList]; exact hy
      simp only [hy, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons hy']
      simp only [cmpBytesList, Array.getElem_toList]
      by_cases h1 : x.data[i] < y.data[i]
      · simp [h1]
      · by_cases h2 : y.data[i] < x.data[i]
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte]
          exact cmpBytesAt_eq_list x y (i + 1)
    · have hy' : y.data.toList.length ≤ i := by
        rw [Array.length_toList]; exact Nat.le_of_not_lt hy
      simp only [hy, ↓reduceDIte, List.drop_eq_nil_of_le hy', cmpBytesList]
  · have hx' : x.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_not_lt hx
    simp only [hx, ↓reduceDIte, List.drop_eq_nil_of_le hx']
    by_cases hy : i < y.size
    · have hy' : i < y.data.toList.length := by rw [Array.length_toList]; exact hy
      simp only [hy, ↓reduceIte]
      rw [List.drop_eq_getElem_cons hy']
      rfl
    · have hy' : y.data.toList.length ≤ i := by
        rw [Array.length_toList]; exact Nat.le_of_not_lt hy
      simp only [hy, ↓reduceIte, List.drop_eq_nil_of_le hy', cmpBytesList]
termination_by x.size - i

private theorem cmpAddr_eq_list (a b : Address) :
    cmpAddr a b = cmpBytesList a.hash.data.toList b.hash.data.toList := by
  simpa [cmpAddr] using cmpBytesAt_eq_list a.hash b.hash 0

/-- `cmpAddr` agrees with `Ord Address`. -/
theorem cmpAddr_eq_compare (a b : Address) : cmpAddr a b = compare a b := by
  rw [cmpAddr_eq_list, cmpBytesList_eq_compareLex]
  cases a; cases b; rfl

private theorem listUInt8_cmp_refl : ∀ l : List UInt8, cmpBytesList l l = .eq
  | [] => rfl
  | x :: xs => by
    have hirr : ¬ x < x := Nat.lt_irrefl x.toBitVec.toNat
    simp only [cmpBytesList, hirr, ↓reduceIte]
    exact listUInt8_cmp_refl xs

private theorem listUInt8_cmp_eq_iff : ∀ l₁ l₂ : List UInt8, cmpBytesList l₁ l₂ = .eq ↔ l₁ = l₂
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | x :: xs, y :: ys => by
    simp only [cmpBytesList]
    by_cases h1 : x < y
    · have hne : x ≠ y := fun h => by subst h; exact Nat.lt_irrefl _ h1
      simp [h1, hne]
    · by_cases h2 : y < x
      · have hne : x ≠ y := fun h => by subst h; exact Nat.lt_irrefl _ h2
        simp [h1, h2, hne]
      · have heq : x = y := uint8_eq_of_not_lt h1 h2
        subst heq
        simp only [h1, ↓reduceIte, List.cons.injEq, true_and]
        exact listUInt8_cmp_eq_iff xs ys

private theorem listUInt8_cmp_swap : ∀ l₁ l₂ : List UInt8, (cmpBytesList l₁ l₂).swap = cmpBytesList l₂ l₁
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [cmpBytesList]
    by_cases h1 : x < y
    · have h2 : ¬ y < x := Nat.not_lt_of_gt h1
      simp [h1, h2]
    · by_cases h2 : y < x
      · simp [h1, h2]
      · simp [h1, h2, listUInt8_cmp_swap xs ys]

private theorem listUInt8_cmp_lt_trans :
    ∀ {l₁ l₂ l₃ : List UInt8}, cmpBytesList l₁ l₂ = .lt → cmpBytesList l₂ l₃ = .lt → cmpBytesList l₁ l₃ = .lt
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [cmpBytesList] at h1 h2 ⊢
    by_cases hxy : x < y
    · by_cases hyz : y < z
      · have hxz : x < z := Nat.lt_trans hxy hyz
        simp [hxz]
      · by_cases hzy : z < y
        · simp [hyz, hzy] at h2
        · have heq : y = z := uint8_eq_of_not_lt hyz hzy
          subst heq; simp [hxy]
    · by_cases hyx : y < x
      · simp [hxy, hyx] at h1
      · have heq : x = y := uint8_eq_of_not_lt hxy hyx
        subst heq
        simp only [hxy, ↓reduceIte] at h1
        by_cases hxz : x < z
        · simp [hxz]
        · by_cases hzx : z < x
          · simp [hxz, hzx] at h2
          · simp only [hxz, hzx, ↓reduceIte] at h2 ⊢
            exact listUInt8_cmp_lt_trans h1 h2

theorem cmpAddr_refl (a : Address) : cmpAddr a a = .eq := by
  rw [cmpAddr_eq_list]
  exact listUInt8_cmp_refl _

theorem cmpAddr_eq_iff {a b : Address} : cmpAddr a b = .eq ↔ a = b := by
  rw [cmpAddr_eq_list, listUInt8_cmp_eq_iff]
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  constructor
  · intro h
    congr 1; congr 1
    exact Array.toList_inj.mp h
  · intro h; cases h; rfl

theorem cmpAddr_swap (a b : Address) : (cmpAddr a b).swap = cmpAddr b a := by
  rw [cmpAddr_eq_list, cmpAddr_eq_list]
  exact listUInt8_cmp_swap _ _

theorem cmpAddr_lt_trans {a b c : Address}
    (h1 : cmpAddr a b = .lt) (h2 : cmpAddr b c = .lt) : cmpAddr a c = .lt := by
  rw [cmpAddr_eq_list] at h1 h2 ⊢
  exact listUInt8_cmp_lt_trans h1 h2

private theorem ordering_bne_gt_iff (o : Ordering) : (o != .gt) = true ↔ o ≠ .gt := by
  cases o <;> decide

theorem cmpAddr_lt_of_lt_of_le {a b c : Address}
    (h1 : cmpAddr a b = .lt) (h2 : addrLe b c = true) : cmpAddr a c = .lt := by
  unfold addrLe at h2
  rw [ordering_bne_gt_iff] at h2
  cases hbc : cmpAddr b c with
  | lt => exact cmpAddr_lt_trans h1 hbc
  | eq => rw [cmpAddr_eq_iff.mp hbc] at h1; exact h1
  | gt => exact absurd hbc h2

theorem cmpAddr_lt_of_le_of_lt {a b c : Address}
    (h1 : addrLe a b = true) (h2 : cmpAddr b c = .lt) : cmpAddr a c = .lt := by
  unfold addrLe at h1
  rw [ordering_bne_gt_iff] at h1
  cases hab : cmpAddr a b with
  | lt => exact cmpAddr_lt_trans hab h2
  | eq => rw [cmpAddr_eq_iff.mp hab]; exact h2
  | gt => exact absurd hab h1

theorem addrLe_trans (a b c : Address)
    (h1 : addrLe a b = true) (h2 : addrLe b c = true) : addrLe a c = true := by
  unfold addrLe at h1 h2 ⊢
  rw [ordering_bne_gt_iff] at h1 h2 ⊢
  cases hab : cmpAddr a b with
  | lt =>
    cases hbc : cmpAddr b c with
    | lt => rw [cmpAddr_lt_trans hab hbc]; intro h; cases h
    | eq => rw [cmpAddr_eq_iff.mp hbc] at hab; rw [hab]; intro h; cases h
    | gt => exact absurd hbc h2
  | eq => rw [cmpAddr_eq_iff.mp hab]; exact h2
  | gt => exact absurd hab h1

theorem addrLe_total (a b : Address) : (addrLe a b || addrLe b a) = true := by
  unfold addrLe
  rw [Bool.or_eq_true, ordering_bne_gt_iff, ordering_bne_gt_iff]
  have hs := cmpAddr_swap a b
  cases hab : cmpAddr a b with
  | lt => left; intro h; cases h
  | eq => left; intro h; cases h
  | gt => right; rw [hab] at hs; rw [← hs]; intro h; cases h

theorem addrLe_antisymm {a b : Address}
    (h1 : addrLe a b = true) (h2 : addrLe b a = true) : a = b := by
  unfold addrLe at h1 h2
  rw [ordering_bne_gt_iff] at h1 h2
  have hs := cmpAddr_swap a b
  cases hab : cmpAddr a b with
  | lt => rw [hab] at hs; exact absurd hs.symm h2
  | eq => exact cmpAddr_eq_iff.mp hab
  | gt => exact absurd hab h1

theorem cmpAddr_ne_of_lt {a b : Address} (h : cmpAddr a b = .lt) : a ≠ b := by
  intro heq; subst heq; rw [cmpAddr_refl] at h; cases h

theorem cmpAddr_lt_of_le_of_ne {a b : Address}
    (hle : addrLe a b = true) (hne : a ≠ b) : cmpAddr a b = .lt := by
  unfold addrLe at hle
  rw [ordering_bne_gt_iff] at hle
  cases hab : cmpAddr a b with
  | lt => rfl
  | eq => exact absurd (cmpAddr_eq_iff.mp hab) hne
  | gt => exact absurd hab hle

theorem mem_dedupSortedAux (xs acc : List Address) (x : Address) :
    x ∈ dedupSortedAux xs acc ↔ x ∈ xs ∨ x ∈ acc := by
  match xs, acc with
  | [], acc => simp [dedupSortedAux]
  | a :: rest, [] =>
    rw [dedupSortedAux, mem_dedupSortedAux]
    simp [or_comm]
  | a :: rest, b :: bs =>
    rw [dedupSortedAux]
    split
    · rename_i heq
      have h := eq_of_beq heq
      subst h
      rw [mem_dedupSortedAux]
      simp only [List.mem_cons]
      constructor
      · rintro (h' | (rfl | h'))
        · exact .inl (.inr h')
        · exact .inr (.inl rfl)
        · exact .inr (.inr h')
      · rintro ((rfl | h') | (rfl | h'))
        · exact .inr (.inl rfl)
        · exact .inl h'
        · exact .inr (.inl rfl)
        · exact .inr (.inr h')
    · rw [mem_dedupSortedAux]
      simp only [List.mem_cons]
      constructor
      · rintro (h' | (rfl | h'))
        · exact .inl (.inr h')
        · exact .inl (.inl rfl)
        · exact .inr h'
      · rintro ((rfl | h') | h')
        · exact .inr (.inl rfl)
        · exact .inl h'
        · exact .inr (.inr h')

theorem mem_dedupSorted (xs : List Address) (x : Address) :
    x ∈ dedupSorted xs ↔ x ∈ xs := by
  simp [dedupSorted, mem_dedupSortedAux]

private theorem dedupSortedAux_eq_nil_iff (xs acc : List Address) :
    dedupSortedAux xs acc = [] ↔ xs = [] ∧ acc = [] := by
  constructor
  · intro h
    constructor
    · cases xs with
      | nil => rfl
      | cons a rest =>
        have hm := (mem_dedupSortedAux (a :: rest) acc a).mpr (.inl (by simp))
        rw [h] at hm; simp at hm
    · cases acc with
      | nil => rfl
      | cons b bs =>
        have hm := (mem_dedupSortedAux xs (b :: bs) b).mpr (.inr (by simp))
        rw [h] at hm; simp at hm
  · rintro ⟨rfl, rfl⟩; rfl

theorem dedupSorted_eq_nil_iff (xs : List Address) : dedupSorted xs = [] ↔ xs = [] := by
  simp [dedupSorted, dedupSortedAux_eq_nil_iff]

private theorem dedupSortedAux_pairwise (xs acc : List Address)
    (hxs : xs.Pairwise (fun a b => addrLe a b = true))
    (hacc : acc.reverse.Pairwise (fun a b => cmpAddr a b = .lt))
    (hbridge : ∀ x ∈ xs, ∀ y ∈ acc, addrLe y x = true)
    (hstrict : ∀ x ∈ xs, match acc with
      | [] => True
      | _ :: bs => ∀ y ∈ bs, cmpAddr y x = .lt) :
    (dedupSortedAux xs acc).Pairwise (fun a b => cmpAddr a b = .lt) := by
  match xs, acc with
  | [], acc => simpa [dedupSortedAux] using hacc
  | a :: rest, [] =>
    rw [dedupSortedAux]
    have ⟨ha, hrest⟩ := List.pairwise_cons.mp hxs
    refine dedupSortedAux_pairwise rest [a] hrest (by simp) ?_ ?_
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      exact ha x hx
    · intro _ _ _ hy; cases hy
  | a :: rest, b :: bs =>
    rw [dedupSortedAux]
    have ⟨ha, hrest⟩ := List.pairwise_cons.mp hxs
    have hba : addrLe b a = true := hbridge a List.mem_cons_self b List.mem_cons_self
    by_cases heq : (a == b) = true
    · simp only [heq, ↓reduceIte]
      refine dedupSortedAux_pairwise rest (b :: bs) hrest hacc ?_ ?_
      · intro x hx y hy
        exact hbridge x (List.mem_cons_of_mem a hx) y hy
      · intro x hx y hy
        exact hstrict x (List.mem_cons_of_mem a hx) y hy
    · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte]
      have hne' : b ≠ a := fun h => heq (by subst h; exact beq_self_eq_true _)
      have hlt_ba : cmpAddr b a = .lt := cmpAddr_lt_of_le_of_ne hba hne'
      have hacc' : (a :: b :: bs).reverse.Pairwise (fun u v => cmpAddr u v = .lt) := by
        rw [List.reverse_cons, List.pairwise_append]
        refine ⟨hacc, by simp, fun u hu v hv => ?_⟩
        rw [List.mem_singleton] at hv
        subst hv
        rw [List.mem_reverse, List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hlt_ba
        · exact hstrict v List.mem_cons_self u hu
      refine dedupSortedAux_pairwise rest (a :: b :: bs) hrest hacc' ?_ ?_
      · intro x hx y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ha x hx
        · exact hbridge x (List.mem_cons_of_mem a hx) y hy
      · intro x hx y hy
        have hax : addrLe a x = true := ha x hx
        rcases List.mem_cons.mp hy with rfl | hy
        · exact cmpAddr_lt_of_lt_of_le hlt_ba hax
        · exact cmpAddr_lt_of_lt_of_le (hstrict a List.mem_cons_self y hy) hax

theorem pairwise_lt_dedupSorted {xs : List Address}
    (h : xs.Pairwise (fun a b => addrLe a b = true)) :
    (dedupSorted xs).Pairwise (fun a b => cmpAddr a b = .lt) := by
  exact dedupSortedAux_pairwise xs [] h (by simp) (by simp) (by simp)

theorem mem_sortDedupList (xs : List Address) (x : Address) :
    x ∈ sortDedupList xs ↔ x ∈ xs := by
  unfold sortDedupList
  rw [mem_dedupSorted]
  exact (List.mergeSort_perm xs addrLe).mem_iff

theorem sortDedupList_eq_nil_iff (xs : List Address) :
    sortDedupList xs = [] ↔ xs = [] := by
  unfold sortDedupList
  rw [dedupSorted_eq_nil_iff]
  constructor
  · intro h
    have hlen := (List.mergeSort_perm xs addrLe).length_eq
    rw [h, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  · intro h; subst h
    have hlen := (List.mergeSort_perm [] addrLe).length_eq
    rw [List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen

theorem pairwise_lt_sortDedupList (xs : List Address) :
    (sortDedupList xs).Pairwise (fun a b => cmpAddr a b = .lt) :=
  pairwise_lt_dedupSorted (List.pairwise_mergeSort addrLe_trans addrLe_total xs)

theorem nodup_sortDedupList (xs : List Address) : (sortDedupList xs).Nodup :=
  (pairwise_lt_sortDedupList xs).imp cmpAddr_ne_of_lt

theorem pairwise_lt_eq_of_mem_iff :
    ∀ {xs ys : List Address},
      xs.Pairwise (fun a b => cmpAddr a b = .lt) →
      ys.Pairwise (fun a b => cmpAddr a b = .lt) →
      (∀ a, a ∈ xs ↔ a ∈ ys) →
      xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, hmem => by
    have := (hmem y).mpr (by simp); simp at this
  | x :: xs, [], _, _, hmem => by
    have := (hmem x).mp (by simp); simp at this
  | x :: xs, y :: ys, hx, hy, hmem => by
    have ⟨hx1, hx2⟩ := List.pairwise_cons.mp hx
    have ⟨hy1, hy2⟩ := List.pairwise_cons.mp hy
    have hxy : x = y := by
      have hx_in := (hmem x).mp (by simp)
      have hy_in := (hmem y).mpr (by simp)
      simp only [List.mem_cons] at hx_in hy_in
      rcases hx_in with rfl | hx_in
      · rfl
      · rcases hy_in with rfl | hy_in
        · rfl
        · have h1 := hy1 x hx_in
          have h2 := hx1 y hy_in
          exact absurd rfl (cmpAddr_ne_of_lt (cmpAddr_lt_trans h1 h2))
    subst hxy
    congr 1
    apply pairwise_lt_eq_of_mem_iff hx2 hy2
    intro a
    constructor
    · intro ha
      have hne : x ≠ a := cmpAddr_ne_of_lt (hx1 a ha)
      have := (hmem a).mp (List.mem_cons_of_mem x ha)
      simpa [hne.symm] using this
    · intro ha
      have hne : x ≠ a := cmpAddr_ne_of_lt (hy1 a ha)
      have := (hmem a).mpr (List.mem_cons_of_mem x ha)
      simpa [hne.symm] using this

theorem sortDedupList_eq_of_mem_iff {xs ys : List Address}
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : sortDedupList xs = sortDedupList ys :=
  pairwise_lt_eq_of_mem_iff (pairwise_lt_sortDedupList xs) (pairwise_lt_sortDedupList ys)
    fun a => by rw [mem_sortDedupList, mem_sortDedupList, h]

theorem sortDedupList_eq_self {xs : List Address}
    (h : xs.Pairwise (fun a b => cmpAddr a b = .lt)) : sortDedupList xs = xs :=
  pairwise_lt_eq_of_mem_iff (pairwise_lt_sortDedupList xs) h (mem_sortDedupList xs)

theorem sortDedupList_idem (xs : List Address) :
    sortDedupList (sortDedupList xs) = sortDedupList xs :=
  sortDedupList_eq_self (pairwise_lt_sortDedupList xs)

theorem sortDedupList_perm_of_nodup {xs : List Address} (hnd : xs.Nodup) :
    (sortDedupList xs).Perm xs :=
  (List.perm_ext_iff_of_nodup (nodup_sortDedupList xs) hnd).mpr (mem_sortDedupList xs)

theorem sortEntriesByAddr_perm {α : Type} (xs : List (Address × α)) :
    (sortEntriesByAddr xs).Perm xs :=
  List.mergeSort_perm xs (fun x y => addrLe x.1 y.1)

theorem mem_sortEntriesByAddr {α : Type} (xs : List (Address × α)) (p : Address × α) :
    p ∈ sortEntriesByAddr xs ↔ p ∈ xs :=
  (sortEntriesByAddr_perm xs).mem_iff

theorem pairwise_lt_sortEntriesByAddr {α : Type} {xs : List (Address × α)}
    (hnd : (xs.map Prod.fst).Nodup) :
    (sortEntriesByAddr xs).Pairwise (fun x y => cmpAddr x.1 y.1 = .lt) := by
  have hle : (sortEntriesByAddr xs).Pairwise (fun x y => addrLe x.1 y.1 = true) :=
    List.pairwise_mergeSort
      (fun a b c => addrLe_trans a.1 b.1 c.1)
      (fun a b => addrLe_total a.1 b.1) xs
  have hnd' : ((sortEntriesByAddr xs).map Prod.fst).Nodup :=
    ((sortEntriesByAddr_perm xs).map Prod.fst).nodup_iff.mpr hnd
  have hpw_ne : (sortEntriesByAddr xs).Pairwise (fun x y => x.1 ≠ y.1) := by
    rwa [List.Nodup, List.pairwise_map] at hnd'
  exact (hle.and hpw_ne).imp fun ⟨h1, h2⟩ => cmpAddr_lt_of_le_of_ne h1 h2

/-! ## Section 2: Total `Ix.AssumptionTree` helpers -/

theorem treeLeavesAux_eq (t : Ix.AssumptionTree) (acc : List Address) :
    treeLeavesAux t acc = treeLeaves t ++ acc := by
  match t with
  | .leaf a => simp [treeLeaves, treeLeavesAux]
  | .padding => simp [treeLeaves, treeLeavesAux]
  | .node l r =>
    unfold treeLeaves
    simp only [treeLeavesAux]
    rw [treeLeavesAux_eq l (treeLeavesAux r acc),
        treeLeavesAux_eq r acc,
        treeLeavesAux_eq l (treeLeavesAux r []),
        List.append_assoc]
    rfl

theorem treeLeaves_leaf (a : Address) : treeLeaves (.leaf a) = [a] := rfl
theorem treeLeaves_padding : treeLeaves .padding = [] := rfl
theorem treeLeaves_node (l r : Ix.AssumptionTree) :
    treeLeaves (.node l r) = treeLeaves l ++ treeLeaves r := by
  unfold treeLeaves
  simp only [treeLeavesAux]
  rw [treeLeavesAux_eq]
  rfl

private theorem pairTreesAux_flatMap_leaves (xs acc : List Ix.AssumptionTree) :
    (pairTreesAux xs acc).flatMap treeLeaves =
      acc.reverse.flatMap treeLeaves ++ xs.flatMap treeLeaves := by
  match xs with
  | [] => simp [pairTreesAux]
  | [a] => simp [pairTreesAux, treeLeaves_node, treeLeaves_padding]
  | a :: b :: rest =>
    rw [pairTreesAux, pairTreesAux_flatMap_leaves rest]
    simp [treeLeaves_node, List.append_assoc]

theorem pairTrees_flatMap_leaves (xs : List Ix.AssumptionTree) :
    (pairTrees xs).flatMap treeLeaves = xs.flatMap treeLeaves := by
  simp [pairTrees, pairTreesAux_flatMap_leaves]

theorem reduceTrees_leaves {xs : List Ix.AssumptionTree} {t : Ix.AssumptionTree}
    (h : reduceTrees xs = some t) : treeLeaves t = xs.flatMap treeLeaves := by
  induction xs using reduceTrees.induct with
  | case1 => simp [reduceTrees] at h
  | case2 a =>
    simp only [reduceTrees, Option.some.injEq] at h
    subst h; simp
  | case3 a b rest ih =>
    rw [reduceTrees] at h
    rw [ih h, pairTrees_flatMap_leaves]

theorem canonicalTreeOfSorted_leaves {xs : List Address} {t : Ix.AssumptionTree}
    (h : canonicalTreeOfSorted xs = some t) : treeLeaves t = xs := by
  unfold canonicalTreeOfSorted at h
  rw [reduceTrees_leaves h]
  clear h t
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

theorem canonicalTree_of_sorted_eq {xs : List Address}
    (h : xs.Pairwise (fun a b => cmpAddr a b = .lt)) :
    canonicalTree xs.toArray = canonicalTreeOfSorted xs := by
  simp [canonicalTree, sortDedupList_eq_self h]

/-! ## Section 3: Exclusion classification and `claimableConstsWithInert` -/

theorem isUnsafeDefn_implies_outsideLogic {d : Ixon.Definition}
    (h : isUnsafeDefn d = true) : d.outsideLogic = true := by
  unfold isUnsafeDefn at h
  unfold Ixon.Definition.outsideLogic
  cases hk : d.kind <;> rw [hk] at h
  · cases hs : d.safety <;> rw [hs] at h <;> cases h <;> rfl
  · exact h
  · simp at h

theorem isUnsafeMutConst_implies_outsideLogic {m : Ixon.MutConst}
    (h : isUnsafeMutConst m = true) : m.outsideLogic = true := by
  cases m with
  | defn d => exact isUnsafeDefn_implies_outsideLogic h
  | indc i => exact h
  | recr r => exact h

theorem isUnsafeConst_implies_outsideLogic {c : Ixon.Constant}
    (h : isUnsafeConst c = true) : c.outsideLogic = true := by
  unfold isUnsafeConst at h
  unfold Ixon.Constant.outsideLogic
  cases hi : c.info <;> rw [hi] at h
  · exact isUnsafeDefn_implies_outsideLogic h
  · exact h
  · exact h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rename_i ms
    rw [Array.any_eq_true] at h ⊢
    obtain ⟨i, hi', hm⟩ := h
    exact ⟨i, hi', isUnsafeMutConst_implies_outsideLogic hm⟩

theorem outsideLogic_ownerAt_self {c : Ixon.Constant} {a : Address}
    (h : c.outsideLogic = true) : c.ownerAt a = a := by
  unfold Ixon.Constant.outsideLogic at h
  unfold Ixon.Constant.ownerAt
  cases hi : c.info <;> simp [hi] at h ⊢

theorem inertRoleMap_sound (env : Ixon.Env) {a : Address} {r : Ix.Kernel.Role}
    (h : (inertRoleMap env).get? a = some r) : r.inert = true := by
  unfold inertRoleMap at h
  dsimp only at h
  split at h
  · simp [Std.HashMap.get?_eq_getElem?] at h
  · rename_i t _
    have inv : ∀ (rs : List (Ix.Kernel.Role × Address)) (m : Std.HashMap Address Ix.Kernel.Role),
        (∀ x role, m.get? x = some role → role.inert = true) →
        ∀ x role, (rs.foldl (fun m (r, a) =>
          if r.inert && !m.contains a then m.insert a r else m) m).get? x = some role →
          role.inert = true := by
      intro rs
      induction rs with
      | nil => intro m hm x role hx; exact hm x role hx
      | cons p rest ih =>
        intro m hm x role hx
        apply ih _ _ x role hx
        intro y ry hy
        dsimp only at hy
        split at hy
        · rename_i hcond
          have hp_inert : p.1.inert = true := (Bool.and_eq_true _ _ |>.mp hcond).1
          rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hy
          split at hy
          · cases hy; exact hp_inert
          · exact hm y ry (by rwa [Std.HashMap.get?_eq_getElem?])
        · exact hm y ry hy
    rw [← Array.foldl_toList] at h
    exact inv t.bound.toList {} (fun x role hx => by
      simp [Std.HashMap.get?_eq_getElem?] at hx) a r h

/-- Every valid `ExclReason` implies the constant is excluded from
`IxVM.ClaimHarness.claimableConstsWithInert`. -/
theorem exclReason_valid_unclaimable {env : Ixon.Env} {inert : Std.HashSet Address}
    {a : Address} {why : ExclReason} (h : why.Valid env inert a) :
    env.outsideLogicAt a = true ∨ inert.contains a = true := by
  unfold ExclReason.Valid ExclReason.isValid at h
  cases hc : env.getConst? a with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    cases why with
    | unsafeConst =>
      left
      simp [Ixon.Env.outsideLogicAt, hc, isUnsafeConst_implies_outsideLogic h]
    | partialConst =>
      left
      have h1 : c.outsideLogic = true := (Bool.and_eq_true _ _ |>.mp h).1
      simp [Ixon.Env.outsideLogicAt, hc, h1]
    | outsideLogicBlock block =>
      left
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨_, hown⟩, _⟩, hblk⟩ := h
      cases hb : env.getConst? block with
      | none => simp [hb] at hblk
      | some b =>
        rw [hb] at hblk
        simp [Ixon.Env.outsideLogicAt, hc, hown, hb, hblk]
    | inertSorryAx =>
      right; exact (Bool.and_eq_true _ _ |>.mp h).1
    | compilerTrustRole role =>
      right
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1
    | nativeEvalAxiom =>
      right
      simp only [Bool.and_eq_true] at h
      exact h.1.1
    | inertTransitive =>
      right
      simp only [Bool.and_eq_true] at h
      exact h.1.1

private theorem lazyGetWithin_eq_some_imp_get {lc : Ixon.LazyConstant} {d : Nat}
    {c : Ixon.Constant} (h : lc.getWithin? d = some c) : lc.get? = some c := by
  unfold Ixon.LazyConstant.getWithin? at h
  split at h
  · exact h
  · cases h

private theorem decodeAndCollectOutside_spec :
    ∀ (entries : List (Address × Ixon.LazyConstant))
      (acc decoded : List (Address × Ixon.Constant))
      (aside aside' : Std.HashSet Address),
      decodeAndCollectOutside entries acc aside = .ok (decoded, aside') →
      (decoded.map Prod.fst = acc.reverse.map Prod.fst ++ entries.map Prod.fst) ∧
      (∀ p, p ∈ decoded ↔
        p ∈ acc ∨ ∃ lc, (p.1, lc) ∈ entries ∧ lc.get? = some p.2) ∧
      (∀ a lc, (a, lc) ∈ entries → ∃ c, lc.get? = some c) ∧
      (∀ a, aside'.contains a = true ↔
        aside.contains a = true ∨
        ∃ lc c, (a, lc) ∈ entries ∧ lc.get? = some c ∧ c.outsideLogic = true)
  | [], acc, decoded, aside, aside', h => by
    simp only [decodeAndCollectOutside, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | (addr, lc) :: rest, acc, decoded, aside, aside', h => by
    rw [decodeAndCollectOutside] at h
    cases hg : lc.getWithin? Ixon.loadMaxDepth with
    | none => rw [hg] at h; cases h
    | some c =>
      rw [hg] at h
      have hget : lc.get? = some c := lazyGetWithin_eq_some_imp_get hg
      obtain ⟨hkeys, hmem, hall, haside⟩ :=
        decodeAndCollectOutside_spec rest ((addr, c) :: acc) decoded
          (if c.outsideLogic then aside.insert addr else aside) aside' h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hkeys
      · intro p
        rw [hmem p]
        constructor
        · rintro (hp | ⟨lc', hlc', hlc'_get⟩)
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact .inr ⟨lc, by simp, hget⟩
            · exact .inl hp
          · exact .inr ⟨lc', List.mem_cons_of_mem _ hlc', hlc'_get⟩
        · rintro (hp | ⟨lc', hlc', hlc'_get⟩)
          · exact .inl (List.mem_cons_of_mem _ hp)
          · rcases List.mem_cons.mp hlc' with heq | hlc'
            · cases heq
              have : c = p.2 := Option.some.inj (hget.symm.trans hlc'_get)
              subst this
              exact .inl (by simp)
            · exact .inr ⟨lc', hlc', hlc'_get⟩
      · intro a lc' hlc'
        rcases List.mem_cons.mp hlc' with heq | hlc'
        · cases heq; exact ⟨c, hget⟩
        · exact hall a lc' hlc'
      · intro a
        rw [haside a]
        have hins : (if c.outsideLogic then aside.insert addr else aside).contains a = true ↔
            aside.contains a = true ∨ (a = addr ∧ c.outsideLogic = true) := by
          split
          · rename_i ho
            simp only [Std.HashSet.contains_insert, beq_iff_eq, Bool.or_eq_true, ho, and_true]
            exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl,
              fun h => h.elim .inr (fun e => .inl e.symm)⟩
          · rename_i ho
            simp [ho]
        rw [hins]
        constructor
        · rintro ((ha | ⟨rfl, ho⟩) | ⟨lc', c', hlc', hlc'_get, ho⟩)
          · exact .inl ha
          · exact .inr ⟨lc, c, by simp, hget, ho⟩
          · exact .inr ⟨lc', c', List.mem_cons_of_mem _ hlc', hlc'_get, ho⟩
        · rintro (ha | ⟨lc', c', hlc', hlc'_get, ho⟩)
          · exact .inl (.inl ha)
          · rcases List.mem_cons.mp hlc' with heq | hlc'
            · cases heq
              have : c = c' := Option.some.inj (hget.symm.trans hlc'_get)
              subst this
              exact .inl (.inr ⟨rfl, ho⟩)
            · exact .inr ⟨lc', c', hlc', hlc'_get, ho⟩

private theorem partitionConsts_spec
    (inertRoles : Std.HashMap Address Ix.Kernel.Role)
    (nativeAddrs inert aside : Std.HashSet Address) :
    ∀ (decoded : List (Address × Ixon.Constant))
      (covAcc cov : List (Address × Address))
      (exclAcc excl : List (Address × ExclReason)),
      partitionConsts inertRoles nativeAddrs inert aside decoded covAcc exclAcc = (cov, excl) →
      (cov.map Prod.fst).length + (excl.map Prod.fst).length =
        covAcc.length + exclAcc.length + decoded.length ∧
      (∀ p, p ∈ cov ↔
        p ∈ covAcc ∨
        ∃ c, (p.1, c) ∈ decoded ∧ c.ownerAt p.1 = p.2 ∧
          classifyConst inertRoles nativeAddrs inert aside p.1 c = none) ∧
      (∀ p, p ∈ excl ↔
        p ∈ exclAcc ∨
        ∃ c, (p.1, c) ∈ decoded ∧
          classifyConst inertRoles nativeAddrs inert aside p.1 c = some p.2)
  | [], covAcc, cov, exclAcc, excl, h => by
    simp only [partitionConsts, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | (addr, c) :: rest, covAcc, cov, exclAcc, excl, h => by
    rw [partitionConsts] at h
    cases hc : classifyConst inertRoles nativeAddrs inert aside addr c with
    | some reason =>
      rw [hc] at h
      obtain ⟨hlen, hcov, hexcl⟩ := partitionConsts_spec inertRoles nativeAddrs inert aside
        rest covAcc cov ((addr, reason) :: exclAcc) excl h
      refine ⟨by simp at hlen ⊢; omega, ?_, ?_⟩
      · intro p
        rw [hcov p]
        constructor
        · rintro (hp | ⟨c', hc', hown, hcls⟩)
          · exact .inl hp
          · exact .inr ⟨c', List.mem_cons_of_mem _ hc', hown, hcls⟩
        · rintro (hp | ⟨c', hc', hown, hcls⟩)
          · exact .inl hp
          · rcases List.mem_cons.mp hc' with heq | hc'
            · cases heq; rw [hc] at hcls; cases hcls
            · exact .inr ⟨c', hc', hown, hcls⟩
      · intro p
        rw [hexcl p]
        constructor
        · rintro (hp | ⟨c', hc', hcls⟩)
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact .inr ⟨c, by simp, hc⟩
            · exact .inl hp
          · exact .inr ⟨c', List.mem_cons_of_mem _ hc', hcls⟩
        · rintro (hp | ⟨c', hc', hcls⟩)
          · exact .inl (List.mem_cons_of_mem _ hp)
          · rcases List.mem_cons.mp hc' with heq | hc'
            · cases heq
              have : reason = p.2 := Option.some.inj (hc.symm.trans hcls)
              subst this
              exact .inl (by simp)
            · exact .inr ⟨c', hc', hcls⟩
    | none =>
      rw [hc] at h
      obtain ⟨hlen, hcov, hexcl⟩ := partitionConsts_spec inertRoles nativeAddrs inert aside
        rest ((addr, c.ownerAt addr) :: covAcc) cov exclAcc excl h
      refine ⟨by simp at hlen ⊢; omega, ?_, ?_⟩
      · intro p
        rw [hcov p]
        constructor
        · rintro (hp | ⟨c', hc', hown, hcls⟩)
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact .inr ⟨c, by simp, rfl, hc⟩
            · exact .inl hp
          · exact .inr ⟨c', List.mem_cons_of_mem _ hc', hown, hcls⟩
        · rintro (hp | ⟨c', hc', hown, hcls⟩)
          · exact .inl (List.mem_cons_of_mem _ hp)
          · rcases List.mem_cons.mp hc' with heq | hc'
            · cases heq
              cases p
              dsimp only at hown
              subst hown
              exact .inl (by simp)
            · exact .inr ⟨c', hc', hown, hcls⟩
      · intro p
        rw [hexcl p]
        constructor
        · rintro (hp | ⟨c', hc', hcls⟩)
          · exact .inl hp
          · exact .inr ⟨c', List.mem_cons_of_mem _ hc', hcls⟩
        · rintro (hp | ⟨c', hc', hcls⟩)
          · exact .inl hp
          · rcases List.mem_cons.mp hc' with heq | hc'
            · cases heq; rw [hc] at hcls; cases hcls
            · exact .inr ⟨c', hc', hcls⟩

private theorem partitionConsts_perm_keys
    (inertRoles : Std.HashMap Address Ix.Kernel.Role)
    (nativeAddrs inert aside : Std.HashSet Address) :
    ∀ (decoded : List (Address × Ixon.Constant))
      (covAcc cov : List (Address × Address))
      (exclAcc excl : List (Address × ExclReason)),
      partitionConsts inertRoles nativeAddrs inert aside decoded covAcc exclAcc = (cov, excl) →
      (cov.map Prod.fst ++ excl.map Prod.fst).Perm
        (covAcc.map Prod.fst ++ exclAcc.map Prod.fst ++ decoded.map Prod.fst)
  | [], covAcc, cov, exclAcc, excl, h => by
    simp only [partitionConsts, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.map_reverse, List.map_reverse, List.map_nil, List.append_nil]
    exact (List.reverse_perm _).append (List.reverse_perm _)
  | (addr, c) :: rest, covAcc, cov, exclAcc, excl, h => by
    rw [partitionConsts] at h
    cases hc : classifyConst inertRoles nativeAddrs inert aside addr c <;> rw [hc] at h
    · have ih := partitionConsts_perm_keys inertRoles nativeAddrs inert aside
        rest ((addr, c.ownerAt addr) :: covAcc) cov exclAcc excl h
      refine ih.trans ?_
      simp only [List.map_cons]
      have h1 : ((addr :: covAcc.map Prod.fst) ++ exclAcc.map Prod.fst) =
          addr :: (covAcc.map Prod.fst ++ exclAcc.map Prod.fst) := rfl
      rw [h1, List.cons_append]
      exact List.perm_middle.symm
    · have ih := partitionConsts_perm_keys inertRoles nativeAddrs inert aside
        rest covAcc cov ((addr, _) :: exclAcc) excl h
      refine ih.trans ?_
      simp only [List.map_cons]
      have h2 : (covAcc.map Prod.fst ++ addr :: exclAcc.map Prod.fst).Perm
          (addr :: (covAcc.map Prod.fst ++ exclAcc.map Prod.fst)) := List.perm_middle
      exact (h2.append_right _).trans List.perm_middle.symm

private theorem classifyConst_some_valid
    (env : Ixon.Env) (inert aside : Std.HashSet Address)
    (haside : ∀ x, aside.contains x = true ↔
      ∃ b, env.getConst? x = some b ∧ b.outsideLogic = true)
    {a : Address} {c : Ixon.Constant} (hget : env.getConst? a = some c)
    {why : ExclReason}
    (hcls : classifyConst (inertRoleMap env) (Ix.ClaimContext.nativeEvalAxiomAddrs env)
      inert aside a c = some why) :
    why.Valid env inert a := by
  unfold classifyConst at hcls
  unfold ExclReason.Valid ExclReason.isValid
  rw [hget]
  by_cases ho : c.outsideLogic = true
  · simp only [ho, ↓reduceIte, Option.some.injEq] at hcls
    cases hcls
    by_cases hu : isUnsafeConst c = true
    · simp [hu]
    · simp [ho, hu]
  · have hoF : c.outsideLogic = false := Bool.eq_false_iff.mpr ho
    simp only [hoF, Bool.false_eq_true, ↓reduceIte] at hcls
    by_cases hown : aside.contains (c.ownerAt a) = true
    · simp only [hown, ↓reduceIte, Option.some.injEq] at hcls
      cases hcls
      obtain ⟨b, hb_get, hb_out⟩ := (haside (c.ownerAt a)).mp hown
      have hne : c.ownerAt a ≠ a := by
        intro heq
        rw [heq, hget, Option.some.injEq] at hb_get
        subst hb_get
        exact ho hb_out
      simp [hoF, hb_get, hb_out, hne]
    · have hownF : aside.contains (c.ownerAt a) = false := Bool.eq_false_iff.mpr hown
      simp only [hownF, Bool.false_eq_true, ↓reduceIte] at hcls
      by_cases hin : inert.contains a = true
      · simp only [hin, ↓reduceIte] at hcls
        cases hr : (inertRoleMap env).get? a with
        | some role =>
          rw [hr] at hcls
          cases hsr : role == .sorryAx with
          | false =>
            have hne : role ≠ .sorryAx := fun heq => by subst heq; cases hsr
            have hcases : ExclReason.compilerTrustRole role = why := by
              cases role <;> (try cases hsr) <;> exact Option.some.inj hcls
            cases hcases
            simp [hin, inertRoleMap_sound env hr, hne]
          | true =>
            have heq : role = .sorryAx := eq_of_beq hsr
            subst heq
            cases Option.some.inj hcls
            simp [hin]
        | none =>
          rw [hr] at hcls
          by_cases hnat : (Ix.ClaimContext.nativeEvalAxiomAddrs env).contains a = true
          · simp only [hnat, ↓reduceIte, Option.some.injEq] at hcls
            cases hcls
            simp [hin, hnat]
          · have hnatF : (Ix.ClaimContext.nativeEvalAxiomAddrs env).contains a = false :=
              Bool.eq_false_iff.mpr hnat
            simp only [hnatF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcls
            cases hcls
            simp [hin, hnatF]
      · simp [hin] at hcls

private theorem classifyConst_none_iff
    (env : Ixon.Env) (inert aside : Std.HashSet Address)
    (haside : ∀ x, aside.contains x = true ↔
      ∃ b, env.getConst? x = some b ∧ b.outsideLogic = true)
    {a : Address} {c : Ixon.Constant} (hget : env.getConst? a = some c) :
    classifyConst (inertRoleMap env) (Ix.ClaimContext.nativeEvalAxiomAddrs env)
      inert aside a c = none ↔
      env.outsideLogicAt a = false ∧ inert.contains a = false := by
  unfold classifyConst Ixon.Env.outsideLogicAt
  rw [hget]
  by_cases ho : c.outsideLogic = true
  · simp [ho]
  · have hoF : c.outsideLogic = false := Bool.eq_false_iff.mpr ho
    simp only [hoF, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    have hown_iff : aside.contains (c.ownerAt a) = true ↔
        ((env.getConst? (c.ownerAt a)).map (·.outsideLogic)).getD false = true := by
      rw [haside]
      cases env.getConst? (c.ownerAt a) <;> simp
    by_cases hown : aside.contains (c.ownerAt a) = true
    · simp [hown, hown_iff.mp hown]
    · have hownF : ((env.getConst? (c.ownerAt a)).map (·.outsideLogic)).getD false = false :=
        Bool.eq_false_iff.mpr (fun ht => hown (hown_iff.mpr ht))
      simp only [hown, hownF, true_and]
      by_cases hin : inert.contains a = true
      · simp only [hin, ↓reduceIte, Bool.true_eq_false, iff_false]
        cases (inertRoleMap env).get? a with
        | none =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hn : (Ix.ClaimContext.nativeEvalAxiomAddrs env).contains a = true <;>
            simp [hn]
        | some r =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases r <;> simp
      · simp [hin]

private theorem mem_inLogicConsts_iff (env : Ixon.Env) (a : Address) :
    a ∈ env.inLogicConsts.toList ↔ a ∈ env.consts ∧ env.outsideLogicAt a = false := by
  unfold Ixon.Env.inLogicConsts
  have hloop : ∀ (xs : List (Address × Ixon.LazyConstant))
      (aside : Std.HashSet Address) (entries : Array (Address × Address)),
      let res := xs.foldl (fun (st : Std.HashSet Address × Array (Address × Address)) p =>
        match p.2.get? with
        | none => (st.1, st.2.push (p.1, p.1))
        | some c =>
          let aside' := if c.outsideLogic then st.1.insert p.1 else st.1
          (aside', st.2.push (p.1, c.ownerAt p.1))) (aside, entries)
      (∀ x, res.1.contains x = true ↔
        aside.contains x = true ∨
        ∃ lc c, (x, lc) ∈ xs ∧ lc.get? = some c ∧ c.outsideLogic = true) ∧
      (∀ q, q ∈ res.2.toList ↔
        q ∈ entries.toList ∨
        ∃ lc, (q.1, lc) ∈ xs ∧
          match lc.get? with
          | none => q.2 = q.1
          | some c => q.2 = c.ownerAt q.1) := by
    intro xs
    induction xs with
    | nil => intro aside entries; simp
    | cons p rest ih =>
      intro aside entries
      dsimp only [List.foldl_cons]
      cases hg : p.2.get? with
      | none =>
        have ⟨h1, h2⟩ := ih aside (entries.push (p.1, p.1))
        refine ⟨fun x => ?_, fun q => ?_⟩
        · rw [h1 x]; simp only [List.mem_cons]
          constructor
          · rintro (hx | ⟨lc, c, hlc, hget, ho⟩)
            · exact .inl hx
            · exact .inr ⟨lc, c, .inr hlc, hget, ho⟩
          · rintro (hx | ⟨lc, c, hlc | hlc, hget, ho⟩)
            · exact .inl hx
            · cases hlc; rw [hg] at hget; cases hget
            · exact .inr ⟨lc, c, hlc, hget, ho⟩
        · rw [h2 q]; simp only [Array.toList_push, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false]
          constructor
          · rintro ((hq | rfl) | ⟨lc, hlc, hq⟩)
            · exact .inl hq
            · exact .inr ⟨p.2, .inl rfl, by simp [hg]⟩
            · exact .inr ⟨lc, .inr hlc, hq⟩
          · rintro (hq | ⟨lc, hlc | hlc, hq⟩)
            · exact .inl (.inl hq)
            · cases hlc; rw [hg] at hq; cases q; dsimp only at hq; subst hq
              exact .inl (.inr rfl)
            · exact .inr ⟨lc, hlc, hq⟩
      | some c =>
        have ⟨h1, h2⟩ := ih (if c.outsideLogic then aside.insert p.1 else aside)
          (entries.push (p.1, c.ownerAt p.1))
        refine ⟨fun x => ?_, fun q => ?_⟩
        · rw [h1 x]
          have hins : (if c.outsideLogic then aside.insert p.1 else aside).contains x = true ↔
              aside.contains x = true ∨ (x = p.1 ∧ c.outsideLogic = true) := by
            split
            · rename_i ho
              simp only [Std.HashSet.contains_insert, beq_iff_eq, Bool.or_eq_true, ho, and_true]
              exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl,
                fun h => h.elim .inr (fun e => .inl e.symm)⟩
            · rename_i ho; simp [ho]
          rw [hins]; simp only [List.mem_cons]
          constructor
          · rintro ((hx | ⟨rfl, ho⟩) | ⟨lc, c', hlc, hget, ho⟩)
            · exact .inl hx
            · exact .inr ⟨p.2, c, .inl rfl, hg, ho⟩
            · exact .inr ⟨lc, c', .inr hlc, hget, ho⟩
          · rintro (hx | ⟨lc, c', hlc | hlc, hget, ho⟩)
            · exact .inl (.inl hx)
            · cases hlc
              have : c = c' := Option.some.inj (hg.symm.trans hget)
              subst this; exact .inl (.inr ⟨rfl, ho⟩)
            · exact .inr ⟨lc, c', hlc, hget, ho⟩
        · rw [h2 q]; simp only [Array.toList_push, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false]
          constructor
          · rintro ((hq | rfl) | ⟨lc, hlc, hq⟩)
            · exact .inl hq
            · exact .inr ⟨p.2, .inl rfl, by simp [hg]⟩
            · exact .inr ⟨lc, .inr hlc, hq⟩
          · rintro (hq | ⟨lc, hlc | hlc, hq⟩)
            · exact .inl (.inl hq)
            · cases hlc; rw [hg] at hq; cases q; dsimp only at hq; subst hq
              exact .inl (.inr rfl)
            · exact .inr ⟨lc, hlc, hq⟩
  let step : Std.HashSet Address × Array (Address × Address) → Address × Ixon.LazyConstant →
      Std.HashSet Address × Array (Address × Address) := fun st p =>
    match p.2.get? with
    | none => (st.1, st.2.push (p.1, p.1))
    | some c =>
      let aside' := if c.outsideLogic then st.1.insert p.1 else st.1
      (aside', st.2.push (p.1, c.ownerAt p.1))
  have hforIn : ∀ (xs : List (Address × Ixon.LazyConstant))
      (st : Std.HashSet Address × Array (Address × Address)),
      forIn (m := Id) xs st (fun x __s =>
        match x.2.get? with
        | none => ForInStep.yield (__s.1, __s.2.push (x.1, x.1))
        | some c =>
          if c.outsideLogic = true then
            ForInStep.yield (__s.1.insert x.1, __s.2.push (x.1, c.ownerAt x.1))
          else
            ForInStep.yield (__s.1, __s.2.push (x.1, c.ownerAt x.1))) =
      xs.foldl step st := by
    intro xs
    induction xs with
    | nil => intro st; rfl
    | cons p rest ih =>
      intro st
      rw [List.forIn_cons]
      dsimp only [List.foldl_cons, step]
      cases p.2.get? with
      | none => exact ih _
      | some c =>
        by_cases ho : c.outsideLogic = true
        · simp only [ho, ↓reduceIte]; exact ih _
        · simp only [Bool.eq_false_iff.mpr ho, Bool.false_eq_true, ↓reduceIte]; exact ih _
  have hhm_eq : (forIn (m := Id) env.consts (({} : Std.HashSet Address), #[]) fun x __s =>
        match x.2.get? with
        | none => ForInStep.yield (__s.1, __s.2.push (x.1, x.1))
        | some c =>
          if c.outsideLogic = true then
            ForInStep.yield (__s.1.insert x.1, __s.2.push (x.1, c.ownerAt x.1))
          else
            ForInStep.yield (__s.1, __s.2.push (x.1, c.ownerAt x.1))) =
      env.consts.toList.foldl step ({}, #[]) := by
    rw [Std.HashMap.forIn_eq_forIn_toList]
    exact hforIn env.consts.toList ({}, #[])
  dsimp only [Id.run, pure, bind]
  erw [hhm_eq]
  obtain ⟨h1, h2⟩ := hloop env.consts.toList {} #[]
  simp only [Std.HashSet.contains_empty,
    Bool.false_eq_true, false_or, List.not_mem_nil] at h1 h2
  rw [Array.toList_filterMap, List.mem_filterMap]
  have haside_iff : ∀ x, (env.consts.toList.foldl step ({}, #[])).1.contains x = true ↔
      ∃ c, env.getConst? x = some c ∧ c.outsideLogic = true := by
    intro x
    rw [show (env.consts.toList.foldl step ({}, #[])).1.contains x = true ↔
        ∃ lc c, (x, lc) ∈ env.consts.toList ∧ lc.get? = some c ∧ c.outsideLogic = true from h1 x]
    simp only [Std.HashMap.mem_toList_iff_getElem?_eq_some, Ixon.Env.getConst?,
      Std.HashMap.get?_eq_getElem?, Option.bind_eq_some_iff]
    exact ⟨fun ⟨lc, c, hlc, hg, ho⟩ => ⟨c, ⟨lc, hlc, hg⟩, ho⟩,
      fun ⟨c, ⟨lc, hlc, hg⟩, ho⟩ => ⟨lc, c, hlc, hg, ho⟩⟩
  constructor
  · rintro ⟨⟨a', o⟩, hq, hkeep⟩
    split at hkeep
    · cases hkeep
    · rename_i hnot
      have _ : a' = a := Option.some.inj hkeep
      subst a'
      obtain ⟨lc, hlc, hq⟩ := (h2 (a, o)).mp hq
      have hlc' : env.consts[a]? = some lc :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hlc
      have hmem : a ∈ env.consts := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hlc'])
      refine ⟨hmem, ?_⟩
      unfold Ixon.Env.outsideLogicAt
      rw [show env.getConst? a = lc.get? by
        simp [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?, hlc']]
      cases hg : lc.get? with
      | none => rfl
      | some c =>
        rw [hg] at hq
        dsimp only at hq hnot
        subst hq
        simp only [Bool.or_eq_false_iff]
        constructor
        · exact Classical.byContradiction fun hc => by
            simp only [Bool.not_eq_false] at hc
            apply hnot
            rw [outsideLogic_ownerAt_self hc, haside_iff]
            exact ⟨c, by simp [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?, hlc', hg], hc⟩
        · cases hb : env.getConst? (c.ownerAt a) with
          | none => rfl
          | some b =>
            exact Classical.byContradiction fun hbo => by
              simp only [Option.map_some, Option.getD_some, Bool.not_eq_false] at hbo
              exact hnot ((haside_iff (c.ownerAt a)).mpr ⟨b, hb, hbo⟩)
  · rintro ⟨hmem, hout⟩
    obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hmem)
    have hlc_mem : (a, lc) ∈ env.consts.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlc
    unfold Ixon.Env.outsideLogicAt at hout
    have hget : env.getConst? a = lc.get? := by
      simp [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?, hlc]
    rw [hget] at hout
    cases hg : lc.get? with
    | none =>
      refine ⟨(a, a), (h2 (a, a)).mpr ⟨lc, hlc_mem, by simp [hg]⟩, ?_⟩
      have hnot : ¬ (env.consts.toList.foldl step ({}, #[])).1.contains a = true := by
        intro hc
        obtain ⟨c, hc_get, _⟩ := (haside_iff a).mp hc
        rw [hget, hg] at hc_get; cases hc_get
      exact ite_eq_right_iff.mpr fun hc => absurd hc hnot
    | some c =>
      rw [hg] at hout
      simp only [Bool.or_eq_false_iff] at hout
      refine ⟨(a, c.ownerAt a), (h2 (a, c.ownerAt a)).mpr ⟨lc, hlc_mem, by simp [hg]⟩, ?_⟩
      have hnot : ¬ (env.consts.toList.foldl step ({}, #[])).1.contains (c.ownerAt a) = true := by
        intro hc
        obtain ⟨b, hb_get, hb_out⟩ := (haside_iff (c.ownerAt a)).mp hc
        rw [hb_get] at hout
        simp [hb_out] at hout
      exact ite_eq_right_iff.mpr fun hc => absurd hc hnot

theorem mem_claimableConstsWithInert_iff (env : Ixon.Env) (inert : Std.HashSet Address)
    (a : Address) :
    a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList ↔
      a ∈ env.consts ∧ env.outsideLogicAt a = false ∧ inert.contains a = false := by
  unfold IxVM.ClaimHarness.claimableConstsWithInert
  rw [Array.toList_filter, List.mem_filter, mem_inLogicConsts_iff]
  simp [and_assoc]

/-! ## Section 4: Manifest validation and subject-tree folding -/

private theorem aggTreeLeavesAux_eq (t : Ix.Shard.AggregationTree) (acc : List Nat) :
    aggTreeLeavesAux t acc = aggTreeLeaves t ++ acc := by
  match t with
  | .leaf s => simp [aggTreeLeaves, aggTreeLeavesAux]
  | .node l r =>
    unfold aggTreeLeaves
    simp only [aggTreeLeavesAux]
    rw [aggTreeLeavesAux_eq l (aggTreeLeavesAux r acc),
        aggTreeLeavesAux_eq r acc,
        aggTreeLeavesAux_eq l (aggTreeLeavesAux r []),
        List.append_assoc]
    rfl

theorem aggTreeLeaves_leaf (s : Nat) : aggTreeLeaves (.leaf s) = [s] := rfl
theorem aggTreeLeaves_node (l r : Ix.Shard.AggregationTree) :
    aggTreeLeaves (.node l r) = aggTreeLeaves l ++ aggTreeLeaves r := by
  unfold aggTreeLeaves
  simp only [aggTreeLeavesAux]
  rw [aggTreeLeavesAux_eq]
  rfl

private theorem insertShardBlocks_bounds (k n : Nat) (hk : k < n) :
    ∀ (bs : List Address) (m m' : Std.HashMap Address Nat),
      insertShardBlocks k bs m = .ok m' →
      (∀ a j, m.get? a = some j → j < n) →
      ∀ a j, m'.get? a = some j → j < n
  | [], m, m', h, hm => by
    simp only [insertShardBlocks, Except.ok.injEq] at h
    subst h; exact hm
  | b :: rest, m, m', h, hm => by
    rw [insertShardBlocks] at h
    cases hg : m.get? b with
    | some _ => simp only [Std.HashMap.get?_eq_getElem?] at hg; simp [hg] at h
    | none =>
      rw [hg] at h
      apply insertShardBlocks_bounds k n hk rest _ m' h
      intro a j hj
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
      split at hj
      · cases hj; exact hk
      · exact hm a j (by rwa [Std.HashMap.get?_eq_getElem?])

private theorem buildBlockIndexAux_bounds (shards : Array (Array Address)) (k : Nat)
    (m m' : Std.HashMap Address Nat)
    (h : buildBlockIndexAux shards k m = .ok m')
    (hm : ∀ a j, m.get? a = some j → j < shards.size) :
    ∀ a j, m'.get? a = some j → j < shards.size := by
  unfold buildBlockIndexAux at h
  split at h
  · rename_i hk
    cases hi : insertShardBlocks k shards[k].toList m with
    | error e => simp [hi] at h
    | ok m1 =>
      rw [hi] at h
      exact buildBlockIndexAux_bounds shards (k + 1) m1 m' h
        (insertShardBlocks_bounds k shards.size hk _ _ _ hi hm)
  · simp only [Except.ok.injEq] at h
    subst h; exact hm
termination_by shards.size - k

private theorem buildBlockIndex_bounds {shards : Array (Array Address)}
    {m : Std.HashMap Address Nat} (h : buildBlockIndex shards = .ok m) :
    ∀ a j, m.get? a = some j → j < shards.size :=
  buildBlockIndexAux_bounds shards 0 {} m h (by simp)

private theorem checkAggLeaves_spec (n : Nat) :
    ∀ (ls : List Nat) (seen seen' : Std.HashSet Nat),
      checkAggLeaves n ls seen = .ok seen' →
      (∀ s, s ∈ seen' ↔ s ∈ seen ∨ s ∈ ls) ∧
      (∀ s ∈ ls, s ∉ seen) ∧
      ls.Nodup ∧
      (∀ s ∈ ls, s < n)
  | [], seen, seen', h => by
    simp only [checkAggLeaves, Except.ok.injEq] at h
    subst h; simp
  | s :: rest, seen, seen', h => by
    rw [checkAggLeaves] at h
    split at h
    · rename_i hlt
      split at h
      · cases h
      · rename_i hnot
        have hnot' : s ∉ seen := fun hm => hnot (Std.HashSet.mem_iff_contains.mp hm)
        obtain ⟨hseen, hdisj, hnd, hbnd⟩ := checkAggLeaves_spec n rest (seen.insert s) seen' h
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x
          rw [hseen x, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
          constructor
          · rintro ((rfl | hx) | hx)
            · exact .inr (.inl rfl)
            · exact .inl hx
            · exact .inr (.inr hx)
          · rintro (hx | (rfl | hx))
            · exact .inl (.inr hx)
            · exact .inl (.inl rfl)
            · exact .inr hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hnot'
          · intro hxm
            exact hdisj x hx (Std.HashSet.mem_insert.mpr (.inr hxm))
        · rw [List.nodup_cons]
          refine ⟨fun hs => hdisj s hs (Std.HashSet.mem_insert.mpr (.inl (beq_self_eq_true _))),
            hnd⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hlt
          · exact hbnd x hx
    · cases h

private theorem checkAllShardsSeen_none (n : Nat) (seen : Std.HashSet Nat) (k : Nat)
    (h : checkAllShardsSeen n seen k = none) :
    ∀ s, k ≤ s → s < n → s ∈ seen := by
  unfold checkAllShardsSeen at h
  split at h
  · rename_i hk
    split at h
    · rename_i hcont
      intro s hks hsn
      by_cases heq : s = k
      · subst heq; exact Std.HashSet.mem_iff_contains.mpr hcont
      · exact checkAllShardsSeen_none n seen (k + 1) h s (by omega) hsn
    · cases h
  · rename_i hk
    intro s hks hsn; omega
termination_by n - k

private theorem validateAggTree_spec {tree : Ix.Shard.AggregationTree} {n : Nat}
    (h : validateAggTree tree n = .ok ()) :
    (aggTreeLeaves tree).Nodup ∧ ∀ s, s ∈ aggTreeLeaves tree ↔ s < n := by
  unfold validateAggTree at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · cases hc : checkAggLeaves n (aggTreeLeaves tree) {} with
    | error e => simp [hc] at h
    | ok seen =>
      rw [hc] at h
      obtain ⟨hseen, _, hnd, hbnd⟩ := checkAggLeaves_spec n (aggTreeLeaves tree) {} seen hc
      cases ha : checkAllShardsSeen n seen 0 with
      | some m => simp [ha] at h
      | none =>
        refine ⟨hnd, fun s => ⟨hbnd s, fun hlt => ?_⟩⟩
        have hs : s ∈ seen := checkAllShardsSeen_none n seen 0 ha s (Nat.zero_le _) hlt
        simpa using (hseen s).mp hs

private theorem assignCoveredToShards_spec (m : Std.HashMap Address Nat) :
    ∀ (pairs : List (Address × Address)) (acc owned : Array (List Address)),
      (∀ a j, m.get? a = some j → j < acc.size) →
      assignCoveredToShards m pairs acc = .ok owned →
      owned.size = acc.size ∧
      (∀ a o, (a, o) ∈ pairs → ∃ k < acc.size, m.get? o = some k) ∧
      (∀ (k : Nat) (_hk : k < acc.size) (a : Address),
        a ∈ owned.getD k [] ↔
          a ∈ acc.getD k [] ∨ ∃ o, (a, o) ∈ pairs ∧ m.get? o = some k)
  | [], acc, owned, _, h => by
    simp only [assignCoveredToShards, Except.ok.injEq] at h
    subst h; simp
  | (addr, owner) :: rest, acc, owned, hm, h => by
    rw [assignCoveredToShards] at h
    cases hg : m.get? owner with
    | none => simp only [Std.HashMap.get?_eq_getElem?] at hg; simp [hg] at h
    | some k0 =>
      rw [hg] at h
      have hk0 : k0 < acc.size := hm owner k0 hg
      have hm' : ∀ a j, m.get? a = some j → j < (acc.modify k0 (addr :: ·)).size := by
        simpa [Array.size_modify] using hm
      obtain ⟨hsz, hcov, hmem⟩ :=
        assignCoveredToShards_spec m rest (acc.modify k0 (addr :: ·)) owned hm' h
      refine ⟨by simpa [Array.size_modify] using hsz, ?_, ?_⟩
      · intro a o hao
        rcases List.mem_cons.mp hao with heq | hao
        · cases heq; exact ⟨k0, hk0, hg⟩
        · have ⟨k, hk, hmk⟩ := hcov a o hao
          exact ⟨k, by simpa [Array.size_modify] using hk, hmk⟩
      · intro k hk a
        have hk' : k < (acc.modify k0 (addr :: ·)).size := by simpa [Array.size_modify] using hk
        rw [hmem k hk' a]
        have hmod : (acc.modify k0 (addr :: ·)).getD k [] =
            if k0 = k then addr :: acc.getD k [] else acc.getD k [] := by
          by_cases heq : k0 = k
          · subst heq; simp [Array.getD, hk, Array.getElem_modify]
          · simp [Array.getD, hk, Array.getElem_modify, heq]
        rw [hmod]
        by_cases heq : k0 = k
        · subst heq
          simp only [↓reduceIte, List.mem_cons]
          constructor
          · rintro ((rfl | ha) | ⟨o, ho, hmo⟩)
            · exact .inr ⟨owner, .inl rfl, hg⟩
            · exact .inl ha
            · exact .inr ⟨o, .inr ho, hmo⟩
          · rintro (ha | ⟨o, ho | ho, hmo⟩)
            · exact .inl (.inr ha)
            · cases ho; exact .inl (.inl rfl)
            · exact .inr ⟨o, ho, hmo⟩
        · simp only [heq, ↓reduceIte, List.mem_cons]
          constructor
          · rintro (ha | ⟨o, ho, hmo⟩)
            · exact .inl ha
            · exact .inr ⟨o, .inr ho, hmo⟩
          · rintro (ha | ⟨o, ho | ho, hmo⟩)
            · exact .inl ha
            · cases ho; rw [hg, Option.some.injEq] at hmo; exact absurd hmo heq
            · exact .inr ⟨o, ho, hmo⟩

private theorem assignCoveredToShards_exists_ok (m : Std.HashMap Address Nat) :
    ∀ (pairs : List (Address × Address)) (acc : Array (List Address)),
      (∀ a o, (a, o) ∈ pairs → (m.get? o).isSome = true) →
      ∃ owned, assignCoveredToShards m pairs acc = .ok owned
  | [], acc, _ => ⟨acc, rfl⟩
  | (addr, owner) :: rest, acc, hall => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hall addr owner (by simp))
    rw [assignCoveredToShards, hk]
    exact assignCoveredToShards_exists_ok m rest _ (fun a o h => hall a o (List.mem_cons_of_mem _ h))

private theorem pruneAggTree_leaves (keep : Nat → Bool) :
    ∀ (t : Ix.Shard.AggregationTree),
      (∀ t', pruneAggTree keep t = some t' → aggTreeLeaves t' = (aggTreeLeaves t).filter keep) ∧
      (pruneAggTree keep t = none → (aggTreeLeaves t).filter keep = [])
  | .leaf s => by
    unfold pruneAggTree
    cases hk : keep s <;> simp [aggTreeLeaves_leaf, hk]
  | .node l r => by
    unfold pruneAggTree
    obtain ⟨hl_s, hl_n⟩ := pruneAggTree_leaves keep l
    obtain ⟨hr_s, hr_n⟩ := pruneAggTree_leaves keep r
    cases hpl : pruneAggTree keep l <;> cases hpr : pruneAggTree keep r
    · simp [aggTreeLeaves_node, hl_n hpl, hr_n hpr]
    · simp [aggTreeLeaves_node, hl_n hpl, hr_s _ hpr]
    · simp [aggTreeLeaves_node, hl_s _ hpl, hr_n hpr]
    · simp [aggTreeLeaves_node, hl_s _ hpl, hr_s _ hpr]

private theorem foldAggTree_spec (owned : Array (List Address)) (structuralAbove : Nat)
    (hnd_owned : ∀ s, (owned.getD s []).Nodup)
    (hdisj_owned : ∀ s₁ s₂ a, s₁ ≠ s₂ → a ∈ owned.getD s₁ [] → a ∉ owned.getD s₂ []) :
    ∀ (t : Ix.Shard.AggregationTree) (tree : Ix.AssumptionTree) (count : Nat),
      (aggTreeLeaves t).Nodup →
      foldAggTree owned structuralAbove t = .ok (tree, count) →
      (treeLeaves tree).Nodup ∧
      (∀ a, a ∈ treeLeaves tree ↔ ∃ s ∈ aggTreeLeaves t, a ∈ owned.getD s []) ∧
      count = (treeLeaves tree).length
  | .leaf s, tree, count, _, h => by
    rw [foldAggTree] at h
    cases hc : canonicalTreeOfSorted (owned.getD s []) with
    | none => simp only [hc] at h; cases h
    | some t0 =>
      simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [canonicalTreeOfSorted_leaves hc]
      exact ⟨hnd_owned s, fun a => by simp [aggTreeLeaves_leaf], rfl⟩
  | .node l r, tree, count, hnd, h => by
    rw [aggTreeLeaves_node, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hlr⟩ := hnd
    unfold foldAggTree at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases hl : foldAggTree owned structuralAbove l with
    | error e => simp [hl] at h
    | ok pl =>
      cases pl with | mk tl nl =>
      cases hr : foldAggTree owned structuralAbove r with
      | error e => simp [hl, hr] at h
      | ok pr =>
        cases pr with | mk tr nr =>
        simp only [hl, hr] at h
        obtain ⟨hnd_tl, hmem_tl, hlen_tl⟩ :=
          foldAggTree_spec owned structuralAbove hnd_owned hdisj_owned l tl nl hndl hl
        obtain ⟨hnd_tr, hmem_tr, hlen_tr⟩ :=
          foldAggTree_spec owned structuralAbove hnd_owned hdisj_owned r tr nr hndr hr
        have hdisj_lr : ∀ a ∈ treeLeaves tl, ∀ b ∈ treeLeaves tr, a ≠ b := by
          intro a hal b hbr heq
          subst heq
          obtain ⟨sl, hsl, hsal⟩ := (hmem_tl a).mp hal
          obtain ⟨sr, hsr, hsar⟩ := (hmem_tr a).mp hbr
          exact hdisj_owned sl sr a (hlr sl hsl sr hsr) hsal hsar
        have hnd_app : (treeLeaves tl ++ treeLeaves tr).Nodup :=
          List.nodup_append.mpr ⟨hnd_tl, hnd_tr, hdisj_lr⟩
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [treeLeaves_node]
          refine ⟨hnd_app, fun a => ?_, by simp [hlen_tl, hlen_tr]⟩
          simp only [List.mem_append, hmem_tl, hmem_tr, aggTreeLeaves_node]
          constructor
          · rintro (⟨s, hs, ha⟩ | ⟨s, hs, ha⟩)
            · exact ⟨s, .inl hs, ha⟩
            · exact ⟨s, .inr hs, ha⟩
          · rintro ⟨s, hs | hs, ha⟩
            · exact .inl ⟨s, hs, ha⟩
            · exact .inr ⟨s, hs, ha⟩
        · cases hm : canonicalTreeOfSorted (sortDedupList (treeLeaves tl ++ treeLeaves tr)) with
          | none => simp [hm] at h
          | some tm =>
            simp only [hm, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [canonicalTreeOfSorted_leaves hm]
            refine ⟨nodup_sortDedupList _, fun a => ?_, ?_⟩
            · rw [mem_sortDedupList]
              simp only [List.mem_append, hmem_tl, hmem_tr, aggTreeLeaves_node]
              constructor
              · rintro (⟨s, hs, ha⟩ | ⟨s, hs, ha⟩)
                · exact ⟨s, .inl hs, ha⟩
                · exact ⟨s, .inr hs, ha⟩
              · rintro ⟨s, hs | hs, ha⟩
                · exact .inl ⟨s, hs, ha⟩
                · exact .inr ⟨s, hs, ha⟩
            · rw [(sortDedupList_perm_of_nodup hnd_app).length_eq, List.length_append,
                hlen_tl, hlen_tr]

private theorem buildManifestTree_spec (view : Ix.Shard.IxesManifestView) (structuralAbove : Nat)
    {pairs : List (Address × Address)} {tree : Ix.AssumptionTree}
    (hnd_keys : (pairs.map Prod.fst).Nodup)
    (h : buildManifestTree view structuralAbove pairs = .ok tree) :
    (treeLeaves tree).Nodup ∧ (treeLeaves tree).Perm (pairs.map Prod.fst) := by
  unfold buildManifestTree at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hb : buildBlockIndex view.shards with
  | error e => rw [hb] at h; cases h
  | ok m =>
    rw [hb] at h; dsimp only at h
    have hmb := buildBlockIndex_bounds hb
    cases hv : validateAggTree view.aggregationTree view.shards.size with
    | error e => rw [hv] at h; cases h
    | ok u =>
      cases u
      rw [hv] at h; dsimp only at h
      obtain ⟨hnd_agg, hmem_agg⟩ := validateAggTree_spec hv
      cases ha : assignCoveredToShards m pairs (Array.replicate view.shards.size []) with
      | error e => rw [ha] at h; cases h
      | ok ownedRaw =>
        rw [ha] at h; dsimp only at h
        obtain ⟨hsz, hcov, hmem_raw⟩ := assignCoveredToShards_spec m pairs
          (Array.replicate view.shards.size []) ownedRaw (by simpa using hmb) ha
        simp only [Array.size_replicate] at hsz hcov hmem_raw
        let owned := ownedRaw.map sortDedupList
        have howned_get : ∀ s, owned.getD s [] = sortDedupList (ownedRaw.getD s []) := by
          intro s
          by_cases hs : s < ownedRaw.size
          · simp [owned, Array.getD, hs]
          · simp [owned, Array.getD, hs, sortDedupList, dedupSorted, dedupSortedAux]
        have hnd_owned : ∀ s, (owned.getD s []).Nodup := by
          intro s; rw [howned_get s]; exact nodup_sortDedupList _
        have hpair_uniq : ∀ (ps : List (Address × Address)), (ps.map Prod.fst).Nodup →
            ∀ {a o₁ o₂}, (a, o₁) ∈ ps → (a, o₂) ∈ ps → o₁ = o₂ := by
          intro ps
          induction ps with
          | nil => intro _ _ _ _ h1; simp at h1
          | cons q rest ih =>
            intro hnd a o₁ o₂ h1 h2
            rw [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp h1 with h1e | h1'
            · rcases List.mem_cons.mp h2 with h2e | h2'
              · cases h1e; cases h2e; rfl
              · cases h1e
                have hn : a ∉ rest.map Prod.fst := hnd.1
                exact absurd (List.mem_map.mpr ⟨(a, o₂), h2', rfl⟩) hn
            · rcases List.mem_cons.mp h2 with h2e | h2'
              · cases h2e
                have hn : a ∉ rest.map Prod.fst := hnd.1
                exact absurd (List.mem_map.mpr ⟨(a, o₁), h1', rfl⟩) hn
              · exact ih hnd.2 h1' h2'
        have hdisj_owned : ∀ s₁ s₂ a, s₁ ≠ s₂ →
            a ∈ owned.getD s₁ [] → a ∉ owned.getD s₂ [] := by
          intro s₁ s₂ a hne h1 h2
          rw [howned_get, mem_sortDedupList] at h1 h2
          have hs₁ : s₁ < view.shards.size :=
            Classical.byContradiction fun hge => by
              have : ownedRaw.getD s₁ [] = [] := by simp [Array.getD, hsz, hge]
              rw [this] at h1; simp at h1
          have hs₂ : s₂ < view.shards.size :=
            Classical.byContradiction fun hge => by
              have : ownedRaw.getD s₂ [] = [] := by simp [Array.getD, hsz, hge]
              rw [this] at h2; simp at h2
          have h1' := (hmem_raw s₁ hs₁ a).mp h1
          have h2' := (hmem_raw s₂ hs₂ a).mp h2
          simp [Array.getD, hs₁] at h1'
          simp [Array.getD, hs₂] at h2'
          obtain ⟨o₁, ho₁, hm₁⟩ := h1'
          obtain ⟨o₂, ho₂, hm₂⟩ := h2'
          have ho : o₁ = o₂ := hpair_uniq pairs hnd_keys ho₁ ho₂
          subst ho
          rw [hm₁] at hm₂
          exact hne (Option.some.inj hm₂)
        cases hp : pruneAggTree (fun s => !(owned.getD s []).isEmpty) view.aggregationTree with
        | none => rw [hp] at h; cases h
        | some pruned =>
          rw [hp] at h; dsimp only at h
          have hpruned_leaves : aggTreeLeaves pruned =
              (aggTreeLeaves view.aggregationTree).filter (fun s => !(owned.getD s []).isEmpty) :=
            (pruneAggTree_leaves _ _).1 pruned hp
          have hnd_pruned : (aggTreeLeaves pruned).Nodup := by
            rw [hpruned_leaves]; exact hnd_agg.filter _
          cases hf : foldAggTree owned structuralAbove pruned with
          | error e => rw [hf] at h; cases h
          | ok res =>
            cases res with | mk t0 cnt =>
            rw [hf] at h; dsimp only at h; cases h
            obtain ⟨hnd_t, hmem_t, _⟩ :=
              foldAggTree_spec owned structuralAbove hnd_owned hdisj_owned pruned tree cnt hnd_pruned hf
            refine ⟨hnd_t, (List.perm_ext_iff_of_nodup hnd_t hnd_keys).mpr fun a => ?_⟩
            rw [hmem_t a, List.mem_map]
            constructor
            · rintro ⟨s, hs, has⟩
              rw [howned_get, mem_sortDedupList] at has
              rw [hpruned_leaves, List.mem_filter] at hs
              have hslt : s < view.shards.size := (hmem_agg s).mp hs.1
              have has' := (hmem_raw s hslt a).mp has
              simp [Array.getD, hslt] at has'
              obtain ⟨o, ho, _⟩ := has'
              exact ⟨(a, o), ho, rfl⟩
            · rintro ⟨⟨a', o⟩, hao, rfl⟩
              obtain ⟨k, hk, hmk⟩ := hcov a' o hao
              have ha_raw : a' ∈ ownedRaw.getD k [] := by
                rw [hmem_raw k hk a']
                exact .inr ⟨o, hao, hmk⟩
              have ha_own : a' ∈ owned.getD k [] := by
                rw [howned_get, mem_sortDedupList]; exact ha_raw
              have hne_k : (!(owned.getD k []).isEmpty) = true := by
                cases he : owned.getD k [] with
                | nil => rw [he] at ha_own; simp at ha_own
                | cons _ _ => rfl
              refine ⟨k, ?_, ha_own⟩
              rw [hpruned_leaves, List.mem_filter]
              exact ⟨(hmem_agg k).mpr hk, by simpa using hne_k⟩

private theorem buildManifestTree_perm (view : Ix.Shard.IxesManifestView) (structuralAbove : Nat)
    {pairs₁ pairs₂ : List (Address × Address)} {tree : Ix.AssumptionTree}
    (hmem_eq : ∀ p, p ∈ pairs₁ ↔ p ∈ pairs₂)
    (h : buildManifestTree view structuralAbove pairs₁ = .ok tree) :
    buildManifestTree view structuralAbove pairs₂ = .ok tree := by
  unfold buildManifestTree at h ⊢
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h ⊢
  cases hb : buildBlockIndex view.shards with
  | error e => rw [hb] at h; cases h
  | ok m =>
    dsimp only at ⊢
    rw [hb] at h; dsimp only at h
    have hmb := buildBlockIndex_bounds hb
    cases hv : validateAggTree view.aggregationTree view.shards.size with
    | error e => rw [hv] at h; cases h
    | ok u =>
      cases u
      dsimp only at ⊢
      rw [hv] at h; dsimp only at h
      cases ha1 : assignCoveredToShards m pairs₁ (Array.replicate view.shards.size []) with
      | error e => rw [ha1] at h; cases h
      | ok ownedRaw1 =>
        rw [ha1] at h; dsimp only at h
        obtain ⟨hsz1, hcov1, hmem1⟩ := assignCoveredToShards_spec m pairs₁
          (Array.replicate view.shards.size []) ownedRaw1 (by simpa using hmb) ha1
        obtain ⟨ownedRaw2, ha2⟩ := assignCoveredToShards_exists_ok m pairs₂
          (Array.replicate view.shards.size []) fun a o hao => by
            obtain ⟨k, _, hmk⟩ := hcov1 a o ((hmem_eq (a, o)).mpr hao)
            rw [hmk]; rfl
        rw [ha2]; dsimp only
        obtain ⟨hsz2, _, hmem2⟩ := assignCoveredToShards_spec m pairs₂
          (Array.replicate view.shards.size []) ownedRaw2 (by simpa using hmb) ha2
        have heq_owned : ownedRaw1.map sortDedupList = ownedRaw2.map sortDedupList := by
          apply Array.ext
          · simp [hsz1, hsz2]
          · intro i hi1 hi2
            simp only [Array.size_map, hsz1, Array.size_replicate] at hi1
            simp only [Array.getElem_map]
            apply sortDedupList_eq_of_mem_iff
            intro a
            have hlt1 : i < ownedRaw1.size := by simpa [hsz1] using hi1
            have hlt2 : i < ownedRaw2.size := by simpa [hsz2] using hi1
            have e1 : ownedRaw1[i] = ownedRaw1.getD i [] := by simp [Array.getD, hlt1]
            have e2 : ownedRaw2[i] = ownedRaw2.getD i [] := by simp [Array.getD, hlt2]
            rw [e1, e2, hmem1 i (by simpa using hi1) a, hmem2 i (by simpa using hi1) a]
            simp only [Array.getD, Array.size_replicate, hi1, ↓reduceDIte, hmem_eq]
        rw [← heq_owned]
        exact h

/-! ## Section 5: Summary counting helper -/

private def summaryReasonSum (s : CoverageSummary) : Nat :=
  s.unsafeCount + s.partialCount + s.outsideLogicBlockCount +
    s.inertSorryAxCount + s.compilerTrustRoleCount +
    s.nativeEvalAxiomCount + s.inertTransitiveCount

private theorem foldl_addExclCount (xs : List (Address × ExclReason)) (s : CoverageSummary) :
    let r := xs.foldl (fun acc (_, why) => addExclCount acc why) s
    r.totalConsts = s.totalConsts ∧
    r.coveredCount = s.coveredCount ∧
    r.excludedCount = s.excludedCount ∧
    r.userAxiomCount = s.userAxiomCount ∧
    summaryReasonSum r = summaryReasonSum s + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨_, why⟩ := p
    dsimp only [List.foldl_cons]
    have hstep := ih (addExclCount s why)
    cases why <;> simp only [addExclCount, summaryReasonSum, List.length_cons] at hstep ⊢ <;> omega

/-! ## Section 6: Core structural decomposition of `coverageWithInert` -/

private theorem coverageWithInert_core
    {env : Ixon.Env} {inert : Std.HashSet Address}
    {manifest? : Option Ix.Shard.IxesManifestView} {structuralAbove : Nat}
    {rep : CoverageReport}
    (h : coverageWithInert env inert manifest? structuralAbove = .ok rep) :
    (subjectTreeFor env manifest? structuralAbove rep.covered = .ok rep.tree ∧
      rep.root = treeRoot rep.tree ∧
      (treeLeaves rep.tree).Nodup ∧
      (treeLeaves rep.tree).Perm rep.covered.toList ∧
      (manifest? = none →
        canonicalTree rep.covered = some rep.tree ∧
        canonicalRoot rep.covered = some rep.root ∧
        treeLeaves rep.tree = rep.covered.toList)) ∧
    ((∀ a, a ∈ env.consts ↔
        a ∈ rep.covered.toList ∨ ∃ why, (a, why) ∈ rep.excluded.toList) ∧
      (∀ a why, a ∈ rep.covered.toList → (a, why) ∉ rep.excluded.toList) ∧
      rep.covered.toList.Pairwise (fun a b => cmpAddr a b = .lt) ∧
      rep.covered.toList.Nodup ∧
      rep.excluded.toList.Pairwise (fun x y => cmpAddr x.1 y.1 = .lt) ∧
      (rep.excluded.toList.map Prod.fst).Nodup ∧
      (∀ a why, (a, why) ∈ rep.excluded.toList → why.Valid env inert a) ∧
      (∀ a, a ∈ rep.covered.toList ↔
        a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList)) ∧
    (rep.summary.totalConsts = env.consts.size ∧
      rep.summary.coveredCount = rep.covered.size ∧
      rep.summary.excludedCount = rep.excluded.size ∧
      rep.covered.size + rep.excluded.size = env.consts.size ∧
      rep.summary.userAxiomCount = rep.userAxioms.size ∧
      summaryReasonSum rep.summary = rep.summary.excludedCount) := by
  unfold coverageWithInert at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hd : decodeAndCollectOutside env.consts.toList [] {} with
  | error e => simp [hd] at h
  | ok decRes =>
    cases decRes with | mk decoded aside =>
    rw [hd] at h; dsimp only at h
    obtain ⟨hdec_keys, hdec_mem, hdec_all, haside_raw⟩ :=
      decodeAndCollectOutside_spec env.consts.toList [] decoded {} aside hd
    simp only [List.reverse_nil, List.map_nil, List.nil_append, List.not_mem_nil, false_or,
      Std.HashSet.contains_empty, Bool.false_eq_true] at hdec_keys hdec_mem haside_raw
    have haside : ∀ x, aside.contains x = true ↔
        ∃ b, env.getConst? x = some b ∧ b.outsideLogic = true := by
      intro x
      rw [haside_raw x]
      simp only [Std.HashMap.mem_toList_iff_getElem?_eq_some, Ixon.Env.getConst?,
        Std.HashMap.get?_eq_getElem?, Option.bind_eq_some_iff]
      exact ⟨fun ⟨lc, b, h1, h2, h3⟩ => ⟨b, ⟨lc, h1, h2⟩, h3⟩,
        fun ⟨b, ⟨lc, h1, h2⟩, h3⟩ => ⟨lc, b, h1, h2, h3⟩⟩
    have hdec_get : ∀ {a c}, (a, c) ∈ decoded → env.getConst? a = some c := by
      intro a c hac
      obtain ⟨lc, hlc, hget⟩ := (hdec_mem (a, c)).mp hac
      simp [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?,
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hlc, hget]
    let inertRoles := inertRoleMap env
    let nativeAddrs := Ix.ClaimContext.nativeEvalAxiomAddrs env
    cases hp : partitionConsts inertRoles nativeAddrs inert aside decoded [] [] with
    | mk rawCovered rawExcluded =>
      rw [hp] at h
      dsimp only at h
      obtain ⟨_, hcov_mem, hexcl_mem⟩ :=
        partitionConsts_spec inertRoles nativeAddrs inert aside decoded [] rawCovered [] rawExcluded hp
      simp only [List.not_mem_nil, false_or] at hcov_mem hexcl_mem
      have hperm_keys :=
        partitionConsts_perm_keys inertRoles nativeAddrs inert aside decoded [] rawCovered [] rawExcluded hp
      simp only [List.map_nil, List.nil_append] at hperm_keys
      have hnd_dec_keys : (decoded.map Prod.fst).Nodup := by
        rw [hdec_keys, Std.HashMap.map_fst_toList_eq_keys]
        exact Std.HashMap.distinct_keys.imp fun h => ne_of_beq_false h
      have hnd_app : (rawCovered.map Prod.fst ++ rawExcluded.map Prod.fst).Nodup :=
        hperm_keys.nodup_iff.mpr hnd_dec_keys
      obtain ⟨hnd_rawCov, hnd_rawExcl, hdisj_raw⟩ := List.nodup_append.mp hnd_app
      let covList := sortDedupList (rawCovered.map Prod.fst)
      by_cases hempty : covList.isEmpty = true
      · simp [covList, hempty] at h
      · have hemptyF : covList.isEmpty = false := Bool.eq_false_iff.mpr hempty
        have hcovList_ne : covList ≠ [] := by
          intro hnil; rw [hnil] at hemptyF; simp at hemptyF
        simp only [covList, hemptyF, Bool.false_eq_true, ↓reduceIte] at h
        have hcov_pw : covList.Pairwise (fun a b => cmpAddr a b = .lt) :=
          pairwise_lt_sortDedupList _
        have hcov_nd : covList.Nodup := nodup_sortDedupList _
        have hcov_perm_raw : covList.Perm (rawCovered.map Prod.fst) :=
          sortDedupList_perm_of_nodup hnd_rawCov
        have hcov_claim_iff : ∀ a, a ∈ covList ↔
            a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList := by
          intro a
          rw [mem_sortDedupList, List.mem_map, mem_claimableConstsWithInert_iff]
          constructor
          · rintro ⟨⟨a', o⟩, hao, rfl⟩
            obtain ⟨c, hac, _, hcls⟩ := (hcov_mem (a', o)).mp hao
            have hget := hdec_get hac
            obtain ⟨lc, hlc, _⟩ := (hdec_mem (a', c)).mp hac
            have hmem : a' ∈ env.consts :=
              Std.HashMap.mem_iff_isSome_getElem?.mpr
                (by simp [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hlc])
            exact ⟨hmem, (classifyConst_none_iff env inert aside haside hget).mp hcls⟩
          · rintro ⟨hmem, hout, hin⟩
            obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp
              (Std.HashMap.mem_iff_isSome_getElem?.mp hmem)
            have hlc_mem : (a, lc) ∈ env.consts.toList :=
              Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlc
            obtain ⟨c, hget⟩ := hdec_all a lc hlc_mem
            have hac : (a, c) ∈ decoded := (hdec_mem (a, c)).mpr ⟨lc, hlc_mem, hget⟩
            have hget' : env.getConst? a = some c := hdec_get hac
            have hcls := (classifyConst_none_iff env inert aside haside hget').mpr ⟨hout, hin⟩
            exact ⟨(a, c.ownerAt a), (hcov_mem (a, c.ownerAt a)).mpr ⟨c, hac, rfl, hcls⟩, rfl⟩
        have hbuild : ∀ (t : Ix.AssumptionTree),
            (match manifest? with
              | none =>
                match canonicalTreeOfSorted covList with
                | none => Except.error CoverageError.emptyCovered
                | some t => Except.ok t
              | some view => buildManifestTree view structuralAbove rawCovered) = .ok t →
            subjectTreeFor env manifest? structuralAbove covList.toArray = .ok t ∧
            (treeLeaves t).Nodup ∧
            (treeLeaves t).Perm covList ∧
            (manifest? = none →
              canonicalTree covList.toArray = some t ∧
              canonicalRoot covList.toArray = some (treeRoot t) ∧
              treeLeaves t = covList) := by
          intro t ht
          cases manifest? with
          | none =>
            dsimp only at ht
            cases hc : canonicalTreeOfSorted covList with
            | none => rw [hc] at ht; cases ht
            | some t0 =>
              rw [hc] at ht
              have ht' := Except.ok.inj ht
              subst ht'
              have hcan : canonicalTree covList.toArray = some t0 := by
                rw [canonicalTree_of_sorted_eq hcov_pw, hc]
              have hlvs : treeLeaves t0 = covList := canonicalTreeOfSorted_leaves hc
              refine ⟨by simp [subjectTreeFor, hcan], by rwa [hlvs], by rw [hlvs], fun _ => ?_⟩
              exact ⟨hcan, by simp [canonicalRoot, hcan], hlvs⟩
          | some view =>
            dsimp only at ht
            obtain ⟨hnd_t, hperm_t⟩ := buildManifestTree_spec view structuralAbove hnd_rawCov ht
            have hpairs_eq : ∀ p, p ∈ rawCovered ↔
                p ∈ covList.map (fun a =>
                  match env.getConst? a with
                  | some c => (a, c.ownerAt a)
                  | none => (a, a)) := by
              intro ⟨a, o⟩
              rw [hcov_mem (a, o), List.mem_map]
              constructor
              · rintro ⟨c, hac, hown, hcls⟩
                have ha_cov : a ∈ covList := by
                  rw [mem_sortDedupList, List.mem_map]
                  exact ⟨(a, o), (hcov_mem (a, o)).mpr ⟨c, hac, hown, hcls⟩, rfl⟩
                refine ⟨a, ha_cov, ?_⟩
                simp [hdec_get hac, hown]
              · rintro ⟨a', ha', heq⟩
                rw [mem_sortDedupList, List.mem_map] at ha'
                obtain ⟨⟨a'', o'⟩, hao', rfl⟩ := ha'
                obtain ⟨c, hac, hown, hcls⟩ := (hcov_mem (a'', o')).mp hao'
                rw [hdec_get hac] at heq
                cases heq
                exact ⟨c, hac, rfl, hcls⟩
            have hsubj : subjectTreeFor env (some view) structuralAbove covList.toArray = .ok t := by
              unfold subjectTreeFor
              have hne_arr : covList.toArray.isEmpty = false := by
                simpa [Array.isEmpty] using hemptyF
              simp only [hne_arr, Bool.false_eq_true, ↓reduceIte]
              exact buildManifestTree_perm view structuralAbove hpairs_eq ht
            exact ⟨hsubj, hnd_t, hperm_t.trans hcov_perm_raw.symm, fun hnone => by cases hnone⟩
        have htree_eq : ∃ tree,
            (match manifest? with
              | none =>
                match canonicalTreeOfSorted covList with
                | none => Except.error CoverageError.emptyCovered
                | some t => Except.ok t
              | some view => buildManifestTree view structuralAbove rawCovered) = .ok tree ∧
            rep = {
              covered := covList.toArray
              excluded := (sortEntriesByAddr rawExcluded).toArray
              tree := tree
              root := treeRoot tree
              userAxioms := sortDedupAddrs (Ix.ClaimContext.userAxioms env)
              summary := computeSummary env.consts.size covList.toArray.size
                (sortEntriesByAddr rawExcluded)
                (sortDedupAddrs (Ix.ClaimContext.userAxioms env)).size
            } := by
          cases hm : manifest? with
          | none =>
            rw [hm] at h; dsimp only at h
            cases hc : canonicalTreeOfSorted (sortDedupList (rawCovered.map Prod.fst)) with
            | none => rw [hc] at h; cases h
            | some t =>
              rw [hc] at h
              exact ⟨t, rfl, (Except.ok.inj h).symm⟩
          | some view =>
            rw [hm] at h; dsimp only at h
            cases hb : buildManifestTree view structuralAbove rawCovered with
            | error e => rw [hb] at h; cases h
            | ok t =>
              rw [hb] at h
              exact ⟨t, by dsimp only; exact hb, (Except.ok.inj h).symm⟩
        obtain ⟨tree, htr, hrep_eq⟩ := htree_eq
        subst hrep_eq
        have htree_props := hbuild tree htr
        let exclList := sortEntriesByAddr rawExcluded
        have hexcl_perm := sortEntriesByAddr_perm rawExcluded
        have hsum := foldl_addExclCount exclList {
          totalConsts := env.consts.size
          coveredCount := covList.toArray.size
          excludedCount := exclList.length
          unsafeCount := 0
          partialCount := 0
          outsideLogicBlockCount := 0
          inertSorryAxCount := 0
          compilerTrustRoleCount := 0
          nativeEvalAxiomCount := 0
          inertTransitiveCount := 0
          userAxiomCount := (sortDedupAddrs (Ix.ClaimContext.userAxioms env)).size
        }
        refine ⟨⟨htree_props.1, rfl, htree_props.2.1, htree_props.2.2.1, htree_props.2.2.2⟩,
          ?_, ?_⟩
        · refine ⟨?_, ?_, hcov_pw, hcov_nd,
            pairwise_lt_sortEntriesByAddr hnd_rawExcl,
            (hexcl_perm.map Prod.fst).nodup_iff.mpr hnd_rawExcl, ?_, hcov_claim_iff⟩
          · intro a
            have hmem_dec : a ∈ env.consts ↔ a ∈ decoded.map Prod.fst := by
              rw [hdec_keys, Std.HashMap.mem_iff_isSome_getElem?, List.mem_map]
              constructor
              · intro hs
                obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp hs
                exact ⟨(a, lc), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlc, rfl⟩
              · rintro ⟨⟨a', lc⟩, hlc, rfl⟩
                simp [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hlc]
            rw [hmem_dec, ← hperm_keys.mem_iff, List.mem_append, ← hcov_perm_raw.mem_iff,
              ← (hexcl_perm.map Prod.fst).mem_iff, List.mem_map]
            constructor
            · rintro (hc | ⟨⟨a', why⟩, hwhy, rfl⟩)
              · exact .inl hc
              · exact .inr ⟨why, hwhy⟩
            · rintro (hc | ⟨why, hwhy⟩)
              · exact .inl hc
              · exact .inr ⟨(a, why), hwhy, rfl⟩
          · intro a why ha hwhy
            have ha' : a ∈ rawCovered.map Prod.fst := hcov_perm_raw.subset ha
            have hwhy' : a ∈ rawExcluded.map Prod.fst :=
              List.mem_map.mpr ⟨(a, why), hexcl_perm.subset hwhy, rfl⟩
            exact hdisj_raw a ha' a hwhy' rfl
          · intro a why hwhy
            have hwhy' : (a, why) ∈ rawExcluded := hexcl_perm.subset hwhy
            obtain ⟨c, hac, hcls⟩ := (hexcl_mem (a, why)).mp hwhy'
            exact classifyConst_some_valid env inert aside haside (hdec_get hac) hcls
        · refine ⟨hsum.1, hsum.2.1, hsum.2.2.1, ?_, hsum.2.2.2.1, ?_⟩
          · simp only [List.size_toArray]
            have hlen_cov : covList.length = rawCovered.length := by
              simpa using hcov_perm_raw.length_eq
            have hlen_excl : (sortEntriesByAddr rawExcluded).length = rawExcluded.length :=
              hexcl_perm.length_eq
            have hlen_sum : rawCovered.length + rawExcluded.length = decoded.length := by
              have := hperm_keys.length_eq
              simpa [List.length_append] using this
            have hlen_dec : decoded.length = env.consts.size := by
              have := congrArg List.length hdec_keys
              simpa [Std.HashMap.length_toList] using this
            omega
          · dsimp only [exclList] at hsum ⊢
            unfold computeSummary
            dsimp only
            rw [hsum.2.2.1]
            simpa [summaryReasonSum] using hsum.2.2.2.2

/-! ## Section 7: Public capstone theorems -/

/-- **Root soundness (`coverageWithInert`).** `rep.root` is the exact Merkle root
(`treeRoot`) of `rep.tree = subjectTreeFor env manifest? structuralAbove rep.covered`,
whose leaves are a duplicate-free permutation of `rep.covered` (and equal to
`rep.covered` in canonical mode, where `canonicalRoot rep.covered = some rep.root`). -/
theorem coverageWithInert_root
    {env : Ixon.Env} {inert : Std.HashSet Address}
    {manifest? : Option Ix.Shard.IxesManifestView} {structuralAbove : Nat}
    {rep : CoverageReport}
    (h : coverageWithInert env inert manifest? structuralAbove = .ok rep) :
    subjectTreeFor env manifest? structuralAbove rep.covered = .ok rep.tree ∧
      rep.root = treeRoot rep.tree ∧
      (treeLeaves rep.tree).Nodup ∧
      (treeLeaves rep.tree).Perm rep.covered.toList ∧
      (manifest? = none →
        canonicalTree rep.covered = some rep.tree ∧
        canonicalRoot rep.covered = some rep.root ∧
        treeLeaves rep.tree = rep.covered.toList) :=
  (coverageWithInert_core h).1

/-- **Root soundness (`coverage`).** Matches `Ix.Cli.FormalAggregate.expectedClaimForVerify`
in both canonical (`manifest? = none`) and manifest (`manifest? = some view`) modes. -/
theorem coverage_root
    {env : Ixon.Env} {manifest? : Option Ix.Shard.IxesManifestView}
    {structuralAbove : Nat} {rep : CoverageReport}
    (h : coverage env manifest? structuralAbove = .ok rep) :
    subjectTreeFor env manifest? structuralAbove rep.covered = .ok rep.tree ∧
      rep.root = treeRoot rep.tree ∧
      (treeLeaves rep.tree).Nodup ∧
      (treeLeaves rep.tree).Perm rep.covered.toList ∧
      (manifest? = none →
        canonicalTree rep.covered = some rep.tree ∧
        canonicalRoot rep.covered = some rep.root ∧
        treeLeaves rep.tree = rep.covered.toList) :=
  coverageWithInert_root h

/-- Canonical-mode specialization of `coverage_root`. -/
theorem coverage_root_canonical
    {env : Ixon.Env} {structuralAbove : Nat} {rep : CoverageReport}
    (h : coverage env none structuralAbove = .ok rep) :
    canonicalTree rep.covered = some rep.tree ∧
      canonicalRoot rep.covered = some rep.root ∧
      treeLeaves rep.tree = rep.covered.toList :=
  (coverage_root h).2.2.2.2 rfl

/-- **Partition soundness (`coverageWithInert`).** Every constant in `env.consts`
is either covered or paired with a valid `ExclReason` in `rep.excluded`, the two
sets are disjoint, both are strictly ascending and deduplicated, and `rep.covered`
matches `IxVM.ClaimHarness.claimableConstsWithInert env inert` exactly. -/
theorem coverageWithInert_partition
    {env : Ixon.Env} {inert : Std.HashSet Address}
    {manifest? : Option Ix.Shard.IxesManifestView} {structuralAbove : Nat}
    {rep : CoverageReport}
    (h : coverageWithInert env inert manifest? structuralAbove = .ok rep) :
    (∀ a, a ∈ env.consts ↔
        a ∈ rep.covered.toList ∨ ∃ why, (a, why) ∈ rep.excluded.toList) ∧
      (∀ a why, a ∈ rep.covered.toList → (a, why) ∉ rep.excluded.toList) ∧
      rep.covered.toList.Pairwise (fun a b => cmpAddr a b = .lt) ∧
      rep.covered.toList.Nodup ∧
      rep.excluded.toList.Pairwise (fun x y => cmpAddr x.1 y.1 = .lt) ∧
      (rep.excluded.toList.map Prod.fst).Nodup ∧
      (∀ a why, (a, why) ∈ rep.excluded.toList → why.Valid env inert a) ∧
      (∀ a, a ∈ rep.covered.toList ↔
        a ∈ (IxVM.ClaimHarness.claimableConstsWithInert env inert).toList) :=
  (coverageWithInert_core h).2.1

/-- **Partition soundness (`coverage`).** -/
theorem coverage_partition
    {env : Ixon.Env} {manifest? : Option Ix.Shard.IxesManifestView}
    {structuralAbove : Nat} {rep : CoverageReport}
    (h : coverage env manifest? structuralAbove = .ok rep) :
    (∀ a, a ∈ env.consts ↔
        a ∈ rep.covered.toList ∨ ∃ why, (a, why) ∈ rep.excluded.toList) ∧
      (∀ a why, a ∈ rep.covered.toList → (a, why) ∉ rep.excluded.toList) ∧
      rep.covered.toList.Pairwise (fun a b => cmpAddr a b = .lt) ∧
      rep.covered.toList.Nodup ∧
      rep.excluded.toList.Pairwise (fun x y => cmpAddr x.1 y.1 = .lt) ∧
      (rep.excluded.toList.map Prod.fst).Nodup ∧
      (∀ a why, (a, why) ∈ rep.excluded.toList →
        why.Valid env (IxVM.ClaimHarness.inertUsers env) a) ∧
      (∀ a, a ∈ rep.covered.toList ↔
        a ∈ (IxVM.ClaimHarness.claimableConsts env).toList) :=
  coverageWithInert_partition h

/-- **Summary accuracy (`coverageWithInert`).** -/
theorem coverageWithInert_summary
    {env : Ixon.Env} {inert : Std.HashSet Address}
    {manifest? : Option Ix.Shard.IxesManifestView} {structuralAbove : Nat}
    {rep : CoverageReport}
    (h : coverageWithInert env inert manifest? structuralAbove = .ok rep) :
    rep.summary.totalConsts = env.consts.size ∧
      rep.summary.coveredCount = rep.covered.size ∧
      rep.summary.excludedCount = rep.excluded.size ∧
      rep.covered.size + rep.excluded.size = env.consts.size ∧
      rep.summary.userAxiomCount = rep.userAxioms.size ∧
      rep.summary.unsafeCount + rep.summary.partialCount +
          rep.summary.outsideLogicBlockCount + rep.summary.inertSorryAxCount +
          rep.summary.compilerTrustRoleCount + rep.summary.nativeEvalAxiomCount +
          rep.summary.inertTransitiveCount = rep.summary.excludedCount :=
  (coverageWithInert_core h).2.2

/-- **Summary accuracy (`coverage`).** -/
theorem coverage_summary
    {env : Ixon.Env} {manifest? : Option Ix.Shard.IxesManifestView}
    {structuralAbove : Nat} {rep : CoverageReport}
    (h : coverage env manifest? structuralAbove = .ok rep) :
    rep.summary.totalConsts = env.consts.size ∧
      rep.summary.coveredCount = rep.covered.size ∧
      rep.summary.excludedCount = rep.excluded.size ∧
      rep.covered.size + rep.excluded.size = env.consts.size ∧
      rep.summary.userAxiomCount = rep.userAxioms.size ∧
      rep.summary.unsafeCount + rep.summary.partialCount +
          rep.summary.outsideLogicBlockCount + rep.summary.inertSorryAxCount +
          rep.summary.compilerTrustRoleCount + rep.summary.nativeEvalAxiomCount +
          rep.summary.inertTransitiveCount = rep.summary.excludedCount :=
  coverageWithInert_summary h

/-- **Root-match equivalence (`coverageWithInert`).** -/
theorem coverageWithInert_matches_root_iff
    {env : Ixon.Env} {inert : Std.HashSet Address}
    {manifest? : Option Ix.Shard.IxesManifestView} {structuralAbove : Nat}
    {rep : CoverageReport} {r : Address}
    (h : coverageWithInert env inert manifest? structuralAbove = .ok rep) :
    coverageMatchesRoot rep r = true ↔
      (subjectTreeFor env manifest? structuralAbove rep.covered).map treeRoot = .ok r := by
  obtain ⟨hsubj, hroot, _⟩ := coverageWithInert_root h
  unfold coverageMatchesRoot
  rw [beq_iff_eq, hsubj, hroot]
  simp [Except.map]

/-- **Root-match equivalence (`coverage`).** `coverageMatchesRoot rep r = true`
iff `r` is the exact `Ix.AssumptionTree` Merkle root of `rep.covered` under
`(env, manifest?, structuralAbove)`. -/
theorem coverage_matches_root_iff
    {env : Ixon.Env} {manifest? : Option Ix.Shard.IxesManifestView}
    {structuralAbove : Nat} {rep : CoverageReport} {r : Address}
    (h : coverage env manifest? structuralAbove = .ok rep) :
    coverageMatchesRoot rep r = true ↔
      (subjectTreeFor env manifest? structuralAbove rep.covered).map treeRoot = .ok r :=
  coverageWithInert_matches_root_iff h

/-- Canonical-mode specialization of `coverage_matches_root_iff`. -/
theorem coverage_matches_root_canonical_iff
    {env : Ixon.Env} {structuralAbove : Nat} {rep : CoverageReport} {r : Address}
    (h : coverage env none structuralAbove = .ok rep) :
    coverageMatchesRoot rep r = true ↔ canonicalRoot rep.covered = some r := by
  obtain ⟨_, hroot, _⟩ := coverage_root_canonical h
  unfold coverageMatchesRoot
  rw [beq_iff_eq, hroot, Option.some.injEq]

/-! ## Section 8: Concrete non-vacuity witnesses -/

/-- Concrete 32-byte sample address for non-vacuity witnesses. -/
@[expose] def sampleAddr (b : UInt8) : Address := ⟨ByteArray.mk (Array.replicate 32 b)⟩

private def sampleSafeDef : Ixon.Constant :=
  { info := .defn { kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .sort 0 }
    sharing := #[], refs := #[], univs := #[] }

private def sampleUnsafeDef : Ixon.Constant :=
  { info := .defn { kind := .defn, safety := .unsaf, lvls := 0, typ := .sort 0, value := .sort 0 }
    sharing := #[], refs := #[], univs := #[] }

private def samplePartialDef : Ixon.Constant :=
  { info := .defn { kind := .defn, safety := .part, lvls := 0, typ := .sort 0, value := .sort 0 }
    sharing := #[], refs := #[], univs := #[] }

private def sampleProj (blk : Address) : Ixon.Constant :=
  { info := .dPrj { idx := 0, block := blk }
    sharing := #[], refs := #[], univs := #[] }

private def sampleLazy (c : Ixon.Constant) : Ixon.LazyConstant :=
  { buf := ByteArray.empty, off := 0, len := 0, cache := some c }

private def sampleEnv (entries : List (Address × Ixon.Constant)) : Ixon.Env :=
  { consts := (entries.map fun (a, c) => (a, sampleLazy c)).foldl
      (fun acc p => acc.insert p.1 p.2) {}
    roleBinding := some { address := sampleAddr 0, bytes := ByteArray.empty } }

private theorem sample_inertUsers_empty (entries : List (Address × Ixon.Constant)) :
    IxVM.ClaimHarness.inertUsers (sampleEnv entries) = {} := by
  have hrb : Ix.Kernel.RoleTable.ofBytes ByteArray.empty = none := by decide
  have hnat : Ix.ClaimContext.nativeEvalAxiomAddrs (sampleEnv entries) = {} := by
    unfold Ix.ClaimContext.nativeEvalAxiomAddrs Ix.ClaimContext.classifyNativeEvalAxioms
    simp [sampleEnv]
  have hrole : IxVM.ClaimHarness.inertRoleAddrs (sampleEnv entries) = {} := by
    simp [IxVM.ClaimHarness.inertRoleAddrs, sampleEnv, hrb]
  have hroots : IxVM.ClaimHarness.inertRoots (sampleEnv entries) = {} := by
    unfold IxVM.ClaimHarness.inertRoots
    rw [hnat, hrole]
    have hfi : ∀ (f : Address → Std.HashSet Address → Id (ForInStep (Std.HashSet Address))),
        forIn (m := Id) ({} : Std.HashSet Address) ({} : Std.HashSet Address) f =
          pure ({} : Std.HashSet Address) := by
      intro f
      rw [Std.HashSet.forIn_eq_forIn_toList]
      have hnil : ({} : Std.HashSet Address).toList = [] := by simp
      rw [hnil]
      rfl
    exact hfi _
  unfold IxVM.ClaimHarness.inertUsers
  rw [hroots]
  have hta : ({} : Std.HashSet Address).toArray = #[] := by
    rw [← Std.HashSet.toArray_toList]
    change (Std.HashSet.emptyWithCapacity 8 : Std.HashSet Address).toList.toArray = #[]
    rw [Std.HashSet.toList_emptyWithCapacity]
  simp [Id.run, pure, hta]

private theorem decodeAndCollectOutside_exists_ok :
    ∀ (entries : List (Address × Ixon.LazyConstant))
      (acc : List (Address × Ixon.Constant)) (aside : Std.HashSet Address),
      (∀ a lc, (a, lc) ∈ entries → ∃ c, lc.getWithin? Ixon.loadMaxDepth = some c) →
      ∃ res, decodeAndCollectOutside entries acc aside = .ok res
  | [], acc, aside, _ => ⟨(acc.reverse, aside), rfl⟩
  | (addr, lc) :: rest, acc, aside, hall => by
    obtain ⟨c, hc⟩ := hall addr lc List.mem_cons_self
    rw [decodeAndCollectOutside, hc]
    exact decodeAndCollectOutside_exists_ok rest _ _ fun a l h => hall a l (List.mem_cons_of_mem _ h)

private theorem reduceTrees_exists_some :
    ∀ (xs : List Ix.AssumptionTree), xs ≠ [] → ∃ t, reduceTrees xs = some t
  | [], h => absurd rfl h
  | [t], _ => ⟨t, by simp [reduceTrees]⟩
  | a :: b :: rest, _ => by
    rw [reduceTrees]
    apply reduceTrees_exists_some
    intro hnil
    have hlen := pairTreesAux_length (a :: b :: rest) []
    change (pairTreesAux (a :: b :: rest) []) = [] at hnil
    rw [hnil] at hlen
    simp at hlen
    omega
termination_by xs => xs.length
decreasing_by
  simp only [pairTrees, pairTreesAux_length, List.length_cons, List.length_nil]
  omega

private theorem foldAggTree_exists_ok (owned : Array (List Address)) (structuralAbove : Nat) :
    ∀ (t : Ix.Shard.AggregationTree),
      (∀ s ∈ aggTreeLeaves t, owned.getD s [] ≠ []) →
      ∃ tree count, foldAggTree owned structuralAbove t = .ok (tree, count) ∧ treeLeaves tree ≠ []
  | .leaf s, hne => by
    have hs := hne s List.mem_cons_self
    obtain ⟨t0, ht0⟩ := reduceTrees_exists_some ((owned.getD s []).map .leaf)
      (fun hn => hs (List.map_eq_nil_iff.mp hn))
    have hc : canonicalTreeOfSorted (owned.getD s []) = some t0 := ht0
    refine ⟨t0, (owned.getD s []).length, ?_, ?_⟩
    · simp only [foldAggTree]; rw [hc]
    rw [canonicalTreeOfSorted_leaves hc]; exact hs
  | .node l r, hne => by
    obtain ⟨tl, nl, hl, hl_ne⟩ := foldAggTree_exists_ok owned structuralAbove l
      fun s hs => hne s (by rw [aggTreeLeaves_node]; exact List.mem_append_left _ hs)
    obtain ⟨tr, nr, hr, _⟩ := foldAggTree_exists_ok owned structuralAbove r
      fun s hs => hne s (by rw [aggTreeLeaves_node]; exact List.mem_append_right _ hs)
    unfold foldAggTree
    simp only [bind, Except.bind, pure, Except.pure, hl, hr]
    by_cases hgt : nl + nr > structuralAbove
    · refine ⟨.node tl tr, nl + nr, by simp [hgt], ?_⟩
      rw [treeLeaves_node]
      intro hn; exact hl_ne (List.append_eq_nil_iff.mp hn).1
    · have hm_ne : sortDedupList (treeLeaves tl ++ treeLeaves tr) ≠ [] := by
        intro hn
        have := (sortDedupList_eq_nil_iff _).mp hn
        exact hl_ne (List.append_eq_nil_iff.mp this).1
      obtain ⟨tm, htm⟩ := reduceTrees_exists_some
        ((sortDedupList (treeLeaves tl ++ treeLeaves tr)).map .leaf)
        (fun hn => hm_ne (List.map_eq_nil_iff.mp hn))
      have hc : canonicalTreeOfSorted (sortDedupList (treeLeaves tl ++ treeLeaves tr)) = some tm := htm
      refine ⟨tm, nl + nr, by simp [hgt, hc], ?_⟩
      rw [canonicalTreeOfSorted_leaves hc]; exact hm_ne

private theorem coverageWithInert_exists_ok
    (env : Ixon.Env) (inert : Std.HashSet Address)
    (manifest? : Option Ix.Shard.IxesManifestView) (structuralAbove : Nat)
    (hparse : ∀ a lc, (a, lc) ∈ env.consts.toList → ∃ c, lc.getWithin? Ixon.loadMaxDepth = some c)
    (a0 : Address) (ha0_mem : a0 ∈ env.consts)
    (ha0_in : env.outsideLogicAt a0 = false) (ha0_ni : inert.contains a0 = false)
    (hman : ∀ view, manifest? = some view →
      ∃ m, buildBlockIndex view.shards = .ok m ∧
        validateAggTree view.aggregationTree view.shards.size = .ok () ∧
        ∀ a c, env.getConst? a = some c →
          env.outsideLogicAt a = false → inert.contains a = false →
          ∃ k, m.get? (c.ownerAt a) = some k) :
    ∃ rep, coverageWithInert env inert manifest? structuralAbove = .ok rep := by
  unfold coverageWithInert
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  obtain ⟨⟨decoded, aside⟩, hd⟩ := decodeAndCollectOutside_exists_ok env.consts.toList [] {} hparse
  rw [hd]; dsimp only
  obtain ⟨_, hdec_mem, hdec_all, haside_raw⟩ :=
    decodeAndCollectOutside_spec env.consts.toList [] decoded {} aside hd
  simp only [List.not_mem_nil, false_or,
    Std.HashSet.contains_empty, Bool.false_eq_true] at hdec_mem haside_raw
  have haside : ∀ x, aside.contains x = true ↔
      ∃ b, env.getConst? x = some b ∧ b.outsideLogic = true := by
    intro x
    rw [haside_raw x]
    simp only [Std.HashMap.mem_toList_iff_getElem?_eq_some, Ixon.Env.getConst?,
      Std.HashMap.get?_eq_getElem?, Option.bind_eq_some_iff]
    exact ⟨fun ⟨lc, b, h1, h2, h3⟩ => ⟨b, ⟨lc, h1, h2⟩, h3⟩,
      fun ⟨b, ⟨lc, h1, h2⟩, h3⟩ => ⟨lc, b, h1, h2, h3⟩⟩
  cases hp : partitionConsts (inertRoleMap env) (Ix.ClaimContext.nativeEvalAxiomAddrs env)
      inert aside decoded [] [] with
  | mk rawCovered rawExcluded =>
    obtain ⟨_, hcov_mem, _⟩ := partitionConsts_spec (inertRoleMap env)
      (Ix.ClaimContext.nativeEvalAxiomAddrs env) inert aside decoded [] rawCovered [] rawExcluded hp
    simp only [List.not_mem_nil, false_or] at hcov_mem
    obtain ⟨lc0, hlc0⟩ := Option.isSome_iff_exists.mp
      (Std.HashMap.mem_iff_isSome_getElem?.mp ha0_mem)
    obtain ⟨c0, hc0⟩ := hdec_all a0 lc0 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlc0)
    have hget0 : env.getConst? a0 = some c0 := by
      simp [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?, hlc0, hc0]
    have hcls0 := (classifyConst_none_iff env inert aside haside hget0).mpr ⟨ha0_in, ha0_ni⟩
    have ha0_raw : (a0, c0.ownerAt a0) ∈ rawCovered :=
      (hcov_mem _).mpr ⟨c0, (hdec_mem _).mpr ⟨lc0,
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlc0, hc0⟩, rfl, hcls0⟩
    have hcov_ne : sortDedupList (rawCovered.map Prod.fst) ≠ [] := by
      intro hn
      have := (mem_sortDedupList (rawCovered.map Prod.fst) a0).mpr
        (List.mem_map.mpr ⟨(a0, c0.ownerAt a0), ha0_raw, rfl⟩)
      rw [hn] at this; cases this
    have hemptyF : (sortDedupList (rawCovered.map Prod.fst)).isEmpty = false := by
      cases hc : sortDedupList (rawCovered.map Prod.fst) with
      | nil => exact absurd hc hcov_ne
      | cons _ _ => rfl
    dsimp only
    simp only [hemptyF, Bool.false_eq_true, ↓reduceIte]
    cases manifest? with
    | none =>
      obtain ⟨t, ht⟩ := reduceTrees_exists_some
        ((sortDedupList (rawCovered.map Prod.fst)).map .leaf)
        (fun hn => hcov_ne (List.map_eq_nil_iff.mp hn))
      have hc : canonicalTreeOfSorted (sortDedupList (rawCovered.map Prod.fst)) = some t := ht
      dsimp only
      rw [hc]
      exact ⟨_, rfl⟩
    | some view =>
      obtain ⟨m, hbm, hvm, hmcov⟩ := hman view rfl
      have hmb := buildBlockIndex_bounds hbm
      obtain ⟨_, hmem_agg⟩ := validateAggTree_spec hvm
      obtain ⟨ownedRaw, hoa⟩ := assignCoveredToShards_exists_ok m rawCovered
        (Array.replicate view.shards.size []) fun a o hao => by
          obtain ⟨c, hac, hown, hcls⟩ := (hcov_mem (a, o)).mp hao
          obtain ⟨lc, hlc, hget⟩ := (hdec_mem (a, c)).mp hac
          have hgc : env.getConst? a = some c := by
            simp [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?,
              Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hlc, hget]
          obtain ⟨hout, hin⟩ := (classifyConst_none_iff env inert aside haside hgc).mp hcls
          obtain ⟨k, hk⟩ := hmcov a c hgc hout hin
          rw [hown] at hk; rw [hk]; rfl
      obtain ⟨hsz, hcov_s, hmem_raw⟩ := assignCoveredToShards_spec m rawCovered
        (Array.replicate view.shards.size []) ownedRaw (by simpa using hmb) hoa
      let owned := ownedRaw.map sortDedupList
      have howned_get : ∀ s, owned.getD s [] = sortDedupList (ownedRaw.getD s []) := by
        intro s
        by_cases hs : s < ownedRaw.size
        · simp [owned, Array.getD, hs]
        · have hnil : sortDedupList [] = [] := (sortDedupList_eq_nil_iff []).mpr rfl
          simp [owned, Array.getD, hs, hnil]
      obtain ⟨k0, hk0, hmk0⟩ := hcov_s a0 (c0.ownerAt a0) ha0_raw
      simp only [Array.size_replicate] at hk0
      have ha0_own : a0 ∈ owned.getD k0 [] := by
        rw [howned_get, mem_sortDedupList, hmem_raw k0 (by simpa using hk0) a0]
        exact .inr ⟨c0.ownerAt a0, ha0_raw, hmk0⟩
      have hk0_keep : !(owned.getD k0 []).isEmpty = true := by
        cases he : owned.getD k0 [] with
        | nil => rw [he] at ha0_own; cases ha0_own
        | cons _ _ => rfl
      cases hpr : pruneAggTree (fun s => !(owned.getD s []).isEmpty) view.aggregationTree with
      | none =>
        have hflt := (pruneAggTree_leaves _ _).2 hpr
        have hm : k0 ∈ (aggTreeLeaves view.aggregationTree).filter
            (fun s => !(owned.getD s []).isEmpty) :=
          List.mem_filter.mpr ⟨(hmem_agg k0).mpr hk0, by simpa using hk0_keep⟩
        rw [hflt] at hm; cases hm
      | some pruned =>
        have hpr_ne : ∀ s ∈ aggTreeLeaves pruned, owned.getD s [] ≠ [] := by
          intro s hs hnil
          rw [(pruneAggTree_leaves _ _).1 pruned hpr, List.mem_filter] at hs
          rw [hnil] at hs; simp at hs
        obtain ⟨tree, _, hres, _⟩ := foldAggTree_exists_ok owned structuralAbove pruned hpr_ne
        have hbt : buildManifestTree view structuralAbove rawCovered = .ok tree := by
          unfold buildManifestTree
          dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          rw [hbm]; dsimp only
          rw [hvm]; dsimp only
          rw [hoa]; dsimp only
          dsimp only [owned] at hpr hres ⊢
          rw [hpr]; dsimp only; rw [hres]
        dsimp only
        rw [hbt]
        exact ⟨_, rfl⟩

private theorem sampleAddr_cmp_lt {a b : UInt8} (h : a < b) :
    cmpAddr (sampleAddr a) (sampleAddr b) = .lt := by
  unfold cmpAddr cmpBytesAt sampleAddr
  have h0 : 0 < (ByteArray.mk (Array.replicate 32 a)).size := by
    change 0 < (Array.replicate 32 a).size; simp
  have h1 : 0 < (ByteArray.mk (Array.replicate 32 b)).size := by
    change 0 < (Array.replicate 32 b).size; simp
  simp [h0, h1, h]

private theorem sampleAddr_ne {a b : UInt8} (h : a < b) : sampleAddr a ≠ sampleAddr b :=
  cmpAddr_ne_of_lt (sampleAddr_cmp_lt h)

private theorem canonicalRoot_singleton (a : Address) :
    canonicalRoot #[a] = some (Ix.Merkle.leafHash a) := by
  unfold canonicalRoot
  rw [show #[a] = [a].toArray from rfl, canonicalTree_of_sorted_eq (by simp)]
  simp [canonicalTreeOfSorted, reduceTrees, treeRoot]

private theorem canonicalRoot_pair {a b : Address} (h : cmpAddr a b = .lt) :
    canonicalRoot #[a, b] = some (Ix.Merkle.nodeHash (Ix.Merkle.leafHash a) (Ix.Merkle.leafHash b)) := by
  unfold canonicalRoot
  rw [show #[a, b] = [a, b].toArray from rfl, canonicalTree_of_sorted_eq (by simp [h])]
  simp [canonicalTreeOfSorted, reduceTrees, pairTrees, pairTreesAux, treeRoot]

private theorem lookup_cons_eq (a k : Address) (v : Ixon.Constant)
    (rest : List (Address × Ixon.Constant)) :
    ((k, v) :: rest).lookup a = if a = k then some v else rest.lookup a := by
  by_cases h : a = k
  · subst h; simp [List.lookup]
  · simp [List.lookup, beq_false_of_ne h, h]

private theorem safety_outside_facts :
    (Ix.DefinitionSafety.safe != .safe) = false ∧
    (Ix.DefinitionSafety.unsaf != .safe) = true ∧
    (Ix.DefinitionSafety.part != .safe) = true ∧
    (Ix.DefinitionSafety.safe == .unsaf) = false ∧
    (Ix.DefinitionSafety.unsaf == .unsaf) = true ∧
    (Ix.DefinitionSafety.part == .unsaf) = false := by
  decide

private theorem sampleEnv_getConst?_aux :
    ∀ (entries : List (Address × Ixon.Constant)) (m : Std.HashMap Address Ixon.LazyConstant),
      (∀ a, ((entries.map fun (a, c) => (a, sampleLazy c)).foldl
        (fun acc p => acc.insert p.1 p.2) m)[a]? =
        match entries.reverse.lookup a with
        | some c => some (sampleLazy c)
        | none => m[a]?)
  | [], m => fun _ => rfl
  | (k, v) :: rest, m => by
    intro a
    rw [List.map_cons, List.foldl_cons, sampleEnv_getConst?_aux rest, List.reverse_cons,
      List.lookup_append]
    cases rest.reverse.lookup a with
    | some c => rfl
    | none =>
      rw [lookup_cons_eq]
      simp only [List.lookup_nil, Std.HashMap.getElem?_insert]
      by_cases hke : a = k
      · subst hke; simp
      · simp [hke, Ne.symm hke]

private theorem sampleEnv_spec (entries : List (Address × Ixon.Constant)) :
    (∀ a, (sampleEnv entries).getConst? a = entries.reverse.lookup a) ∧
    (∀ a, a ∈ (sampleEnv entries).consts ↔ (entries.reverse.lookup a).isSome = true) ∧
    (∀ a lc, (a, lc) ∈ (sampleEnv entries).consts.toList →
      ∃ c, lc.getWithin? Ixon.loadMaxDepth = some c) := by
  have hm : ∀ a, (sampleEnv entries).consts[a]? = (entries.reverse.lookup a).map sampleLazy := by
    intro a
    have h := sampleEnv_getConst?_aux entries {} a
    change (sampleEnv entries).consts[a]? = _ at h
    rw [h]
    cases entries.reverse.lookup a with
    | some c => rfl
    | none => simp
  refine ⟨fun a => ?_, fun a => ?_, fun a lc hlc => ?_⟩
  · simp only [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?, hm a]
    cases entries.reverse.lookup a <;> rfl
  · rw [Std.HashMap.mem_iff_isSome_getElem?, hm a]
    cases entries.reverse.lookup a <;> rfl
  · have hg := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hlc
    rw [hm a] at hg
    cases hl : entries.reverse.lookup a with
    | none => rw [hl] at hg; cases hg
    | some c =>
      rw [hl] at hg
      cases Option.some.inj hg
      exact ⟨c, by simp [Ixon.LazyConstant.getWithin?, Ixon.LazyConstant.withinDepth,
        Ixon.LazyConstant.get?, sampleLazy]⟩

private theorem sampleEnv_getConst?_two (a₁ a₂ : Address) (c₁ c₂ : Ixon.Constant) :
    let env := sampleEnv [(a₁, c₁), (a₂, c₂)]
    (∀ a, env.getConst? a = if a = a₂ then some c₂ else if a = a₁ then some c₁ else none) ∧
    (∀ a lc, (a, lc) ∈ env.consts.toList → ∃ c, lc.getWithin? Ixon.loadMaxDepth = some c) := by
  obtain ⟨hg, _, hp⟩ := sampleEnv_spec [(a₁, c₁), (a₂, c₂)]
  refine ⟨fun a => ?_, hp⟩
  rw [hg a]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.lookup]
  by_cases h2 : a = a₂
  · subst h2; simp
  · have h2b : (a == a₂) = false := beq_false_of_ne h2
    by_cases h1 : a = a₁
    · subst h1; simp [h2, h2b]
    · simp [h2, h2b, h1, beq_false_of_ne h1]

private theorem excluded_eq_of_mem_iff {xs ys : List (Address × ExclReason)}
    (hx : xs.Pairwise (fun x y => cmpAddr x.1 y.1 = .lt))
    (hy : ys.Pairwise (fun x y => cmpAddr x.1 y.1 = .lt))
    (hmem : ∀ p, p ∈ xs ↔ p ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => cases (hmem y).mpr List.mem_cons_self
  | cons x xs ih =>
    cases ys with
    | nil => cases (hmem x).mp List.mem_cons_self
    | cons y ys =>
      have ⟨hx1, hx2⟩ := List.pairwise_cons.mp hx
      have ⟨hy1, hy2⟩ := List.pairwise_cons.mp hy
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with rfl | hxin
        · rfl
        · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with rfl | hyin
          · rfl
          · exact absurd rfl (cmpAddr_ne_of_lt (cmpAddr_lt_trans (hy1 x hxin) (hx1 y hyin)))
      subst hxy
      congr 1
      apply ih hx2 hy2
      intro p
      constructor
      · intro hp
        have hne : x.1 ≠ p.1 := cmpAddr_ne_of_lt (hx1 p hp)
        rcases List.mem_cons.mp ((hmem p).mp (List.mem_cons_of_mem x hp)) with rfl | hp'
        · exact absurd rfl hne
        · exact hp'
      · intro hp
        have hne : x.1 ≠ p.1 := cmpAddr_ne_of_lt (hy1 p hp)
        rcases List.mem_cons.mp ((hmem p).mpr (List.mem_cons_of_mem x hp)) with rfl | hp'
        · exact absurd rfl hne
        · exact hp'

/-- **Non-vacuity witness (`coverage`, canonical mode).** On a two-constant
environment containing one safe covered definition and one unsafe excluded
definition, `coverage` returns `.ok` with the expected partition, summary, and
canonical Merkle root, and `coverageMatchesRoot` accepts it. -/
theorem coverage_nonvacuous :
    ∃ env rep,
      coverage env none 0 = .ok rep ∧
      rep.covered = #[sampleAddr 1] ∧
      rep.excluded = #[(sampleAddr 2, .unsafeConst)] ∧
      rep.root = Ix.Merkle.leafHash (sampleAddr 1) ∧
      coverageMatchesRoot rep (Ix.Merkle.leafHash (sampleAddr 1)) = true ∧
      canonicalRoot rep.covered = some rep.root ∧
      rep.summary.totalConsts = 2 ∧
      rep.summary.coveredCount = 1 ∧
      rep.summary.excludedCount = 1 ∧
      rep.summary.unsafeCount = 1 := by
  let a1 := sampleAddr 1
  let a2 := sampleAddr 2
  have h12 : a1 ≠ a2 := sampleAddr_ne (by decide)
  let env := sampleEnv [(a1, sampleSafeDef), (a2, sampleUnsafeDef)]
  have ⟨hget0, hparse⟩ := sampleEnv_getConst?_two a1 a2 sampleSafeDef sampleUnsafeDef
  have hget : ∀ a, env.getConst? a =
      if a = a2 then some sampleUnsafeDef else if a = a1 then some sampleSafeDef else none := hget0
  have hout1 : env.outsideLogicAt a1 = false := by
    simp [Ixon.Env.outsideLogicAt, hget a1, h12, sampleSafeDef, Ixon.Constant.outsideLogic,
      Ixon.Definition.outsideLogic, Ixon.Constant.ownerAt, safety_outside_facts]
  have hout2 : env.outsideLogicAt a2 = true := by
    simp [Ixon.Env.outsideLogicAt, hget a2, sampleUnsafeDef, Ixon.Constant.outsideLogic,
      Ixon.Definition.outsideLogic, safety_outside_facts]
  have hmem1 : a1 ∈ env.consts := by
    rw [Std.HashMap.mem_iff_isSome_getElem?]
    have := hget a1
    simp only [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?, h12, ↓reduceIte] at this
    cases hg : env.consts[a1]? <;> simp [hg] at this ⊢
  have hin_empty : IxVM.ClaimHarness.inertUsers env = {} := sample_inertUsers_empty _
  obtain ⟨rep, hcov⟩ := coverageWithInert_exists_ok env {} none 0 hparse a1 hmem1 hout1
    (by simp) (fun _ h => by cases h)
  have hcov' : coverage env none 0 = .ok rep := by unfold coverage; rwa [hin_empty]
  obtain ⟨hmem_all, hdisj, hcov_pw, _, hexcl_pw, _, hexcl_val, hclaim⟩ := coverage_partition hcov'
  obtain ⟨_, hcan_root, _⟩ := coverage_root_canonical hcov'
  obtain ⟨htot, hcc, hec, hsum_sz, _, _⟩ := coverage_summary hcov'
  have hcov_eq : rep.covered = #[a1] := by
    apply Array.toList_inj.mp
    apply pairwise_lt_eq_of_mem_iff hcov_pw (by simp)
    intro a
    rw [hclaim a, IxVM.ClaimHarness.claimableConsts, mem_claimableConstsWithInert_iff, hin_empty]
    simp only [Std.HashSet.contains_empty, List.mem_singleton, and_true]
    constructor
    · rintro ⟨hm, ho⟩
      by_cases h2 : a = a2
      · subst h2; rw [hout2] at ho; cases ho
      · by_cases h1 : a = a1
        · exact h1
        · exfalso
          obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hm)
          obtain ⟨c, hc⟩ := hparse a lc (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlc)
          have := hget a
          simp [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?, hlc,
            lazyGetWithin_eq_some_imp_get hc, h1, h2] at this
    · rintro rfl; exact ⟨hmem1, hout1⟩
  have hroot_eq : rep.root = Ix.Merkle.leafHash a1 := by
    rw [hcov_eq, canonicalRoot_singleton] at hcan_root
    exact (Option.some.inj hcan_root).symm
  have hmem2 : a2 ∈ env.consts := by
    rw [Std.HashMap.mem_iff_isSome_getElem?]
    have := hget a2
    simp only [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?, ↓reduceIte] at this
    cases hg : env.consts[a2]? <;> simp [hg] at this ⊢
  have hexcl_eq : rep.excluded = #[(a2, .unsafeConst)] := by
    apply Array.toList_inj.mp
    apply excluded_eq_of_mem_iff hexcl_pw (by simp)
    intro ⟨a, why⟩
    simp only [List.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hp
      have ha_mem : a ∈ env.consts := (hmem_all a).mpr (.inr ⟨why, hp⟩)
      have ha_ncov : a ≠ a1 := by
        rintro rfl; exact hdisj a1 why (by simp [hcov_eq]) hp
      have ha2 : a = a2 := by
        by_cases h2 : a = a2
        · exact h2
        · exfalso
          obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp ha_mem)
          obtain ⟨c, hc⟩ := hparse a lc (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlc)
          have := hget a
          simp [Ixon.Env.getConst?, Std.HashMap.get?_eq_getElem?, hlc,
            lazyGetWithin_eq_some_imp_get hc, ha_ncov, h2] at this
      subst ha2
      have hv := hexcl_val a2 why hp
      unfold ExclReason.Valid ExclReason.isValid at hv
      rw [hget a2, (ite_eq_left_iff.mpr fun h => absurd rfl h), hin_empty] at hv
      cases why <;>
        simp [sampleUnsafeDef, isUnsafeConst, isUnsafeDefn, Ixon.Constant.outsideLogic,
          Ixon.Definition.outsideLogic, safety_outside_facts] at hv
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rcases (hmem_all a2).mp hmem2 with hc | ⟨why, hwhy⟩
      · rw [hcov_eq] at hc; simp [h12.symm] at hc
      · have hv := hexcl_val a2 why hwhy
        unfold ExclReason.Valid ExclReason.isValid at hv
        rw [hget a2, (ite_eq_left_iff.mpr fun h => absurd rfl h), hin_empty] at hv
        cases why <;>
          simp [sampleUnsafeDef, isUnsafeConst, isUnsafeDefn, Ixon.Constant.outsideLogic,
            Ixon.Definition.outsideLogic, safety_outside_facts] at hv
        exact hwhy
  have hunsafe : rep.summary.unsafeCount = 1 := by
    have hcov2 := hcov
    unfold coverageWithInert at hcov2
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hcov2
    cases hd : decodeAndCollectOutside env.consts.toList [] {} with
    | error _ => rw [hd] at hcov2; cases hcov2
    | ok dr =>
      rw [hd] at hcov2; dsimp only at hcov2
      cases hp : partitionConsts (inertRoleMap env) (Ix.ClaimContext.nativeEvalAxiomAddrs env)
          {} dr.2 dr.1 [] [] with
      | mk rc re =>
        rw [hp] at hcov2; dsimp only at hcov2
        split at hcov2
        · cases hcov2
        · cases ht : canonicalTreeOfSorted (sortDedupList (rc.map Prod.fst)) with
          | none => rw [ht] at hcov2; cases hcov2
          | some t0 =>
            rw [ht] at hcov2; dsimp only at hcov2
            have hre := Except.ok.inj hcov2
            rw [← hre] at hexcl_eq ⊢
            dsimp only at hexcl_eq ⊢
            have hlist : sortEntriesByAddr re = [(a2, .unsafeConst)] := by
              have hc := congrArg Array.toList hexcl_eq
              simpa using hc
            rw [hlist]
            rfl
  refine ⟨env, rep, hcov', hcov_eq, hexcl_eq, hroot_eq,
    (coverage_matches_root_canonical_iff hcov').mpr (by rw [← hroot_eq]; exact hcan_root),
    hcan_root, ?_, ?_, ?_, hunsafe⟩
  · rw [htot, ← hsum_sz, hcov_eq, hexcl_eq]; rfl
  · rw [hcc, hcov_eq]; rfl
  · rw [hec, hexcl_eq]; rfl

/-- **Non-vacuity witness (`coverage`, manifest structural vs. flat mode).** On
a three-constant environment with two covered definitions (`sampleAddr 1` in
shard 1, `sampleAddr 2` in shard 0) and one partial excluded definition,
`structuralAbove = 0` yields the structural root-of-roots preserving shard order,
while `structuralAbove = 2` yields the sorted canonical root. -/
theorem coverage_nonvacuous_manifest :
    ∃ env view repStruct repFlat,
      coverage env (some view) 0 = .ok repStruct ∧
      coverage env (some view) 2 = .ok repFlat ∧
      repStruct.covered = #[sampleAddr 1, sampleAddr 2] ∧
      repStruct.excluded = #[(sampleAddr 3, .partialConst)] ∧
      repStruct.root = Ix.Merkle.nodeHash
        (Ix.Merkle.leafHash (sampleAddr 2)) (Ix.Merkle.leafHash (sampleAddr 1)) ∧
      repFlat.root = Ix.Merkle.nodeHash
        (Ix.Merkle.leafHash (sampleAddr 1)) (Ix.Merkle.leafHash (sampleAddr 2)) ∧
      canonicalRoot repFlat.covered = some repFlat.root := by
  let a1 := sampleAddr 1
  let a2 := sampleAddr 2
  let a3 := sampleAddr 3
  have h12 : cmpAddr a1 a2 = .lt := sampleAddr_cmp_lt (by decide)
  have h23 : cmpAddr a2 a3 = .lt := sampleAddr_cmp_lt (by decide)
  have h13 : cmpAddr a1 a3 = .lt := cmpAddr_lt_trans h12 h23
  have hne12 : a1 ≠ a2 := cmpAddr_ne_of_lt h12
  have hne23 : a2 ≠ a3 := cmpAddr_ne_of_lt h23
  have hne13 : a1 ≠ a3 := cmpAddr_ne_of_lt h13
  let env := sampleEnv [(a1, sampleSafeDef), (a2, sampleSafeDef), (a3, samplePartialDef)]
  have ⟨hget, hmem_env, hparse⟩ := sampleEnv_spec
    [(a1, sampleSafeDef), (a2, sampleSafeDef), (a3, samplePartialDef)]
  have hget' : ∀ a, env.getConst? a =
      if a = a3 then some samplePartialDef
      else if a = a2 then some sampleSafeDef
      else if a = a1 then some sampleSafeDef else none := by
    intro a
    rw [hget a]
    simp [lookup_cons_eq]
  have hout1 : env.outsideLogicAt a1 = false := by
    simp [Ixon.Env.outsideLogicAt, hget' a1, hne12, hne13, sampleSafeDef,
      Ixon.Constant.outsideLogic, Ixon.Definition.outsideLogic, Ixon.Constant.ownerAt,
      safety_outside_facts]
  have hout2 : env.outsideLogicAt a2 = false := by
    simp [Ixon.Env.outsideLogicAt, hget' a2, hne23, sampleSafeDef,
      Ixon.Constant.outsideLogic, Ixon.Definition.outsideLogic, Ixon.Constant.ownerAt,
      safety_outside_facts]
  have hout3 : env.outsideLogicAt a3 = true := by
    simp [Ixon.Env.outsideLogicAt, hget' a3, samplePartialDef,
      Ixon.Constant.outsideLogic, Ixon.Definition.outsideLogic, safety_outside_facts]
  have hmem1 : a1 ∈ env.consts := by
    rw [hmem_env a1]
    have := hget' a1; rw [hget a1] at this; simp [hne12, hne13] at this; simp [this]
  have hmem2 : a2 ∈ env.consts := by
    rw [hmem_env a2]
    have := hget' a2; rw [hget a2] at this; simp [hne23] at this; simp [this]
  have hmem3 : a3 ∈ env.consts := by
    rw [hmem_env a3]
    have := hget' a3; rw [hget a3] at this; simp at this ⊢
  let view : Ix.Shard.IxesManifestView :=
    { shards := #[#[a2], #[a1]]
      shardIds := #[0, 1]
      aggregationTree := .node (.leaf 0) (.leaf 1)
      measuredPeakBytes := #[0, 0]
      measuredRecordBytes := #[0, 0] }
  let m : Std.HashMap Address Nat := (({} : Std.HashMap Address Nat).insert a2 0).insert a1 1
  have hm_a1 : m[a1]? = some 1 := by simp [m]
  have hm_a2 : m[a2]? = some 0 := by
    simp only [m, Std.HashMap.getElem?_insert, beq_iff_eq, hne12, ↓reduceIte]
  have hbm : buildBlockIndex view.shards = .ok m := by
    have hs0 : insertShardBlocks 0 [a2] {} = .ok (({} : Std.HashMap Address Nat).insert a2 0) := by
      simp [insertShardBlocks, Std.HashMap.get?_eq_getElem?]
    have hs1 : insertShardBlocks 1 [a1] (({} : Std.HashMap Address Nat).insert a2 0) = .ok m := by
      simp [insertShardBlocks, Std.HashMap.get?_eq_getElem?, beq_iff_eq, hne12.symm, m]
    have hstep2 : buildBlockIndexAux #[#[a2], #[a1]] 2 m = .ok m := by
      rw [buildBlockIndexAux]; simp
    have hstep1 : buildBlockIndexAux #[#[a2], #[a1]] 1
        (({} : Std.HashMap Address Nat).insert a2 0) = .ok m := by
      rw [buildBlockIndexAux]
      have h1 : (1 : Nat) < (#[#[a2], #[a1]] : Array (Array Address)).size := by decide
      simp only [h1, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_succ,
        List.getElem_cons_zero, List.toList_toArray]
      rw [hs1]; exact hstep2
    unfold buildBlockIndex
    change buildBlockIndexAux #[#[a2], #[a1]] 0 {} = .ok m
    rw [buildBlockIndexAux]
    have h0 : (0 : Nat) < (#[#[a2], #[a1]] : Array (Array Address)).size := by decide
    simp only [h0, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero, List.toList_toArray]
    rw [hs0]; exact hstep1
  have hvm : validateAggTree view.aggregationTree view.shards.size = .ok () := by
    simp [validateAggTree, view, aggTreeLeaves, aggTreeLeavesAux, checkAggLeaves,
      checkAllShardsSeen, bind, Except.bind, pure, Except.pure, Std.HashSet.contains_insert]
  have hman : ∀ v, some view = some v →
      ∃ bm, buildBlockIndex v.shards = .ok bm ∧
        validateAggTree v.aggregationTree v.shards.size = .ok () ∧
        ∀ a c, env.getConst? a = some c →
          env.outsideLogicAt a = false → ({} : Std.HashSet Address).contains a = false →
          ∃ k, bm.get? (c.ownerAt a) = some k := by
    intro v hveq
    cases Option.some.inj hveq
    refine ⟨m, hbm, hvm, fun a c hgc ho _ => ?_⟩
    rw [hget' a] at hgc
    by_cases h3 : a = a3
    · subst h3; rw [hout3] at ho; cases ho
    · by_cases h2 : a = a2
      · subst h2; simp [h3] at hgc; subst hgc
        exact ⟨0, by rw [sampleSafeDef, Ixon.Constant.ownerAt, Std.HashMap.get?_eq_getElem?]; exact hm_a2⟩
      · by_cases h1 : a = a1
        · subst h1; simp [h3, h2] at hgc; subst hgc
          exact ⟨1, by rw [sampleSafeDef, Ixon.Constant.ownerAt, Std.HashMap.get?_eq_getElem?]; exact hm_a1⟩
        · simp [h3, h2, h1] at hgc
  have hin_empty : IxVM.ClaimHarness.inertUsers env = {} := sample_inertUsers_empty _
  obtain ⟨repStruct, hs0⟩ := coverageWithInert_exists_ok env {} (some view) 0 hparse a1 hmem1 hout1
    (by simp) hman
  obtain ⟨repFlat, hf0⟩ := coverageWithInert_exists_ok env {} (some view) 2 hparse a1 hmem1 hout1
    (by simp) hman
  have hs : coverage env (some view) 0 = .ok repStruct := by unfold coverage; rwa [hin_empty]
  have hf : coverage env (some view) 2 = .ok repFlat := by unfold coverage; rwa [hin_empty]
  have hcov_char : ∀ (k : Nat) (rep : CoverageReport), coverage env (some view) k = .ok rep →
      rep.covered = #[a1, a2] := by
    intro k rep hr
    obtain ⟨_, _, hpw, _, _, _, _, hclaim⟩ := coverage_partition hr
    apply Array.toList_inj.mp
    apply pairwise_lt_eq_of_mem_iff hpw (by simp [h12])
    intro a
    rw [hclaim a, IxVM.ClaimHarness.claimableConsts, mem_claimableConstsWithInert_iff, hin_empty]
    simp only [Std.HashSet.contains_empty, and_true, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hm, ho⟩
      rw [hmem_env a, ← hget a, hget' a] at hm
      by_cases h3 : a = a3
      · subst h3; rw [hout3] at ho; cases ho
      · by_cases h2 : a = a2
        · exact .inr h2
        · by_cases h1 : a = a1
          · exact .inl h1
          · simp [h3, h2, h1] at hm
    · rintro (rfl | rfl)
      · exact ⟨hmem1, hout1⟩
      · exact ⟨hmem2, hout2⟩
  have hcovS : repStruct.covered = #[a1, a2] := hcov_char 0 repStruct hs
  have hcovF : repFlat.covered = #[a1, a2] := hcov_char 2 repFlat hf
  obtain ⟨hmem_all, hdisj, _, _, hexcl_pw, _, hexcl_val, _⟩ := coverage_partition hs
  have hexclS : repStruct.excluded = #[(a3, .partialConst)] := by
    apply Array.toList_inj.mp
    apply excluded_eq_of_mem_iff hexcl_pw (by simp)
    intro ⟨a, why⟩
    simp only [List.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hp
      have hm := (hmem_all a).mpr (.inr ⟨why, hp⟩)
      rw [hmem_env a, ← hget a, hget' a] at hm
      have hna1 : a ≠ a1 := by rintro rfl; exact hdisj a1 why (by simp [hcovS]) hp
      have hna2 : a ≠ a2 := by rintro rfl; exact hdisj a2 why (by simp [hcovS]) hp
      have ha3 : a = a3 := by
        by_cases h3 : a = a3
        · exact h3
        · simp [h3, hna1, hna2] at hm
      subst ha3
      have hv := hexcl_val a3 why hp
      unfold ExclReason.Valid ExclReason.isValid at hv
      rw [hget' a3, (ite_eq_left_iff.mpr fun h => absurd rfl h), hin_empty] at hv
      cases why <;>
        simp [samplePartialDef, isUnsafeConst, isUnsafeDefn, Ixon.Constant.outsideLogic,
          Ixon.Definition.outsideLogic, safety_outside_facts] at hv
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rcases (hmem_all a3).mp hmem3 with hc | ⟨why, hwhy⟩
      · rw [hcovS] at hc; simp [hne13.symm, hne23.symm] at hc
      · have hv := hexcl_val a3 why hwhy
        unfold ExclReason.Valid ExclReason.isValid at hv
        rw [hget' a3, (ite_eq_left_iff.mpr fun h => absurd rfl h), hin_empty] at hv
        cases why <;>
          simp [samplePartialDef, isUnsafeConst, isUnsafeDefn, Ixon.Constant.outsideLogic,
            Ixon.Definition.outsideLogic, safety_outside_facts] at hv
        exact hwhy
  have hsd_sing : ∀ x : Address, sortDedupList [x] = [x] :=
    fun x => sortDedupList_eq_self (by simp)
  have hsd_pair : sortDedupList [a2, a1] = [a1, a2] :=
    sortDedupList_eq_of_mem_iff (xs := [a2, a1]) (ys := [a1, a2])
      (fun x => by simp [or_comm]) |>.trans (sortDedupList_eq_self (by simp [h12]))
  have hbuild_k : ∀ k : Nat, subjectTreeFor env (some view) k #[a1, a2] =
      .ok (if 2 > k then .node (.leaf a2) (.leaf a1) else .node (.leaf a1) (.leaf a2)) := by
    intro k
    have hass : assignCoveredToShards m [(a1, a1), (a2, a2)] (Array.replicate 2 []) =
        .ok #[[a2], [a1]] := by
      simp only [assignCoveredToShards, Std.HashMap.get?_eq_getElem?, hm_a1, hm_a2]
      congr 1
      apply Array.ext
      · simp
      · intro i hi1 _
        simp only [Array.size_modify, Array.size_replicate] at hi1
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl <;> simp [Array.getElem_modify]
    have hmap : (#[[a2], [a1]] : Array (List Address)).map sortDedupList = #[[a2], [a1]] := by
      simp [hsd_sing]
    have hl0 : foldAggTree #[[a2], [a1]] k (.leaf 0) = .ok (.leaf a2, 1) := by
      simp [foldAggTree, Array.getD, canonicalTreeOfSorted, reduceTrees]
    have hl1 : foldAggTree #[[a2], [a1]] k (.leaf 1) = .ok (.leaf a1, 1) := by
      simp [foldAggTree, Array.getD, canonicalTreeOfSorted, reduceTrees]
    have hfl : foldAggTree #[[a2], [a1]] k (.node (.leaf 0) (.leaf 1)) =
        .ok (if 2 > k then .node (.leaf a2) (.leaf a1) else .node (.leaf a1) (.leaf a2), 2) := by
      unfold foldAggTree
      simp only [bind, Except.bind, pure, Except.pure, hl0, hl1]
      by_cases hgt : 2 > k
      · simp [hgt]
      · simp only [hgt, ↓reduceIte, canonicalTreeOfSorted, treeLeaves_leaf, List.singleton_append,
          hsd_pair, List.map_cons, List.map_nil, reduceTrees, pairTrees, pairTreesAux,
          List.reverse_cons, List.reverse_nil, List.nil_append]
    unfold subjectTreeFor buildManifestTree
    simp only [Array.isEmpty, List.size_toArray, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, hget' a1, hget' a2,
      hne12, hne13, hne23, ↓reduceIte, sampleSafeDef, Ixon.Constant.ownerAt,
      bind, Except.bind, pure, Except.pure, hbm,
      show ¬ (decide (0 + 1 + 1 = 0) = true) from by decide,
      show view.shards.size = 2 from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hass]
    dsimp only
    rw [hmap]
    dsimp only [view]
    have hvm2 : validateAggTree ((Ix.Shard.AggregationTree.leaf 0).node (.leaf 1)) 2 = .ok () := hvm
    rw [hvm2]
    dsimp only
    have hpr : pruneAggTree (fun s => !(#[[a2], [a1]].getD s []).isEmpty)
        ((Ix.Shard.AggregationTree.leaf 0).node (.leaf 1)) =
        some ((Ix.Shard.AggregationTree.leaf 0).node (.leaf 1)) := by
      simp [pruneAggTree, Array.getD]
    rw [hpr]
    dsimp only
    rw [hfl]
  obtain ⟨hsubjS, hrtS, _⟩ := coverage_root hs
  obtain ⟨hsubjF, hrtF, _⟩ := coverage_root hf
  rw [hcovS, hbuild_k 0] at hsubjS
  rw [hcovF, hbuild_k 2] at hsubjF
  have htS : repStruct.tree = .node (.leaf a2) (.leaf a1) := (Except.ok.inj hsubjS).symm
  have htF : repFlat.tree = .node (.leaf a1) (.leaf a2) := (Except.ok.inj hsubjF).symm
  have hrootS : repStruct.root = Ix.Merkle.nodeHash (Ix.Merkle.leafHash a2) (Ix.Merkle.leafHash a1) := by
    rw [hrtS, htS]; rfl
  have hrootF : repFlat.root = Ix.Merkle.nodeHash (Ix.Merkle.leafHash a1) (Ix.Merkle.leafHash a2) := by
    rw [hrtF, htF]; rfl
  exact ⟨env, view, repStruct, repFlat, hs, hf, hcovS, hexclS, hrootS, hrootF,
    by rw [hcovF, hrootF, canonicalRoot_pair h12]⟩

/-- **Non-vacuity witness (`coverageWithInert`, outside-logic projection & inert
exclusion).** Exercises `.unsafeConst`, `.outsideLogicBlock`, and `.inertTransitive`
simultaneously alongside one covered constant. -/
theorem coverageWithInert_nonvacuous_inert :
    ∃ env inert rep,
      coverageWithInert env inert none 0 = .ok rep ∧
      rep.covered = #[sampleAddr 1] ∧
      rep.excluded =
        #[(sampleAddr 2, .unsafeConst),
          (sampleAddr 3, .outsideLogicBlock (sampleAddr 2)),
          (sampleAddr 4, .inertTransitive)] ∧
      rep.summary.totalConsts = 4 ∧
      rep.summary.coveredCount = 1 ∧
      rep.summary.excludedCount = 3 := by
  let a1 := sampleAddr 1
  let a2 := sampleAddr 2
  let a3 := sampleAddr 3
  let a4 := sampleAddr 4
  have h12 : cmpAddr a1 a2 = .lt := sampleAddr_cmp_lt (by decide)
  have h23 : cmpAddr a2 a3 = .lt := sampleAddr_cmp_lt (by decide)
  have h34 : cmpAddr a3 a4 = .lt := sampleAddr_cmp_lt (by decide)
  have h13 : cmpAddr a1 a3 = .lt := cmpAddr_lt_trans h12 h23
  have h24 : cmpAddr a2 a4 = .lt := cmpAddr_lt_trans h23 h34
  have h14 : cmpAddr a1 a4 = .lt := cmpAddr_lt_trans h13 h34
  have hne12 := cmpAddr_ne_of_lt h12
  have hne13 := cmpAddr_ne_of_lt h13
  have hne14 := cmpAddr_ne_of_lt h14
  have hne23 := cmpAddr_ne_of_lt h23
  have hne24 := cmpAddr_ne_of_lt h24
  have hne34 := cmpAddr_ne_of_lt h34
  let env := sampleEnv
    [(a1, sampleSafeDef), (a2, sampleUnsafeDef), (a3, sampleProj a2), (a4, sampleSafeDef)]
  have ⟨hget, hmem_env, hparse⟩ := sampleEnv_spec
    [(a1, sampleSafeDef), (a2, sampleUnsafeDef), (a3, sampleProj a2), (a4, sampleSafeDef)]
  have hget' : ∀ a, env.getConst? a =
      if a = a4 then some sampleSafeDef
      else if a = a3 then some (sampleProj a2)
      else if a = a2 then some sampleUnsafeDef
      else if a = a1 then some sampleSafeDef else none := by
    intro a; rw [hget a]; simp [lookup_cons_eq]
  have hout1 : env.outsideLogicAt a1 = false := by
    simp [Ixon.Env.outsideLogicAt, hget' a1, hne12, hne13, hne14, sampleSafeDef,
      Ixon.Constant.outsideLogic, Ixon.Definition.outsideLogic, Ixon.Constant.ownerAt,
      safety_outside_facts]
  have hout2 : env.outsideLogicAt a2 = true := by
    simp [Ixon.Env.outsideLogicAt, hget' a2, hne23, hne24, sampleUnsafeDef,
      Ixon.Constant.outsideLogic, Ixon.Definition.outsideLogic, safety_outside_facts]
  have hout3 : env.outsideLogicAt a3 = true := by
    simp [Ixon.Env.outsideLogicAt, hget' a3, hne34, sampleProj, Ixon.Constant.outsideLogic,
      Ixon.Constant.ownerAt, hget' a2, hne23, hne24, sampleUnsafeDef,
      Ixon.Definition.outsideLogic, safety_outside_facts]
  let inert : Std.HashSet Address := ({} : Std.HashSet Address).insert a4
  have hin1 : inert.contains a1 = false := by
    simp [inert, Std.HashSet.contains_insert, hne14.symm]
  have hin2 : inert.contains a2 = false := by
    simp [inert, Std.HashSet.contains_insert, hne24.symm]
  have hin3 : inert.contains a3 = false := by
    simp [inert, Std.HashSet.contains_insert, hne34.symm]
  have hin4 : inert.contains a4 = true := by
    simp [inert, Std.HashSet.contains_insert]
  have hrb : Ix.Kernel.RoleTable.ofBytes ByteArray.empty = none := by decide
  have hirm : inertRoleMap env = {} := by simp [inertRoleMap, env, sampleEnv, hrb]
  have hnat : Ix.ClaimContext.nativeEvalAxiomAddrs env = {} := by
    unfold Ix.ClaimContext.nativeEvalAxiomAddrs Ix.ClaimContext.classifyNativeEvalAxioms
    simp [env, sampleEnv]
  have hmem_of : ∀ a, (env.getConst? a).isSome = true → a ∈ env.consts := by
    intro a h; rw [hmem_env a, ← hget a]; exact h
  have hmem1 : a1 ∈ env.consts := hmem_of a1 (by simp [hget' a1, hne12, hne13, hne14])
  have hmem2 : a2 ∈ env.consts := hmem_of a2 (by simp [hget' a2, hne23, hne24])
  have hmem3 : a3 ∈ env.consts := hmem_of a3 (by simp [hget' a3, hne34])
  have hmem4 : a4 ∈ env.consts := hmem_of a4 (by simp [hget' a4])
  obtain ⟨rep, hcov⟩ := coverageWithInert_exists_ok env inert none 0 hparse a1 hmem1 hout1 hin1
    (fun _ h => by cases h)
  obtain ⟨hmem_all, hdisj, hcov_pw, _, hexcl_pw, _, hexcl_val, hclaim⟩ :=
    coverageWithInert_partition hcov
  obtain ⟨htot, hcc, hec, hsum_sz, _, _⟩ := coverageWithInert_summary hcov
  have hcov_eq : rep.covered = #[a1] := by
    apply Array.toList_inj.mp
    apply pairwise_lt_eq_of_mem_iff hcov_pw (by simp)
    intro a
    rw [hclaim a, mem_claimableConstsWithInert_iff]
    simp only [List.mem_singleton]
    constructor
    · rintro ⟨hm, ho, hi⟩
      rw [hmem_env a, ← hget a, hget' a] at hm
      by_cases h4 : a = a4
      · subst h4; rw [hin4] at hi; cases hi
      · by_cases h3 : a = a3
        · subst h3; rw [hout3] at ho; cases ho
        · by_cases h2 : a = a2
          · subst h2; rw [hout2] at ho; cases ho
          · by_cases h1 : a = a1
            · exact h1
            · simp [h4, h3, h2, h1] at hm
    · rintro rfl; exact ⟨hmem1, hout1, hin1⟩
  have hwhy2 : ∀ (why : ExclReason), why.Valid env inert a2 → why = .unsafeConst := by
    intro why hv
    unfold ExclReason.Valid ExclReason.isValid at hv
    rw [hget' a2] at hv
    simp only [hne23, hne24, ↓reduceIte, hin2] at hv
    cases why <;>
      simp [sampleUnsafeDef, isUnsafeConst, isUnsafeDefn, Ixon.Constant.outsideLogic,
        Ixon.Definition.outsideLogic, safety_outside_facts] at hv ⊢
  have hwhy3 : ∀ (why : ExclReason), why.Valid env inert a3 → why = .outsideLogicBlock a2 := by
    intro why hv
    unfold ExclReason.Valid ExclReason.isValid at hv
    rw [hget' a3] at hv
    simp only [hne34, ↓reduceIte, hin3] at hv
    cases why <;>
      simp [sampleProj, isUnsafeConst, Ixon.Constant.outsideLogic, Ixon.Constant.ownerAt,
        beq_iff_eq] at hv ⊢
    exact hv.1.1.symm
  have hwhy4 : ∀ (why : ExclReason), why.Valid env inert a4 → why = .inertTransitive := by
    intro why hv
    unfold ExclReason.Valid ExclReason.isValid at hv
    rw [hget' a4, (ite_eq_left_iff.mpr fun h => absurd rfl h), hirm, hnat] at hv
    cases why with
    | outsideLogicBlock blk =>
      simp only [sampleSafeDef, Ixon.Constant.outsideLogic, Ixon.Constant.ownerAt,
        Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hv
      exact absurd hv.1.1.2.symm hv.1.2
    | _ =>
      simp [sampleSafeDef, isUnsafeConst, isUnsafeDefn, Ixon.Constant.outsideLogic,
        Ixon.Definition.outsideLogic, safety_outside_facts,
        Std.HashMap.get?_eq_getElem?] at hv ⊢
  have hexcl_eq : rep.excluded =
      #[(a2, .unsafeConst), (a3, .outsideLogicBlock a2), (a4, .inertTransitive)] := by
    apply Array.toList_inj.mp
    apply excluded_eq_of_mem_iff hexcl_pw (by simp [h23, h34, h24])
    intro ⟨a, why⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · intro hp
      have hm := (hmem_all a).mpr (.inr ⟨why, hp⟩)
      rw [hmem_env a, ← hget a, hget' a] at hm
      have hna1 : a ≠ a1 := by rintro rfl; exact hdisj a1 why (by simp [hcov_eq]) hp
      have hv := hexcl_val a why hp
      by_cases h4 : a = a4
      · subst h4; exact .inr (.inr ⟨rfl, hwhy4 why hv⟩)
      · by_cases h3 : a = a3
        · subst h3; exact .inr (.inl ⟨rfl, hwhy3 why hv⟩)
        · by_cases h2 : a = a2
          · subst h2; exact .inl ⟨rfl, hwhy2 why hv⟩
          · simp [h4, h3, h2, hna1] at hm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rcases (hmem_all a2).mp hmem2 with hc | ⟨why, hwhy⟩
        · rw [hcov_eq] at hc; simp [hne12.symm] at hc
        · rwa [← hwhy2 why (hexcl_val a2 why hwhy)]
      · rcases (hmem_all a3).mp hmem3 with hc | ⟨why, hwhy⟩
        · rw [hcov_eq] at hc; simp [hne13.symm] at hc
        · rwa [← hwhy3 why (hexcl_val a3 why hwhy)]
      · rcases (hmem_all a4).mp hmem4 with hc | ⟨why, hwhy⟩
        · rw [hcov_eq] at hc; simp [hne14.symm] at hc
        · rwa [← hwhy4 why (hexcl_val a4 why hwhy)]
  refine ⟨env, inert, rep, hcov, hcov_eq, hexcl_eq, ?_, ?_, ?_⟩
  · rw [htot, ← hsum_sz, hcov_eq, hexcl_eq]; rfl
  · rw [hcc, hcov_eq]; rfl
  · rw [hec, hexcl_eq]; rfl

end Ix.Cert.Aggr.Coverage

end

