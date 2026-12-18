import IxCC.Rt.Proof.LangBig
import IxCC.Rt.Rc.Array.Proof.UnifiedBasic
import IxCC.Nat.Proof.Basic

/-!
# A placed leaf cell is a live cell of a ready unified heap (`Rt.placeLeaf_ready`)

`placeLeaf` writes a natural's leaf cell at the bump pointer of a region and advances the bump
pointer by the class's bytes. On a big-`Nat` (`Heap true`) heap whose allocator is ready and whose
free lists are empty (as `cx_init` leaves it), the placed cell is

* a `NatCells.NatLeafCell` of `n` with one reference, in the least class holding its limbs and with
  that class's capacity, and
* the cell of a fresh location holding `Own.natBody n`: the unified allocator stays ready for the
  heap extended by that cell, with the location bound to the cell's address and one more external
  reference to it.

`UnifiedAllocatorReady.idle.placed` and `slot_live` then give the cell's live slot of class `cls` at
the old bump pointer. -/

set_option autoImplicit false

namespace IxCC.Rt

open IxCC.Lir (Word)
open IxCC.X86 (Memory Width)
open IxCC.Rt.Proof (WordAt addr_toNat read?_ok wordAt_write64)
open IxCC.Rt.Rc (classFor classBytes classWords maxClass maxCount classFor_spec)
open IxCC.Rt.Rc.Array (ElemKind ArrCell ArrShell MemFrame Span UnifiedAllocatorReady
  UnifiedLiveCell placeAddr AllocStep AllocBytes CellBytes ArrayAllocator ValAt elemAddr
  arrayPayloadOffset arrayHeaderWords minArrayClass wordArrayWords unifiedCursorTokens)
open IxCC.Rt.Rc.Procs (AddressMap Slot bumpAddress limitAddress)
open IxCC.Own.Rc (Balance refsIn HeapOk)

/-- The stores of `storeWordsFrom` touch only their own words. -/
theorem storeWordsFrom_frame (base : Word) :
    ∀ (m : Memory) (k : Nat) (ws : List Word), base.toNat + 8 * (k + ws.length) ≤ 2 ^ 64 →
      MemFrame m (storeWordsFrom m base k ws)
        (fun x => base.toNat + 8 * k ≤ x ∧ x < base.toNat + 8 * (k + ws.length))
  | m, _, [], _ => MemFrame.refl m _
  | m, k, w :: ws, hfit => by
    simp only [List.length_cons] at hfit
    have hk : (base + UInt64.ofNat (8 * k)).toNat = base.toNat + 8 * k := addr_toNat (by omega)
    have f1 := MemFrame.write m .w64 (base + UInt64.ofNat (8 * k)) w
      (by rw [hk]; simp only [Width.bytes]; omega)
    have f2 := storeWordsFrom_frame base (m.write .w64 (base + UInt64.ofNat (8 * k)) w) (k + 1) ws
      (by omega)
    simp only [storeWordsFrom, List.length_cons]
    exact (f1.mono (fun x hx => by
      unfold Span at hx; rw [hk] at hx; simp only [Width.bytes] at hx; omega)).trans
      (f2.mono (fun x hx => by omega))

/-- `storeWordsFrom` writes the word `ws[idx]` at `base + 8 * (k + idx)`. -/
theorem storeWordsFrom_wordAt (base : Word) :
    ∀ (m : Memory) (k : Nat) (ws : List Word), base.toNat + 8 * (k + ws.length) ≤ 2 ^ 64 →
      (∀ a : Word, base.toNat + 8 * k ≤ a.toNat → a.toNat < base.toNat + 8 * (k + ws.length) →
        m.readable a = true) →
      ∀ (idx : Nat) (hidx : idx < ws.length),
        WordAt (storeWordsFrom m base k ws) (base + UInt64.ofNat (8 * (k + idx))) ws[idx]
  | _, _, [], _, _, _, hidx => nomatch hidx
  | m, k, w :: ws, hfit, hread, idx, hidx => by
    simp only [List.length_cons] at hfit
    have hk : (base + UInt64.ofNat (8 * k)).toNat = base.toNat + 8 * k := addr_toNat (by omega)
    have hread' : ∀ a : Word, base.toNat + 8 * (k + 1) ≤ a.toNat →
        a.toNat < base.toNat + 8 * (k + 1 + ws.length) →
        (m.write .w64 (base + UInt64.ofNat (8 * k)) w).readable a = true := by
      intro a h1 h2
      simp only [Memory.write]
      exact hread a (by omega) (by simp only [List.length_cons]; omega)
    cases idx with
    | zero =>
      simp only [storeWordsFrom, Nat.add_zero, List.getElem_cons_zero]
      have hw0 : WordAt (m.write .w64 (base + UInt64.ofNat (8 * k)) w)
          (base + UInt64.ofNat (8 * k)) w := by
        apply wordAt_write64
        intro j hj
        have hj' : (base + UInt64.ofNat (8 * k) + UInt64.ofNat j).toNat = base.toNat + 8 * k + j :=
          by rw [addr_toNat (by rw [hk]; omega), hk]
        exact hread _ (by omega) (by simp only [List.length_cons]; omega)
      exact (storeWordsFrom_frame base _ (k + 1) ws (by omega)).wordAt hw0 (by omega)
        (fun x h1 h2 hx => by rw [hk] at h1 h2; omega)
    | succ idx =>
      simp only [storeWordsFrom, List.getElem_cons_succ]
      have h := storeWordsFrom_wordAt base _ (k + 1) ws (by omega) hread' idx
        (by simpa using hidx)
      rwa [show k + 1 + idx = k + (idx + 1) by omega] at h

private theorem read64_of_wordAt {m : Memory} {b v : Word} (h : WordAt m b v) :
    m.read .w64 b = v := by
  have hr := h.read64
  rw [read?_ok (fun i hi => h.readable i (by simpa [Width.bytes] using hi))] at hr
  injection hr

/-- `classFor (wordArrayWords k)` is the class `allocClass` picks for `k` packed words. -/
private theorem cellWords_w64 (k : Nat) :
    (ElemKind.packed .w64).cellWords k = wordArrayWords k := by
  simp only [ElemKind.cellWords, wordArrayWords, ElemKind.bytes, ElemKind.width, Width.bytes]
  omega

/-- **Placing a leaf cell.** On a ready big-`Nat` heap with empty free lists, `placeLeaf ctx mem n`
for `n ≥ natCellMin` places, at the old bump pointer, the `NatLeafCell` of `n`'s canonical limbs
with one reference in class `cls = leafClass …` and that class's capacity; the allocator stays
ready for the heap extended by `Own.natBody n` at a fresh location bound to the cell, with the bump
pointer advanced by the class's bytes and the new reference counted as external. -/
theorem placeLeaf_ready {heap : Own.Heap true} {addresses : AddressMap} {mem mem' : Memory}
    {external : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external ctx base bump limit slots lists)
    (hHok : HeapOk heap) (hempty : ∀ c, lists c = [])
    {n : Nat} (hge : Own.natCellMin ≤ n) {a : Word}
    (hp : placeLeaf ctx mem n = some (a, mem')) :
    ∃ cls, leafClass (natLimbs n).length = some cls ∧ a = bump ∧
      NatCells.NatLeafCell mem' a 1 cls ((ElemKind.packed .w64).capOfClass cls) (natLimbs n) n ∧
      ∃ slots', UnifiedAllocatorReady (heap.alloc .rc (Own.natBody n)).2
        (placeAddr addresses heap.size a) mem' (fun l => external l + refsIn l [.loc heap.size])
        ctx base (bump + UInt64.ofNat (classBytes cls)) limit slots' lists := by
  have halloc := h.toArrayAllocator
  have hb := h.idle.bounds
  have hcl := h.idle.context_lower
  have hcb := h.idle.context_before
  have hcf := h.idle.context_fit
  unfold placeLeaf at hp
  generalize hlimbs : natLimbs n = limbs at hp ⊢
  cases hcls : leafClass limbs.length with
  | none => simp [hcls] at hp
  | some cls =>
  simp only [hcls, read64_of_wordAt h.bump_word, read64_of_wordAt h.limit_word] at hp
  split at hp
  case isFalse => cases hp
  case isTrue hroom =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hspec := classFor_spec hcls
  have hclsF : classFor ((ElemKind.packed .w64).cellWords limbs.length) = some cls := by
    rw [cellWords_w64]; exact hcls
  obtain ⟨hlo, hhi, hcap⟩ := (ElemKind.packed .w64).capOfClass_spec hclsF
  have hwords : 3 + limbs.length ≤ classWords cls := by
    have := hspec.2.2.1; unfold wordArrayWords arrayHeaderWords at this; omega
  have hcbytes : classBytes cls = 8 * classWords cls := rfl
  obtain ⟨_, halloc1, _⟩ := halloc.advance_bump (cls := cls) hroom
  let mem1 := mem.write .w64 (bumpAddress ctx) (bump + UInt64.ofNat (classBytes cls))
  let ws := leafCellWords cls limbs
  have hwsl : ws.length = 3 + limbs.length := by
    simp only [ws, leafCellWords, List.length_cons]; omega
  have hfitS : bump.toNat + 8 * (0 + ws.length) ≤ 2 ^ 64 := by rw [hwsl]; omega
  have hbn := halloc.bump_toNat
  have hfB : MemFrame mem mem1 (fun x => AllocBytes ctx lists x) :=
    (MemFrame.write mem .w64 _ _ (by rw [hbn]; simp only [Width.bytes]; omega)).mono
      (fun x hx => by
        unfold Span at hx; rw [hbn] at hx; simp only [Width.bytes] at hx
        exact Or.inl ⟨by omega, by unfold maxClass; omega⟩)
  have hfS := storeWordsFrom_frame bump mem1 0 ws hfitS
  have hnotAlloc : ∀ x, bump.toNat + 8 * 0 ≤ x → ¬ AllocBytes ctx lists x := by
    intro x h1 hx
    rcases hx with ⟨_, hx⟩ | ⟨c, a, hmem, _⟩
    · have hmc : maxClass = 71 := rfl
      omega
    · rw [hempty c] at hmem; cases hmem
  have hfr : MemFrame mem (storeWordsFrom mem1 bump 0 ws)
      (fun y => AllocBytes ctx lists y ∨ CellBytes bump cls y) :=
    (hfB.mono (fun x hx => Or.inl hx)).trans
      (hfS.mono (fun x hx => Or.inr ⟨by omega, by rw [hwsl] at hx; omega⟩))
  have halloc' : ArrayAllocator (storeWordsFrom mem1 bump 0 ws) ctx base
      (bump + UInt64.ofNat (classBytes cls)) limit lists :=
    halloc1.frame hfS (fun x hx => hnotAlloc x hx.1)
  have hacc : ∀ j < classBytes cls,
      (storeWordsFrom mem1 bump 0 ws).readable (bump + UInt64.ofNat j) = true ∧
      (storeWordsFrom mem1 bump 0 ws).writable (bump + UInt64.ofNat j) = true := by
    intro j hj
    rw [hfr.readable, hfr.writable]
    have hj' : (bump + UInt64.ofNat j).toNat = bump.toNat + j := addr_toNat (by omega)
    exact h.arena_access _ (by omega) (by omega)
  have hread1 : ∀ x : Word, bump.toNat + 8 * 0 ≤ x.toNat → x.toNat < bump.toNat + 8 * (0 + ws.length) →
      mem1.readable x = true := by
    intro x h1 h2
    simp only [mem1, Memory.write]
    exact (h.arena_access x (by omega) (by rw [hwsl] at h2; omega)).1
  have hw := storeWordsFrom_wordAt bump mem1 0 ws hfitS hread1
  have hnz : bump ≠ 0 := fun hz => by rw [hz] at hb; simp at hb; omega
  have hcell : ArrCell (storeWordsFrom mem1 bump 0 ws) bump 1 cls
      ((ElemKind.packed .w64).capOfClass cls) (.packed .w64) limbs := by
    refine ⟨⟨h.bump_aligned, hnz, hlo, hhi, by decide, by unfold maxCount; omega, by omega,
      hcap, Nat.le_refl _, hacc, ?_, ?_, ?_⟩, ?_, fun x _ => ElemKind.fits_w64 rfl x⟩
    · simpa [ws, leafCellWords] using hw 0 (by rw [hwsl]; omega)
    · simpa [ws, leafCellWords] using hw 1 (by rw [hwsl]; omega)
    · simpa [ws, leafCellWords] using hw 2 (by rw [hwsl]; omega)
    · intro j hj
      have hj3 := hw (j + 3) (by rw [hwsl]; omega)
      have haddr : bump + UInt64.ofNat (8 * (0 + (j + 3))) =
          elemAddr bump (.packed .w64) j := by
        rw [show 8 * (0 + (j + 3)) = 24 + 8 * j by omega]; rfl
      rw [haddr] at hj3
      exact ValAt.of_wordAt (by simpa [ws, leafCellWords] using hj3)
  have hleaf : NatCells.NatLeafCell (storeWordsFrom mem1 bump 0 ws) bump 1 cls
      ((ElemKind.packed .w64).capOfClass cls) limbs n := by
    subst hlimbs
    exact ⟨hcell, by simpa [natLimbs] using NatLib.wf_ofNat n,
      by simpa [natLimbs] using NatLib.toNat_ofNat n, hge⟩
  refine ⟨cls, rfl, rfl, hleaf, ?_⟩
  have hbal0 : Balance heap external (Own.natBody n).fields := fun l => by
    have := (show Balance heap external [] by
      simpa [unifiedCursorTokens] using h.idle.balance) l
    simpa [Own.natBody, refsIn] using this
  have hbal1 := Own.Rc.balance_alloc hbal0
  exact h.install_fresh_cell hHok (Or.inr ⟨hempty cls, rfl, rfl, rfl⟩)
    (by unfold minArrayClass at hlo; omega) hhi halloc'
    (.nat n rfl _ limbs hleaf rfl) hfr
    (fun child hmem => by simp [Own.natBody] at hmem)
    (fun l => hbal1 l)

/-- A natural's leaf cell keeps the counted heap's shape. -/
theorem heapOk_alloc_natBody {heap : Own.Heap true} (hHok : HeapOk heap) (n : Nat) :
    HeapOk (heap.alloc .rc (Own.natBody n)).2 :=
  Own.Rc.heapOk_alloc hHok ⟨rfl, Nat.zero_lt_one, fun k hk => by simp [Own.natBody] at hk⟩

end IxCC.Rt
