import IxCC.Cfg.Rc.Proof.Array.CellsSlowHeap

/-! # Composing slow steps (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`SlowStep` relates a heap to a later `SlowHeap` state through the cells live in the first heap.
Two steps compose when every cell live at the start is still live in the middle heap, the middle
heap is at least as large as the first, and a cell of the first heap's range that is live at the
end was live in the middle (`SlowStep.trans`). An append-only middle heap (`placeNat`, an
allocation) meets the last two clauses by agreeing with the first heap below its size
(`SlowStep.trans_ext`), and an unchanged middle heap meets all of them
(`SlowStep.trans_same`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-- **Two slow steps compose** across a middle heap that keeps every cell live at the start,
is at least as large, and in which every cell of the start's range live at the end is live. -/
theorem SlowStep.trans {ok : Own.Body → Prop} {H0 H1 H2 : Own.Heap true}
    {a0 a1 a2 : AddressMap} {m0 m1 m2 : Memory} {S0 S1 S2 : StaticSet} {e1 e2 : Nat → Nat}
    {ctx base b1 b2 limit : Word} {regionBytes : Nat} {sl1 sl2 : List Slot}
    {li1 li2 : Nat → List Word}
    (s1 : SlowStep ok H0 a0 m0 S0 H1 a1 m1 e1 ctx base b1 limit regionBytes sl1 li1 S1)
    (s2 : SlowStep ok H1 a1 m1 S1 H2 a2 m2 e2 ctx base b2 limit regionBytes sl2 li2 S2)
    (hlive : ∀ l rc m b, H0.cell? l = some (.live rc m b) →
      ∃ rc' m' b', H1.cell? l = some (.live rc' m' b'))
    (hsize : H0.size ≤ H1.size)
    (hback : ∀ l rc m b, l < H0.size → H2.cell? l = some (.live rc m b) →
      ∃ rc' m' b', H1.cell? l = some (.live rc' m' b')) :
    SlowStep ok H0 a0 m0 S0 H2 a2 m2 e2 ctx base b2 limit regionBytes sl2 li2 S2 where
  inv := s2.inv
  addrs := fun l rc m b h0 => by
    obtain ⟨rc', m', b', h1⟩ := hlive l rc m b h0
    exact (s2.addrs l rc' m' b' h1).trans (s1.addrs l rc m b h0)
  kinds := fun l rc m b k hl h2 hk => by
    obtain ⟨rc', m', b', h1⟩ := hback l rc m b hl h2
    exact s2.kinds l rc m b k (Nat.lt_of_lt_of_le hl hsize) h2 (s1.kinds l rc' m' b' k hl h1 hk)
  statics := fun a n hs => s2.statics a n (s1.statics a n hs)

/-- **Two slow steps compose** across a middle heap that agrees with the first below its size,
when the last heap agrees with the middle one below the middle's size. -/
theorem SlowStep.trans_ext {ok : Own.Body → Prop} {H0 H1 H2 : Own.Heap true}
    {a0 a1 a2 : AddressMap} {m0 m1 m2 : Memory} {S0 S1 S2 : StaticSet} {e1 e2 : Nat → Nat}
    {ctx base b1 b2 limit : Word} {regionBytes : Nat} {sl1 sl2 : List Slot}
    {li1 li2 : Nat → List Word}
    (s1 : SlowStep ok H0 a0 m0 S0 H1 a1 m1 e1 ctx base b1 limit regionBytes sl1 li1 S1)
    (s2 : SlowStep ok H1 a1 m1 S1 H2 a2 m2 e2 ctx base b2 limit regionBytes sl2 li2 S2)
    (hsize : H0.size ≤ H1.size)
    (h01 : ∀ l, l < H0.size → H1.cell? l = H0.cell? l)
    (h12 : ∀ l, l < H1.size → H2.cell? l = H1.cell? l) :
    SlowStep ok H0 a0 m0 S0 H2 a2 m2 e2 ctx base b2 limit regionBytes sl2 li2 S2 := by
  refine s1.trans s2 (fun l rc m b h0 => ⟨rc, m, b, ?_⟩) hsize
    (fun l rc m b hl h2 => ⟨rc, m, b, ?_⟩)
  · have hl : l < H0.size := by
      rcases Nat.lt_or_ge l H0.size with hl | hn
      · exact hl
      · have : H0.cell? l = none := by
          simp only [Own.Heap.cell?, Own.Heap.size] at hn ⊢
          exact Array.getElem?_eq_none hn
        rw [this] at h0; cases h0
    rw [h01 l hl, h0]
  · rw [← h12 l (Nat.lt_of_lt_of_le hl hsize), h2]

/-- **A slow step that keeps the model heap, then any slow step** from it: the composition
holds once every cell of the heap's range live at the end was live at the start. -/
theorem SlowStep.trans_same {ok : Own.Body → Prop} {H0 H2 : Own.Heap true}
    {a0 a1 a2 : AddressMap} {m0 m1 m2 : Memory} {S0 S1 S2 : StaticSet} {e1 e2 : Nat → Nat}
    {ctx base b1 b2 limit : Word} {regionBytes : Nat} {sl1 sl2 : List Slot}
    {li1 li2 : Nat → List Word}
    (s1 : SlowStep ok H0 a0 m0 S0 H0 a1 m1 e1 ctx base b1 limit regionBytes sl1 li1 S1)
    (s2 : SlowStep ok H0 a1 m1 S1 H2 a2 m2 e2 ctx base b2 limit regionBytes sl2 li2 S2)
    (hback : ∀ l rc m b, l < H0.size → H2.cell? l = some (.live rc m b) →
      ∃ rc' m' b', H0.cell? l = some (.live rc' m' b')) :
    SlowStep ok H0 a0 m0 S0 H2 a2 m2 e2 ctx base b2 limit regionBytes sl2 li2 S2 :=
  s1.trans s2 (fun _ rc m b h => ⟨rc, m, b, h⟩) (Nat.le_refl _) hback

/-- `placeNat` agrees with its heap below the heap's size. -/
theorem placeNat_cell?_lt (H : Own.Heap true) (n : Nat) {l : Nat} (hl : l < H.size) :
    (Own.Plain.placeNat H n).2.cell? l = H.cell? l := by
  unfold Own.Plain.placeNat
  split
  · rfl
  · simp only [Own.Heap.alloc, Own.Heap.cell?]
    rw [Array.getElem?_push_lt hl]
    exact (Array.getElem?_eq_getElem hl).symm

/-- `placeNat` does not shrink its heap. -/
theorem placeNat_size_le (H : Own.Heap true) (n : Nat) :
    H.size ≤ (Own.Plain.placeNat H n).2.size := by
  unfold Own.Plain.placeNat
  split
  · exact Nat.le_refl _
  · simp only [Own.Heap.alloc, Own.Heap.size, Array.size_push]
    exact Nat.le_succ _

end IxCC.Cfg.Rc.Proof.Array.Cells
