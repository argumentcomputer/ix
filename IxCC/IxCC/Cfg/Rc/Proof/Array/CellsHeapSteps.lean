import IxCC.Cfg.Rc.Proof.Array.CellsHeapRel
import IxCC.Cfg.Rc.Proof.Array.CellsSlowEdge

/-! # Steps of the cells heap relation (`CellsHeapSteps`)

How `CellsHeapState` and its packed-literal clause `PackedLitsAt` survive a step of the owned heap:

* `CellsHeapState.of_heap`: the machine half (the allocator state, the array kinds, the static
  cells) comes from the step's own lemma; the model half needs the new heap ordered
  (`Own.Rc.HeapOk`), every live body admitted (`ArrHeapCtorOk`), and every live array body of
  the new heap a body that was live at its location before (so the packed-literal clause carries
  over through `PackedLitsAt.transfer`). A heap whose new bodies are canonical leaf cells of
  naturals (`NatNew`) meets the last two.
* `CellsHeapState.of_entryHeap`: the four outcomes of a library entry (`EntryHeap`), and
  `CellsHeapState.of_placeNat`: the model's placement of a primitive's natural, which is what the
  entry's result becomes after `ensureUnique` (`entryResult_unique`).
* `PackedLitsAt.of_newBodies`: across a step whose new bodies satisfy `Q` (`NewBodies`), a
  surviving cell keeps its packed kind (`ArrKindsPreserved`) and a new body of packed kind must
  hold literals; `PackedLitsAt.of_evalArr` reduces the latter for an array operation
  (`evalArr_new`) to the element gates of `ElemSource.lit` at the new cell's width
  (`ArrLitGates`).
* `PackedLitsAt.asArr`: the elements of an array operand of packed kind are literals. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc
open IxCC.Rt.Rc.Procs (AddressMap Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady LiveArrKind ArrKindsPreserved)
open IxCC.Cfg.Rc.NatCells.PackedLits (BodyLits widthBound LitBelow NewBodies ArrNew ElemSource
  storedArgs)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-! ## New bodies that are natural leaf cells -/

/-- A canonical natural's leaf cell. -/
def NatNew (b : Own.Body) : Prop := ∃ n, b = Own.natBody n ∧ Own.natCellMin ≤ n

theorem natBody_not_arr (n : Nat) :
    (Own.natBody n).ctor ≠ Fir.arrInfo (Own.natBody n).fields.length := by
  simp [Own.natBody, Own.natInfo, Fir.arrInfo]

theorem bodyOk_natBody (l n : Nat) : Own.Rc.BodyOk l (Own.natBody n) := by
  refine ⟨rfl, by simp [Own.natBody, Own.natInfo, Fir.CtorInfo.arity], fun k hk => ?_⟩
  simp [Own.natBody] at hk

theorem arrBodyCtorOk_natNew {T : RTables} {b : Own.Body} (h : NatNew b) :
    ArrBodyCtorOk T b := by
  obtain ⟨n, rfl, hn⟩ := h
  refine ⟨.inr (.inr ⟨n, rfl, hn⟩), fun v hv => ?_⟩
  simp only [Own.natBody, List.mem_singleton] at hv
  subst hv
  trivial

/-- New canonical leaf cells keep `ArrHeapCtorOk`. -/
theorem ArrHeapCtorOk.of_natNew {T : RTables} {H H' : Own.Heap true}
    (h : ArrHeapCtorOk T H) (hn : NewBodies H H' NatNew) : ArrHeapCtorOk T H' := by
  intro l rc m b hc
  rcases hn l rc m b hc with ⟨rc0, m0, h0⟩ | hq
  · exact h l rc0 m0 b h0
  · exact arrBodyCtorOk_natNew hq

/-- Every live array body of `H'` was live at its location in `H` with the same body. -/
def ArrBodiesBack (H H' : Own.Heap true) : Prop :=
  ∀ ℓ rc m (b : Own.Body), H'.cell? ℓ = some (.live rc m b) →
    b.ctor = Fir.arrInfo b.fields.length → ∃ rc0 m0, H.cell? ℓ = some (.live rc0 m0 b)

theorem ArrBodiesBack.of_natNew {H H' : Own.Heap true} (hn : NewBodies H H' NatNew) :
    ArrBodiesBack H H' := by
  intro l rc m b hc harr
  rcases hn l rc m b hc with h0 | ⟨n, rfl, -⟩
  · exact h0
  · exact absurd harr (natBody_not_arr n)

/-! ## The heap relation across a step -/

/-- **The cells relation after a step**, from the machine half of the step (the allocator state,
array kinds and static cells) and the model half (order, admitted bodies, array bodies kept). -/
theorem CellsHeapState.of_heap {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H0 H' : Own.Heap true} {addresses addresses' : AddressMap} {mem mem' : Memory}
    {external external' : Nat → Nat} {roots roots' : List Own.RVal}
    {ctx base bump bump' limit : Word} {regionBytes : Nat} {slots slots' : List Slot}
    {lists lists' : Nat → List Word} {S S' : StaticSet}
    (h0 : CellsHeapState P pairs H0 addresses mem external roots ctx base bump limit regionBytes
      slots lists S)
    (ready : UnifiedAllocatorReady H' addresses' mem' (Own.Rc.holdRoots external' roots') ctx base
      bump' limit slots' lists')
    (kinds : ArrKindsPreserved H0 H' addresses addresses' mem mem')
    (statics : StaticNatCells mem' S') (home : StaticHome slots' S')
    (ordered : Own.Rc.HeapOk H') (compatible : ArrHeapCtorOk (arrTablesOf P pairs) H')
    (back : ArrBodiesBack H0 H') :
    CellsHeapState P pairs H' addresses' mem' external' roots' ctx base bump' limit regionBytes
      slots' lists' S' where
  arr := ⟨ready, ordered, compatible, h0.arr.extent⟩
  statics := statics
  home := home
  packed := h0.packed.transfer h0.arr.ready kinds back

/-- The new bodies of `EntryHeap`'s outcomes are canonical leaf cells, and the heap stays
ordered. -/
theorem EntryHeap.natNew {H0 H' : Own.Heap true} {S : StaticSet} {addresses' : AddressMap}
    {n : Nat} {rv : Own.RVal} {rw : Word} (heh : EntryHeap H0 S addresses' n rv rw H')
    (hok : Own.Rc.HeapOk H0) : Own.Rc.HeapOk H' ∧ NewBodies H0 H' NatNew := by
  rcases heh with ⟨-, -, -, rfl⟩ | ⟨hn, -, -, rfl⟩ | ⟨l0, rc, hc0, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · exact ⟨hok, .refl _ _⟩
  · exact ⟨Own.Rc.heapOk_alloc hok (bodyOk_natBody _ _), .alloc _ ⟨n, rfl, hn⟩ .rc⟩
  · refine ⟨Own.Rc.heapOk_set_count hok hc0 (Nat.succ_pos rc), fun l r m b hc => .inl ?_⟩
    have hl0 := Own.Proof.cell?_some hc0
    rw [Own.Rc.setCell_cell H0 l0 _ hl0] at hc
    by_cases hk : l0 = l
    · subst hk
      simp only [ite_true, Option.some.injEq, Own.Cell.live.injEq] at hc
      obtain ⟨-, -, rfl⟩ := hc
      exact ⟨rc, .dyn, hc0⟩
    · rw [ite_eq_right hk] at hc
      exact ⟨r, m, hc⟩
  · exact ⟨hok, .refl _ _⟩

/-- **The cells relation after a library entry**: each of `EntryHeap`'s four outcomes keeps it,
given the entry's machine half. -/
theorem CellsHeapState.of_entryHeap {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H0 H' : Own.Heap true} {addresses addresses' : AddressMap} {mem mem' : Memory}
    {external external' : Nat → Nat} {roots roots' : List Own.RVal}
    {ctx base bump bump' limit : Word} {regionBytes : Nat} {slots slots' : List Slot}
    {lists lists' : Nat → List Word} {S S' : StaticSet} {n : Nat} {rv : Own.RVal} {rw : Word}
    (h0 : CellsHeapState P pairs H0 addresses mem external roots ctx base bump limit regionBytes
      slots lists S)
    (heh : EntryHeap H0 S' addresses' n rv rw H')
    (ready : UnifiedAllocatorReady H' addresses' mem' (Own.Rc.holdRoots external' roots') ctx base
      bump' limit slots' lists')
    (kinds : ArrKindsPreserved H0 H' addresses addresses' mem mem')
    (statics : StaticNatCells mem' S') (home : StaticHome slots' S') :
    CellsHeapState P pairs H' addresses' mem' external' roots' ctx base bump' limit regionBytes
      slots' lists' S' :=
  have hn := heh.natNew h0.arr.ordered
  h0.of_heap ready kinds statics home hn.1 (ArrHeapCtorOk.of_natNew h0.arr.compatible hn.2)
    (.of_natNew hn.2)

/-- The model's placement of a natural adds at most a canonical leaf cell and keeps the heap
ordered. -/
theorem placeNat_natNew {H H' : Own.Heap true} {n : Nat} {r : Own.RVal}
    (h : Own.Plain.placeNat H n = (r, H')) (hok : Own.Rc.HeapOk H) :
    Own.Rc.HeapOk H' ∧ NewBodies H H' NatNew := by
  by_cases hn : n < 2 ^ 63
  · rw [placeNat_small H hn] at h
    cases h
    exact ⟨hok, .refl _ _⟩
  · rw [placeNat_big H (Nat.le_of_not_lt hn)] at h
    cases h
    exact ⟨Own.Rc.heapOk_alloc hok (bodyOk_natBody _ _),
      .alloc _ ⟨n, rfl, Nat.le_of_not_lt hn⟩ .rc⟩

/-- **The cells relation after the placement of a natural** (`Own.Plain.placeNat`), given the
step's machine half. -/
theorem CellsHeapState.of_placeNat {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H0 H' : Own.Heap true} {addresses addresses' : AddressMap} {mem mem' : Memory}
    {external external' : Nat → Nat} {roots roots' : List Own.RVal}
    {ctx base bump bump' limit : Word} {regionBytes : Nat} {slots slots' : List Slot}
    {lists lists' : Nat → List Word} {S S' : StaticSet} {n : Nat} {r : Own.RVal}
    (h0 : CellsHeapState P pairs H0 addresses mem external roots ctx base bump limit regionBytes
      slots lists S)
    (hpl : Own.Plain.placeNat H0 n = (r, H'))
    (ready : UnifiedAllocatorReady H' addresses' mem' (Own.Rc.holdRoots external' roots') ctx base
      bump' limit slots' lists')
    (kinds : ArrKindsPreserved H0 H' addresses addresses' mem mem')
    (statics : StaticNatCells mem' S') (home : StaticHome slots' S') :
    CellsHeapState P pairs H' addresses' mem' external' roots' ctx base bump' limit regionBytes
      slots' lists' S' :=
  have hn := placeNat_natNew hpl h0.arr.ordered
  h0.of_heap ready kinds statics home hn.1 (ArrHeapCtorOk.of_natNew h0.arr.compatible hn.2)
    (.of_natNew hn.2)

/-! ## The packed-literal clause across a step -/

/-- **The packed-literal clause across a step** whose new bodies satisfy `Q`: (K) a surviving
cell keeps its recorded kind (`ArrKindsPreserved`), so it keeps its literals; (N) a new array body
whose header records a packed kind of width `w` must hold literals below `2 ^ w.bits`. -/
theorem PackedLitsAt.of_newBodies {H H' : Own.Heap true} {addresses addresses' : AddressMap}
    {mem mem' : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word} {Q : Own.Body → Prop}
    (hp : PackedLitsAt H addresses mem)
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hn : NewBodies H H' Q) (hk : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hnew : ∀ ℓ w rc m (b : Own.Body), H'.cell? ℓ = some (.live rc m b) →
      b.ctor = Fir.arrInfo b.fields.length → LiveArrKind addresses' mem' ℓ (.packed w) →
      (∀ rc0 m0, H.cell? ℓ ≠ some (.live rc0 m0 b)) → Q b → BodyLits (widthBound w) b) :
    PackedLitsAt H' addresses' mem' := by
  intro ℓ w rc m b hc harr hkind
  by_cases hold : ∃ rc0 m0, H.cell? ℓ = some (.live rc0 m0 b)
  · obtain ⟨rc0, m0, hc0⟩ := hold
    obtain ⟨k, hk0⟩ := liveArrKind_of_ready ready hc0 harr
    have hk1 := hk ℓ rc m b k (Own.Proof.cell?_some hc0) hc hk0
    rw [LiveArrKind.unique hk1 hkind] at hk0
    exact hp ℓ w rc0 m0 b hc0 harr hk0
  · have hnot : ∀ rc0 m0, H.cell? ℓ ≠ some (.live rc0 m0 b) := fun rc0 m0 h0 =>
      hold ⟨rc0, m0, h0⟩
    rcases hn ℓ rc m b hc with h0 | hq
    · exact (hold h0).elim
    · exact hnew ℓ w rc m b hc harr hkind hnot hq

/-- The element gates of `ElemSource.lit` at the bound `B`: stored operands, elements of operand
arrays and of an operand `List` are literals below `B`, and `toLimbs`'s limbs fit. -/
structure ArrLitGates (H : Own.Heap true) (lc : Option (Fir.CtorInfo × Fir.CtorInfo))
    (op : Src.ArrOp) (vs : List Own.RVal) (B : Nat) : Prop where
  stored : ∀ v ∈ storedArgs op vs, LitBelow B v
  arr : ∀ a ∈ vs, ∀ xs, Own.RVal.asArr H a = some xs → ∀ x ∈ xs, LitBelow B x
  list : ∀ l ∈ vs, ∀ nilC consC xs, lc = some (nilC, consC) →
    Own.RVal.asList nilC consC H l = some xs → ∀ x ∈ xs, LitBelow B x
  limbs : op = .toLimbs → 2 ^ 64 ≤ B

/-- **The packed-literal clause across an array operation** (`Own.Plain.evalArr`): survivors
keep their kinds, and a new array cell whose header records the packed kind of width `w` has
elements meeting the gates at `2 ^ w.bits`. The `List.cons` constructor of `lc` is no array
constructor. -/
theorem PackedLitsAt.of_evalArr {H H' : Own.Heap true} {addresses addresses' : AddressMap}
    {mem mem' : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word} {op : Src.ArrOp} {vs : List Own.RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {r : Own.RVal}
    (he : Own.Plain.evalArr H op vs lc = .ok (r, H'))
    (hp : PackedLitsAt H addresses mem)
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hk : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hcons : ∀ nilC consC, lc = some (nilC, consC) → ∀ k, consC ≠ Fir.arrInfo k)
    (hgates : ∀ ℓ w rc m (us : List Own.RVal),
      H'.cell? ℓ = some (.live rc m (Own.Plain.arrBody us)) →
      LiveArrKind addresses' mem' ℓ (.packed w) →
      (∀ rc0 m0, H.cell? ℓ ≠ some (.live rc0 m0 (Own.Plain.arrBody us))) →
      ArrLitGates H lc op vs (widthBound w)) :
    PackedLitsAt H' addresses' mem' := by
  refine hp.of_newBodies ready (NatCells.PackedLits.evalArr_new he) hk ?_
  intro ℓ w rc m b hc harr hkind hnot hq
  rcases hq with ⟨us, rfl, hsrc⟩ | ⟨n, rfl⟩ | ⟨nilC, consC, hlc, hctor⟩
  · have g := hgates ℓ w rc m us hc hkind hnot
    exact NatCells.PackedLits.bodyLits_arrBody fun u hu =>
      (hsrc u hu).lit g.stored g.arr g.list g.limbs
  · exact absurd harr (natBody_not_arr n)
  · exact absurd (hctor.symm.trans harr) (hcons nilC consC hlc _)

/-- **The elements of an array operand of packed kind** are literals below `2 ^ w.bits`, when a
live cell read as an array (key `.arr`, no natural's leaf cell) holds an array body. -/
theorem PackedLitsAt.asArr {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    (hp : PackedLitsAt H addresses mem) {a : Own.RVal} {w : X86.Width}
    (hk : ∀ ℓ, a = .loc ℓ → LiveArrKind addresses mem ℓ (.packed w))
    (hbody : ∀ ℓ rc m (b : Own.Body), a = .loc ℓ → H.cell? ℓ = some (.live rc m b) →
      b.ctor.key = .arr → Own.natCell? m b = none → b.ctor = Fir.arrInfo b.fields.length) :
    ∀ xs, Own.RVal.asArr H a = some xs → ∀ x ∈ xs, LitBelow (widthBound w) x := by
  intro xs hxs x hx
  cases a with
  | loc ℓ =>
    rw [Own.RVal.asArr_loc] at hxs
    cases hc : H.cell? ℓ with
    | none => simp [hc] at hxs
    | some c =>
      cases c with
      | dead => simp [hc] at hxs
      | live rc m b =>
        simp only [hc] at hxs
        split at hxs
        · next hkey =>
          cases hxs
          exact hp ℓ w rc m b hc (hbody ℓ rc m b rfl hc hkey.1 hkey.2) (hk ℓ rfl) x hx
        · cases hxs
  | ctor0 c =>
    simp only [Own.RVal.asArr] at hxs
    split at hxs
    · cases hxs
      cases hx
    · cases hxs
  | lit _ => simp [Own.RVal.asArr] at hxs
  | erased => simp [Own.RVal.asArr] at hxs

end IxCC.Cfg.Rc.Proof.Array.Cells
